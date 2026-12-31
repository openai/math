module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Slab.Tones

/-!
# Open estimates on the slab: interface

The Rf field estimates (cf. Rf3–8) split into

* Deterministic estimates in open orientation prices
* High-probability evaluation and closure of the bills

Here is the seam between the two, `ScoreAPI`. We use batches of trajectories,
parametrized by an arbitrary P, with valid seeds and following the field evolution
equations. The most useful batches have their remainder histories in an
Rf5.4 cluster. See `Prices` for the estimates required.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Slab

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Micro Ultra Set

/-- Trajectories to be run up to some time. -/
structure Scene (I K : Type) where
  r : ℝ → FSeq 3 I
  F : ℝ → Blocks I K

/-- Which array we will evaluate in Wick noise.
The side cases use a Bool: false for the raw source, true for its response. -/
inductive View
  | state (b : Grade)
  | change (b : Grade)
  | side (b : Side) (g : Bool)
  deriving Fintype

namespace View

@[instance_reducible] def lbl : View → Type → Type
  | .state b | .change b => b.lbl
  | .side b _ => b.lbl

def deg : View → ℕ
  | .state b | .change b => b.deg
  | .side b _ => b.deg

variable {K : Type}

instance (v : View) [Fintype K] : Fintype (v.lbl K) :=
  match v with
  | .state b | .change b => (inferInstance : Fintype (b.lbl K))
  | .side b _ => (inferInstance : Fintype (b.lbl K))

def slots (v : View) : v.lbl K ≃ (Fin v.deg → K) :=
  match v with
  | .state b | .change b => b.slots
  | .side b _ => b.slots

abbrev wick {E : Type} [AddCommMonoid E] [Module ℝ E]
    (v : View) [Fintype K] (g : K → ℝ) : (v.lbl K → E) →ₗ[ℝ] E :=
  wickEval v.slots g

def InBand [Freq] : View → Hy ℝ → Prop
  | .state b | .change b => b.piece.InBand
  | .side _ _ => fun _ => True

/-- Fee for a dyadic piece, prior to Bernstein. -/
def rate : View → ℝ → ℝ → ℝ
  | .state b => fun N p => b.piece.size N p / bern p
  | .change b => fun N p => b.piece.dsize N p / bern p
  | .side _ g => Loose.sideFee g

end View

scoped instance (priority := 450) (v : View) {K : Hy Type} [Testable K] :
    Testable (v.lbl K) := by
  cases v <;> unfold View.lbl <;> exact inferInstance

variable {I : Type} {X : Indices}

namespace Scene

variable {K : Type} [Fintype K]

structure Honest (s : Sys I X) (N T : ℝ) (z : Scene I K) : Prop where
  hist : Admissible N (radius N) T z.r
  cap : ∀ t ∈ Icc 0 T, Capped N (z.r t)
  fields : IsFields s N T z.r z.F

theorem Honest.restrict {s : Sys I X} {N T : ℝ} {z : Scene I K}
    (h : Honest s N T z) {t : ℝ} (ht : t ∈ Icc 0 T) : Honest s N t z where
  hist := h.hist.restrict ht
  cap u hu := h.cap u (Icc_subset_Icc_right ht.2 hu)
  fields := h.fields.mono ht.2

variable (z : Scene I K) (s : Sys I X) (N : ℝ)

abbrev snap (t : ℝ) := s.snap N t (z.r t) (z.F t)
abbrev source (t : ℝ) := s.fieldSrc N t (z.r t) (z.F t)
abbrev speed (t : ℝ) := s.fieldD N t (z.r t) (z.F t)

abbrev wave (t : ℝ) := z.F t .a

/-- Arrays to be evaluated. -/
def showAt (t : ℝ) : (v : View) → v.lbl K → FSeq 3 I
  | .state b => z.F t b
  | .change b => z.speed s N t b
  | .side b false => (z.snap s N t).side b
  | .side b true => fun k =>
      respond (s.lin N) 0 (fun u => (z.snap s N u).side b k) t

/-- Normalized response to the source of V¹ (for the sharp estimate). -/
abbrev rebate (t : ℝ) (i : K) :=
  collect (s.gen N .soft z.r) (Mode.tight.rate N) (Mode.tight.factor N)
    (fun u => z.source s N u .v1 i) t

theorem Honest.capped [Fintype I] {s : Sys I X} {N T : ℝ} {z : Scene I K}
    (h : Honest s N T z) (hs : GenBase N s) (hN : 1 ≤ N)
    {t : ℝ} (ht : t ∈ Icc 0 T) (v : View) (k) :
    Capped N (z.showAt s N t v k) := by
  rcases v with b | b | ⟨b, _|_⟩
  · exact h.fields.capped ht b k
  · exact s.capped_fieldD hN t (z.r t) (h.fields.capped ht) b k
  · exact s.capped_side hN t (z.r t) (h.fields.capped ht) b k
  · exact (hs.lin_fgen hN isPreconnected_Icc).respond_supported
      (left_mem_Icc.mpr h.hist.time.1) ht
      (hs.side_on continuousOn_id h.hist.continuousOn h.fields.cont b k)
      (fun u hu => s.capped_side hN u (z.r u) (h.fields.capped hu) b k)

end Scene

open Freq (N)

variable [Engine] [Freq] {P K : Hy Type} [∀ [UIdx], Fintype K]

/-- White estimate on the coefficients (noise label input, spatial output). -/
def White (b : Budget) {L : Hy Type}
    (w : Family (P → L → FSeq 3 I)) (f : Hy ℝ) : Prop :=
  Open b (mask2 false true) (fun j ik => w j ik.1 ik.2) f

/-- Frequency and white estimate for one view. -/
structure Cost (v : View) (p : Hy ℝ)
    (w : Family (P → v.lbl K → FSeq 3 I)) : Prop where
  white : White subpow w (v.rate N p)
  off : ¬v.InBand p → ∀ (j : Family P) (k : Family (v.lbl K)), Dust (w j k)

structure Ready [Fintype I] (s : Hy (Sys I X)) (T : Hy ℝ) (Z : Family (P → Scene I K)) : Prop where
  good : Good s
  time : Ev (T ∈ Icc 0 1)
  honest : Ev (∀ j, (Z j).Honest s N T)
  seed : Seed (fun j => (Z j).F 0)
  card : Fintype.card K ≲[poly] 1

def Clustered (T d : Hy ℝ) (Z : Family (P → Scene I K)) : Prop :=
  Ev (Cluster N (radius N) T d (range fun j => (Z j).r))

/-- Soft prices on a clustered batch. -/
structure SoftPrices (s : Hy (Sys I X)) (t : Hy ℝ) (Z : Family (P → Scene I K)) : Prop where
  view (v : View) {p : Hy ℝ} : Dyad p →
    Cost v p (fun j k => lpBand p ((Z j).showAt s N t v k))
  whole : White subpow (fun j i => (Z j).wave t i) (baseFee N)

/-- Sharp prices for lp(A), the H¹ source, and V¹ normalized response.
These are required only for a single trajectory. -/
structure SoloPrices (s : Hy (Sys I X)) (t p : Hy ℝ) (Z : Family (P → Scene I K)) : Prop where
  wave (l : ℝ) : White sharp (fun j i => lpBand p ((Z j).wave t i))
    (baseFee N * wt N p ^ l)
  charge (l : ℝ) : White sharp (fun j i => lpBand p ((Z j).source s N t .h1 i))
    (baseFee N * wt N p ^ l * N ^ (-1.01 : ℝ))
  rebate : White sharp (fun j i => lpBand p ((Z j).rebate s N t i)) (Tight.settle N p)

/-- Offers on a batch, including the distinguished estimate on A for sharp
hp evaluation. The latter uses clustering at a frequency-dependent scale;
the fee is inflated but still sharply rapid in frequency. -/
structure Prices (s : Hy (Sys I X)) (T t : Hy ℝ) (Z : Family (P → Scene I K)) : Prop where
  soft {d : Hy ℝ} : Ev (1 ≤ d) → 1 ≺ₛ d → Clustered T d Z → SoftPrices s t Z
  wave {p : Hy ℝ} : Dyad p → Clustered T (max 1 (p / N)) Z → ∀ l : ℝ,
    White sharp (fun j i => lpBand p ((Z j).wave t i))
      (baseFee N * wt N p ^ l * Real.exp (radius N ^ 2))
  solo {p : Hy ℝ} : Ev (Subsingleton P) → Dyad p → SoloPrices s t p Z

class ScoreAPI : Prop where
  prices [Freq] [Later] {I : Type} [Fintype I] {X : Indices}
    {P K : Hy Type} [∀ [UIdx], Nonempty P] [∀ [UIdx], Fintype K] [Testable K]
    {s : Hy (Sys I X)} {T : Hy ℝ} {Z : Family (P → Scene I K)}
    (h : Ready s T Z) {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 T)) :
    Prices s T t Z

attribute [irreducible] White Clustered

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Slab
