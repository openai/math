module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Stock.Etch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Fits
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Alias

/-!
# Pixel: echo in port

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

set_option linter.unusedSectionVars false

open Real TimeGroup Set Filter _root_.Topology
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]


variable {B : Type} [Fintype B]

open Light

def Heard (e : Echo K) (i : e.I) (x : TimeGroup K) : Prop :=
  ∃ n, 0 < e.deep i n x

structure Pod (R : Rates K) (q : Nat.Primes) (c : ℝ)
    (α : B → TimeGroup K → ℝ) (ε : ℝ) (e : Echo K) : Prop where
  span (x) : 0 < e.P x → InPort q c x
  chamber : e.Chamber R (pier q)
  port {i x} : Heard e i x → InPort q c x
  read {i x} : Heard e i x → ∀ b,
    |cuffed c (α b) x - cuffed c (α b) (e.tag i)| ≤ ε

variable {l m : LieQuotient K} {q : Nat.Primes} {α : B → TimeGroup K → ℝ}
  {c A T ε : ℝ} {P : Profile K}

lemma Fits.clear (f : Fits m A T P α)
    (h : ∀ x, 0 < P x → InPort q c x)
    (g : Good l q) (r : ∀ b, Letter l (α b)) :
    (f.stock (some c)).Clear (pier q) :=
  fun x y o a b => funext fun i => o.cuffed_eq g (h x a) (h y b) (r i)

variable (R : Rates K) [R.Valid]

lemma Fits.pod (f : Fits m A T P α)
    (h : ∀ x, 0 < P x → InPort q c x)
    (g : Good l q) (r : ∀ b, Letter l (α b)) (δ : exp (-T) / 2 ≤ ε) :
    Pod R q c α ε ((f.stock (some c)).echo R false (sail R m A T (pier q))) := by
  let s := f.stock (some c)
  have cl := f.clear h g r
  refine ⟨h, s.chamber (s.sail_pays R cl) cl, ?_, ?_⟩
  · rintro i x ⟨n,p⟩
    exact h x (s.deep_trace i p)
  · rintro i x ⟨n,p⟩ b
    exact (s.deep_close i p b).trans δ

lemma pod_exists (hp : Gentle P) (h : ∀ x, 0 < P x → InPort q c x)
    (g : Good l q) (r : ∀ b, Letter l (α b)) (pos : 0 < ε) :
    ∃ e : Echo K, e.P = P ∧ Pod R q c α ε e := by
  obtain ⟨m,p,j⟩ := (hp.eventually.and (eventually_ge_atTop l)).exists
  obtain ⟨A,f⟩ := fits_large p (fun b => (r b).mono j)
  obtain ⟨T,f,t⟩ := (f.and (tendsto_exp_neg_atTop_nhds_zero.eventually
    (ge_mem_nhds pos))).exists
  change exp (-T) ≤ ε at t
  exact ⟨_,rfl,f.pod R h g r (by linarith)⟩

variable {R}

lemma Pod.gentle {e} (p : Pod R q c α ε e) : Gentle e.P :=
  p.chamber.comb.large.gentle


end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
