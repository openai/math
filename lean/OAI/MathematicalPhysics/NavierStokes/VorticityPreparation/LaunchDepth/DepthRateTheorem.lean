module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Screen
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Sharp
public import OAI.Analysis.AsymptoticField.Length


open OAI.Analysis.AsymptoticField.Hyperfinite
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

/-!
## Admissible data on the spools

In the tail comparison, each spool has a fixed thread: one can think
of conormal regularity in adapted coordinates. We require all launch
data laced, i.e., belonging to that algebra.

The guard hypothesis handles a specific nonlinear inverse. At setting zero
of the tension-disc parameter, W is horizontal and a normalization
denominator remains laced, under multiplication of W by any slow
matrix isometric on horizontal vectors.
-/

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth

open Analysis.AsymptoticField
open scoped Matrix Matrix.Norms.Elementwise

variable [Scale]

/-- State fields in thread algebras of the rooms. -/
structure State.Laced (T : Bool → Thread) (w : State) : Prop where
  x (b) (j) : (T b).has (fun p => w.x b p j)
  N (b) (j) : (T b).has (fun p => w.N b p j)

/-- Force fields in thread algebras of the rooms. -/
structure Force.Laced (T : Bool → Thread) (F : Force) : Prop where
  W (b) (j) : (T b).has (fun p => F.W b p j)
  a (b) : (T b).has (F.a b)
  d (b) : (T b).has (F.d b)

/-- Extra force conditions at zero disc parameter; see module. -/
structure Force.Guard (T : Bool → Thread) (F : Force) : Prop where
  horizontal (b) (p) : F.W b p 2 = 0
  den (b) {M : AsymptoticVector3 → AsymptoticMatrix3} : Band 1 M 1 →
    (∀ p v, v 2 = 0 → ‖M p *ᵥ v‖ = ‖v‖) →
    (T b).has (fun p => MovingDomain.Plummer.rad (F.d b p) (M p *ᵥ F.W b p))

/-!
## Instantaneous hypotheses for the depth rates

We now specify the extra hypotheses on a screen needed for
peeling and the rates theorem. They fall into three families:

* `mask`: sparse dependence on bits of a suppression mask;
* `ripple`: sparse dependence (frequencies in a suitable
  additive set) on a phase offset common to an interval of levels;
* `hole`: spectral dependence (depth rates) as a suppressed
  interval of levels changes length.

The first two use pointwise assumptions (`Scene.Plain`). The last
uses analyticity in twists at local widths (debt), and flatness
after untwisting. We only need these properties of instantaneous
scene coefficients, and their propagation by instantaneous shell
operators.
-/

open Asymptotic.Wind Set

variable {I : Type} {I₀ : ℕ → Type} [Model I I₀]

def Scene.horiz (k : Scene) (b : Bool) (p : AsymptoticVector3)
    (v : AsymptoticVector3) : AsymptoticVector3 :=
  k.h⁻¹ • (k.A b p *ᵥ v)

/-- Inverse length with smoothing, in the normalized horizontal frame. -/
def Scene.baseline (k : Scene) (b : Bool) (p : AsymptoticVector3)
    (v : AsymptoticVector3) (d : 𝓡) : 𝓡 :=
  MovingDomain.Plummer.rad d (k.horiz b p v)

/-- Pointwise requirements at a varying scene. Includes preservation
by P (for admissible fields). -/
structure Scene.Plain (e : EvalParams) (sh : Shade I) (k : I → Scene) : Prop where
  A (b p j l) : sh.fit (fun i => (k i).A b p j l) 0
  B (b p j l) : sh.fit (fun i => (k i).B b p j l) 0
  hinv : sh.fit (fun i => (k i).h⁻¹) 0
  gate : sh.fit (fun i => (k i).gate) 0
  base (b p) {v : AsymptoticVector3} {d : 𝓡} : v 2 = 0 → max ‖v‖ ‖d‖ = 1 →
    sh.fit (fun i => (k i).baseline b p v d) 0
  P {f : I → Bool → AsymptoticVector3 → AsymptoticVector3} {M} :
    (∀ b, NearlyInternal (fun q : I × AsymptoticVector3 => f q.1 b q.2)) →
    (∀ i, Source e (f i) M) →
    (∀ b p j, sh.fit (fun i => f i b p j) 0) →
    ∀ b p j, sh.fit (fun i => (k i).P (f i) b p j) 0

/-- Column weights in the deep case. Zero in the shallow case. -/
def colWeight (deep : Bool) (j : Fin 3) : ℤ :=
  if deep then (if j = 2 then 2 else -1) else 0

/-- Scene hypotheses used as a suppressed gap changes length. -/
structure Scene.Flats (e : EvalParams) (deep : Bool) (c d : ℝ)
    (R : Bool → Bundle I) (k : I × 𝓡 × 𝓡 → Scene) : Prop where
  A (b j l) : (R b).Flat (fun q => (k q.1).A b q.2 j l) (colWeight deep l)
  B (b j l) : (R b).Flat (fun q => (k q.1).B b q.2 j l) (-colWeight deep j : ℤ)
  hinv (b) : (R b).Flat (fun q => (k q.1).h⁻¹) (-colWeight deep 0 : ℤ)
  gate (b) : (R b).Flat (fun q => (k q.1).gate) 0

  base (b θ φ p) {v : AsymptoticVector3} {δ : 𝓡} : v 2 = 0 → max ‖v‖ ‖δ‖ = 1 →
    (R b).shade.fit (fun i => (k ((R b).label i θ φ p).1).baseline b p v δ) 0
  frame (b i θ φ) : ∃ M : AsymptoticVector3 → AsymptoticMatrix3,
    Band 1 M 1 ∧ ∀ p (v : AsymptoticVector3), v 2 = 0 →
    (k ((R b).label i θ φ p).1).horiz b p v = M p *ᵥ v

  P {f : I × 𝓡 × 𝓡 → Bool → AsymptoticVector3 → AsymptoticVector3} {M w} :
    (∀ b, NearlyInternal (fun q : (I × 𝓡 × 𝓡) × AsymptoticVector3 => f q.1 b q.2)) →
    (∀ i, Source e (f i) M) →
    (∀ b j, ((R b).sharp c d).fit (fun q => f q.1 b q.2 j) w) →
    ∀ b j, (R b).Flat (fun q => (k q.1).P (f q.1) b q.2 j) w

namespace Hole
variable (h : Hole I)

open Classical in
def deep (a : Hyper ℕ) : Bool := decide (h.s ≤ a)

/-- Budget on the shallow twist for the gap problem. -/
def thetaFreq (s : Single) : ℝ := ‖s.len h.s‖

/-- Budget on the deep twist (only for a deep visit). -/
def phiFreq (s : Single) (a : Hyper ℕ) : ℝ :=
  if h.deep a then ‖s.len (a - h.s)‖ else 0

def stretch (s : Single) (i : I) : 𝓡 := s.len (h.stop i)

def bundle (s : Single) (ni : NearlyInternal (h.stretch s))
    (sh : Shade I) (T : Bool → Thread) (b : Bool) : Bundle I where
  shade := sh
  thread := T b
  D := h.stretch s
  ni := ni

def visit (s : Single) (cap : Hyper ℕ) (v : I → Visit) (i : I × 𝓡 × 𝓡) : Visit :=
  (v i.1).turn (h.offset s cap i.1 i.2.1 i.2.2)

/-- A family of visits for insertions at the hole, corresponding
to a single visit at depth `a`. -/
structure Aligned (cap : Hyper ℕ) (v : I → Visit) (a : Hyper ℕ) : Prop where
  ni : Visit.Family v univ
  valid (i) : (v i).Valid cap
  depth (i) : (v i).depth = h.ins i a
  time (i j) : (v i).time = (v j).time
  angle (i j t) : t ≤ a → (v i).angle (h.ins i t) = (v j).angle (h.ins j t)

end Hole

namespace Screen

/-- Screen hypotheses on masked, rippled and gap visits. -/
structure Tint (e : EvalParams) (s : Single) (cap : Hyper ℕ)
    (sh : Shade 𝓡) (K : Screen) : Prop where
  mask {I : Type} {I₀ : ℕ → Type} [Model I I₀] [Nonempty I]
    {S : Shade I} {μ : I → Mask} (rule : MaskRule S s.α μ)
    {v : Visit} (hv : v.Valid cap) :
    Scene.Plain e S (fun i => K (μ i) v)

  ripple (μ : Mask) {v : Visit} (hv : v.Valid cap) (l r : Hyper ℕ) (hr : r ≤ cap) :
    Scene.Plain e sh (fun θ => K μ (v.turn (s.ripple l r θ)))

  hole {I : Type} {I₀ : ℕ → Type} [Model I I₀] [Nonempty I]
    (h : Hole I) (valid : h.Valid s.m) (start : h.s ≤ cap)
    {S : Shade I} (spectral : h.Spectral s S)
    {μ : I → Mask} (hμ : NearlyInternal μ) {v : I → Visit} {a}
    (masked : h.Masked μ a) (aligned : h.Aligned cap v a)
    (ni : NearlyInternal (h.stretch s))
    (T : Bool → Thread) :
    Scene.Flats e (h.deep a) (h.thetaFreq s) (h.phiFreq s a)
      (h.bundle s ni S T) (fun i => K (μ i.1) (h.visit s cap v i))

end Screen

/-! ## The correction goal and the setup -/

/-- Successful short-versus-long correction, in tiny signature evaluation.

On laced data (e.g., conormal data) with planar zero-input and guarded
force with zero tension at zero-input, the order-zero state is unchanged,
as is the off-plane first variation. The full output remains laced.
-/
def Reader.Correction (e : EvalParams) (r : Reader Excursion.Spot)
    (U : Excursion.Schedule Excursion.Spot) : Prop :=
  ∀ (w : 𝓡 → State) (F : 𝓡 → Force),
    State.Disk e w → Force.Disk e F →
    (w 0).Planar → (F 0).a = 0 →
    ∀ (T : Bool → Thread), (F 0).Guard T →
      (∀ z, ‖z‖ < 1 → (w z).Laced T) →
      (∀ z, ‖z‖ < 1 → (F z).Laced T) →
      ∀ u : 𝓡, ‖u‖ < 1 →
        let y := (r.diskAction e F).sig U u w
        (∀ z, ‖z‖ < 1 → (y z).Laced T) ∧
          (∀ j : Reader.TestDisk, j.bad → j.eval y = j.eval w)

namespace Rate

/-- Assumptions of the rate theorem. -/
structure Setup (e : EvalParams) (s : Single) (d : Excursion.Drum) (K : Screen) where
  sh : Shade 𝓡
  valid : d.Valid
  m : d.w.m = s.m
  cap : s.fits d.cap
  ok : K.OK e d.cap
  tint : K.Tint e s d.cap sh
  notch : Notch sh d.w.scheme.n

end Rate
end VorticityPreparation.LaunchDepth

/-! ## Insertion API -/

namespace VorticityPreparation.LaunchDepth.Hole
open Set Analysis.AsymptoticField Asymptotic.Wind
open scoped FastCol

variable {I : Type} (o : Hole I) (i : I) {a t : Hyper ℕ}

theorem ins_low (h : a < o.s) : o.ins i a = a := by
  transfer n [h]
  exact ite_eq_left h

theorem ins_high (h : o.s ≤ a) : o.ins i a = a + o.gap i := by
  transfer n [h]
  exact ite_eq_right (not_lt.mpr h)

@[simp] theorem ins_s : o.ins i o.s = o.stop i := o.ins_high i le_rfl

@[simp] theorem ins_zero : o.ins i 0 = 0 := o.ins_low i o.pos

theorem le_ins : a ≤ o.ins i a := by
  transfer n
  split
  · exact le_rfl
  · exact Nat.le_add_right ..

theorem strictMono_ins : StrictMono (o.ins i) := by
  intro a b h
  rcases lt_or_ge a o.s with ha | ha
  · rw [o.ins_low i ha]
    exact h.trans_le (o.le_ins i)
  · rw [o.ins_high i ha, o.ins_high i (ha.trans h.le)]
    exact add_lt_add_left h _

@[simp] theorem ins_lt_ins : o.ins i t < o.ins i a ↔ t < a :=
  (o.strictMono_ins i).lt_iff_lt

@[simp] theorem ins_le_ins : o.ins i t ≤ o.ins i a ↔ t ≤ a :=
  (o.strictMono_ins i).le_iff_le

theorem le_stop : o.s ≤ o.stop i := le_self_add

theorem ins_or_gap (t : Hyper ℕ) :
    (∃ u, o.ins i u = t) ∨ (o.s ≤ t ∧ t < o.stop i) := by
  rcases lt_or_ge t o.s with h | h
  · exact .inl ⟨t, o.ins_low i h⟩
  rcases lt_or_ge t (o.stop i) with h' | h'
  · exact .inr ⟨h, h'⟩
  refine .inl ⟨t - o.gap i, ?_⟩
  transfer n [h']
  split <;> omega

theorem s_le_of_le_ins (h : o.s ≤ o.ins i a) : o.s ≤ a := by
  by_contra! e
  rw [o.ins_low i e] at h
  exact not_lt.mpr h e

open Classical in
theorem ins_sub (a t) :
    o.ins i a - o.ins i t =
      if o.s ≤ a ∧ t < o.s then a - t + o.gap i else a - t := by
  split <;> rename_i h <;> transfer n [h] <;> split_ifs <;> omega

theorem ni_ins_right : NearlyInternal (o.ins i) := by ni_hyper

variable [Scale]

/-- Reindex across a hole, for summands supported off the hole. -/
theorem sum_insert
    {E : Type} {E₀} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
    {S T : Hyper (Finset ℕ)} (h : S.card.Poly) (ht : T.card.Poly)
    (cart : ∀ j, o.ins i j ∈ T ↔ j ∈ S) {f : Hyper ℕ → E}
    (hf : NearlyInternalOn f T.carrier)
    (gap : ∀ k ∈ T, o.s ≤ k → k < o.stop i → f k = 0) :
    T.sum f = S.sum (fun j => f (o.ins i j)) := by
  obtain ⟨e, he⟩ := NearlyInternalOn.hyper_extension (o.ni_ins_right i)
  have he' j : e j = o.ins i j := he trivial
  symm
  refine Hyper.sum_inj h ht e ?_ ?_ hf ?_ (fun _ _ => by rw [he'])
  · rw [show (fun x => e x) = _ from funext he']
    exact fun j hj => (cart j).mpr hj
  · rw [show (fun x => e x) = _ from funext he']
    exact (o.strictMono_ins i).injective.injOn
  · intro k hk hy
    rcases o.ins_or_gap i k with ⟨j, rfl⟩ | ⟨hs, he⟩
    · exact (hy ⟨j, (cart j).mp hk, he' j⟩).elim
    · exact gap k hk hs he

variable {I₀ : ℕ → Type} [Model I I₀]

omit [Scale] in
theorem ni_ins (hn : NearlyInternal o.gap) :
    NearlyInternal (fun q : I × Hyper ℕ => o.ins q.1 q.2) := by
  ni_hyper <;> fun_prop

variable {o} {s : Single}

theorem Valid.fits_stop (h : o.Valid s.m) : s.fits (o.stop i) :=
  let ⟨_, hb, hi⟩ := h.height
  Single.fits.mono hb (hi i)

theorem Valid.fits_gap (h : o.Valid s.m) : s.fits (o.gap i) :=
  (h.fits_stop i).mono le_add_self

open Classical

omit [Model I I₀] in
theorem wid_sub (o : Hole I) (b i) :
    s.wid (o.ins i a - o.ins i b) =
      s.wid (a - b) * (if o.s ≤ a ∧ b < o.s then s.wid (o.gap i) else 1) := by
  rw [ins_sub]
  split
  · exact s.wid_add _ _
  · rw [mul_one]

end VorticityPreparation.LaunchDepth.Hole

end

end OAI.MathematicalPhysics.NavierStokes
