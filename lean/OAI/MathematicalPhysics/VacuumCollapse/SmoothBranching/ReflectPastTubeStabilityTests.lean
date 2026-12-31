module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Stability.Spectrum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectPastTubeWardSymbol

/-!
# Trilinear tests in tube continuation

Contract `TriAPI`. These are estimates of integrated quantities on a slab
for the stability proof. See ADS ("A priori estimates for the difference...",
trilinear estimates, file atube). Inputs are understood as already localized
in a spacetime box and normalized (so that coefficients can be frozen).
We give Fourier conditions for the estimates to hold. As usual n=w⁻².

* Leading-order characterizations can be given at the generic sample
  (here spacetime frequency); see `ear`. At a sample, we only have to
  understand quantities up to errors with a power gain.
* `Acoustic` for the kinetic polarizations. We also identify packets
  `Tangent` satisfying a propagation constraint from a flux argument
  (thus not needing angular multipliers in the trilinear estimates).
* Test I couples two waves from the variation with a fixed carrier
  from the background (amplitude factors can already be absorbed).
* Test Ic is the commuted analogue.
* Test II couples a variation coframe and a wave interaction. For
  significant frequencies of this coframe we impose kinetic-symbol
  constraints `Transfer` including at lower frequency.
* `Blend` convenient closure under small-list superposition.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

namespace ADS.Tube.Stability
open scoped Extensions.Matrix RealArith Ultra.Grow

open Ultra Filter CEFE Topology
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix

open CEFE.Wave (kin quad)

variable [Setup]

abbrev Legs := Frm (V 4)

def pitch (k : Axis) : ℝ := ‖Micro.freq k‖
def dir (k : Axis) : V 4 := (pitch k)⁻¹ • Micro.freq k

def Fast (k : Hy Axis) : Prop :=
  w^(-2 : ℝ) ≲[loss] pitch k

def High (k : Hy Axis) : Prop :=
  w^(-1 : ℝ) ≲[loss] pitch k

def Resonant (m : Hy Mtx) (k : Hy Axis) : Prop :=
  Gain Size 0 (quad m (dir k))

/-! ## Positivity -/

/-- Time-time. -/
def flux (m : Mtx) (a c : Pot) : ℝ :=
  m.det * (JC (colegs m) a c 0 0)

/-- Transverse energy. -/
def fee (m : Mtx) (y : V 4) (a c : Pot) : ℝ :=
  m.det * dot4 (pull₁ m⁻¹ y) (contract4 y (JC (colegs m) a c))

/-- A pair (cosine/sine) of sampled modes satisfying the kinetic
polarization condition and a longitudinal exclusion inequality. -/
structure Doublet (m : Hy Mtx) (k : Hy Axis) (C : ℝ)
    (a : Hy (Bool → Pot)) : Prop where
  size (t : Bool) : Size 0 (a t)
  fast (t : Bool) : ¬Gain Size 0 (a t) → Fast k
  kinetic (t : Bool) : Gain Size 0 (kin m (dir k) (a t))
  gauge : Favor (C * (∑ t, ‖wedgeK (dir k) (a t)‖) - ∑ t, ‖a t‖)

/-! ## Wave packets -/

structure Sound (m : Hy Mtx) (k : Hy Axis) (a : Hy Pot) : Prop where
  size : Size 0 a
  kinetic : Gain Size 0 (kin m (dir k) a)
  survives : ¬Gain Size 0 a → Fast k ∧ Resonant m k

structure Acoustic (m : Hy Mtx) (u : HF Pot) : Prop where
  fine : Ev (Fine u)
  sounds : ∀ᶠ s in ear, ∀ t, Sound m s.idx (s.coeff t u)

/-- Geometry of a sheet. Covector y₁=p is optical.
y₂, y₃ are transverse gradients. -/
structure Scene (m : Hy Mtx) (p : Hy (V 4)) (y : Hy (Frm (V 4))) : Prop where
  margin : Within Sym.Bright (m,p,y 2)
  size (i : Fin 4) : Size 0 (y i)
  one : Ev (y 1 = p)
  transverse (i : Fin 4) : 2 ≤ i → Ev (Sym.dotQ m (y i) p = 0)
  dual : ∃ z : Hy (Frm (V 4)), (∀ i : Fin 4, Size 0 (z i)) ∧
    Ev (∀ i j, y i ⬝ᵥ z j = if i = j then 1 else 0)

structure Tangent (m : Hy Mtx) (y : Hy (Frm (V 4))) (u : HF Pot) : Prop
    extends Acoustic m u where
  alongside : ∀ᶠ s in ear, ∀ t, ¬Gain Size 0 (s.coeff t u) →
    ∀ i : Fin 4, 2 ≤ i → Gain Size 0 (Sym.dotQ m (y i) (dir s.idx))

/-- Condition ruling out a correction term; will follow by divergence. -/
def Across (m : Hy Mtx) (p : Hy (V 4)) (f g : HF Pot) : Prop :=
  Gain Size 0 (mean (fun x => contract4 p (JC (colegs m) (f x) (g x))))

/-- Shift by a frequency ∼n in the p direction. -/
def Carrier (p : Hy (V 4)) (k : Hy Axis) : Prop :=
  ∃ c : Hy ℝ, (c ≐[loss] 1) ∧
    Gain Size 0 (w^(2:ℝ) • Micro.freq k - c • p)

/-- Modulate a field by a cosine or sine mode. -/
def modulate {E : Type} [SMul ℝ E] (k : Axis) (t : Bool) (u : Fld E) := fun x => tone k t x • u x

/-! ## Test terms -/

/-- Test I at amplitude h. -/
def testOne (m : Mtx) (I : Tcr) (h a c : Pot) : V 4 :=
  pair13 h (HJ I (JC (colegs m) a c))

/-- Commutator integrand at coframe amplitude e; the input A is
thought of as a gradient array. -/
def testGrad (e : Legs) (A : Frm Pot) (c : Pot) : V 4 :=
  pair13 c (d₂ (fun i => kinetic e (A i)))

/-- Test II at amplitude h and frequency p. -/
def testTwo (p : V 4) (h : Pot) (e : Legs) (a : Pot) : V 4 :=
  pair13 a (kin (legsMat e) p h)

/-! ## Test II setup -/

/-- Constraint at k on the coframe variation from the structure
equations. At high frequencies:
* corresponding potential C solves the kinetic symbol equation with
  source along ppH;
* torsion symbol prescribes coframe e modulo gauge;
* k cannot be too large;
* k is also null if comparable to n.
-/
def Transfer (m : Hy Mtx) (p : Hy (V 4)) (k : Hy Axis) (e : Hy Legs) : Prop :=
  Size 0 e ∧
  (High k → ¬Gain Size 0 e →
    (∃ (C : Hy Pot) (r s : Hy ℝ), Size 0 C ∧ Size 0 r ∧ Size 0 s ∧
      Gain Size 0 (kin m (dir k) C - r • Sym.ppH m p) ∧
      Gain Size 0 (wedgeK (dir k) e - s • Sym.torsionSrc m C)) ∧
    Size (-2) (pitch k) ∧ (Fast k → Resonant m k))

/-- Cross current constraint for the wave interaction: negligible
at low frequencies and leading symbol divergence free. -/
structure Beat (k : Hy Axis) (j : Hy Current) : Prop where
  size : Size 0 j
  high : ¬Gain Size 0 j → High k
  div : Gain Size 0 (contract4 (dir k) j)

/-- Closure under sums with subpower-cardinality. -/
inductive Blend {X : Type} [AddCommMonoid X] (P : Hy X → Prop) : Hy X → Prop
  | atom {x : Hy X} (h : P x) : Blend P x
  | congr {x y : Hy X} (h : Blend P @x) (e : Ev (x = y)) : Blend P y
  | sum {ι : Type} {u : Hy (Finset ι)} {a : Hy (ι → X)}
      (hu : Size 0 (Nat.cast (R := ℝ) u.card))
      (h : ∀ i : Hy ι, Ev (i ∈ u) → Blend P (a i)) :
      Blend P (∑ i ∈ u, a i)

/-- A single wave. Its varying amplitude can be absorbed into u,
giving an acoustic packet. For II we allow a blend of such waves. -/
def Ringing (m : Hy Mtx) (p : Hy (V 4)) (u : HF Pot) (v : HF Pot) : Prop :=
  ∃ (k : Hy Axis) (t : Bool) (g : HF ℝ) (h : Hy Pot), Carrier p k ∧
    Acoustic m (fun x => g x • u x) ∧ Size 0 h ∧ Ev (kin m p h = 0) ∧
    Ev (v = modulate k t (fun x => g x • h))

/-! ## Contract -/

class TriAPI : Prop where
  /-- Positivity of total time-time flux. -/
  positive [Setup] {K : Set Mtx} (hK : IsCompact K)
      (ht : ∀ m ∈ K, Thread m 0) {C : ℝ} (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {m : Hy Mtx} {k : Hy Axis} {a : Hy (Bool → Pot)},
        Ev (m ∈ K) → Doublet m k C a →
          Favor (∑ t, (flux m (a t) (a t) - c * solid (a t) (a t)))

  sounds [Setup] {m : Hy Mtx} (hm : Within (fun m ↦ Thread m 0) m)
      {C : ℝ} (hC : 0 < C) {k : Hy Axis} {a : Hy (Bool → Pot)}
      (ha : Doublet m k C a) (t : Bool) :
    Sound m k (a t)

  /-- Nonnegative transverse energy; when it vanishes the wave at k, if
  nontrivial, travels tangent to y. -/
  transverse [Setup] {m : Hy Mtx} (hm : Within (fun m ↦ Thread m 0) m)
      {C : ℝ} (hC : 0 < C) {k : Hy Axis} {a : Hy (Bool → Pot)}
      (ha : Doublet m k C a) {y : Hy (V 4)} (hy : Size 0 y) :
    Favor (∑ t, fee m y (a t) (a t)) ∧
    (Gain Size 0 (∑ t, fee m y (a t) (a t)) →
      ∀ t, ¬Gain Size 0 (a t) → Gain Size 0 (Sym.dotQ m y (dir k)))

  /-- Test I. -/
  one [Setup] [Ready]
      {m : Hy Mtx} {p : Hy (V 4)} {y : Hy (Frm (V 4))}
      (hs : Scene m p y) {k : Hy Axis} (hk : Carrier p k) {t : Bool}
      {I : Hy Tcr} (hI : Size 0 I) {h : Hy Pot} (hh : Size 0 h) (hp : Ev (kin m p h = 0))
      {f g : HF Pot} (hf : Tangent m y f) (hg : Acoustic m g)
      (hx : Across m p f (modulate k t g)) :
    Gain Size 0 (mean (fun x => testOne m I h (f x) (modulate k t g x)))

  /-- Test Ic. -/
  grad [Setup] [Ready]
      {m : Hy Mtx} {p : Hy (V 4)} {y : Hy (Frm (V 4))}
      (hs : Scene m p y) {k : Hy Axis} (hk : Carrier p k) {t : Bool}
      {e : Hy Legs} (he : Size 0 e) (hp : Ev (Sym.sweep m p (legsMat e) = 0))
      {f : HF (Frm Pot)} (hf : Ev (Fine f))
      (ht : ∀ i : Fin 4, Tangent m y (fun x => f x i))
      (hc : ∀ᶠ s in ear, ∀ b, Gain Size 0 (wedgeK (dir s.idx) (s.coeff b f)))
      {g : HF Pot} (hg : Acoustic m g)
      (hx : ∀ i : Fin 4, Across m p (fun x => f x i) (modulate k t g)) :
    Gain Size 0 (mean (fun x => testGrad e (f x) (modulate k t g x)))

  /-- Test II. -/
  two [Setup] [Ready]
      {m : Hy Mtx} {p : Hy (V 4)} {y : Hy (Frm (V 4))}
      (hs : Scene m p y)
      {e : HF Legs} (he : Ev (Fine e))
      (ht : ∀ᶠ s in ear, ∀ t, Transfer m p s.idx (s.coeff t e))
      {u v : HF Pot} (hu : Ev (Fine u)) (hv : Ev (Fine v))
      (hb : Blend (Ringing m p u) v)
      (hj : ∀ᶠ s in ear, ∀ t, Beat s.idx (s.coeff t (fun x => JC (colegs m) (u x) (v x)))) :
    Gain Size 0 (mean (fun x => testTwo p (v x) (e x) (u x)))

/-! ## Blend lemmas -/
namespace Blend

variable {X Y : Type} [AddCommMonoid X] [AddCommMonoid Y]
  {P : Hy X → Prop} {Q : Hy Y → Prop} {x y : Hy X}

lemma sum_fin {ι : Type} [Fintype ι] {f : Hy (ι → X)}
    (h : ∀ i : ι, Blend P (f i)) :
    Blend P (∑ i, f i) := by
  refine sum (Size.const _) fun i _ => ?_
  obtain ⟨i,e⟩ : ∃ j : ι, Ev (i = j) := by
    by_contra! hn
    exact ev_const.mp ((eventually_all.mpr fun j => ev_not.mpr (hn j)).mono fun n h => h (@i n) rfl)
  exact (h i).congr (e.mono fun h => by rw [h])

lemma add (hx : Blend P x) (hy : Blend P y) : Blend P (x+y) := by
  let f : Hy (Bool → X) := fun b => if b then x else y
  have h : ∀ i : Bool, Blend P (f i) := by
    intro i
    cases i <;> assumption
  simpa [f] using sum_fin h

lemma mono {P' : Hy X → Prop} (h : Blend P @x)
    (hp : ∀ z : Hy X, P z → Blend P' z) : Blend P' @x := by
  induction h with
  | atom hx => exact hp _ hx
  | congr _ e ih => exact ih.congr e
  | sum hu _ ih => exact sum hu ih

variable [Module ℝ X] [Module ℝ Y]

lemma map (h : Blend P @x) {L : Hy (X → Y)} (hL : Ev (IsLinearMap ℝ L))
    (hp : ∀ z : Hy X, P z → Blend Q (L z)) : Blend Q (L x) := by
  induction h with
  | atom hx => exact hp _ hx
  | congr _ e ih => exact ih.congr (e.mono fun e => congrArg L e)
  | sum hu _ ih =>
    exact (sum hu ih).congr (hL.mono fun h => (map_sum (h.mk' L) ..).symm)

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
variable {v : ℝ}

omit [FiniteDimensional ℝ E] in
/-- To estimate any linear quantity. -/
lemma gain (h : Blend P @x) {L : Hy (X → E)} (hL : Ev (IsLinearMap ℝ L))
    (hp : ∀ z : Hy X, P z → Gain Size v (L z)) :
    Gain Size v (L x) := by
  induction h with
  | atom hx => exact hp _ hx
  | congr _ e ih => exact gain_congr ih (e.mono fun e => congrArg L e)
  | sum hu _ ih =>
    exact gain_congr (gain_hsum hu ih) (hL.mono fun h => (map_sum (h.mk' L) ..).symm)

omit [FiniteDimensional ℝ G] in
/-- To estimate a frequency pairing (generically). -/
lemma pair (h : Blend P @x) {L : Hy (X → Fld F)} (hL : Ev (IsLinearMap ℝ L))
    {B : Hy (E → F → G)} (hB : Ev (IsBilinearMap ℝ B)) {f : HF E} {t : Bool}
    (hp : ∀ z : Hy X, P z →
      ∀ᶠ s in ear, Gain Size v (B (s.coeff t f) (s.coeff t (L z)))) :
    ∀ᶠ s in ear, Gain Size v (B (s.coeff t f) (s.coeff t (L x))) := by
  induction h with
  | atom hx => exact hp _ hx
  | congr _ e ih =>
    filter_upwards [ih] with s hs
    exact gain_congr hs (e.mono fun e => by rw [e])
  | @sum ι u a hu _ ih =>
    filter_upwards [coeff_hsum (f := f) (a := fun i => L (a i)) hB hu t ih] with s hs
    exact gain_congr hs (hL.mono fun h => by
      have e := map_sum (h.mk' L) a u
      rw [show L _ = _ from e]
      rfl)

end Blend

/-! ## Utilities -/

section
open scoped Toll.Tactic PolyFamily
omit [Setup]

poly_compile [flux, fee, testOne, testGrad, testTwo]

@[toll_rule] lemma bi_flux (m : Mtx) : IsBilinearMap ℝ (flux m) := by poly_fam

@[toll_rule] lemma bi_fee (m : Mtx) (y : V 4) : IsBilinearMap ℝ (fee m y) := by poly_fam

@[toll_rule] lemma bi_testOne (m : Mtx) (I : Tcr) (h : Pot) :
    IsBilinearMap ℝ (testOne m I h) := by poly_fam

@[toll_rule] lemma bi_testGrad (e : Legs) : IsBilinearMap ℝ (testGrad e) := by poly_fam

@[toll_rule] lemma bi_testTwo (p : V 4) (h : Pot) :
    IsBilinearMap ℝ (testTwo p h) := by poly_fam

lemma pitch_nn (k : Axis) : 0 ≤ pitch k := norm_nonneg _

lemma pitch_dir (k : Axis) : pitch k • dir k = Micro.freq k := by
  unfold dir pitch
  by_cases h : Micro.freq k = 0
  · rw [h, smul_zero, smul_zero]
  · exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _

lemma norm_dir {k : Axis} (h : pitch k ≠ 0) : ‖dir k‖ = 1 := by
  rw [dir, norm_smul, norm_inv, Real.norm_of_nonneg (pitch_nn _)]
  exact inv_mul_cancel₀ h

lemma dir_bound (k : Axis) : ‖dir k‖ ≤ 1 := by
  by_cases h : pitch k = 0
  · simp [dir,h]
  · exact (norm_dir h).le

lemma fine_modulate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Fld E} (hu : Fine u) (k : Axis) (t : Bool) :
    Fine (modulate k t u) :=
  ⟨(fine_tone k t).cd.smul hu.cd, fun x z =>
    congrArg₂ (· • ·) ((fine_tone _ _).periodic x z) (hu.periodic x z)⟩

end

lemma val_not_gain {a : ℝ} {x : Hy ℝ} :
    ¬ Gain Size a x ↔ w^a ≲[loss] x := by
  rw [gain_iff_strict]
  constructor
  · intro h
    ugrow [h]
  · intro h h'
    ugrow [h,h']

lemma inv_nonzero {a : ℝ} {x : Hy ℝ} (h : w^a ≲[loss] x) : Ev (x ≠ 0) :=
  ev_not.mpr fun e => (val_not_gain.mpr h) (gain_congr (x := 0) ⟨a+1,by rarith, Size.zero⟩ (e.mono fun h => h.symm))

lemma inv_size {a : ℝ} {x : Hy ℝ} (h : w^(-a) ≲[loss] x) :
    Size a x⁻¹ := by
  refine Size.real.mpr ?_
  have he : Ev (w^(-a) = (w^a)⁻¹) := .of_forall (Real.rpow_neg wpos.le _)
  have hn : Ev (w^(-a) ≠ 0) := .of_forall (wppos _).ne'
  ugrow [h,he,hn]

variable {k : Hy Axis}

lemma dir_size (k : Hy Axis) : Size 0 (dir k) :=
  size_shorter (Size.const 1) (.of_forall (dir_bound _))

lemma Fast.high (h : Fast k) : High k :=
  (wp_bound (by norm_num : (-2 : ℝ) ≤ -1)).trans h

lemma High.ne (h : High k) : Ev (pitch k ≠ 0) := inv_nonzero h

lemma High.unit (h : High k) : Ev (‖dir k‖ = 1) := h.ne.mono fun h => norm_dir h

lemma High.inv (h : High k) : Size 1 (pitch k)⁻¹ := inv_size h

lemma Fast.inv (h : Fast k) : Size 2 (pitch k)⁻¹ := inv_size h

lemma not_fast (h : ¬ Fast k) : Gain Size (-2) (pitch k) :=
  not_not.mp (h ∘ val_not_gain.mp)

lemma not_high (h : ¬ High k) : Gain Size (-1) (pitch k) :=
  not_not.mp (h ∘ val_not_gain.mp)

end ADS.Tube.Stability

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
