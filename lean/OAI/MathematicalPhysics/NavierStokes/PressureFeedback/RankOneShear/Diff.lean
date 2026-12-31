module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.Vector
public import OAI.Analysis.AsymptoticField.JetSymbol
public import OAI.Analysis.AsymptoticField.MatrixCD

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Field size, derivative rates and calculus
-/

open OAI.Analysis.AsymptoticField.SpatialIntegral
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.RankOneShear

open Analysis.AsymptoticField Set Function
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix

variable [Scale]

/-! ## Smallness and support -/

section

variable {X Y Z : Type} {I J : Set 𝓡} {A D : ℝ}

namespace Small
variable [NormedAddCommGroup X] {f : Sheet3 X}

lemma mono (h : Small I f A) (ha : A ≤ D) : Small I f D :=
  fun _ ht x => (h ht x).trans ha

lemma shrink (h : Small I f A) (hi : J ⊆ I) : Small J f A :=
  fun _ ht => h (hi ht)

lemma pull (h : Small I f A) (g : Field3) :
    Small I (fun t x => f t (g t x)) A :=
  fun _ ht _ => h ht _

lemma retime (h : Small I f A) {l} (hj : MapsTo l J I) :
    Small J (fun t => f (l t)) A :=
  fun _ ht => h (hj ht)

lemma congr (h : Small I f A) {g} (k : ∀ t ∈ I, g t = f t) : Small I g A := by
  intro t ht
  rw [k t ht]
  exact h ht

lemma neg (h : Small I f A) : Small I (-f) A :=
  fun _ ht x => (norm_neg _).trans_le (h ht x)

lemma scale [NormedSpace 𝓡 X] (h : Small I f A) (c : 𝓡) : Small I (c • f) (‖c‖ * A) :=
  fun _ ht x => (norm_smul ..).trans_le
    (mul_le_mul_of_nonneg_left (h ht x) (norm_nonneg _))

variable [IsUltrametricDist X] {g : Sheet3 X}

lemma add (h : Small I f A) (k : Small I g D) : Small I (f + g) (max A D) :=
  fun _ ht x => (IsUltrametricDist.norm_add_le_max ..).trans (max_le_max (h ht x) (k ht x))

lemma sub (h : Small I f A) (k : Small I g D) : Small I (f - g) (max A D) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

end Small

namespace Home
variable {f : Sheet3 X}

section
variable [Zero X]

lemma mono (h : Home I A f) (ha : A ≤ D) : Home I D f :=
  fun _ ht _ hx => h ht (ha.trans_lt hx)

lemma shrink (h : Home I A f) (hi : J ⊆ I) : Home J A f :=
  fun _ ht => h (hi ht)

lemma retime (h : Home I A f) {l} (hj : MapsTo l J I) :
    Home J A (fun t => f (l t)) :=
  fun _ ht => h (hj ht)

lemma ball (h : Home I A f) {t} (ht : t ∈ I) :
    support (f t) ⊆ Metric.closedBall 0 A := by
  intro x hx
  exact mem_closedBall_zero_iff.mpr (le_of_not_gt fun k => hx (h ht k))

lemma compact (h : Home I A f) {t} (ht : t ∈ I) : BoundedSupport (f t) :=
  ⟨_, fun _ hx => h ht hx⟩

lemma uniform (h : Home I A f) : UniformSupportOn (uncurry f) I :=
  ⟨_, fun _ ht _ hx => h ht hx⟩

lemma through (h : Home I A f) (hi : IsOpen I) : CompactThrough I f :=
  ⟨_, hi, Subset.rfl, _, h⟩

end

lemma add [AddGroup X] (h : Home I A f) {g} (k : Home I A g) : Home I A (f + g) := by
  intro t ht x hx
  change f t x + g t x = _
  rw [h ht hx, k ht hx, zero_add]

lemma sub [AddGroup X] (h : Home I A f) {g} (k : Home I A g) : Home I A (f - g) := by
  intro t ht x hx
  change f t x - g t x = _
  rw [h ht hx, k ht hx, sub_self]

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]
open Filter

lemma scale (h : Home I A f) (c : 𝓡) : Home I A (c • f) := by
  intro t ht x hx
  change c • f t x = _
  rw [h ht hx, smul_zero]

lemma dx (h : Home I A f) (v : AsymptoticVector3) : Home I A (RankOneShear.dx v f) := by
  intro t ht x hx
  exact cds_zero_near (Eventually.mono (continuous_norm.continuousAt.eventually
    (lt_mem_nhds hx)) (fun _ hy => h ht hy)) [v]

end Home

namespace CompactThrough

lemma shrink [Zero X] {f : Sheet3 X} (h : CompactThrough I f) (hi : J ⊆ I) :
    CompactThrough J f := by
  obtain ⟨_, ho, hs, h⟩ := h
  exact ⟨_, ho, hi.trans hs, h⟩

lemma retime [Zero X] {f : Sheet3 X} (h : CompactThrough I f) {l : 𝓡 → 𝓡} (hl : Continuous l)
    (hj : MapsTo l J I) : CompactThrough J (fun t => f (l t)) := by
  obtain ⟨_, ho, hs, _, h⟩ := h
  exact ⟨_, ho.preimage hl, fun _ ht => hs (hj ht), _, h.retime (fun _ ht => ht)⟩

end CompactThrough

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
  {f : Sheet3 X} {L : X → Y} {B : X → Y → Z}

lemma CompactThrough.scale (h : CompactThrough I f) (c : 𝓡) : CompactThrough I (c • f) := by
  obtain ⟨_, ho, hs, _, h⟩ := h
  exact ⟨_, ho, hs, _, h.scale c⟩

lemma Lin.small (h : Lin L) (hf : Small I f A) :
    Small I (fun t x => L (f t x)) A :=
  fun _ ht x => (h.bound _).trans (hf ht x)

lemma Bi.small (h : Bi B) {g} (hf : Small I f A) (hg : Small I g D) :
    Small I (fun t x => B (f t x) (g t x)) (A * D) :=
  fun _ ht x => (h.bound ..).trans
    (mul_le_mul (hf ht x) (hg ht x) (norm_nonneg _) ((norm_nonneg _).trans (hf ht x)))

lemma Lin.home (h : Lin L) (hf : Home I A f) :
    Home I A (fun t x => L (f t x)) := by
  intro t ht x hx
  beta_reduce
  rw [hf ht hx, h.zero]

lemma Bi.home (h : Bi B) (hf : Home I A f) (g : Sheet3 Y) :
    Home I A (fun t x => B (f t x) (g t x)) := by
  intro t ht x hx
  beta_reduce
  rw [hf ht hx, h.zero_left]

end

/-! ## Spatial rate calculus -/

section

/-- Directions for rate `R`. -/
def dirs (R : ℝ) : Set AsymptoticVector3 := {v | ‖v‖ ≤ R⁻¹}

lemma dirs_anti {R S} (hr : 0 < R) (hrs : R ≤ S) : dirs S ⊆ dirs R :=
  fun _ h => le_trans h (inv_anti₀ hr hrs)

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {I J : Set 𝓡} {R S A D : ℝ}

namespace Band
variable {f : Sheet3 X}

lemma shrink (h : Band I R f) (hi : J ⊆ I) : Band J R f :=
  fun _ ht => h (hi ht)

lemma mono (h : Band I R f) (hr : 0 < R) (hrs : R ≤ S) : Band I S f := by
  intro _ ht
  obtain ⟨_, k⟩ := h ht
  exact ⟨_, fun x => (k x).mono_set (dirs_anti hr hrs)⟩

lemma retime (h : Band I R f) {l} (hj : MapsTo l J I) :
    Band J R (fun t => f (l t)) := fun _ ht => h (hj ht)

lemma congr (h : Band I R f) {g} (k : ∀ t ∈ I, g t = f t) :
    Band I R g := by
  intro t ht
  rw [k t ht]
  exact h ht

variable [ModelVectorSpace X X₀]

/-- Re-price all spatial derivatives at a given time by the uniform size bound. -/
lemma symbol (h : Band I R f) (hs : Smooth I f) (ha : Small I f A) {t} (ht : t ∈ I) :
    CSymbol R⁻¹ (f t) A := by
  obtain ⟨_, hb⟩ := h ht
  exact CSymbol.improve ⟨hs.slice ht, hb⟩ (ha ht)

lemma jet (h : Band I R f) (hs : Smooth I f) (ha : Small I f A) {t} (ht : t ∈ I) (x) :
    JetBound (dirs R) (f t) x A := (h.symbol hs ha ht).jetNorm x

lemma pull (h : Band I R f) {g : Field3}
    (k : ∀ t ∈ I, ∀ x, PositiveOrderJetBound (dirs S) (g t) x (dirs R)) :
    Band I S (fun t x => f t (g t x)) := by
  intro t ht
  obtain ⟨_, h⟩ := h ht
  exact ⟨_, fun x => (h _).comp (k t ht x)⟩

lemma add (h : Band I R f) {g} (k : Band I R g) : Band I R (f + g) := by
  intro t ht
  obtain ⟨_, h⟩ := h ht
  obtain ⟨_, k⟩ := k ht
  exact ⟨_, fun x => (h x).add (k x)⟩

lemma neg (h : Band I R f) : Band I R (-f) := by
  intro t ht
  obtain ⟨_, h⟩ := h ht
  exact ⟨_, fun x => (h x).neg⟩

lemma sub (h : Band I R f) {g} (k : Band I R g) : Band I R (f - g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

lemma scale (h : Band I R f) (c : 𝓡) : Band I R (c • f) := by
  intro t ht
  obtain ⟨_, h⟩ := h ht
  exact ⟨_, fun x => (JetBound.const c).smul (h x)⟩

end Band

variable [ModelVectorSpace X X₀]

omit [ModelVectorSpace X X₀] in
lemma jet_dirDerivWithin (hr : 0 < R) {f : AsymptoticVector3 → X}
    {x} (hf : JetBound (dirs R) f x A) (v) :
    JetBound (dirs R) (dirDerivWithin univ v f) x (‖v‖ * R * A) := by
  rw [mul_assoc, mul_comm R, ← div_inv_eq_mul A]
  exact hf.dirDerivWithin_of_ball_subset (inv_pos.mpr hr) um_box_eq.ge v

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
  [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] [ModelVectorSpace Z Z₀]

variable [FiniteDimensional 𝓡 X]

section
variable {W : Type} {W₀ : ℕ → Type} [Model W W₀]
  [NormedAddCommGroup W] [NormedSpace 𝓡 W]
variable {S : Set W} {x : W}

lemma Lin.jet {L : X → Y} (h : Lin L) {f} (hf : JetBound S f x A) :
    JetBound S (fun y => L (f y)) x A :=
  (hf.clm h.clm).mono (mul_le_of_le_one_left hf.nonneg h.norm)

lemma Bi.jet [FiniteDimensional 𝓡 Y] {B : X → Y → Z} (h : Bi B)
    {f g} (hf : JetBound S f x A) (hg : JetBound S g x D) :
    JetBound S (fun y => B (f y) (g y)) x (A * D) :=
  (hf.bilinear hg h.clm).mono (mul_le_of_le_one_left (mul_nonneg hf.nonneg hg.nonneg) h.norm)

end

lemma Lin.band {L : X → Y} (h : Lin L) {f} (hf : Band I R f) :
    Band I R (fun t x => L (f t x)) := by
  intro t ht
  obtain ⟨_, hf⟩ := hf ht
  exact ⟨_, fun x => h.jet (hf x)⟩

lemma Bi.band [FiniteDimensional 𝓡 Y] {B : X → Y → Z} (h : Bi B)
    {f g} (hf : Band I R f) (hg : Band I R g) :
    Band I R (fun t x => B (f t x) (g t x)) := by
  intro t ht
  obtain ⟨_, hf⟩ := hf ht
  obtain ⟨_, hg⟩ := hg ht
  exact ⟨_, fun x => h.jet (hf x) (hg x)⟩

end

/-! ## Time derivatives: including along paths -/

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]

variable {I J : Set 𝓡} {f : Sheet3 X} {t : 𝓡}

lemma Smooth.common (h : Smooth I f) (k : CompactThrough I f) :
    ∃ O, IsOpen O ∧ I ⊆ O ∧ RegularOn (uncurry f) (O ×ˢ univ) ∧ ∃ R, Home O R f := by
  obtain ⟨_, ho, hs, h⟩ := h
  obtain ⟨_, hp, ht, _, k⟩ := k
  exact ⟨_, ho.inter hp, subset_inter hs ht, h.mono (prod_mono inter_subset_left Subset.rfl),
    _, k.shrink inter_subset_right⟩

lemma Smooth.cdt (h : Smooth I f) {t} (ht : t ∈ I) (x) :
    HasRegularDerivAlongAt t 1 (f · x) (RankOneShear.dt f t x) :=
  ⟨h.timeAt ht x, (dt_dirDerivWithin f t x).symm⟩

lemma Smooth.timeReg (h : Smooth I f) (x) : RegularOn (f · x) I :=
  h.joint.comp (RegularOn.id.prod (.const x)) (fun _ ht => ⟨ht, trivial⟩)

omit [Model X X₀] X₀ in
lemma dt_congr (hi : IsOpen I) {g} (h : EqOn f g I) {s} (hs : s ∈ I) :
    dt f s = dt g s :=
  funext fun x => Filter.EventuallyEq.deriv_eq
    (Filter.Eventually.mono (hi.mem_nhds hs) (fun _ ht => congrFun (h ht) x))

lemma dt_sub (h : Smooth I f) {g} (k : Smooth I g) {s} (hs : s ∈ I) :
    dt (f - g) s = dt f s - dt g s :=
  funext fun x => ((h.slope hs x).sub (k.slope hs x)).deriv

lemma along (hf : Smooth I f) {l y a b}
    (hl : HasDerivWithinAt l a J t) (hy : HasDerivWithinAt y b J t) (ht : l t ∈ I) :
    HasDerivWithinAt (fun s => f (l s) (y s))
      (a • dt f (l t) (y t) + dx b f (l t) (y t)) J t := by
  have h := hf.regAt ht (y t)
  refine HasRegularDerivAlongAt.along (f := uncurry f) ⟨h, ?_⟩ (hl.prodMk hy)
  rw [h.dirDerivWithin_pair, dirDerivWithin_as_smul_deriv]
  rfl

lemma follow (hf : Smooth I f) {y b} (hy : HasDerivWithinAt y b J t) (ht : t ∈ I) :
    HasDerivWithinAt (fun s => f s (y s))
      (dt f t (y t) + dx b f t (y t)) J t := by
  simpa only [one_smul] using along hf (hasDerivAt_id' t).hasDerivWithinAt hy ht

end

/-! ## Spatial derivatives -/

section
variable {I : Set 𝓡} {A R : ℝ}
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- Spatial gradient (first index for direction). -/
def grad (f : Sheet3 X) : Sheet3 (Fin 3 → X) := fun t => cgrad univ (f t)

/-- Spatial Jacobian. -/
def jac (u : Field3) : Sheet3 AsymptoticMatrix3 := fun t => jacobianWithin univ (u t)

def columns (c : Fin 3 → AsymptoticVector3) : AsymptoticMatrix3 := (Matrix.of c)ᵀ

lemma jac_col (u : Field3) (t x i) : (jac u t x).col i = dx (asymptoticUnitVec i) u t x := rfl
lemma jac_apply (u : Field3) (t x v) : jac u t x *ᵥ v = dx v u t x := jacobianWithin_mulVec ..

lemma Lin.columns : Lin columns := tr

variable {f : Sheet3 X} {u v : Field3}

omit [Model X X₀] X₀ in
lemma Home.grad (h : Home I A f) : Home I A (grad f) :=
  fun _ ht _ hx => funext fun i => h.dx (asymptoticUnitVec i) ht hx

lemma Home.jac (h : Home I A u) : Home I A (jac u) := Lin.columns.home h.grad

lemma Smooth.grad (h : Smooth I f) : Smooth I (grad f) :=
  Smooth.pi fun _ => h.dx _

lemma Smooth.jac (h : Smooth I u) : Smooth I (jac u) := Lin.columns.smooth h.grad

lemma jet_grad (hr : 0 < R) {t x} (h : JetBound (dirs R) (f t) x A) :
    JetBound (dirs R) (grad f t) x (R * A) := by
  refine JetBound.pi (mul_nonneg hr.le h.nonneg) (fun i => ?_)
  simpa only [norm_asymptoticUnitVec, one_mul] using! jet_dirDerivWithin hr h (asymptoticUnitVec i)

/-- Derivative preserves bandwidth. -/
lemma Band.grad (h : Band I R f) (hr : 0 < R) : Band I R (grad f) := by
  intro _ ht
  obtain ⟨_, h⟩ := h ht
  exact ⟨_, fun x => jet_grad hr (h x)⟩

lemma Band.jac (h : Band I R u) (hr : 0 < R) : Band I R (jac u) :=
  Lin.columns.band (h.grad hr)

variable [ModelVectorSpace X X₀]

lemma Small.grad (h : Small I f A) (hs : Smooth I f) (hb : Band I R f) (hr : 0 < R) :
    Small I (grad f) (R * A) :=
  fun _ ht x => (jet_grad hr (hb.jet hs h ht x)).norm

lemma Small.jac (h : Small I u A) (hs : Smooth I u) (hb : Band I R u) (hr : 0 < R) :
    Small I (jac u) (R * A) :=
  Lin.columns.small (h.grad hs hb hr)

lemma jac_sub (h : Smooth I u) (k : Smooth I v) {t} (ht : t ∈ I) :
    jac (u - v) t = jac u t - jac v t :=
  funext fun x => jacobianWithin_sub (h.sliceAt ht x).diff (k.sliceAt ht x).diff

lemma jac_dt (h : Smooth I u) {t} (ht : t ∈ I) :
    jac (dt u) t = dt (jac u) t := by
  funext x
  refine Matrix.ext_col (fun i => ?_)
  rw [jac_col, ← h.dt_dx _ ht, dt_dirDerivWithin]
  exact ((h.jac.cdt ht x).col i).eqn

lemma Small.chord (h : Small I f A) (hs : Smooth I f) (hb : Band I R f) (hr : 0 < R)
    {t} (ht : t ∈ I) (x y) :
    ‖f t x - f t y‖ ≤ ‖x - y‖ * (R * A) := by
  rw [mul_comm R, ← div_inv_eq_mul A]
  exact (hb.symbol hs h ht).lip (inv_pos.mpr hr) x y

lemma chord_jac {g : AsymptoticVector3 → AsymptoticVector3} (hg : Regular g) {x y}
    (h : ∀ s ∈ Icc (0 : 𝓡) 1, ‖jacobianWithin univ g (y + s • (x - y))‖ ≤ A) :
    ‖g x - g y‖ ≤ ‖x - y‖ * A := by
  refine hg.step_to_univ (fun s hs => ?_)
  rw [← jacobianWithin_mulVec, mul_comm]
  exact (norm_mulVec_le ..).trans (mul_le_mul_of_nonneg_right (h s hs) (norm_nonneg _))

end

section
variable (c : 𝓡) (f : AsymptoticVector3 → AsymptoticVector3)

lemma dirDerivWithin_scale (v) : dirDerivWithin univ v (c • f) = c • dirDerivWithin univ v f :=
  funext fun _ => dirDerivWithin_smul_post ..

lemma jacobianWithin_scale (x) : jacobianWithin univ (c • f) x = c • jacobianWithin univ f x :=
  jacobianWithin_smul_left f c

lemma ccurl_scale : ccurl univ (c • f) = c • ccurl univ f :=
  funext (ccurl_smul_post f c)

end

section Curl
variable {f g : Field3} {I : Set 𝓡} {R A : ℝ}

/-- Spatial curl. -/
def rot (f : Field3) : Field3 := fun t => ccurl univ (f t)

lemma rot_eq (f : Field3) (t x) : rot f t x = axial (jac f t x) := rfl

lemma Smooth.rot (h : Smooth I f) : Smooth I (rot f) := Lin.ax.smooth h.jac

lemma Band.rot (h : Band I R f) (hr : 0 < R) : Band I R (rot f) :=
  Lin.ax.band (h.jac hr)

lemma Home.rot (h : Home I R f) : Home I R (rot f) := Lin.ax.home h.jac

lemma Small.rot (h : Small I f A) (hf : Smooth I f) (hb : Band I R f) (hr : 0 < R) :
    Small I (rot f) (R * A) := Lin.ax.small (f := RankOneShear.jac f) (h.jac hf hb hr)

lemma Small.rot_rot (h : Small I f A) (hf : Smooth I f) (hb : Band I R f) (hr : 0 < R) :
    Small I (RankOneShear.rot (RankOneShear.rot f)) (R * (R * A)) :=
  (h.rot hf hb hr).rot hf.rot (hb.rot hr) hr

lemma rot_sub (hf : Smooth I f) (hg : Smooth I g) {t} (ht : t ∈ I) :
    rot (f - g) t = rot f t - rot g t :=
  funext fun x => (hf.sliceAt ht x).ccurl_sub (hg.sliceAt ht x)

lemma rot_rot_sub (hf : Smooth I f) (hg : Smooth I g) {t} (ht : t ∈ I) :
    rot (rot (f - g)) t = rot (rot f) t - rot (rot g) t := by
  rw [← rot_sub hf.rot hg.rot ht, rot, rot_sub hf hg ht]; rfl

lemma rot_scale (c : 𝓡) (t) : rot (c • f) t = c • rot f t := ccurl_scale ..

lemma Sol.rot_rot (h : Sol I f) (hf : Smooth I f) {t} (ht : t ∈ I) :
    rot (rot f) t = -clap univ (f t) := by
  funext x
  rw [rot, rot, (hf.sliceAt ht x).ccurl_ccurl, h ht]
  rw [show cgrad univ 0 x = 0 from cgrad_const univ 0 x, zero_sub]; rfl

end Curl

end PressureFeedback.RankOneShear

end

end OAI.MathematicalPhysics.NavierStokes
