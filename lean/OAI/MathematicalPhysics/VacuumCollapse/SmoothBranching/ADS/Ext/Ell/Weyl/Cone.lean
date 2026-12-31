module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl.Silk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Conormal analysis and the meridian

Here and below, exterior regions at infinity include all hyper-real
radii. To state estimates, one can take an arbitrary annular scale
`s`, so that e.g. a conormal zeroth order bound with decay `p` at infinity
means an ordinary zeroth order bound times `s ^ p` there.

Here we develop some of the language as well as a local-to-global
invertibility principle on conormal regions. We also give an explicit
primitive operator convenient for 1-forms on exterior regions of a
meridian plane with suitable parity. Finally we study the oblate
coordinate change used on the reference geometries.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Ultra
open scoped ContDiff
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Filter Topology
open scoped FastInstances.Normed

open Cal
open scoped Matrix

abbrev P := V 2
abbrev X := V 3
abbrev Z := V 4

structure Scope where
  s : Hy ℝ
  σ : ℝ
  pos : Ev (0 < s)
  focus : s ≈ₛ σ

/-- Farther than radius R with a standard margin. -/
def Far {n : ℕ} (R : ℝ) (x : Hy (V n)) : Prop :=
  ∃ r > R, Ev (r ≤ rad x)

/-- Zone of rescaled variables corresponding to `Far R`. -/
def Scope.zone {n : ℕ} (S : Scope) (R : ℝ) (a : V n) : Prop :=
  R * S.σ < rad a

variable {n : ℕ} {r R : ℝ}

section
variable {x y : Hy (V n)}

lemma Far.lt (h : Far R x) : Ev (R < rad x) :=
  let ⟨_, hl, hx⟩ := h
  hx.mono fun hi => hl.trans_le hi

lemma Far.mono (h : Far R x) (hr : r ≤ R) : Far r x :=
  let ⟨_, hl, hx⟩ := h
  ⟨_, hr.trans_lt hl, hx⟩

lemma Far.move (h : Far R x) (hm : Ev (rad x ≤ rad y)) : Far R y := by
  obtain ⟨_, hl, hx⟩ := h
  refine ⟨_, hl, ?_⟩
  filter_upwards [hx, hm] with _ h h' using h.trans h'

lemma far_ev (p : Hy (V n → Prop)) (h : ∀ z : Hy (V n), Far R z → Ev (p z))
    (hr : R < r) : Ev (∀ z, r ≤ rad z → p z) := by
  rw [ev_forall]
  exact fun _ => ev_imp.mpr fun hz => h _ ⟨r, hr, hz⟩

lemma Far.germ (hx : Far R x) (p : Hy (V n → Prop))
    (h : ∀ z : Hy (V n), Far R z → Ev (p z)) : Ev (∀ᶠ z in 𝓝 x, p z) := by
  obtain ⟨_, hr, hx⟩ := hx
  obtain ⟨t, ht, ht'⟩ := exists_between hr
  filter_upwards [far_ev p h ht, hx] with _ h hx
  filter_upwards [continuous_rad.continuousAt.eventually
    (lt_mem_nhds (ht'.trans_le hx))] with z hz using h z hz.le

end

namespace Blur
variable {u v : Hy ℝ} {a b : ℝ}

lemma lt (h : u ≈ₛ a) (h' : v ≈ₛ b) (hab : a < b) : Ev (u < v) :=
  h.tendsto.eventually_lt h'.tendsto hab

lemma le (h : u ≈ₛ a) (h' : v ≈ₛ b) (he : Ev (u ≤ v)) : a ≤ b :=
  le_of_tendsto_of_tendsto h.tendsto h'.tendsto he

lemma pos (h : u ≈ₛ a) (ha : 0 < a) : Ev (0 < u) :=
  Blur.self.lt h ha

lemma same (h : u ≈ₛ a) : u ≐ 1 ↔ a ≠ 0 := by
  constructor
  · rintro hu rfl
    exact (blur_zero.mp h) hu.2
  · exact fun ha => ⟨h.bound, not_not.mp (fun hu => ha (h.unique (blur_zero.mpr hu)))⟩

lemma mul (h : u ≈ₛ a) (h' : v ≈ₛ b) : u * v ≈ₛ a * b :=
  h.tendsto.mul h'.tendsto

lemma rad {x : Hy (V n)} {a : V n} (h : x ≈ₛ a) : rad x ≈ₛ rad a :=
  h.map continuous_rad.continuousAt

end Blur

namespace Scope
variable (S : Scope) {x : Hy (V n)} {a : V n}

lemma nonneg : 0 ≤ S.σ := Blur.self.le S.focus (S.pos.mono fun h => h.le)

lemma ne : Ev (S.s ≠ 0) := S.pos.mono fun h => h.ne'

lemma bound : S.s ≲ 1 := S.focus.bound

def one : Scope := ⟨1, 1, .of_forall one_pos, .self⟩

def fee : Hy ℝ := S.s ^ (0.8:ℝ)

lemma fee_pos : Ev (0 < S.fee) :=
  S.pos.mono fun h => Real.rpow_pos_of_pos h _

lemma fee_blur : S.fee ≈ₛ S.σ ^ (0.8:ℝ) :=
  S.focus.map (continuousAt_id.rpow_const (.inr (by norm_num)))

def warp (c : Warp) : Warp where
  ε i := S.fee * c.ε i
  pos i := by filter_upwards [S.fee_pos, c.pos i] with _ h h' using mul_pos h h'
  tiny i := by
    simpa using S.fee_blur.bound.mul_strict (c.tiny i) (.of_forall one_ne_zero)

lemma rad_eq (hx : S.s • x ≈ₛ a) : S.s * rad x ≈ₛ rad a :=
  hx.rad.congr (S.pos.mono fun h => by rw [rad_smul, abs_of_pos h])

variable {S}

lemma zone.mono (ha : S.zone R a) (hr : r ≤ R) : S.zone r a :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right hr S.nonneg) ha

lemma zone.pos (ha : S.zone R a) (hr : 0 ≤ R) : 0 < rad a :=
  lt_of_le_of_lt (mul_nonneg hr S.nonneg) ha

lemma zone.far (ha : S.zone R a) (hx : S.s • x ≈ₛ a) : Far R x := by
  have h : ∀ᶠ r in 𝓝[>] R, R < r ∧ r * S.σ < rad a :=
    eventually_and.mpr ⟨self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds
        ((continuousAt_id.mul continuousAt_const).eventually (gt_mem_nhds ha))⟩
  obtain ⟨r, hr, hra⟩ := h.exists
  refine ⟨r, hr, ?_⟩
  rw [mul_comm] at hra
  filter_upwards [S.pos, (S.focus.mul .self).lt (S.rad_eq hx) hra] with _ hs h
    using ((mul_lt_mul_iff_right₀ hs).mp h).le

lemma scale_back (S : Scope) (hx : x ≈ₛ a) : S.s • S.s⁻¹ • x ≈ₛ a :=
  hx.congr (S.ne.mono fun h => (smul_inv_smul₀ h _).symm)

lemma zone.unscale (ha : S.zone R a) (hx : x ≈ₛ a) : Far R (S.s⁻¹ • x) :=
  ha.far (S.scale_back hx)

lemma locate (S : Scope) (hx : Far R x) (h : S.s * rad x ≐ 1) :
    ∃ a, S.zone R a ∧ S.s • x ≈ₛ a := by
  have hb : ‖S.s • x‖ ≲ S.s * rad x := by
    refine .of_le (.of_forall (norm_nonneg _)) (S.pos.mono fun hi => ?_)
    simpa only [rad_smul, abs_of_pos hi] using norm_le_rad (S.s • x)
  obtain ⟨a, ha⟩ := Blur.exists_of_bounded (hb.trans h.1)
  refine ⟨a, ?_, ha⟩
  rcases S.nonneg.eq_or_lt with hs|hs
  · rw [zone, ← hs, mul_zero]
    exact (rad_nonneg a).lt_of_ne' ((S.rad_eq ha).same.mp h)
  obtain ⟨r, hr, hx⟩ := hx
  rw [zone, mul_comm]
  refine (mul_lt_mul_of_pos_left hr hs).trans_le ((S.focus.mul .self).le (S.rad_eq ha) ?_)
  filter_upwards [S.pos, hx] with _ hp h using mul_le_mul_of_nonneg_left h hp.le

end Scope

lemma Far.scope {x : Hy (V n)} (hx : Far R x) (hr : 0 ≤ R) :
    ∃ S : Scope, ∃ a, S.zone R a ∧ S.s • x ≈ₛ a := by
  obtain ⟨t, ht, hx'⟩ := hx
  have hp := hr.trans_lt ht
  have hh : Ev ((rad x)⁻¹ ∈ Set.Icc 0 (t⁻¹)) :=
    hx'.mono fun h => ⟨inv_nonneg.mpr (hp.trans_le h).le, inv_anti₀ hp h⟩
  obtain ⟨s, _, hs⟩ := Blur.compact isCompact_Icc hh
  refine ⟨⟨(rad x)⁻¹, s, hx'.mono (fun h => inv_pos.mpr (hp.trans_le h)), hs⟩, ?_⟩
  exact Scope.locate _ ⟨t, ht, hx'⟩
    (.of_ev_eq (hx'.mono fun h => inv_mul_cancel₀ (hp.trans_le h).ne'))

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {m : ℕ} {c : Warp}

lemma fderiv_scale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → F) {s : ℝ} (hs : s ≠ 0) (x : E) :
    fderiv ℝ (fun z => s • f (s⁻¹ • z)) x = fderiv ℝ f (s⁻¹ • x) := by
  change fderiv ℝ (s • (fun z => f (s⁻¹ • z))) x = _
  rw [fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, smul_inv_smul₀ hs]

/-- Zeroth order conormal estimate in all the charts,
also with the two secants gaining .8 power. -/
def Static (R : ℝ) (c : Warp) (f : Hy (Run → V n → F)) : Prop :=
  ∀ (S : Scope) (a : V n), S.zone R a →
    Weave False (S.warp c) (fun i z => f i (S.s⁻¹ • z)) a

/-- Like `Static` with one power less decay, e.g. for a coordinate. -/
def Swell (R : ℝ) (c : Warp) (f : Hy (Run → V n → F)) : Prop :=
  ∀ (S : Scope) (a : V n), S.zone R a →
    Weave False (S.warp c) (fun i z => S.s • f i (S.s⁻¹ • z)) a

lemma Swell.der {f : Hy (Run → V n → F)} (hf : Swell R c f) :
    Static R c (fun i => fderiv ℝ (f i)) :=
  fun S _ ha => (hf _ _ ha).fderiv.congr fun _ _ _ => S.ne.mono fun h => fderiv_scale _ h _

lemma Swell.cd {f : Hy (Run → V n → F)} (hf : Swell R c f) (hr : 0 ≤ R)
    (i : Run) {x : Hy (V n)} (hx : Far R x) : Ev (ContDiffAt ℝ ∞ (f i) x) := by
  obtain ⟨S,a,ha,h⟩ := hx.scope hr
  filter_upwards [((hf S a ha).leg i).cd h, S.ne] with _ hc hs
  have hh := (hc.of_le sheen_ge).comp x (f := fun z => S.s • z)
    ((contDiffAt_const (c := (S.s : ℝ))).smul contDiffAt_id)
  refine ((contDiffAt_const (c := (S.s : ℝ)⁻¹)).smul hh).congr_of_eventuallyEq (.of_forall fun z => ?_)
  simp [inv_smul_smul₀ hs]

lemma Static.swell [FiniteDimensional ℝ F] {f : Hy (Run → V n → F)} (hf : Static R c f) :
    Swell R c f :=
  fun S a ha => (Weave.const S.focus.bounded).smul (hf S a ha)

lemma Swell.standard {f : Hy (Run → V n → F)} (hf : Swell R c f)
    {a : V n} (ha : R < rad a) : Weave False c f a :=
  ((hf .one a (by simpa [Scope.zone, Scope.one])).stretch
    (fun _ => .of_ev_eq (.of_forall (by simp [Scope.warp, Scope.fee, Scope.one])))).congr
    fun _ _ _ => .of_forall (by simp [Scope.one])

/-- A coordinate map converging with its derivative under all
rescalings; the limits are embeddings. -/
structure Pane (R : ℝ) (c : Warp) (f : Hy (Run → V n → V m))
    (M : ℝ → V n → V m) : Prop where
  nonneg : 0 ≤ R
  swell : Swell R c f
  target (S : Scope) {a} : S.zone R a → S.s • f 0 (S.s⁻¹ • a) ≈ₛ M S.σ a
  tang (S : Scope) {a} : S.zone R a →
    fderiv ℝ (f 0) (S.s⁻¹ • a) ≈ₛ fderiv ℝ (M S.σ) a
  inj (S : Scope) {a b} : S.zone R a → S.zone R b → M S.σ a = M S.σ b → a = b
  pos (S : Scope) {a} : S.zone R a → 0 < rad (M S.σ a)
  invertible (S : Scope) {a} : S.zone R a → (fderiv ℝ (M S.σ) a).IsInvertible

open Classical in
/-- An inverse on an exterior region. -/
def back (r : ℝ) (f : V n → V m) (y : V m) : V n :=
  if h : ∃ x : V n, r ≤ rad x ∧ f x = y then h.choose else 0

lemma back_spec (r : ℝ) (f : V n → V m) (x : V n) (hx : r ≤ rad x) :
    r ≤ rad (back r f (f x)) ∧ f (back r f (f x)) = f x := by
  unfold back; split
  · rename_i h; exact h.choose_spec
  · rename_i h; exact (h ⟨x,hx,rfl⟩).elim

namespace Pane

variable {f : Hy (Run → V n → V m)} {M : ℝ → V n → V m} {S : Scope}
  {x y : Hy (V n)} {a : V n} (hf : Pane R c f M)
include hf

private lemma tangent (ha : S.zone R a) :
    fderiv ℝ (fun z => S.s • f 0 (S.s⁻¹ • z)) a ≈ₛ fderiv ℝ (M S.σ) a :=
  (hf.tang _ ha).congr (S.ne.mono fun h => (fderiv_scale _ h _).symm)

lemma reel (ha : S.zone R a) (i : Run) :
    Reel False (fun z => S.s • f i (S.s⁻¹ • z)) a (M S.σ a) (fderiv ℝ (M S.σ) a) :=
  (hf.swell S a ha).reel (hf.target _ ha) (hf.tangent ha) (hf.invertible _ ha) i

lemma sends (ha : S.zone R a) (i : Run) (hx : S.s • x ≈ₛ a) :
    S.s • f i x ≈ₛ M S.σ a :=
  ((hf.reel ha i).sends hx).congr (S.ne.mono fun h => by rw [inv_smul_smul₀ h])

lemma der (ha : S.zone R a) (i : Run) (hx : x ≈ₛ a) :
    fderiv ℝ (f i) (S.s⁻¹ • x) ≈ₛ fderiv ℝ (M S.σ) a :=
  (hf.swell.der S a ha).blur (hf.tang _ ha) i hx

lemma rad_same (hx : Far R x) (i : Run) : rad (f i x) ≐ rad x := by
  obtain ⟨s,b,hb,hx⟩ := hx.scope hf.nonneg
  have hb1 := (s.rad_eq hx).same.mpr (hb.pos hf.nonneg).ne'
  have hb2 := (s.rad_eq (hf.sends hb i hx)).same.mpr (hf.pos _ hb).ne'
  have aux (z : Hy ℝ) : s.s⁻¹ * (s.s * z) ≐ z :=
    .of_ev_eq (s.ne.mono fun h => inv_mul_cancel_left₀ h z)
  exact (aux _).symm.trans (((SameOrder.refl _).mul (hb2.trans hb1.symm)).trans (aux _))

lemma unique (hx : Far R x) (hy : Far R y) (i : Run)
    (he : Ev (f i x = f i y)) : Ev (x = y) := by
  have hs : rad y ≐ rad x :=
    (hf.rad_same hy i).symm.trans ((SameOrder.of_ev_eq
      (he.mono fun h => congrArg rad h.symm)).trans (hf.rad_same hx i))
  obtain ⟨s,a,ha,hx⟩ := hx.scope hf.nonneg
  obtain ⟨b,hb,hy⟩ := s.locate hy
    (((SameOrder.refl _).mul hs).trans ((s.rad_eq hx).same.mpr (ha.pos hf.nonneg).ne'))
  have eq := ((hf.sends ha i hx).congr (he.mono fun h => congrArg (s.s • ·) h)).unique
    (hf.sends hb i hy)
  obtain rfl := hf.inj _ ha hb eq
  have hu := (hf.reel ha i).unique hx hy (by
    filter_upwards [he,s.ne] with _ h hs
    rw [inv_smul_smul₀ hs, inv_smul_smul₀ hs, h])
  filter_upwards [hu,s.ne] with _ h hs using smul_right_injective _ hs h

variable (hr : R < r)
include hr

lemma left (hx : Ev (r ≤ rad x)) (i : Run) :
    Ev (back r (f i) (f i x) = x) :=
  have h := hx.mono fun h => back_spec _ (f i) x h
  hf.unique ⟨_,hr,h.left⟩ ⟨_,hr,hx⟩ i h.right

private lemma left_zoom (ha : S.zone r a) (i : Run) (x : Hy (V n)) (hx : x ≈ₛ a) :
    Ev (S.s • back r (f i) (S.s⁻¹ • (S.s • f i (S.s⁻¹ • x))) = x) := by
  filter_upwards [hf.left hr ((ha.unscale hx).lt.mono fun h => h.le) i, S.ne] with _ h hs
  rw [inv_smul_smul₀ hs, h, smul_inv_smul₀ hs]

lemma inverse (ha : S.zone r a) :
    Weave False (S.warp c) (fun i z => S.s • back r (f i) (S.s⁻¹ • z)) (M S.σ a) :=
  have ha' := ha.mono hr.le
  (hf.swell _ _ ha').inverse (hf.target _ ha') (hf.tangent ha') (hf.invertible _ ha')
    (hf.left_zoom hr ha)

lemma right (ha : S.zone r a) (i : Run) {y : Hy (V m)} (hy : y ≈ₛ M S.σ a) :
    S.s • back r (f i) (S.s⁻¹ • y) ≈ₛ a ∧ Ev (f i (back r (f i) (S.s⁻¹ • y)) = S.s⁻¹ • y) := by
  obtain ⟨h,h'⟩ := (hf.reel (ha.mono hr.le) i).right
    (g := fun z => S.s • back r (f i) (S.s⁻¹ • z)) (hf.left_zoom hr ha i) hy
  refine ⟨h, ?_⟩
  filter_upwards [h', S.ne] with _ h hs
  rw [eq_inv_smul_iff₀ hs]
  rwa [inv_smul_smul₀ hs] at h

variable {R' : ℝ} (cover : ∀ (S : Scope) (b : V m), S.zone R' b →
  ∃ a, S.zone r a ∧ M S.σ a = b)
include cover

lemma swell_back : Swell R' c (fun i => back r (f i)) := by
  intro S b hb
  obtain ⟨a,ha,rfl⟩ := cover S b hb
  exact hf.inverse hr ha

lemma far_right (hr' : 0 ≤ R') {y : Hy (V m)} (hy : Far R' y) (i : Run) :
    Far r (back r (f i) y) ∧ Ev (f i (back r (f i) y) = y) := by
  obtain ⟨s,b,hb,hy⟩ := hy.scope hr'
  obtain ⟨a,ha,rfl⟩ := cover s b hb
  obtain ⟨h,h'⟩ := hf.right hr ha i hy
  refine ⟨ha.far (h.congr (s.ne.mono fun hs => by rw [inv_smul_smul₀ hs])), ?_⟩
  filter_upwards [h',s.ne] with _ h hs
  rwa [inv_smul_smul₀ hs] at h

end Pane

/-! ### Meridian planes -/

lemma d_dot {x y : ℝ → V n} {x' y' : V n} {t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s => x s ⬝ᵥ y s) (x' ⬝ᵥ y t + x t ⬝ᵥ y') t :=
  ((dotProductB.hasFDerivAt.comp_hasDerivAt _ hx).clm_apply hy)

lemma Weave.dot {Q : Prop} {x y : Hy (Run → F → V n)} {a : F}
    (hx : Weave Q c x a) (hy : Weave Q c y a) :
    Weave Q c (fun i z => x i z ⬝ᵥ y i z) a :=
  (hx.map _ dotProductB.contDiff).app hy

open Real (sin cos)
open scoped Real

namespace Mer
open SmoothBranching.Extensions

def J : P →L[ℝ] P := LinearMap.toContinuousLinearMap {
  toFun x := ![-x 1, x 0]
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' r x := by ext i; fin_cases i <;> simp
}

lemma J_eq (x) : J x = ![-x 1, x 0] := rfl

def turn (t : ℝ) : P →L[ℝ] P := cos t • ContinuousLinearMap.id ℝ P + sin t • J

lemma turn_apply (t x) : turn t x = cos t • x + sin t • J x := rfl

@[simp] lemma JJ (x) : J (J x) = -x := by
  ext i; fin_cases i <;> simp [J_eq]

lemma turn_cd : ContDiff ℝ ω turn :=
  (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

@[simp] lemma turn_zero (x) : turn 0 x = x := by simp [turn_apply]
@[simp] lemma turn_pi (x) : turn π x = -x := by simp [turn_apply]

lemma turn_has (x t) : HasDerivAt (fun t => turn t x) (J (turn t x)) t := by
  rw [turn_apply t, map_add, map_smul, map_smul, JJ, smul_neg, ← neg_smul, add_comm]
  exact ((Real.hasDerivAt_cos t).smul_const x).add ((Real.hasDerivAt_sin t).smul_const (J x))

lemma rad_sq' (x : P) : rad x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [rad_sq, dotProduct, Fin.sum_univ_two, pow_two, pow_two]

@[simp] lemma rad_turn (x t) : rad (turn t x) = rad x := by
  refine (sq_eq_sq₀ (rad_nonneg _) (rad_nonneg _)).mp ?_
  rw [rad_sq', rad_sq', turn_apply, J_eq]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination ((x 0)^2 + (x 1)^2) * Real.sin_sq_add_cos_sq t

/-- Negative half-integral around a half circle. This produces
a primitive on any rotation-invariant region if the form is closed
and antisymmetric under pullback by central inversion. -/
def arch (A : P → P) (x : P) : ℝ :=
  (-1/2) * ∫ t in (0:ℝ)..π, A (turn t x) ⬝ᵥ J (turn t x)

def wick (A : P → P) (p : P × ℝ) : ℝ := A (turn p.2 p.1) ⬝ᵥ J (turn p.2 p.1)

lemma wick_cd {k : ℕ∞ω} {A : P → P} {x : P}
    (h : ∀ y : P, rad y = rad x → ContDiffAt ℝ k A y) (t) :
    ContDiffAt ℝ k (wick A) (x,t) := by
  have g : ContDiffAt ℝ k (fun p : P × ℝ => turn p.2 p.1) (x,t) :=
    (((turn_cd.of_le le_top).comp contDiff_snd).clm_apply contDiff_fst).contDiffAt
  exact ContDiffAt.dotProduct ((h _ (rad_turn _ t)).comp
    (f := fun p : P × ℝ => turn p.2 p.1) (x,t) g)
    (J.contDiff.contDiffAt.comp _ g)

lemma cd_arch {k : ℕ∞ω} {A : P → P} {x : P}
    (h : ∀ y : P, rad y = rad x → ContDiffAt ℝ k A y) : ContDiffAt ℝ k (arch A) x :=
  contDiffAt_const.mul (cd_integral Real.pi_pos.le fun t _ => wick_cd h t)

def closed (A : P → P) (x : P) : Prop :=
  ∀ v w, fderiv ℝ A x v ⬝ᵥ w = fderiv ℝ A x w ⬝ᵥ v

lemma v_split (x : P) : x 0 • (Pi.single 0 1 : P) + x 1 • (Pi.single 1 1 : P) = x := by
  ext i; fin_cases i <;> simp

lemma closed_of {A : P → P} {x : P} (h : D 0 A x 1 = D 1 A x 0) :
    closed A x := by
  change fderiv ℝ A x (Pi.single 0 1) 1 = fderiv ℝ A x (Pi.single 1 1) 0 at h
  intro v w
  rw [← v_split v, ← v_split w]
  simp only [map_add, map_smul, dotProduct_add, dotProduct_smul, dotProduct_single,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, h]
  ring

lemma turn_cd_apply (x t) {k : ℕ∞ω} :
    ContDiffAt ℝ k (fun t => turn t x) t :=
  (turn_cd.of_le le_top).contDiffAt.clm_apply contDiffAt_const

private lemma wick_slide {f : ℝ → P} {v : P} {u : ℝ} (hf : HasDerivAt f v u)
    {A : P → P} (t) (h : DifferentiableAt ℝ A (turn t (f u)))
    (cl : closed A (turn t (f u))) :
    deriv (fun z => wick A (f z, t)) u =
      deriv (fun τ => A (turn τ (f u)) ⬝ᵥ turn τ v) t := by
  have hg := (turn t).hasFDerivAt.comp_hasDerivAt _ hf
  have h₁ := d_dot (h.hasFDerivAt.comp_hasDerivAt u hg) (J.hasFDerivAt.comp_hasDerivAt u hg)
  have h₂ := d_dot (h.hasFDerivAt.comp_hasDerivAt
    (f := fun τ => turn τ (f u)) t (turn_has _ _)) (turn_has v t)
  exact h₁.deriv.trans ((congrArg₂ (· + ·) (cl _ _) rfl).trans h₂.deriv.symm)

variable {A : P → P} {x : P}

private lemma arch_slide {f : ℝ → P} {v : P} {u : ℝ} (hf : HasDerivAt f v u)
    (hc : ContDiffAt ℝ 1 f u)
    (h : ∀ y, rad y = rad (f u) → ContDiffAt ℝ 1 A y ∧ closed A y)
    (ha : A (-f u) = A (f u)) :
    deriv (fun z => arch A (f z)) u = A (f u) ⬝ᵥ v := by
  let k (t : ℝ) := A (turn t (f u)) ⬝ᵥ turn t v
  have hk : ContDiff ℝ 1 k :=
    contDiff_iff_contDiffAt.mpr fun t =>
      ContDiffAt.dotProduct ((h _ (rad_turn _ t)).1.comp (f := fun τ => turn τ (f u)) _ (turn_cd_apply _ _))
        (turn_cd_apply v t)
  change deriv (fun z => -1/2 * ∫ t in (0:ℝ)..π, wick A (f z, t)) u = _
  rw [deriv_const_mul_field, deriv_integral (f := fun p => wick A (f p.1, p.2)) Real.pi_pos.le]
  · rw [intervalIntegral.integral_congr (g := deriv k) fun t _ =>
       let hw := h _ (rad_turn _ t)
       wick_slide hf t (hw.1.differentiableAt one_ne_zero) hw.2,
      intervalIntegral.integral_deriv_eq_sub (fun t _ => hk.differentiable one_ne_zero t)
        ((hk.continuous_deriv le_rfl).intervalIntegrable _ _)]
    simp only [k, turn_pi, turn_zero, ha, dotProduct_neg]
    ring
  · intro t _
    exact (wick_cd (fun y hy => (h y hy).1) t).comp (f := fun p : ℝ × ℝ => (f p.1, p.2))
      _ ((hc.comp (u,t) contDiffAt_fst).prodMk contDiffAt_snd)

lemma arch_der
    (h : ∀ y, rad y = rad x → ContDiffAt ℝ 1 A y ∧ closed A y)
    (ha : A (-x) = A x) (v : P) :
    fderiv ℝ (arch A) x v = A x ⬝ᵥ v := by
  let f := fun t : ℝ => x + t • v
  have hf : HasDerivAt f v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have he : x = f 0 := by simp [f]
  rw [he] at ha h ⊢
  have hg := (cd_arch (fun y hy => (h y hy).1)).differentiableAt one_ne_zero
  rw [← (hg.hasFDerivAt.comp_hasDerivAt _ hf).deriv]
  exact arch_slide hf (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)) h ha

lemma arch_neg (ha : ∀ y, rad y = rad x → A (-y) = A y) :
    arch A (-x) = -arch A x := by
  rw [arch, arch, ← mul_neg, ← intervalIntegral.integral_neg]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [map_neg, ha _ (rad_turn _ _), map_neg, dotProduct_neg]

private lemma arch_eq_aux (k : ℝ → ℝ) (hk : ContDiff ℝ 1 k)
    (h : ∀ t, deriv k t = wick A (x,t)) :
    arch A x = -1/2 * (k π - k 0) := by
  rw [← intervalIntegral.integral_deriv_eq_sub
    (fun t _ => hk.differentiable one_ne_zero t)
    ((hk.continuous_deriv le_rfl).intervalIntegrable _ _), funext h]
  rfl

lemma arch_eq {f : P → ℝ}
    (h : ∀ y, rad y = rad x → ContDiffAt ℝ 1 f y ∧ ∀ v, fderiv ℝ f y v = A y ⬝ᵥ v)
    (ha : f (-x) = -f x) :
    arch A x = f x := by
  rw [arch_eq_aux (fun t => f (turn t x))]
  · rw [turn_pi, turn_zero, ha]; ring
  · exact contDiff_iff_contDiffAt.mpr fun t =>
      (h _ (rad_turn _ t)).1.comp (f := fun τ => turn τ x) _ (turn_cd_apply _ _)
  · intro t
    obtain ⟨hc,hd⟩ := h _ (rad_turn _ t)
    exact ((hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
      (f := fun τ => turn τ x) t (turn_has _ _)).deriv.trans (hd _)

lemma arch_scale (s : ℝ) :
    arch A (s • x) = s * arch (fun z => A (s • z)) x := by
  simp only [arch, map_smul, dotProduct_smul, smul_eq_mul,
    intervalIntegral.integral_const_mul]
  ring

lemma arch_smul (s : ℝ) :
    arch (fun z => s • A z) x = s * arch A x := by
  simp only [arch, smul_dotProduct, smul_eq_mul,
    intervalIntegral.integral_const_mul]
  ring

end Mer

open Mer

lemma Weave.arch {Q : Prop} {a : P} {A : Hy (Run → P → P)}
    (h : ∀ y, rad y = rad a → Weave Q c A y) :
    Weave Q c (fun i => arch (A i)) a := by
  refine (Weave.analytic (contDiffAt_const (c := (-1/2:ℝ)))).mul
    (Weave.integral (f := fun i => wick (A i)) Real.pi_pos.le ?_)
  intro t _
  have g : Weave Q c (fun _ p => turn p.2 p.1) (a,t) :=
    .analytic (((turn_cd.comp contDiff_snd).clm_apply contDiff_fst).contDiffAt)
  exact ((h _ (rad_turn _ t)).comp g .self).dot (g.map J J.contDiff)

lemma Static.arch {A : Hy (Run → P → P)} (h : Static R c A) :
    Swell R c (fun i => arch (A i)) := by
  intro S a ha
  refine (Weave.arch fun y hy => h S y ?_).congr fun i x _ => ?_
  · rwa [Scope.zone, hy]
  · filter_upwards [S.ne] with _ hs
    rw [arch_scale, smul_eq_mul, mul_inv_cancel_left₀ hs]

lemma Jac_mat {f : V n → V m} {a} (h : DifferentiableAt ℝ f a) :
    Jac f a = jacmat f a := by
  ext i j
  rw [jacmat_apply, pd]
  change fderiv ℝ (fun x => f x i) a (Pi.single j 1) = _
  rw [fderiv_apply h]
  rfl

lemma fderiv_invertible {f : V n → V n} {a} (h : (jacmat f a).det ≠ 0) :
    (fderiv ℝ f a).IsInvertible := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  refine ⟨((jacmat f a).toLinearEquiv' hu.invertible).toContinuousLinearEquiv, ?_⟩
  apply ContinuousLinearMap.ext
  exact jacmat_mulVec f a

lemma Swell.mat {f : Hy (Run → V n → V m)} (hf : Swell R c f) :
    Static R c (fun i => jacmat (f i)) :=
  fun S a ha => (hf.der S a ha).map (matCL m n).symm (matCL m n).symm.contDiff

lemma cd_pair {f g : F → ℝ} {a} {k : ℕ∞ω} (hf : ContDiffAt ℝ k f a) (hg : ContDiffAt ℝ k g a) :
    ContDiffAt ℝ k (fun x => ![f x, g x]) a := by
  apply contDiffAt_pi.mpr
  intro i; fin_cases i
  · exact hf
  · exact hg

/-! ### Reference meridian charts

At reciprocal radius v, u and d will play the roles of M v and
spin² v² respectively. The model coordinate-change here is the Kerr
to Weyl coordinate-change. For d=0 we also study its range.
-/

namespace Egg

def delta (u d : ℝ) := 1 - 2 * u + d
def l (u d : ℝ) := √(delta u d)

structure Good (u d : ℝ) : Prop where
  pos : 0 < delta u d
  cap : 0 < 1 - u

def cast (u d : ℝ) (x : P) : P := ![l u d * x 0, (1-u) * x 1]

def frame (x : P) : Mat 2 2 := !![x 0, -x 1; x 1, x 0]

def bar (t : ℝ) : Mat 2 2 := !![t, 0; 0, 1]

def arrow (u d : ℝ) (x : P) : P := ![(1-u)*x 0, l u d * x 1]

def jac (u d : ℝ) (x : P) : Mat 2 2 :=
  frame (arrow u d x) * bar (l u d)⁻¹ * (frame x)ᵀ

variable {u d : ℝ} {x : P}

lemma Good.l_pos (h : Good u d) : 0 < l u d := Real.sqrt_pos.mpr h.pos
lemma Good.l_sq (h : Good u d) : (l u d)^2 = delta u d := Real.sq_sqrt h.pos.le

lemma good_of {M D r : ℝ} (hD : 0 ≤ D) (hr : 0 < r) (hm : 2*M < r) :
    Good (M * r⁻¹) (D * (r⁻¹)^2) := by
  have := (mul_lt_mul_of_pos_right hm (inv_pos.mpr hr)).trans_eq (mul_inv_cancel₀ hr.ne')
  exact ⟨add_pos_of_pos_of_nonneg (by linarith) (by positivity), by linarith⟩

lemma cast_smul (t : ℝ) : cast u d (t • x) = t • cast u d x := by
  ext i; fin_cases i <;> exact mul_left_comm _ _ _

lemma frame_det (x) : (frame x).det = rad x ^ 2 := by
  rw [rad_sq']; simp [frame, Matrix.det_fin_two, sq]

lemma frame_sq (x) : (frame x)ᵀ * frame x = rad x ^ 2 • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [frame, Matrix.mul_apply, Fin.sum_univ_two, rad_sq'] <;> ring

lemma frame_orth (hx : rad x = 1) : (frame x)ᵀ * frame x = 1 := by
  rw [frame_sq, hx, one_pow, one_smul]

lemma bar_det (t) : (bar t).det = t := by simp [bar, Matrix.det_fin_two]
lemma bar_sq (t) : (bar t)ᵀ * bar t = bar (t^2) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bar, Matrix.mul_apply, Fin.sum_univ_two, sq]

def weight (u d : ℝ) (x : P) := rad (arrow u d x)^2

lemma Good.weight_eq (h : Good u d) (hx : rad x = 1) :
    weight u d x = delta u d + (u^2-d) * (x 0)^2 := by
  have e := rad_sq' x
  rw [hx] at e
  change rad ![_, _] ^ 2 = _
  rw [rad_sq', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
    mul_pow, mul_pow, h.l_sq]
  unfold delta
  linear_combination -(1-2*u+d)*e

lemma rad_pair (hx : rad x ≠ 0) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    0 < rad ![a * x 0, b * x 1] := by
  rw [rad_pos_iff]
  intro e
  apply hx
  rw [rad_eq_zero]
  ext i; fin_cases i
  · exact (mul_eq_zero.mp (show a*x 0 = 0 from congrFun e 0)).resolve_left ha
  · exact (mul_eq_zero.mp (show b*x 1 = 0 from congrFun e 1)).resolve_left hb

lemma Good.weight_pos (h : Good u d) (hx : rad x = 1) : 0 < weight u d x :=
  pow_pos (rad_pair (hx.trans_ne one_ne_zero) h.cap.ne' h.l_pos.ne') _

lemma Good.cast_pos (h : Good u d) (hx : rad x ≠ 0) : 0 < rad (cast u d x) :=
  rad_pair hx h.l_pos.ne' h.cap.ne'

lemma jac_det (hx : rad x = 1) : (jac u d x).det = weight u d x / l u d := by
  rw [jac, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, frame_det, frame_det,
    bar_det, hx, one_pow, mul_one, div_eq_mul_inv, weight]

lemma Good.det_pos (h : Good u d) (hx : rad x = 1) : 0 < (jac u d x).det :=
  (jac_det hx).symm ▸ div_pos (h.weight_pos hx) h.l_pos

def panel (t : ℝ) (x : P) : Mat 2 2 :=
  1 + (t-1) • Matrix.vecMulVec x x

lemma panel_eq (t) (hx : rad x = 1) :
    frame x * bar t * (frame x)ᵀ = panel t x := by
  have e := rad_sq' x
  rw [hx] at e
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [frame, bar, panel, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMulVec]
  · linear_combination -e
  · ring
  · ring
  · linear_combination -e

lemma panel_det (t) (hx : rad x = 1) : (panel t x).det = t := by
  simp [← panel_eq t hx, frame_det, bar_det, hx]

lemma Good.jac_sq (h : Good u d) (hx : rad x = 1) :
    (jac u d x)ᵀ * jac u d x = weight u d x • panel (delta u d)⁻¹ x := by
  rw [jac, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul]
  simp only [mul_assoc]
  rw [← mul_assoc (frame _).transpose, frame_sq, smul_mul_assoc, one_mul, mul_smul_comm,
    mul_smul_comm, ← mul_assoc (bar _).transpose, bar_sq, inv_pow, h.l_sq,
    ← mul_assoc, panel_eq _ hx, weight]

/-- Coordinate map. -/
def ob (M D : ℝ) (x : P) : P := cast (M * (rad x)⁻¹) (D * ((rad x)⁻¹)^2) x

lemma ob_smul {s : ℝ} (hs : 0 < s) (M D x) :
    ob M D (s⁻¹ • x) = s⁻¹ • ob (M*s) (D*s^2) x := by
  rw [ob, rad_smul, abs_of_pos (inv_pos.mpr hs), mul_inv, inv_inv, mul_pow,
    ← mul_assoc M, ← mul_assoc D, cast_smul, ob]

lemma ob_ray {r : ℝ} (hr : 0 < r) (hx : rad x = 1) (M D) :
    ob M D (r • x) =
      ![√(r^2-2*M*r+D) * x 0, (r-M) * x 1] := by
  rw [ob, rad_smul, abs_of_pos hr, hx, mul_one, cast, l, delta]
  have e : r^2-2*M*r+D = r^2 * (1-2*(M*r⁻¹)+D*(r⁻¹)^2) := by field_simp
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le]
  simp only [Pi.smul_apply, smul_eq_mul]
  congr 1
  · ring
  · congr 1; field_simp

lemma rad_cast_sq (h : Good u 0) :
    rad (cast u 0 x) ^ 2 = delta u 0 * (rad x)^2 + u^2 * (x 1)^2 := by
  simp only [cast, rad_sq', Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, h.l_sq]
  unfold delta
  ring

variable {a : F} {k : ℕ∞ω}

lemma cd_l {U D : F → ℝ} (hU : ContDiffAt ℝ k U a) (hD : ContDiffAt ℝ k D a)
    (h : Good (U a) (D a)) : ContDiffAt ℝ k (fun z => l (U z) (D z)) a :=
  ((contDiffAt_const.sub (contDiffAt_const.mul hU)).add hD).sqrt h.pos.ne'

lemma cd_cast {U D : F → ℝ} {f : F → P}
    (hU : ContDiffAt ℝ k U a) (hD : ContDiffAt ℝ k D a)
    (hf : ContDiffAt ℝ k f a) (h : Good (U a) (D a)) :
    ContDiffAt ℝ k (fun z => cast (U z) (D z) (f z)) a :=
  cd_pair ((cd_l hU hD h).mul (contDiffAt_pi.mp hf 0))
    ((contDiffAt_const.sub hU).mul (contDiffAt_pi.mp hf 1))

def Safe (M D : ℝ) (x : P) : Prop :=
  0 < rad x ∧ Good (M * (rad x)⁻¹) (D * ((rad x)⁻¹)^2)

lemma cd_ob {M D : F → ℝ} {f : F → P}
    (hM : ContDiffAt ℝ k M a) (hD : ContDiffAt ℝ k D a)
    (hf : ContDiffAt ℝ k f a) (h : Safe (M a) (D a) (f a)) :
    ContDiffAt ℝ k (fun z => ob (M z) (D z) (f z)) a :=
  have hr := ((contDiffAt_rad (rad_pos_iff.mp h.1)).comp a hf).inv h.1.ne'
  cd_cast (hM.mul hr) (hD.mul (hr.pow 2)) hf h.2

variable {M D : ℝ}

lemma Safe.cd (h : Safe M D x) : ContDiffAt ℝ k (ob M D) x :=
  cd_ob contDiffAt_const contDiffAt_const contDiffAt_id h

private lemma unit_safe (h : Good u d) (hx : rad x = 1) : Safe u d x := by
  simpa only [Safe, hx, zero_lt_one, inv_one, one_pow, mul_one, true_and]

private lemma jac_path (h : Safe M D x) {γ : ℝ → P} {v w : P} {t : ℝ}
    (hγ : HasDerivAt γ v t) (hx : γ t = x) (hd : HasDerivAt (fun s => ob M D (γ s)) w t) :
    jacmat (ob M D) x *ᵥ v = w := by
  subst x
  rw [jacmat_mulVec]
  exact ((h.cd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt _ hγ).unique hd

private lemma ray (h : Good u d) (hx : rad x = 1) :
    jacmat (ob u d) x *ᵥ x = ![((1-u) / l u d) * x 0, x 1] := by
  have ht := hasDerivAt_id' (1:ℝ)
  have hd : HasDerivAt (fun s => s^2 - 2*u*s + d) (2-2*u) 1 := by
    simpa using ((ht.pow 2).sub (ht.const_mul (2*u))).add_const d
  have hs := hd.sqrt (by simpa [delta] using h.pos.ne')
  refine jac_path (γ := fun s => s • x) (unit_safe h hx)
    (t := 1) (by simpa using ht.smul_const x) (one_smul _ _) ?_
  refine HasDerivAt.congr_of_eventuallyEq ?_
    ((lt_mem_nhds zero_lt_one).mono fun r hr => ob_ray hr hx u d)
  have e : (2-2*u) / (2 * √((1:ℝ)^2-2*u*1+d)) = (1-u) / l u d := by
    rw [one_pow, mul_one, l, delta, div_mul_eq_div_div]
    ring
  rw [e] at hs
  apply hasDerivAt_pi.mpr
  intro i; fin_cases i
  · exact hs.mul_const _
  · have e' := (ht.sub_const u).mul_const (x 1)
    rw [one_mul] at e'; exact e'

private lemma arc (h : Good u d) (hx : rad x = 1) :
    jacmat (ob u d) x *ᵥ J x = cast u d (J x) := by
  have hv := turn_has x 0
  rw [turn_zero] at hv
  refine jac_path (unit_safe h hx) hv (turn_zero x) ?_
  simp only [ob, rad_turn, hx, inv_one, one_pow, mul_one]
  apply hasDerivAt_pi.mpr
  intro i; fin_cases i
  · exact (hasDerivAt_pi.mp hv 0).const_mul _
  · exact (hasDerivAt_pi.mp hv 1).const_mul _

private lemma cols (B : Mat 2 2) (x) (i) :
    (B * frame x) i 0 = (B *ᵥ x) i ∧
      (B * frame x) i 1 = (B *ᵥ J x) i := by
  simp [frame, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, J_eq]

lemma unit_jac (h : Good u d) (hx : rad x = 1) :
    jacmat (ob u d) x = jac u d x := by
  have h₁ : jacmat (ob u d) x * frame x = frame (arrow u d x) * bar (l u d)⁻¹ := by
    ext i j; rcases (show ∀ k : Fin 2, k=0 ∨ k=1 from by decide) j with rfl|rfl
    · rw [(cols _ _ i).1, ray h hx]
      fin_cases i <;> simp [frame, arrow, bar, Matrix.mul_apply, Fin.sum_univ_two]
      · ring
      · field_simp [h.l_pos.ne']
    · rw [(cols _ _ i).2, arc h hx]
      fin_cases i <;> simp [frame, arrow, bar, Matrix.mul_apply, Fin.sum_univ_two, cast, J_eq]
  rw [jac, ← h₁, mul_assoc, mul_eq_one_comm.mp (frame_orth hx), mul_one]

lemma der_smul {s : ℝ} (hs : 0 < s) (M D x) :
    fderiv ℝ (ob M D) (s⁻¹ • x) = fderiv ℝ (ob (M*s) (D*s^2)) x := by
  rw [← fderiv_scale _ hs.ne']
  simp only [ob_smul hs, smul_inv_smul₀ hs.ne']

lemma Safe.jac_eq (h : Safe M D x) :
    jacmat (ob M D) x = jac (M * (rad x)⁻¹) (D * ((rad x)⁻¹)^2) (dir x) := by
  rw [← unit_jac h.2 (rad_dir (rad_pos_iff.mp h.1))]
  apply (matCL _ _).injective
  rw [matCL_jacmat, matCL_jacmat, ← der_smul (inv_pos.mpr h.1), inv_inv, rad_smul_dir]

lemma Safe.det_pos (h : Safe M D x) : 0 < (jacmat (ob M D) x).det :=
  h.jac_eq.symm ▸ h.2.det_pos (rad_dir (rad_pos_iff.mp h.1))

/-! ### Range (Schwarzschild case)

Focal distances. -/

def focal (M : ℝ) (y : P) := rad (y + ![0,M])
def spread (M : ℝ) (y : P) := (focal M y + focal (-M) y)/2

lemma focal_sq (M y) :
    (focal M y)^2 = (y 0)^2 + (y 1 + M)^2 := by
  rw [focal, rad_sq', Pi.add_apply, Matrix.cons_val_zero, add_zero]; rfl

lemma spread_ge (M y) : rad y ≤ spread M y := by
  rw [spread, focal, focal, le_div_iff₀ (by norm_num)]
  refine le_trans ?_ (rad_add_le _ _)
  have e : (y + ![0,M]) + (y + ![0,-M]) = (2:ℝ) • y := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply]; fin_cases i <;> simp <;> ring
  rw [e, rad_smul, abs_of_pos (by norm_num), mul_comm]

lemma ob_ray₀ (hr : 0 < r) (hx : rad x = 1) (M) :
    ob M 0 (r • x) = ![√((r-M)^2-M^2) * x 0, (r-M) * x 1] := by
  rw [ob_ray hr hx, show r^2 - 2*M*r + 0 = (r-M)^2 - M^2 by ring]

lemma ovoid (t : ℝ) (ht : |M| < t) : 0 < t^2-M^2 :=
  sub_pos.mpr (sq_lt_sq.mpr (ht.trans_le (le_abs_self t)))

private lemma focal_calc (hx : rad x = 1) {t : ℝ} (ht : |M| < t) :
    focal M ![√(t^2-M^2) * x 0, t * x 1] = t + M * x 1 := by
  have he := rad_sq' x
  rw [hx] at he
  have hx1 : |x 1| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  have hp : 0 ≤ t + M * x 1 := by
    have : |M*x 1| < t := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hx1).trans_lt ht
    linarith [(abs_lt.mp this).1]
  refine (sq_eq_sq₀ (rad_nonneg _) hp).mp ?_
  rw [← focal, focal_sq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_pow, Real.sq_sqrt (ovoid _ ht).le]
  linear_combination (M^2-t^2)*he

lemma safe₀ (hm : 0 ≤ M) (hr : 2*M < rad x) : Safe M 0 x :=
  have hp := (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hm).trans_lt hr
  ⟨hp, good_of le_rfl hp hr⟩

lemma spread_ob (hm : 0 ≤ M) (hr : 2*M < rad x) :
    spread M (ob M 0 x) = rad x - M := by
  have hp := (safe₀ hm hr).1
  have hu := rad_dir (rad_pos_iff.mp hp)
  have ht : |M| < rad x - M := by rw [abs_of_nonneg hm]; linarith
  nth_rw 1 [← rad_smul_dir x]
  have hf := focal_calc (M := -M) hu (t := rad x-M) (by simpa)
  rw [neg_sq] at hf
  rw [ob_ray₀ hp hu, spread, focal_calc hu ht, hf]
  ring

lemma unique {y : P} (hm : 0 ≤ M) (hx : 2*M < rad x) (hy : 2*M < rad y)
    (h : ob M 0 x = ob M 0 y) : x = y := by
  have e := spread_ob hm hx
  rw [h, spread_ob hm hy] at e
  have hg := (safe₀ hm hx).2
  rw [ob, ob, show rad y = rad x by linarith] at h
  ext i; fin_cases i
  · exact mul_left_cancel₀ hg.l_pos.ne' (congrFun h 0)
  · exact mul_left_cancel₀ hg.cap.ne' (congrFun h 1)

private lemma spread_relation (y : P) {t : ℝ} (ht : spread M y = t) :
    (y 0)^2*t^2 + (y 1)^2*(t^2-M^2) = (t^2-M^2)*t^2 := by
  let v := (focal M y - focal (-M) y)/2
  have hs : t^2+v^2 = (y 0)^2+(y 1)^2+M^2 := by
    subst t; dsimp only [v, spread]
    linear_combination focal_sq M y / 2 + focal_sq (-M) y / 2
  have hd : t*v = M*y 1 := by
    subst t; dsimp only [v, spread]
    linear_combination focal_sq M y / 4 - focal_sq (-M) y / 4
  linear_combination -(t^2)*hs + (t*v+M*y 1)*hd

lemma covers {y : P} (hm : 0 ≤ M) (hy : M < rad y) :
    ∃ x, rad y + M ≤ rad x ∧ ob M 0 x = y := by
  generalize ht : spread M y = t
  have hg := ht ▸ spread_ge M y
  have htp := hm.trans_lt (hy.trans_le hg)
  have ht' : 0 < t^2-M^2 := ovoid _ (by rw [abs_of_nonneg hm]; exact hy.trans_le hg)
  have hs := Real.sqrt_pos.mpr ht'
  let v := ![y 0 / √(t^2-M^2), y 1/t]
  have hv : rad v = 1 := by
    apply (sq_eq_sq₀ (rad_nonneg _) zero_le_one).mp
    simp only [rad_sq', v, Matrix.cons_val_zero, Matrix.cons_val_one, div_pow, one_pow,
      Real.sq_sqrt ht'.le]
    field_simp
    linear_combination spread_relation y ht
  have hr := add_pos_of_pos_of_nonneg htp hm
  refine ⟨(t+M) • v, ?_, ?_⟩
  · rw [rad_smul, hv, mul_one, abs_of_pos hr]; gcongr
  · rw [ob_ray₀ hr hv, add_sub_cancel_right]
    ext i; fin_cases i
    · exact mul_div_cancel₀ _ hs.ne'
    · exact mul_div_cancel₀ _ htp.ne'

def reference (M : ℝ) := ob M 0

lemma zone_safe {S : Scope} (h : S.zone 3.8 x) : Safe S.σ 0 x :=
  safe₀ S.nonneg (h.mono (by norm_num : (2:ℝ) ≤ 3.8))

lemma cover (S : Scope) (y : P) (hy : S.zone 2.9 y) :
    ∃ x, S.zone 3.82 x ∧ reference S.σ x = y := by
  unfold Scope.zone at *
  obtain ⟨x,hx,e⟩ := covers S.nonneg (y := y) (by linarith [S.nonneg])
  exact ⟨x, by linarith [S.nonneg], e⟩

lemma image {S : Scope} (hx : S.zone 4.18 x) : S.zone 3 (reference S.σ x) := by
  obtain ⟨hr,h⟩ := zone_safe (hx.mono (by norm_num))
  unfold Scope.zone at *
  have hs := S.nonneg
  refine (sq_lt_sq₀ (by positivity) (rad_nonneg _)).mp ?_
  rw [zero_mul] at h
  rw [reference, ob, zero_mul, rad_cast_sq h]
  refine lt_add_of_lt_of_nonneg ?_ (by positivity)
  have e : delta (S.σ * (rad x)⁻¹) 0 * rad x ^ 2 = (rad x - 2*S.σ)*rad x := by
    unfold delta; field_simp; ring
  rw [e]
  have a := mul_pos (sub_pos.mpr hx) (by positivity : 0 < rad x + 2.18*S.σ)
  linarith only [a, sq_nonneg S.σ]

lemma pane {f : Hy (Run → P → P)} (hf : Swell 3.8 c f)
    (e : ∀ z : Hy P, Far 3.8 z → Ev (f 0 z = reference 1 z)) :
    Pane 3.8 c f reference where
  nonneg := by norm_num
  swell := hf
  inj S _ _ ha hb := unique S.nonneg (ha.mono (by norm_num)) (hb.mono (by norm_num))
  pos S _ ha := (zone_safe ha).2.cast_pos (zone_safe ha).1.ne'
  invertible _ _ ha := fderiv_invertible (zone_safe ha).det_pos.ne'
  target S a ha := by
    have hc := cd_ob (k := ω) contDiffAt_id contDiffAt_const contDiffAt_const (zone_safe ha)
    refine (S.focus.map hc.continuousAt).congr ?_
    filter_upwards [S.pos, e _ (ha.unscale .self)] with _ hs h
    rw [h, reference, ob_smul hs, one_mul, zero_mul, smul_inv_smul₀ hs.ne', id_eq]
  tang S a ha := by
    have hc : ContDiffAt ℝ ω (Function.uncurry reference) (S.σ, a) :=
      cd_ob contDiffAt_fst contDiffAt_const contDiffAt_snd (zone_safe ha)
    have hd := hc.fderiv (g := fun _ => a) (m := ω) contDiffAt_const le_top
    refine (S.focus.map hd.continuousAt).congr ?_
    have h := (ha.unscale .self).germ (fun z => f 0 z = reference 1 z) e
    filter_upwards [S.pos,h] with _ hs h
    rw [EventuallyEq.fderiv_eq h, reference, reference, der_smul hs, one_mul, zero_mul]

end Egg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl
