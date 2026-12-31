module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces.Regular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces.GravityAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price

/-!
# Scalar trilinear reductions for gravity estimates

The Hessian on a patch (second derivative of the gravity operator,
with output against a test) is viewed in coordinates as a finite
sum of correlations:
the coefficient (a smooth function of the metric 2-jet)
paired with a product of three scalar fields (derivatives of the
input pair, and one output test component).

We work on a fixed mask and frame (`TestMask` and `recenter`).
We can use jets scaled by r, factoring out an inverse square,
by homogeneity of the gravity operator.

* Mean value reduction: to control secants and remainders, it is
  enough to bound such correlations, somewhere along the segment.
* Atom reduction: a differentiated input controlled in a weighted
  analytic space X can be replaced with a single atom at some
  frequency; price the derivatives there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces.TensorError

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open MeasureTheory Set Micro Cyl Gauge Ultra Zoom
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open SmoothBranching.Extensions
open scoped FilterAll Ultra.Auction Ultra.Grow
open Render Render.Gravity EAlg WJ _root_.Filter Topology

local notation "Fld" => V 4 → ℝ
local notation "Jt" => Jet2 (Ten ℝ)
local notation "I" => Fin 10

/-! ## Scalar components -/

def Slot := I × Option (Fin 4 × Option (Fin 4))
deriving Fintype, DecidableEq, Inhabited

namespace Slot

def dirs : Slot → List (Fin 4)
  | (_, none) => []
  | (_, some (i, none)) => [i]
  | (_, some (i, some j)) => [i,j]

def len (a : Slot) := a.dirs.length

lemma len_le (a : Slot) : a.len ≤ 2 := by
  rcases a with ⟨_,_ | ⟨_,_ | _⟩⟩ <;> simp [len, dirs]

def field (a : Slot) (f : Tensor) : Fld :=
  fun x => pds a.dirs f x a.1

def coord (a : Slot) : Jt →L[ℝ] ℝ :=
  let p : Ten ℝ →L[ℝ] ℝ := .proj a.1
  match a.2 with
  | none => ((p.comp (.fst ..)).comp (.fst ..))
  | some (i, none) => ((p.comp (.proj i)).comp (.snd ..)).comp (.fst ..)
  | some (i, some j) => ((p.comp (.proj j)).comp (.proj i)).comp (.snd ..)

lemma ext {J J' : Jt} (h : ∀ a : Slot, a.coord J = a.coord J') : J = J' := by
  exact Prod.ext (Prod.ext (funext fun k => h (k, none)) (funext fun i => funext fun k =>
    h (k, some (i, none)))) (funext fun i => funext fun j => funext fun k => h (k, some (i, some j)))

def pack (z : Slot → ℝ) : Jt :=
  ((fun k => z (k, none), fun i k => z (k, some (i, none))),
    fun i j k => z (k, some (i, some j)))

def basis (a : Slot) : Jt := pack (Pi.single a 1)

lemma coord_pack (z) (a : Slot) : a.coord (pack z) = z a := by
  rcases a with ⟨_,_ | ⟨_,_ | _⟩⟩ <;> rfl

lemma expansion (J : Jt) : J = ∑ a : Slot, a.coord J • a.basis := by
  refine ext fun b => ?_
  simp [map_sum, basis, coord_pack, Pi.single_apply]

lemma field_cd {n : ℕ} {f : Tensor} (h : OffReg (n+2) f) (a : Slot) :
    OffReg n (a.field f) := by
  intro x hx
  refine (ContinuousLinearMap.proj a.1).contDiff.contDiffAt.comp _ ((h x hx).pds _ ?_)
  exact_mod_cast Nat.add_le_add_left a.len_le n

end Slot

def paint (s : ℝ) (f : Tensor) (x : V 4) : Jt :=
  scaleJet2 s (j2 f x)

lemma paint_coord (s : ℝ) (a : Slot) (f : Tensor) (x : V 4) :
    a.coord (paint s f x) = s^a.len * a.field f x := by
  rcases a with ⟨_,_ | ⟨_,_ | _⟩⟩
  · rw [show Slot.len (_,none) = 0 from rfl, pow_zero, one_mul]; rfl
  · rw [show Slot.len (_,some (_,none)) = 1 from rfl,pow_one]; rfl
  · rfl

def scaleL (s : ℝ) : Jt →L[ℝ] Jt :=
  .prodMap (.prodMap (.id ..) (s • .id ..)) (s^2 • .id ..)

lemma paint_cd {n : ℕ} {f : Tensor} (h : OffReg (n+2) f) (s : ℝ) :
    OffReg n (paint s f) :=
  fun _ hx => (scaleL s).contDiff.contDiffAt.comp _ (j2_cd (h _ hx) (by simp))

lemma paint_slide {x : V 4} {f h : Tensor} (hf : ContDiffAt ℝ 2 f x)
    (hh : ContDiffAt ℝ 2 h x) (s t : ℝ) :
    paint s (f+t • h) x = paint s f x + t • paint s h x := by
  refine Slot.ext fun a => ?_
  have l : (a.dirs.length : ℕ∞ω) ≤ 2 := by exact_mod_cast a.len_le
  simp only [paint_coord, Slot.field, map_add, map_smul]
  rw [pds_add (g:=t • h) (hf.of_le l) ((hh.of_le l).const_smul t), pds_const_smul, Pi.add_apply,
     Pi.smul_apply, mul_add, smul_eq_mul, smul_eq_mul, mul_left_comm _ t]

def first := fderiv ℝ (ein 0)
def second := fderiv ℝ first

def pigment (i : I) (a b : Slot) (J : Jt) := second J a.basis b.basis i

def Rich (J : Jt) := (mat J.1.1).det ≠ 0

section
variable {J : Jt} (h : Rich J)
include h

lemma smooth_first {k} : ContDiffAt ℝ k first J :=
  ein_fderiv_cd contDiffAt_id h

lemma smooth_pigment {k} (i : I) (a b : Slot) : ContDiffAt ℝ k (pigment i a b) J :=
  (ContinuousLinearMap.proj i).contDiff.contDiffAt.comp _
    ((((smooth_first h).fderiv_right le_rfl).clm_apply contDiffAt_const).clm_apply contDiffAt_const)

lemma Rich.near : ∀ᶠ y in 𝓝 J, Rich y :=
  (mat.continuous.comp continuous_fst.fst).matrix_det.continuousAt.eventually
    (eventually_ne_nhds h)
end

lemma first_der {p : ℝ → Jt} {v t} (h : Rich (p t)) (d : HasDerivAt p v t) (w : Jt) :
    HasDerivAt (fun s => first (p s) w) (second (p t) v w) t := by
  simpa only [map_zero, add_zero] using!
    (((smooth_first (k := 1) h).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t d).clm_apply
      (hasDerivAt_const t w)

/-- Freeze all positive-derivative slots at zero. -/
def blank (v : Ten ℝ) : Jt := ((v,0),0)

lemma Slot.blank_basis (a : Slot) (ha : a.len = 0) : a.basis = blank a.basis.1.1 := by
  rcases a with ⟨i,_ | ⟨_,_ | _⟩⟩ <;> simp [len, dirs] at ha
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · funext i k
    exact Pi.single_eq_of_ne (by rintro ⟨⟩) _
  · funext i j k
    exact Pi.single_eq_of_ne (by rintro ⟨⟩) _

lemma first_blank {v} (h : Rich (blank v)) (w) : first (blank v) (blank w) = 0 := by
  have e (v) : scaleJet2 0 (blank v) = blank v := by simp [scaleJet2, scaleJet1, blank]
  simpa [e] using! ein_fderiv_scale 0 (g:=blank v) h (blank w)

lemma pigment_blank {v} (h : Rich (blank v)) {a b : Slot} (ha : a.len = 0) (hb : b.len = 0)
    (i : I) : pigment i a b (blank v) = 0 := by
  let p (t : ℝ) := blank v + t • a.basis
  have ep : p 0 = blank v := by simp [p]
  have d : HasDerivAt p a.basis 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const a.basis).const_add (blank v)
  have hr : Rich (p 0) := ep.symm ▸ h
  have e : (fun t => first (p t) b.basis) =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [d.continuousAt.eventually hr.near] with t ht
    have E : p t = blank (v+t • a.basis.1.1) := by
      unfold p
      rw [a.blank_basis ha]
      simp [blank]
    rw [E] at ht ⊢
    rw [b.blank_basis hb, first_blank ht]
  unfold pigment
  rw [← ep,(first_der hr d b.basis).unique ((hasDerivAt_const ..).congr_of_eventuallyEq e)]
  rfl

/-! ## Differentiation through a patch test -/

def read (η : Fld) (i : I) (z : Fld) (w : Tensor) : ℝ :=
  ∫ x, η x * z x * w x i ∂ringVol

structure Reader (η z : Fld) : Prop where
  mask : TestMask η
  smooth : ContDiff ℝ 1 z

variable {η z : Fld}

lemma read_congr {w w' : Tensor} (h : ∀ x ∈ ringSet, w x = w' x)
    (η : Fld) (i : I) (z : Fld) : read η i z w = read η i z w' :=
  setIntegral_congr_fun ring_compact.measurableSet (fun x hx => by rw [h x hx])

lemma on_ring {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} {n} (h : OffReg n f) : ContinuousOn f ringSet :=
  fun _ hx => (h _ (ring_ne hx)).continuousAt.continuousWithinAt

lemma on_ring_comp {f : Tensor} {n} (h : OffReg n f) (i : I) :
    ContinuousOn (fun x => f x i) ringSet :=
  (continuous_apply i).comp_continuousOn (on_ring h)

namespace Reader

variable (ρ : Reader η z) (i : I)
include ρ

lemma factor : ContDiff ℝ 1 (fun x => η x * z x) :=
  (ρ.mask.smooth.of_le (by decide)).mul ρ.smooth

lemma sub {w w' : Tensor} (h : OffReg 0 w) (g : OffReg 0 w') :
    read η i z (w-w') = read η i z w - read η i z w' := by
  simp only [read, Pi.sub_apply, mul_sub]
  exact integral_sub
    ((ρ.factor.continuous.continuousOn.mul (on_ring_comp h i)).integrableOn_compact ring_compact)
    ((ρ.factor.continuous.continuousOn.mul (on_ring_comp g i)).integrableOn_compact ring_compact)

lemma deriv {P : ℝ → Tensor} {t : ℝ} {Q : Tensor}
    (h : ∀ x, x ≠ 0 → ContDiffAt ℝ 1 (Function.uncurry P) (t,x))
    (d : ∀ x, x ≠ 0 → HasDerivAt (fun s => P s x) (Q x) t) :
    HasDerivAt (fun s => read η i z (P s)) (read η i z Q) t := by
  let L : Ten ℝ →L[ℝ] ℝ := .proj i
  have j := hasDerivAt_setIntegral_compact (f := fun s x => η x * z x * P s x i)
    (μ := volume) (x := t) ring_compact fun x hx =>
      (ρ.factor.contDiffAt.comp _ contDiffAt_snd).mul
        (L.contDiff.contDiffAt.comp _ (h x (ring_ne hx)))
  refine j.congr_deriv (setIntegral_congr_fun ring_compact.measurableSet ?_)
  exact fun x hx => ((L.hasFDerivAt.comp_hasDerivAt t
    (d x (ring_ne hx))).const_mul _).deriv

end Reader

def factor (s : ℝ) (x : V 4) := (s^2)⁻¹ * rad x ^ 2

def model (s : ℝ) (f : Tensor) (x : V 4) := factor s x • ein 0 (paint s f x)
def model₁ (s : ℝ) (f w : Tensor) (x : V 4) :=
  factor s x • first (paint s f x) (paint s w x)

def model₂ (s : ℝ) (f h w : Tensor) (x : V 4) :=
  factor s x • second (paint s f x) (paint s h x) (paint s w x)

variable {s : ℝ} {f w : Tensor}

lemma factor_cd (s : ℝ) {x} (hx : x ≠ 0) {k} : ContDiffAt ℝ k (factor s) x :=
  contDiffAt_const.mul ((contDiffAt_rad hx).pow _)

lemma factor_cancel (hs : s ≠ 0) (x) : factor s x * s^2 = rad x^2 := by
  rw [factor, mul_comm, ←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hs), one_mul]

lemma model_eq (hs : s ≠ 0) : model s f = grav f := by
  funext x
  rcases eq_or_ne x 0 with rfl | hx
  · simp [model, factor]
  rw [model, paint, ein_scale_zero, smul_smul, factor_cancel hs, grav_physical hx]

lemma model₁_eq (hs : s ≠ 0) (hf : Good f) : model₁ s f w = gravLin f w := by
  funext x
  rcases eq_or_ne x 0 with rfl | hx
  · simp [model₁, factor]
  have d := det_ne_of_good hf hx
  rw [model₁, first, paint, paint, ein_fderiv_scale s (g:=j2 f x) d, smul_smul,
    factor_cancel hs, gravLin_physical hx d]

lemma grav_off (hf : OffReg 2 f) (g : Good f) : OffReg 0 (grav f) := by
  rw [← model_eq one_ne_zero]
  exact fun x hx => (factor_cd _ hx).smul
    (ein_cd contDiffAt_const (paint_cd (n:=0) hf 1 _ hx) (det_ne_of_good g hx))

lemma lin_off (hf : OffReg 2 f) (g : Good f) (hw : OffReg 2 w) : OffReg 0 (gravLin f w) := by
  rw [← model₁_eq one_ne_zero g]
  exact fun x hx => (factor_cd _ hx).smul
    ((ein_fderiv_cd (paint_cd (n:=0) hf 1 _ hx) (det_ne_of_good g hx)).clm_apply
      (paint_cd (n:=0) hw 1 _ hx))

structure Route (f h : Tensor) : Prop where
  base : OffReg 3 f
  step : OffReg 3 h
  good : ∀ t ∈ Icc (0:ℝ) 1, Good (f + t • h)

namespace Route

variable {h : Tensor} (p : Route f h)
include p

lemma reg (t : ℝ) : OffReg 3 (f+t • h) :=
  fun _ hx => (p.base _ hx).add ((p.step _ hx).const_smul t)

lemma path (s t : ℝ) (x) (hx : x ≠ 0) :
    paint s (f+t • h) x = paint s f x + t • paint s h x :=
  paint_slide ((p.base _ hx).of_le (by decide)) ((p.step _ hx).of_le (by decide)) _ _

lemma cd (s : ℝ) (t : ℝ) (x) (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (fun q : ℝ × _ => paint s (f + q.1 • h) q.2) (t,x) := by
  refine (((paint_cd (n:=1) p.base s _ hx).comp _ contDiffAt_snd).add
    (contDiffAt_fst.smul ((paint_cd (n:=1) p.step s _ hx).comp _ contDiffAt_snd))).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.eventually_ne hx] with y hy
  exact p.path _ _ _ hy

lemma der (s t : ℝ) (x) (hx : x ≠ 0) :
    HasDerivAt (fun z => paint s (f+z • h) x) (paint s h x) t := by
  simp only [p.path s _ _ hx]
  simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (paint s h x)).const_add (paint s f x)

lemma rich (s : ℝ) {t} (ht : t ∈ Icc (0:ℝ) 1) (x) (hx : x ≠ 0) :
    Rich (paint s (f+t • h) x) := det_ne_of_good (p.good _ ht) hx

variable (ρ : Reader η z) (i : I)
include ρ

lemma grav_step (s : ℝ) (t) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun r => read η i z (model s (f+r • h)))
      (read η i z (model₁ s (f+t • h) h)) t :=
  ρ.deriv i
    (fun x hx => ((factor_cd s hx).comp _ contDiffAt_snd).smul
      (ein_cd contDiffAt_const (p.cd s t x hx) (p.rich s ht x hx)))
    (fun x hx => ((ein_diff (p.rich s ht x hx)).hasFDerivAt.comp_hasDerivAt _
      (p.der s t x hx)).const_smul (factor s x))

lemma lin_step (s : ℝ) (hw : OffReg 3 w) (t) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun r => read η i z (model₁ s (f+r • h) w))
      (read η i z (model₂ s (f+t • h) h w)) t := by
  apply ρ.deriv
  · intro x hx
    exact ((factor_cd (k:=1) s hx).comp (t,x) contDiffAt_snd).smul
      (((smooth_first (p.rich s ht x hx)).comp (t,x) (p.cd s t x hx)).clm_apply
        ((paint_cd (n:=1) hw s x hx).comp (t,x) contDiffAt_snd))
  · intro x hx
    unfold model₁ model₂
    exact (first_der (t:=t) (p:=fun z => paint s (f+z • h) x) (p.rich s ht x hx)
      (p.der s t x hx) (paint s w x)).const_smul (factor s x)

omit p ρ in
lemma mean {F F' : ℝ → ℝ} (d : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt F (F' t) t)
    {v : ℝ} (hv : v ∈ Ioc (0:ℝ) 1) :
    ∃ t ∈ Ioc (0:ℝ) 1, F v - F 0 = v * F' t := by
  have s : Icc (0:ℝ) v ⊆ Icc 0 1 := Icc_subset_Icc_right hv.2
  obtain ⟨t, ht, e⟩ := exists_hasDerivAt_eq_slope F F' hv.1
    (fun t h => (d t (s h)).continuousAt.continuousWithinAt)
    (fun t h => d t (s (Ioo_subset_Icc_self h)))
  exact ⟨t, ⟨ht.1,ht.2.le.trans hv.2⟩, by rw [e, sub_zero,mul_div_cancel₀ _ hv.1.ne']⟩

omit ρ in
lemma lin_reg (hw : OffReg 3 w) {t} (ht : t ∈ Icc (0:ℝ) 1) :
    OffReg 0 (gravLin (f+t • h) w) :=
  lin_off ((p.reg t).mono (by decide)) (p.good t ht) (hw.mono (by decide))

lemma secant (hs : s ≠ 0) (hw : OffReg 3 w) {v : ℝ} (hv : v ∈ Ioc (0:ℝ) 1) :
    ∃ t ∈ Icc (0:ℝ) 1, read η i z (gravLin (f+v • h) w - gravLin f w) =
      v * read η i z (model₂ s (f+t • h) h w) := by
  obtain ⟨t, ht, e⟩ := mean (p.lin_step ρ i s hw) hv
  have h₁ := Ioc_subset_Icc_self hv
  have h₀ := left_mem_Icc.mpr (zero_le_one' ℝ)
  rw [model₁_eq hs (p.good _ h₁), model₁_eq hs (p.good _ h₀),
    ← ρ.sub i (p.lin_reg hw h₁) (p.lin_reg hw h₀), zero_smul, add_zero] at e
  exact ⟨t,Ioc_subset_Icc_self ht,e⟩

lemma diff_step (hs : s ≠ 0) :
    ∃ t ∈ Icc (0:ℝ) 1, ∃ v ∈ Icc (0:ℝ) 1,
      read η i z (grav (f+h) - grav f - gravLin f h) = v * read η i z (model₂ s (f+t • h) h h) := by
  have h₁ : 1 ∈ Ioc (0:ℝ) 1 := ⟨zero_lt_one,le_rfl⟩
  obtain ⟨v, hv, e⟩ := mean (p.grav_step ρ i s) h₁
  obtain ⟨t, ht, q⟩ := p.secant ρ i hs p.step hv
  have g : Good f := by simpa using p.good 0 (left_mem_Icc.mpr zero_le_one)
  have c₀ := grav_off (p.base.mono (by decide)) g
  have c₁ : OffReg 0 (grav (f+h)) := by
    simpa using grav_off ((p.reg 1).mono (by decide)) (p.good _ (Ioc_subset_Icc_self h₁))
  have d := lin_off (p.base.mono (by decide)) g (p.step.mono (by decide))
  have hv' := Ioc_subset_Icc_self hv
  rw [model_eq hs, model_eq hs,one_smul,zero_smul,add_zero,one_mul,model₁_eq hs (p.good _ hv')] at e
  refine ⟨t,ht,v,hv', ?_⟩
  rw [ρ.sub i _ d,ρ.sub i c₁ c₀,e,← q,ρ.sub i (p.lin_reg p.step hv') d]
  exact fun _ hx => (c₁ _ hx).sub (c₀ _ hx)

end Route

/-! ## Scalar correlations -/

/-- Smooth Hessian coefficient with radius density, before masking. -/
def layer (i : I) (a b : Slot) (s : ℝ) (f : Tensor) : Fld :=
  fun x => rad x ^ 2 * pigment i a b (paint s f x)

/-- Pair an in-patch coefficient with an oscillating input. -/
def pulse (η c v : Fld) :=
  ∫ x, η x * c x * v x ∂ringVol

lemma layer_cd {n} (hf : OffReg (n+2) f) (g : Good f) (s : ℝ) (i : I) (a b : Slot) :
    OffReg n (layer i a b s f) :=
  fun x hx => ((contDiffAt_rad hx).pow 2).mul
    ((smooth_pigment (J:=paint s f x) (det_ne_of_good g hx) i a b).comp _ (paint_cd hf s x hx))

lemma model_expand (s : ℝ) (i : I) (f h w : Tensor) (x) :
    model₂ s f h w x i =
      ∑ a : Slot, ∑ b : Slot, ((s^2)⁻¹ * (s^a.len * s^b.len)) *
        (layer i a b s f x * (a.field h x * b.field w x)) := by
  rw [model₂, Slot.expansion (paint s h x), Slot.expansion (paint s w x)]
  simp only [map_sum, sum_apply, map_smul, smul_apply,
    Finset.smul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, paint_coord]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [factor, layer, pigment]
  ac_rfl

lemma read_model {h : Tensor} (hf : OffReg 3 f) (g : Good f)
    (hh : OffReg 3 h) (hw : OffReg 3 w) (ρ : Reader η z) (i : I) (s : ℝ) :
    read η i z (model₂ s f h w) =
      ∑ a : Slot, ∑ b : Slot, ((s^2)⁻¹ * (s^a.len * s^b.len)) *
        pulse η (layer i a b s f) (z * (a.field h * b.field w)) := by
  simp only [read, model_expand, Finset.mul_sum]
  have cont (a b : Slot) (d : ℝ) := (ρ.factor.continuous.continuousOn.mul
    (((on_ring (layer_cd (n:=1) hf g s i a b)).mul
      ((on_ring (a.field_cd (n:=1) hh)).mul (on_ring (b.field_cd (n:=1) hw)))).const_mul d))
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [pulse, ←integral_const_mul]
      congr 1; ext; simp only [Pi.mul_apply]; ac_rfl
    · exact fun _ _ => (cont _ _ _).integrableOn_compact ring_compact
  · exact fun _ _ => integrable_finsetSum _ (fun _ _ => (cont _ _ _).integrableOn_compact ring_compact)

def remainder (f h : Tensor) := grav (f+h) - grav f - gravLin f h
def gap (f h w : Tensor) := gravLin (f+h) w - gravLin f w

def Toll (B : Budget) (s : Hy ℝ) (η : Fld) (i : I) (z : Hy Fld)
    (f h w : Hy Tensor) (P : Hy ℝ) :=
  ∀ (a b : Slot) (t : Hy ℝ), Ev (t ∈ Icc (0:ℝ) 1) →
    s^a.len * s^b.len * pulse η (layer i a b s (f+t • h)) (z * (a.field h * b.field w)) ≲[B] s^2 * P

lemma bsub {B : Budget} {x y z : Hy ℝ} (e : Ev (x = y)) (h : y ≲[B] z) :
    x ≲[B] z := by ugrow [e,h]

lemma bsum {B : Budget} {α : Type} [Fintype α] {f : Hy (α → ℝ)} {P : Hy ℝ}
    (h : ∀ a : α, f a ≲[B] P) : ∑ a, f a ≲[B] P := by
  have s : ‖∑ a, f a‖ ≲[B] P := norm_sum fun a _ => by ugrow [h a]
  ugrow [s]

namespace Toll
variable {B : Budget} {s : Hy ℝ} (hs : Ev (s ≠ 0)) {z : Hy Fld}
  (ρ : Ev (Reader η z)) {i : I} {f h w : Hy Tensor} (p : Ev (Route f h))
  (hw : Ev (OffReg 3 w)) {P : Hy ℝ}
include hs ρ p hw

omit hs in
lemma hess (pay : Toll B s η i z f h w P) {t : Hy ℝ} (ht : Ev (t ∈ Icc (0:ℝ) 1)) :
    read η i z (model₂ s (f+t • h) h w) ≲[B] P := by
  refine bsub (filter_all _ => read_model ((¡p).reg t) ((¡p).good _ ¡ht) (¡p).step ¡hw ¡ρ i s) ?_
  exact bsum fun a => bsum fun b => by ugrow [pay a b t ht]

lemma secant (pay : Toll B s η i z f h w P) : read η i z (gap f h w) ≲[B] P := by
  obtain ⟨t,ht⟩ := ev_exists.mp (filter_all _ => (¡p).secant ¡ρ i ¡hs ¡hw
    (show (1:ℝ) ∈ _ from ⟨zero_lt_one,le_rfl⟩))
  simp only [one_smul, one_mul] at ht
  exact bsub ht.right (pay.hess ρ p hw ht.left)

omit hw in
lemma quadratic (pay : Toll B s η i z f h h P) : read η i z (remainder f h) ≲[B] P := by
  obtain ⟨t,ht⟩ := ev_exists.mp (filter_all _ => (¡p).diff_step ¡ρ i ¡hs)
  obtain ⟨v,hv⟩ := ev_exists.mp ht.right
  refine bsub hv.right ?_
  have m : Ev (0 ≤ v ∧ v ≤ 1) := hv.left
  ugrow [pay.hess ρ p (p.mono Route.step) ht.left,m.left,m.right]

end Toll

/-! ## Transfer to cylinder Y and patch pair estimates -/

lemma gap_zero (f h w : Tensor) : gap f h w 0 = 0 := by simp [gap]
lemma remainder_zero (f h : Tensor) : remainder f h 0 = 0 := by simp [remainder]

lemma gap_center (j : ℤ) (f h w : Tensor) :
    recenter j (gap f h w) = gap (recenter j f) (recenter j h) (recenter j w) := by
  have d (f w) : gravLin (recenter j f) (recenter j w) = recenter j (gravLin f w) :=
    gravLin_dilate (a:=2^j) (by positivity) _ _
  simp only [gap, ← map_add, map_sub,d]

lemma remainder_center (j : ℤ) (f h : Tensor) :
    recenter j (remainder f h) = remainder (recenter j f) (recenter j h) := by
  unfold remainder
  rw [←scroll_field, scroll,←map_add,map_sub,map_sub,grav_dilate (by positivity),
    grav_dilate (by positivity), gravLin_dilate (by positivity)]

lemma Route.endpoints {h : Tensor} (p : Route f h) :
    (OffReg 2 f ∧ Good f) ∧ (OffReg 2 (f+h) ∧ Good (f+h)) :=
  ⟨⟨p.base.mono (by decide), by simpa using p.good 0 (by simp)⟩, by
    simpa using And.intro ((p.reg 1).mono (m:=2) (by decide)) (p.good 1 (by simp))⟩

lemma Route.gap_cd {h : Tensor} (p : Route f h) (hw : OffReg 3 w) : OffReg 0 (gap f h w) := by
  obtain ⟨⟨a,b⟩,c,d⟩ := p.endpoints
  have u := hw.mono (m:=2) (by decide)
  exact fun _ hx => (lin_off c d u _ hx).sub (lin_off a b u _ hx)

lemma Route.rem_cd {h : Tensor} (p : Route f h) : OffReg 0 (remainder f h) := by
  obtain ⟨⟨a,b⟩,c,d⟩ := p.endpoints
  exact fun _ hx => ((grav_off c d _ hx).sub (grav_off a b _ hx)).sub
    (lin_off a b (p.step.mono (by decide)) _ hx)

lemma test_read (hη : TestMask η) (hz : Reg 0 z) (i : I) (hw : OffReg 0 w) :
    test z (framed η w) i = read η i z w := by
  have g := hw.reg hη
  refine (test_clm hz.d.continuous g.d.continuous (.proj i)).symm.trans ?_
  change test z (fun x => framed η w x i) = _
  rw [test, int_ring]
  · refine setIntegral_congr_fun ring_compact.measurableSet (fun x hx => ?_)
    have e : framed η w x = η x • w x := framed_pds hη w [] (ring_small hx)
    rw [e,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm,mul_assoc]
  · intro x k; beta_reduce; rw [hz.p x k,g.p x k]
  · intro x hx h
    rw [show framed η w x = 0 from framed_out hη _ [] hx h, Pi.zero_apply, smul_zero]

lemma interaction_read (hη : TestMask η) (j : ℤ) (f h : Tensor)
    (p : Route (recenter j f) (recenter j h)) (hw : OffReg 3 w)
    {z : Tensor} (hz : Continuous z) :
    interaction (f+h) f j η z w =
      ∑ i : I, read η i (fun x => z x i) (gap (recenter j f) (recenter j h) w) := by
  let u := gap (recenter j f) (recenter j h) w
  rw [interaction,map_add]
  change (∫ x, η x * (z x ⬝ᵥ u x)) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=ringSet)]
  · simp only [dotProduct, Finset.mul_sum, ← mul_assoc]
    rw [integral_finsetSum]
    · rfl
    · exact fun i _ => (((hη.smooth.continuous.mul
        ((continuous_apply i).comp hz)).continuousOn.mul (on_ring_comp (p.gap_cd hw) i))
        |>.integrableOn_compact ring_compact)
  · intro x hx
    rw [show η x = 0 from by_contra fun e =>
      hx (interior_subset (hη.supp (subset_tsupport η e))), zero_mul]

variable [Zoom]

attribute [local instance] kernels

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Atom accounting, at fixed generous band margin. -/
def Ticket (g : Hy Coeff) (k : Hy ℝ) (v : Hy (V 4 → E)) (P : Hy ℝ) :=
  ∃ m : Hy ℝ, AtomBd g⁻¹ 1000 k m v P

namespace Ticket

variable {g : Hy Coeff} {k A P : Hy ℝ} {v : Hy (V 4 → E)} (h : Ticket g k v P)
include h

lemma one : Ev (1 ≤ k) := h.choose_spec.k1
lemma band : Ev (Band 1000 k v) := h.choose_spec.band
lemma off (n : ℕ) : Ev (OffReg n v) :=
  h.band.mono fun hu _ _ => hu.smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
lemma reg : TR 0 v := h.band.mono fun hu => hu.reg.mono (by decide)
lemma cont : Ev (Continuous v) := h.band.mono fun hu => hu.smooth.continuous
lemma trans (hp : P ≲[subp] A) : Ticket g k v A := ⟨_, h.choose_spec.trans hp⟩

lemma clm (L : E →L[ℝ] ℝ) : Ticket g k (L ∘ v) P :=
  ⟨_, h.choose_spec.clm L⟩

lemma smul (c : Hy ℝ) : Ticket g k (c • v) (c*P) := ⟨_, h.choose_spec.smul _⟩

variable [FiniteDimensional ℝ E] [Early]

lemma diffs (hg : GoodTor g) (l : List (Fin 4)) :
    Ticket g k (pds l v) (k^l.length * P) := by
  induction l with
  | nil => simpa using h
  | cons i l ih =>
    refine ⟨_, (ih.choose_spec.pd (by norm_num) hg.inv i).trans ?_⟩
    simp [pow_succ', mul_assoc]
    exact .refl _

lemma shift (hg : GoodTor g) (y : Hy (V 4)) :
    Ticket g k (sh y v) ((1+k*‖y‖)*P) :=
  ⟨_, h.choose_spec.shift (by norm_num) hg.inv.toMacField y⟩

end Ticket
end

section

variable {g : Hy Coeff} {k : Hy ℝ} {z : Hy Fld} {P : Hy ℝ} {B : Budget}

lemma Ticket.reader (h : Ticket g k z P) (hη : TestMask η) : Ev (Reader η z) :=
  h.band.mono fun b => ⟨hη,b.smooth.of_le (by decide)⟩

omit [Zoom] in
lemma weighted_array {v : Hy (Ten ℝ)} {d : Hy ℝ}
    (h : ∀ i : I, d * v i ≲[B] P) : d * ‖v‖ ≲[B] P := by
  have s : ∑ i, |d * v i| ≲[B] P := bsum fun i => by ugrow [h i]
  have b : Ev (|d * ‖v‖| ≤ ∑ i, |d * v i|) := by
    refine .of_forall ?_
    intro
    rw [abs_mul, abs_norm, ← Real.norm_eq_abs, ← norm_smul]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
      Finset.single_le_sum (f := fun j => |d*v j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  ugrow [s,b]

variable {w : Hy (ℝ → ℝ)}

lemma y_of_read {u : Hy Tensor} (u0 : Ev (u 0 = 0))
    (h : ∀ j : Hy ℤ, Ev (OffReg 0 (recenter j u)) ∧
      ∀ {k : Hy ℝ} {z : Hy Fld}, Ticket (torMet g j) k z 1 →
        ∀ i : I, read spotIn i z (recenter j u) ≲[B] P / w k) :
    u ≲g[B,Y g w] P := by
  refine y_iff.mpr ⟨u0,fun j => ?_⟩
  obtain ⟨reg,test⟩ := h j
  have r := reg.mono (fun r => r.reg TestMask.spot_in)
  simp only [spot_frame]
  refine yt_iff.mpr ⟨r.mono (fun r => r.p), r.mono (fun r => r.d.continuous), fun k m z hz => ?_⟩
  have a : Ticket (torMet g j) k z 1 :=
    ⟨_, (AtomBd.ofAtom hz).widen (by norm_num) (by norm_num)⟩
  refine weighted_array fun i => ?_
  have e : Ev (Spaces.test z (framed spotIn (recenter j u)) i = _) :=
    filter_all _ => test_read TestMask.spot_in ¡(a.reg) i ¡reg
  ugrow [test a i,e]

/-- Scalar Toll requirements through every patch. -/
structure Fare (B : Budget) (g : Hy Coeff) (w : Hy (ℝ → ℝ)) (s : Hy ℝ)
    (f h u : Hy Tensor) (P : Hy ℝ) : Prop where
  route (j : Hy ℤ) : Ev (Route (recenter j f) (recenter j h))
  off (j : Hy ℤ) : Ev (OffReg 3 (recenter j u))
  toll (j : Hy ℤ) {k : Hy ℝ} {z : Hy Fld} (hz : Ticket (torMet g j) k z 1) (i : I) :
    Toll B s spotIn i z (recenter j f) (recenter j h) (recenter j u) (P / w k)

variable {s : Hy ℝ} (hs : Ev (s ≠ 0)) {f h u : Hy Tensor}
include hs

lemma Fare.secant (m : Fare B g w s f h u P) : gap f h u ≲g[B,Y g w] P := by
  refine y_of_read (.of_forall (gap_zero ..)) fun j => ?_
  simp only [gap_center]
  exact ⟨filter_all _ => (¡(m.route j)).gap_cd ¡(m.off j),
    fun hz i => (m.toll j hz i).secant hs (hz.reader .spot_in) (m.route j) (m.off j)⟩

lemma Fare.quadratic (m : Fare B g w s f h h P) : remainder f h ≲g[B,Y g w] P := by
  refine y_of_read (.of_forall (remainder_zero ..)) fun j => ?_
  simp only [remainder_center]
  exact ⟨(m.route j).mono Route.rem_cd, fun hz i => (m.toll j hz i).quadratic hs
    (hz.reader .spot_in) (m.route j)⟩

lemma interaction_bound (hη : TestMask η) (j : Hy ℤ)
    (p : Ev (Route (recenter j f) (recenter j h))) {k l : Hy ℝ} {z : Hy Tensor}
    (hz : Ticket g k z 1) (hu : Ticket g l u 1)
    (toll : ∀ {v : Hy Fld}, Ticket g k v 1 → ∀ i : I,
      Toll B s η i v (recenter j f) (recenter j h) u P) :
    interaction (f+h) f j η z u ≲[B] P := by
  have r := hu.off 3
  refine bsub (filter_all _ => interaction_read hη j _ _ ¡p ¡r ¡hz.cont) (bsum fun i => ?_)
  have a := hz.clm (.proj i)
  exact (toll a i).secant hs (a.reader hη) p r

end

/-! ## Selecting a single atom

The two differentiated slots are used symmetrically. Once an atom at
frequency k is chosen in a slot of derivative order d, the slot
contributes a factor k^d. Thus we abstract an input only via this
selection property:

* an X input admits arbitrary frequency and pays (X price) times
  inverse weight and a few logarithms;
* an atom input retains its exact frequency.

The fixed component decomposition means we can price any of the
scalar derivatives separately.
-/

structure Menu where
  allows : Hy ℝ → Prop
  cost : Hy (ℝ → ℝ)

def Menu.only (l : Hy ℝ) : Menu := ⟨fun k => @Eq (Hy ℝ) k l, fun _ => 1⟩

def Menu.weighted [Depth] (w : Hy (ℝ → ℝ)) (P : Hy ℝ) : Menu :=
  ⟨fun _ => True, fun k => P * tau r k / w k⟩

def OnRing (f : Hy Fld) := Ev (ContinuousOn f ringSet)

omit [Zoom] in
lemma OnRing.mul {f g : Hy Fld} (h : OnRing f) (q : OnRing g) : OnRing (f*g) :=
  filter_all _ => (¡h).mul ¡q

structure Input (B : Budget) (g : Hy Coeff) (v : Hy Tensor) (M : Menu) : Prop where
  off : Ev (OffReg 3 v)
  pick (a : Slot) {η} (hη : TestMask η) {c : Hy Fld} (hc : OnRing c) :
    ∃ (k : Hy ℝ) (u : Hy Fld), M.allows k ∧ Ticket g k u 1 ∧
      pulse η c (a.field v) ≲[B] k^a.len * M.cost k * pulse η c u

omit [Zoom] in
lemma pulse_smul (η c u : Fld) (d : ℝ) :
    pulse η c (d • u) = d * pulse η c u := by
  rw [pulse,pulse,←integral_const_mul]
  congr 1; ext; exact mul_left_comm _ d _

section
variable [Early] {g : Hy Coeff} {v : Hy Tensor} {l : Hy ℝ} {B : Budget}

lemma Ticket.input (h : Ticket g l v 1) (hg : GoodTor g) : Input B g v (.only l) where
  off := h.off 3
  pick a η _ c _ := by
    have g : Ticket _ l (a.field v) (l^a.len * 1) := (h.diffs hg a.dirs).clm (.proj a.1)
    refine ⟨l,_,rfl, (g.smul ((l^a.len)⁻¹)).trans (by ugrow []),?_⟩
    have hl : Ev (l^a.len ≠ 0) := h.one.mono fun t => pow_ne_zero _ (zero_lt_one.trans_le t).ne'
    simp only [Menu.only, pulse_smul]
    ugrow [hl]

omit [Zoom] [Early] in
lemma pulse_admits {η c : Fld} (hη : TestMask η) (hc : ContinuousOn c ringSet) :
    Admits (fun u => ‖pulse η c u‖) := by
  have t := hη.smooth.continuous.continuousOn.mul hc
  refine ⟨.of_linear ?_ (fun _ _ _ => pulse_smul ..),
    ∫ x, ‖η x * c x‖ ∂ringVol, integral_nonneg (fun _ => norm_nonneg _),?_⟩
  · intro u v hu hv
    simp only [pulse, Pi.add_apply, mul_add]
    exact integral_add ((t.mul hu.2.continuousOn).integrableOn_compact ring_compact)
      ((t.mul hv.2.continuousOn).integrableOn_compact ring_compact)
  · intro u _ _ d h
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le ((t.norm.mul continuousOn_const).integrableOn_compact ring_compact)
      (.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h x) (norm_nonneg _)

omit [Zoom] [Early] in
lemma patch_near {η σ : Fld} (hη : TestMask η) (he : ∀ᶠ y in 𝓝ˢ (tsupport η), σ y = 1)
    (v : Tensor) (j : ℤ) {x} (hx : x ∈ tsupport η) :
    recenter j v =ᶠ[𝓝 x] look j σ v := by
  have s := (ring_norm (interior_subset (hη.supp hx))).trans_lt (by norm_num : _ < (1:ℝ)/2)
  filter_upwards [he.filter_mono (nhds_le_nhdsSet hx),
    continuous_norm.continuousAt.eventually (gt_mem_nhds s)] with y hy sm
  rw [look_eq _ _ _ sm,hy,one_smul]
  rfl

omit [Zoom] [Early] in
lemma pulse_patch {η σ : Fld} (hη : TestMask η) (he : ∀ᶠ y in 𝓝ˢ (tsupport η), σ y = 1)
    (v : Tensor) (j : ℤ) (a : Slot) (c : Fld) :
    pulse η c (a.field (recenter j v)) = pulse η c (a.field (look j σ v)) := by
  unfold pulse; congr 1; ext x
  by_cases hx : η x = 0
  · simp [hx]
  · simp only [Slot.field, (patch_near hη he v j (subset_tsupport η hx)).pds_eq]

variable {w : Hy (ℝ → ℝ)} {P : Hy ℝ}

omit [Early] in
lemma mod_diff (h : Moderate w) (n : ℕ) : Moderate (fun k => w k / k^n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    simp only [pow_succ, ←div_div]
    exact ih.div .id

variable [Depth] [Slow] [CylAPI]

lemma xt_diff (hg : GoodTor g) (hw : Moderate w) (hb : subp ≤ B)
    (h : v ≲g[B,Xt g⁻¹ w] P) (r : ∀ n : ℕ, TR n v) (l : List (Fin 4)) :
    pds l v ≲g[B,Xt g⁻¹ (fun k => w k / k^l.length)] P := by
  induction l with
  | nil => simpa using h
  | cons i l ih =>
    simp only [List.length_cons,pow_succ,←div_div]
    exact (spaces hb).xt_pd hg.inv (mod_diff hw _) ih
      (((r (3+l.length)).pds l (by simp)).d) i

attribute [local instance] torAPI

omit [Zoom] [Depth] [Early] [Slow] [CylAPI] in
lemma fine_off (h : Fine v) (n : ℕ) : Ev (OffReg n v) :=
  (h.isCd n).mono fun g _ hx => g.contDiffAt hx

omit [Zoom] [Depth] [Early] [Slow] [CylAPI] in
lemma fine_look (h : Fine v) {η} (hη : TestMask η) (j : Hy ℤ) (n : ℕ) : TR n (look j η v) :=
  (h.isCd n).mono fun g =>
    ⟨tPer_look _ _ _, contDiff_look hη.toMask (WithTop.coe_le_coe.mpr le_top) j g⟩

lemma x_input (hg : GoodMetric g) (hw : Moderate w) (hb : subp ≤ B)
    (h : v ≲g[B,X g w] P) (f : Fine v) (j : Hy ℤ) :
    Input B (torMet g j) (recenter j v) (.weighted w P) where
  off := fine_off (f.recentered j) 3
  pick a η hη c hc := by
    obtain ⟨σ,hσ,e⟩ := hη.enlarge
    have good := hg.torMet_good j
    have b : a.field (look j σ v) ≲g[B,Xt (torMet g j)⁻¹ (fun k => w k / k^a.len)] P :=
      (xt_diff good hw hb (((spaces hb).x_bridge hg hw).look hσ h j)
        (fine_look f hσ j) a.dirs).xtClm (.proj a.1)
    obtain ⟨D,d,b⟩ := b.spend subp
    obtain ⟨k,m,z,_,hz,test⟩ := select_atom b good.inv (mod_diff hw _)
      (hc.mono (pulse_admits hη))
    have t : Ticket (torMet g j) k z 1 :=
      ⟨_, (AtomBd.ofAtom hz).widen (by norm_num) (by norm_num)⟩
    refine ⟨k,z,trivial,t,bsub (.of_forall (pulse_patch hη e ..)) ?_⟩
    simp only [Menu.weighted]
    have log := logFee_tau t.one (by norm_num : (0:ℝ) < 1/3)
    have tl : Ev (0 < tau r k) := by unfold tau; ugrow [t.one,r_pos]
    aprice [hb,test,d,log,tl]

end

omit [Zoom] in
lemma pulse_exchange (η c u v : Fld) :
    pulse η c (u*v) = pulse η (c*u) v := by
  simp [pulse,mul_assoc]

lemma Input.pick_last {B : Budget} {g : Hy Coeff} {v : Hy Tensor} {M}
    (h : Input B g v M) (b : Slot) (hη : TestMask η)
    {c z : Hy Fld} (hc : OnRing c) (hz : OnRing z) :
    ∃ (k : Hy ℝ) (u : Hy Fld), M.allows k ∧ Ticket g k u 1 ∧
      pulse η c (z * b.field v) ≲[B] k^b.len * M.cost k * pulse η c (z*u) := by
  simp only [pulse_exchange]
  exact h.pick (c:=c*z) b hη (hc.mul hz)

def embers (i : I) (a b : Slot) (s : ℝ) (f h : Tensor) : Fld :=
  layer i a b s f * (s^a.len • a.field h)

omit [Zoom] in
lemma embers_cd {n} {f h : Tensor} (hf : OffReg (n+2) f) (g : Good f)
    (hh : OffReg (n+2) h) (s : ℝ) (i : I) (a b : Slot) :
    OffReg n (embers i a b s f h) :=
  fun _ hx => (layer_cd hf g s i a b _ hx).mul ((a.field_cd hh _ hx).const_smul (s^a.len))

omit [Zoom] in
lemma pulse_embers (η z y : Fld) (i : I) (a b : Slot) (s : ℝ) (f h : Tensor) :
    pulse η (embers i a b s f h) (z*y) =
      s^a.len * pulse η (layer i a b s f) (z * (a.field h * y)) := by
  rw [pulse,pulse,←integral_const_mul]
  congr 1; ext; simp only [embers, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ac_rfl

lemma Ticket.ring {g : Hy Coeff} {k P : Hy ℝ} {z : Hy Fld} (h : Ticket g k z P) :
    OnRing z := h.cont.mono fun w => w.continuousOn

section

variable {B : Budget} {g : Hy Coeff} {f h v : Hy Tensor} {s P : Hy ℝ} {i : I}
  {z : Hy Fld} {M} (hη : TestMask η) (hz : OnRing z) (p : Ev (Route f h))
  (y : Input B g v M)
include hη hz p y

lemma toll_one (pay : ∀ (a b : Slot) (t : Hy ℝ), Ev (t ∈ Icc (0:ℝ) 1) →
      ∀ {l : Hy ℝ} {u : Hy Fld}, M.allows l → Ticket g l u 1 →
        M.cost l * ((s*l)^b.len * pulse η (embers i a b s (f+t • h) h) (z*u)) ≲[B] s^2 * P) :
    Toll B s η i z f h v P := by
  intro a b t ht
  have hc : OnRing (embers i a b s (f+t • h) h) :=
    filter_all _ => on_ring (embers_cd (n:=1) ((¡p).reg t) ((¡p).good _ ¡ht) (¡p).step s i a b)
  obtain ⟨l,u,ml,hu,test⟩ := y.pick_last b hη hc hz
  have q := pay a b t ht ml hu
  simp only [pulse_embers,mul_pow] at test q
  ugrow [test,q]

lemma toll_two {M'} (x : Input B g h M')
    (pay : ∀ (a b : Slot) (t : Hy ℝ), Ev (t ∈ Icc (0:ℝ) 1) →
      ∀ {k l : Hy ℝ} {w u : Hy Fld}, M'.allows k → Ticket g k w 1 → M.allows l → Ticket g l u 1 →
      M'.cost k * M.cost l * ((s*k)^a.len * (s*l)^b.len *
        pulse η (layer i a b s (f+t • h)) (z * (w*u))) ≲[B] s^2 * P) :
    Toll B s η i z f h v P := by
  refine toll_one hη hz p y fun a b t ht l u ml hu => ?_
  have hc : OnRing (layer i a b s (f+t • h)) :=
    filter_all _ => on_ring (layer_cd (n:=1) ((¡p).reg t) ((¡p).good _ ¡ht) s i a b)
  obtain ⟨k,w,mk,hw,test⟩ := x.pick_last a hη hc (hz.mul hu.ring)
  have q := pay a b t ht mk hw ml hu
  have e (a b c : Fld) : a * (b*c) = a*c*b := by ac_rfl
  simp only [pulse_embers,mul_pow] at q ⊢
  simp only [e] at q ⊢
  ugrow [test,q]

end

/-! ## Off-diagonal gains by translating the oscillating factors -/

def Edge (K : Hy ℝ) (v : Hy Fld) :=
  ∃ C : ℝ, 1 ≤ C ∧ Ev (C < K) ∧ Ev (Band C K v)

def note (σ : ℝ) (η c : Fld) (l : List (Fin 4)) (x : V 4) :=
  σ^l.length * pds l (η • c) x

def sound (u v : Fld) := ∫ x, u x * v x ∂ringVol

def L (D : ℝ) : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
  D • ContinuousLinearMap.mul ℝ ℝ

section
omit [Zoom]

lemma sound_empty (σ) (η c v : Fld) :
    sound (note σ η c []) v = pulse η c v := by simp [sound,note,pulse]

lemma sound_eq (σ D : ℝ) (hη : TestMask η) (c : Fld) (l)
    {v : Fld} (h : TPer v) :
    (∫ x, L (D*σ^l.length) (pds l (framed η c) x) (v x) ∂tvol) =
      D * sound (note σ η c l) v := by
  have p : TPer (framed η c) := tPer_wrapFun _
  rw [int_ring]
  · rw [sound,←integral_const_mul]
    refine setIntegral_congr_fun ring_compact.measurableSet (fun x hx => ?_)
    rw [framed_pds hη c l (ring_small hx), note]
    change D * σ^l.length * (_ * _) = _
    ac_rfl
  · intro x k; beta_reduce; rw [h x k,p.pds l x k]
  · intro x hx hs; rw [framed_out hη c l hx hs,map_zero]; rfl

lemma pulse_gain {B : Budget} {K σ D P : Hy ℝ} {c v : Hy Fld} {n : ℕ}
    (hη : TestMask η) (hc : Ev (OffReg n c)) (e : n ≠ 0 → Edge K v) (d : ℕ)
    (b : ∀ (l : List (Fin 4)), l.length = n → ∀ (y : Hy (V 4)),
      D * sound (note σ η c l) (sh y v) ≲[B] (1+K*‖y‖)^d * P) :
    (σ*K)^n * (D * pulse η c v) ≲[B] P := by
  rcases eq_or_ne n 0 with rfl|ne
  · simpa [sh_zero,sound_empty] using b [] rfl 0
  obtain ⟨C,s,k,bnd⟩ := e ne
  have h := offdiag_one (B:=B) (A:=P) n d (L (D*σ^n)) s k bnd
    (hc.mono (fun z => z.reg hη)) ?_
  · have E : Ev ((∫ x, L (D*σ^n) (framed η c x) (v x) ∂tvol) =
        D*σ^n * pulse η c v) := by
      filter_upwards [bnd] with _ t
      simpa [sound_empty] using sound_eq σ (D*σ^n) hη c [] t.per
    simp only [mul_pow]
    ugrow [h,E]
  · intro l le y
    subst n
    have E : Ev ((∫ x, L (D*σ^l.length) (pds l (framed η c) x) (v (x+y)) ∂tvol)
         = D * sound (note σ η c l) (sh y v)) :=
      bnd.mono fun z => sound_eq _ _ hη _ _ (z.shift y).per
    ugrow [E,b l rfl y]

lemma note_ring {n : ℕ} (σ : Hy ℝ) {c : Hy Fld} (hη : TestMask η)
    (hc : Ev (OffReg n c)) (l) (e : List.length l = n) :
    OnRing (note σ η c l) := by
  refine hc.mono fun r x hx => (continuousAt_const.mul (?_ :
    ContinuousAt (pds l (η • c)) x)).continuousWithinAt
  have z := (hη.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.smul (r x (ring_ne hx))
  exact (z.pds (m:=0) l (by simp [e])).continuousAt

lemma note_out (σ : ℝ) (η c : Fld) (l) {x} (h : x ∉ tsupport η) :
    note σ η c l x = 0 := by
  have e := notMem_tsupport_iff_eventuallyEq.mp h
  have q : η • c =ᶠ[𝓝 x] 0 := e.mono fun y hy => by
    rw [Pi.smul_apply',hy,Pi.zero_apply, zero_smul]
  rw [note,q.pds_eq,pds_zero,mul_zero]

end

/-- Frequency isolation with a fixed generous margin. -/
def Leads (k l : Hy ℝ) := Ev (2^40 * l ≤ k)
def LeadsTwo (k l m : Hy ℝ) := Leads k l ∧ Leads k m
def Apart (k l : Hy ℝ) := Ev (2^40 * min k l ≤ max k l)
def ApartThree (k l m : Hy ℝ) := LeadsTwo k l m ∨ LeadsTwo l k m ∨ LeadsTwo m k l

attribute [local price_def] Apart ApartThree Leads LeadsTwo

section
variable {k l m : Hy ℝ} {z u v : Hy Fld}

omit [Zoom] in
lemma edge_pair (hl : Ev (1 ≤ l)) (hz : Ev (Band 1000 k z))
    (hu : Ev (Band 1000 l u)) (lead : Leads k l) :
    Ev (Band 2000 k (z*u)) := by
  have w : Ev (2*1000^2*l ≤ k) := by aprice [hl, lead]
  filter_upwards [hz,hu,hl,w] with _ hz hu hl w
  rw [show (2000:ℝ) = 2*1000 by norm_num]
  exact Band.mul_hi (by norm_num) hl w hz hu

variable {g : Hy Coeff} {P Q R : Hy ℝ}
  (hz : Ticket g k z P) (hu : Ticket g l u Q) (hv : Ticket g m v R)
include hz hu

lemma pair_edge (sep : Apart k l) : Edge (max k l) (z*u) := by
  refine ⟨2000,by norm_num, by aprice [sep,hz.one,hu.one],?_⟩
  by_cases h : Ev (l ≤ k)
  · have t := edge_pair hu.one hz.band hu.band (by aprice [sep,h])
    filter_upwards [h,t] with _ h t using (max_eq_left h).symm ▸ t
  · have q : Ev (k ≤ l) := by aprice [h]
    have t := edge_pair hz.one hu.band hz.band (by aprice [sep,q])
    filter_upwards [q,t] with _ q t; rwa [max_eq_right q,mul_comm]

include hv

lemma leader_edge (lead : LeadsTwo k l m) :
    Edge (max k (max l m)) (z*(u*v)) := by
  have q : Ev (max k (max l m) = k) := by aprice [lead,hu.one,hv.one]
  refine ⟨4000,by norm_num,by aprice [lead,q,hu.one],?_⟩
  have w : Ev (2*2000^2*m ≤ k) := by aprice [lead,hv.one]
  filter_upwards [q,edge_pair hu.one hz.band hu.band lead.1,hv.one,
    widen hv.one (by norm_num) (by norm_num : (1000:ℝ) ≤ 2000) hv.band,w]
    with _ q t p b w
  rw [q,←mul_assoc,show (4000:ℝ)=2*2000 by norm_num]
  exact Band.mul_hi (by norm_num) p w t b

lemma triple_edge (sep : ApartThree k l m) : Edge (max k (max l m)) (z*(u*v)) := by
  rcases sep with h|h|h
  · exact leader_edge hz hu hv h
  · simpa only [sup_left_comm, mul_left_comm] using leader_edge hu hz hv h
  · simpa only [sup_left_comm,sup_comm,sup_assoc,mul_left_comm,mul_assoc,mul_comm] using
      leader_edge hv hz hu h

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces.TensorError
