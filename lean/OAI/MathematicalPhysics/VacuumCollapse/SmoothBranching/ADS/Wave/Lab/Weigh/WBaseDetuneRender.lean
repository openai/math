module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.WaveWBaseWardKStripAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.Weigh.WBaseDetuneSecular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseDetuneRealize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.RealFactor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoRealAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyStrip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBEEZoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI

/-!
# Rendering the regular pump

## Margin: Room at the wall for rendering

The compact metric differs from its shifted background at order
three, with tracefree cubic. We keep the quotient by `z³`, and
its trace (using adjugate in place of inverse) divided by `z`;
both regular without width loss.

Component symmetries and radial constraints continue a little
beyond the wall. We use this margin when rendering smooth fields,
so exact raw gauge projections need not harm the model.

## Fold: Folding into exact gauge

The projector acts on smooth versions of `layer` and `spark`, not
yet required to obey symmetry or gauge.

* Cut in radius to impose radial gauge in a collar.
* Correct the temporal component at the wall for the trace constraint,
  using the adjugate: this correction extends everywhere using `spark`.
* Average to impose mirror symmetry.

On the zoom margin we already have all the constraints needed, so
the same projector does nothing (after reconstitution of the metric).
No evaluation on projecting rays, and no analytic approximation:
the projector uses pointwise operations, a scale cutoff, and reflection.

This part proves the exact identities on both sides, including fourth
order vanishing of the raw compact defect at the wall.

## Render: A tame lift of the pump

Lift both ingredients of `Fold` to smooth functions by the rendering
theorem, then fold. `DrawsAt` keeps the link through arbitrarily high
finite derivatives, also through physical mirror and the collar
cutoff. Transfer through the compact Ricci operator is direct on
its regular formula (weighted two-jet).

We also get smoothness and negligible jet bounds for the stripped
defect. The lift need not be prescribed beyond moderate times; in
using the division estimate we precompose with a smooth time tuck,
identity near the slices of interest.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.Weigh

set_option autoImplicit false

-- Internal lemmas under common assembly hypotheses.

set_option linter.unusedSectionVars false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

/-! ## Part: Margin -/

section

open Filter ZoomCalc Ext
open scoped Matrix ZFast

variable [Environment]
variable [Request] [Design] [Block] [Loom]

open Ultra Matrix
namespace Bind

variable [LinearTheory] [Ward.KStripTheory] [WAction.Theory]
variable {σ : Speed} {g : LabTen} {x : KV 4}

abbrev p : ℝ := c 150
def core := shell 0 1
def fringe := shell (1-mon p) 1
def margin := kThick p core
def δ := mon (c 158)

structure Data (σ : Speed) (g : LabTen) : Prop where
  speed : High 0 σ
  fit : FitG σ 0 g
  clean : Clean σ.ν g
  vac : ∀ θ x, x ∈ core → res σ.ν g θ x = 0
  reg : RegularZ p (Function.uncurry g) (Set.univ ×ˢ core)
  rad : radial g (1 - mon p)
  wall : drive σ g = 0

def field (σ : Speed) (g : LabTen) := stamp σ.ν g 0
def seat (σ : Speed) := Collar.shift σ.d0 σ.Ω
def dif (σ : Speed) (g : LabTen) := field σ g - seat σ
def layer (σ : Speed) (g : LabTen) := FG.stripM 3 (dif σ g)
def charge (σ : Speed) (g : LabTen) (x) := EE.pair (seat σ x).adjugate (layer σ g x)
def spark (σ : Speed) (g : LabTen) := FG.strip 1 (charge σ g)

/-! ## The margin -/

theorem ppos : 0 < p := by
  exact_mod_cast c_pos (q:=150) (by decide)

theorem pnarrow : p < (c 156 : ℝ) := by
  exact_mod_cast (Slot.lt_step _).trans_le (c_step (p:=150) (q:=156)
    (by decide) (by decide) (by decide))

theorem δpos : 0 < δ := mon_pos _

theorem monSmall : High 0 (mon p) := (ExactPrice.mon p).price.high ppos

theorem monLt : mon p < 1 := by
  simpa [abs_of_pos (mon_pos p)] using monSmall.abs_lt ExactPrice.one.low

theorem small {a : K} (h : High p a) : a < mon p := by
  apply (le_abs_self _).trans_lt
  simpa [abs_of_pos (mon_pos p)] using h.abs_lt (ExactPrice.mon p).low

theorem δshort : δ*8 < mon p := by
  have l : p < (c 158 : ℝ) := by
    exact_mod_cast (Slot.lt_step _).trans_le (c_step (p:=150) (q:=158)
      (by decide) (by decide) (by decide))
  apply small
  simpa [δ] using ((ExactPrice.mon _).price.high l).mul_price (Price.ofNat 8)

theorem rim : ShellWidth p (1-mon p) 1 where
  nonneg := ppos.le
  lower := sub_nonneg.mpr monLt.le
  le := sub_le_self _ (mon_pos p).le
  gap := by simpa using (ExactPrice.mon p).low
  inner := Or.inr ((ExactPrice.one.sub monSmall).low.mono ppos.le)

theorem fringe_sub : fringe ⊆ core := fun _ e => ⟨rim.lower.trans e.1,e.2⟩

theorem core_band : core ⊆ Stamp.band := fun _ e => Or.inl e.2

theorem band_sub : Stamp.band ⊆ margin := by
  rintro x (e|e)
  · exact subset_kThick (s:=core) ⟨krad_nonneg _,e⟩
  let v := KSph.toSph (space x)
  refine ⟨ktx (x 0) v.1,shell_wall zero_le_one _ v,?_⟩
  have h := (e.mono pnarrow.le).smul_price (show Price 0 v.1 from KSph.price_zero v)
  rw [add_zero,sub_smul,one_smul,KSph.krad_smul_toSph] at h
  apply high_pi_iff.mpr
  refine Fin.cases ?_ (fun i => ?_)
  · simp
  · simpa [space] using h.apply i

theorem near_rim (hx : x ∈ margin) (l : kZ x < 2*δ) : x ∈ kThick p fringe := by
  obtain ⟨y,hy,w⟩ := hx
  let r := krad (space x)
  let t := krad (space y)
  have e : High p (r-t) := by
    obtain ⟨q,l,h⟩ := show High p (x-y) from w
    exact ⟨q,l,Price.krad_sub (price_pi_iff.mpr (fun i => h.apply i.succ))⟩
  have e2 : High p ((r-t)*2) := by simpa using e.mul_price (Price.ofNat 2)
  refine ⟨y,⟨show 1-mon p ≤ t from ?_, hy.2⟩,w⟩
  by_contra! h
  have a : r < 1-mon p / 2 := by linarith [small e2]
  change 2 / (1+space x ⬝ᵥ space x) - 1 < _ at l
  rw [←krad_sq, sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)] at l
  have a2 : r^2 ≤ r := by nlinarith [mon_pos p, show 0 ≤ r from krad_nonneg _]
  change 2 < (2*δ+1)*(1+r^2) at l
  nlinarith [δpos, δshort]

section Algebra
variable {A : Type} [Field A]

def mirror (x : Collar.V4 A) := Collar.put (x 0) (-Collar.tail x)
def rod (x : Collar.V4 A) := Collar.put 0 (Collar.tail x)
end Algebra

theorem mirror_core : Set.MapsTo mirror core core := by
  intro x e
  change ktx _ (-space x) ∈ _
  simpa [core,shell,krad_neg] using e

theorem mirror_close (x : KV 4) : Set.MapsTo mirror (kBall p x) (kBall p (mirror x)) := by
  intro y e
  change High p (y-x) at e
  apply high_pi_iff.mpr
  refine Fin.cases (e.apply 0) (fun i => ?_)
  simpa only [Pi.sub_apply,mirror,Collar.put_succ,Pi.neg_apply,Collar.tail,neg_sub_neg,neg_sub] using (e.apply i.succ).neg

theorem mirror_margin : Set.MapsTo mirror margin margin := by
  rintro x ⟨y,e,f⟩
  exact ⟨_,mirror_core e, mirror_close y f⟩

theorem seatReg : RegularZ p (seat σ) core := by
  have eq : co σ = fun x => 1 - Leaf.piston σ x := by
    funext x
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;>
      refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [co,Collar.tilt,Collar.block,Leaf.piston,Leaf.axialV,one_apply] <;> rfl
  have s : RegularZ p (co σ) core := by
    rw [eq]
    exact (.sub (.const _) Leaf.piston_regular)
  exact ((RegularZ.matrix (fun i j => s.entry j i)).mul (Leaf.bg_regular ppos.le)).mul s

namespace Data

variable (b : Data σ g)
include b

theorem regular : RegularZ p (field σ g) core := by
  have r : RegularZ p (fun x : KV 4 => x 0 • σ.ν) core :=
    by
      have t : RegularZ p (fun x : KV 4 => x 0) core := RegularZ.id'.apply 0
      refine ⟨t.lifts.smul (.const _), ?_⟩
      intro x _ f hf _
      exact fun i => (hf.apply 0).smul (.const _)
  unfold field stamp
  simp only [zero_add]
  apply b.reg.comp (r.pair .id') (fun _ e => ⟨trivial,e⟩)
  intro x _ y e
  refine mem_kBall_prod.mpr ⟨?_,e⟩
  change High p (y-x) at e
  change High p (y 0 • σ.ν - x 0 • σ.ν)
  simpa [sub_smul] using (e.apply 0).smul_price (Speed.price_iff.mp b.speed.price).2.2

theorem symmetric (hx : x ∈ margin) : (field σ g x).IsSymm :=
  let w : RegularZ p (fun x => (field σ g x)ᵀ) core :=
    .matrix (fun i j => b.regular.entry j i)
  (Leaf.low_zero ppos.le).eqOn w.hol b.regular.hol (fun _ h => b.fit.symm _ _ h) hx

theorem mirror_field (hx : x ∈ margin) :
    field σ g (mirror x) = mirDisk * field σ g x * mirDisk := by
  have l : RegularZ p mirror core := by
    apply RegularZ.pi
    refine Fin.cases (RegularZ.id'.apply 0) (fun i => ?_)
    simp only [mirror,Collar.put_succ]
    exact (RegularZ.id'.apply i.succ).neg
  refine (Leaf.low_zero ppos.le).eqOn (b.regular.comp l mirror_core (fun x _ => mirror_close x)).hol
    (((RegularZ.const mirDisk).mul b.regular).mul (.const mirDisk)).hol ?_ hx
  intro y hy
  have e := b.fit.invt (0+y 0 • σ.ν) (y 0) (space y) (by simpa)
  rw [show ktx (y 0) (space y) = y from Collar.put_tail y] at e
  exact e

theorem gap : RegularZ p (dif σ g) core := b.regular.sub seatReg

theorem radial_gap (hx : x ∈ margin) (l : kZ x < 2*δ) :
    dif σ g x *ᵥ rod x = 0 := by
  have r : RegularZ p rod core := by
    apply RegularZ.pi
    refine Fin.cases (.const _) (fun i => ?_)
    simp only [rod,Collar.put_succ]
    exact (RegularZ.id'.apply i.succ)
  have s : RegularZ p (fun y => dif σ g y *ᵥ rod y) core := by
    unfold Matrix.mulVec dotProduct
    exact .pi (fun i => .sum (fun j _ => (b.gap.entry i j).mul (r.apply j)))
  refine rim.eqOn (s.mono fringe_sub).hol (fun _ _ => Hol.const 0) ?_ (near_rim hx l)
  intro y hy
  have a : (field σ g y - FG.base K y) *ᵥ rod y = 0 :=
    b.rad (0+y 0 • σ.ν) y hy
  have c : (seat σ y - FG.base K y) *ᵥ rod y = 0 :=
    Collar.radial_shift _ _ _
  change (field σ g y - seat σ y) *ᵥ rod y = 0
  rw [←sub_sub_sub_cancel_right (field σ g y) _ (FG.base K y), sub_mulVec,a,c,sub_self]

/-! ## Around the reflecting edge -/

theorem mf (hx : x ∈ core) : EE.Spot.IsMetricAt (field σ g) x :=
  b.fit.anchor.stamp_metric _ _ hx

theorem ms (x) : EE.Spot.IsMetricAt (seat σ) x :=
  Collar.metric_shift b.fit.pos.ne' _ _

theorem sym (hx : x ∈ core) : WAction.SymAt (dif σ g) x :=
  (WAction.SymAt.of_metric (b.mf hx)).sub (.of_metric (b.ms _))

theorem empty (hx : x ∈ core) : WAction.N kZ (field σ g) =ᶠ[nhdsZ x] 0 :=
  Leaf.same hx (WAction.nice_N (Collar.nice_z _) (b.mf hx).nice
    (b.fit.det _ _ hx)) (.const _) (fun _ h => Leaf.calm_vacuum (calm b.fit b.vac) 0 h)

theorem rim_same (t) (v : KS2) :
    FG.wall (field σ g) t v.1 = FG.wall (seat σ) t v.1 := by
  rw [←FG.coef_zero,←FG.coef_zero]
  have e := congrFun (congrFun (b.wall.trans (bg_drive b.fit.pos).symm) (0+t • σ.ν)) (t,v)
  have u := Brush.unit_wCo b.fit.pos v
  rw [←Brush.setFrame_cancel' (FG.coef _ (field σ g) _ _) u,
      ←Brush.setFrame_cancel' (FG.coef _ (seat σ) _ _) u]
  unfold drive at e
  exact congrArg _ (sub_left_inj.mp e)

theorem cubic (t) (v : KS2) :
    FG.Quiet (dif σ g) t v.1 ∧ FG.CubicTF (seat σ) (dif σ g) t v.1 := by
  have a : FG.Clean (field σ g) t v.1 := b.clean 0 t v
  have c : FG.Clean (seat σ) t v.1 := bg_clean b.fit.pos 0 t v
  have h : Collar.put t v.1 ∈ core := shell_wall zero_le_one t v
  have u : FG.Radial3 (field σ g) t v.1 :=
    (here_radial b.fit σ.ν 0 _ _).self v.2
  have r : FG.Radial3 (seat σ) t v.1 :=
    FG.radial3_side v.2 (b.ms _).nice (.of_forall fun _ => Collar.radial_shift ..)
  have f := (b.mf h).nice
  have j := (b.ms (Collar.put t v.1)).nice
  constructor
  · refine (u.sub r f j).quiet v.2 (.of_sym (b.sym h)) ?_
    intro n hn
    rw [FG.coef_sub f j,sub_eq_zero]
    interval_cases n
    · rw [FG.coef_zero,FG.coef_zero,b.rim_same]
    · rw [a.one,c.one]
    · rw [a.two,c.two]
      exact FG.target_congr v.2 (FG.nice_wall f) (wall_here b.rim_same)
  · apply FG.CubicTF.sub _ c.tf f j
    unfold FG.CubicTF
    rw [←b.rim_same]; exact a.tf

theorem layerReg : RegularZ p (layer σ g) core := by
  rw [core,←Leaf.tube]
  apply RegularZ.matrix
  intro i j
  exact Ward.regularZ_strip ppos.le (by rw [Leaf.tube]; exact b.gap.entry i j)
    (fun t v => FG.vanishM_iff.mp ((b.cubic t v).1.vanish v.2
      (b.sym (shell_wall zero_le_one t v)).nice) i j)

theorem charge_zero (t) (v : KS2) : charge σ g (Collar.put t v.1) = 0 := by
  have h := (b.cubic t v).1.trace_zero (b.cubic t v).2 v.2
    (b.sym (shell_wall zero_le_one t v)).nice (.of_metric (b.ms _)) (Collar.radial_shift ..)
  rw [inv_def,Ring.inverse_eq_inv, EE.smul_pair] at h
  rw [charge,layer,FG.stripM_put v.2]
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (b.ms _).det_ne)

theorem chargeReg : RegularZ p (charge σ g) core := by
  have a (i j) : RegularZ p (fun x => (seat σ x).adjugate i j) core := by
    simp only [adjugate_apply,det_apply']
    refine .sum (fun k _ => .mul (.const _) (.prod (fun l _ => ?_)))
    by_cases e : k l = j
    · simp only [e,updateRow_self]
      exact .const _
    · simp only [updateRow_ne e]
      exact seatReg.entry _ _
  unfold charge EE.pair
  exact .sum (fun i _ => .sum (fun j _ => (a i j).mul (b.layerReg.entry i j)))

theorem sparkReg : RegularZ p (spark σ g) core := by
  rw [core,←Leaf.tube]
  apply Ward.regularZ_strip ppos.le (by rw [Leaf.tube]; exact b.chargeReg)
  intro t v j hj
  rw [show j=0 by omega,FG.rayCoef_zero,b.charge_zero]

theorem recombine (x) :
    seat σ x + Collar.z x ^ 3 • layer σ g x = field σ g x := by
  rw [add_comm,←eq_sub_iff_add_eq]
  change _ = dif σ g x
  by_cases e : Collar.z x = 0
  · rw [e,zero_pow (by decide : 3 ≠ 0),zero_smul]
    obtain ⟨t,v,rfl⟩ := wall_cases e
    exact ((FG.Here.order_quiet (wall_here fun s w => (b.cubic s w).1)
      (b.sym (shell_wall zero_le_one t v)).nice).eq_zero e (by decide)).symm
  · rw [layer,FG.stripM_of_ne e,smul_inv_smul₀ (pow_ne_zero _ e)]

theorem distribute (x) : Collar.z x * spark σ g x = charge σ g x := by
  by_cases e : Collar.z x = 0
  · rw [e,zero_mul]
    obtain ⟨t,v,rfl⟩ := wall_cases e
    exact (b.charge_zero t v).symm
  · rw [spark,FG.strip_of_ne e,pow_one,smul_eq_mul,mul_inv_cancel_left₀ e]

end Data

end Bind
end

/-! ## Part: Fold -/

section

open Filter ZoomCalc Ext
open scoped Matrix ZFast

open Matrix
namespace Bind

open scoped ContDiff Matrix.Norms.Elementwise
sb_fix_matrix

open Collar hiding shift g co

section Fold

variable {F : Type} [Field F]

def screen (δ : F) (move : F → F) (x : V4 F) := move (2-z x/δ)
def denom (x : V4 F) (a : F) := rod x ⬝ᵥ rod x + (1-a)
def lens (x : V4 F) (a : F) : M4 F :=
  1 - (a / denom x a) • vecMulVec (rod x) (rod x)
def half (T U : M4 F) := (2:F)⁻¹ • (T+U)
def clip (x : V4 F) (a : F) (T : M4 F) : M4 F :=
  (lens x a)ᵀ * half T Tᵀ * lens x a
def pin : M4 F := single 0 0 1
def correct (x : V4 F) (G T : M4 F) (b : F) : M4 F :=
  T - (EE.pair G.adjugate T - z x * b) • pin
def sheet (G : V4 F → M4 F) (C : V4 F → F)
    (T : V4 F → M4 F) (B : V4 F → F) (x : V4 F) : M4 F :=
  correct x (G x) (clip x (C x) (T x)) (B x)

def flip : M4 F := diagonal (put 1 (-1))
def back (T : M4 F) : M4 F := flip * T * flip
def double (T : V4 F → M4 F) (x : V4 F) := half (T x) (back (T (mirror x)))

def join (G T : V4 F → M4 F) (x : V4 F) := G x + z x ^ 3 • T x

def project (D : F) (w : V3 F) (C : V4 F → F)
    (T : V4 F → M4 F) (B : V4 F → F) : V4 F → M4 F :=
  join (Collar.shift D w) (double (sheet (Collar.shift D w) C T B))

variable {x : V4 F} {a : F}

theorem lens_tangent (e : denom x 1 ≠ 0) : lens x 1 *ᵥ rod x = 0 := by
  simp only [denom,sub_self,add_zero] at e
  rw [lens,sub_mulVec,one_mulVec,smul_mulVec,vecMulVec_mulVec]
  simp [denom,op_smul_eq_smul,inv_smul_smul₀ e]

theorem pin_tangent (x : V4 F) : pin *ᵥ rod x = 0 := by
  simp [pin, single_mulVec, rod, put_zero]

theorem half_self [CharZero F] (T : M4 F) : half T T = T := by
  rw [half,←two_smul F T,inv_smul_smul₀ (by norm_num : (2:F) ≠ 0)]

theorem clip_fixed [CharZero F] {T : M4 F} (sy : T.IsSymm)
    (e : a ≠ 0 → T *ᵥ rod x = 0) : clip x a T = T := by
  have h : T * lens x a = T := by
    by_cases l : a=0
    · simp [lens,l]
    rw [lens,mul_sub,mul_smul_comm,mul_vecMulVec,e l]
    simp
  rw [clip,sy.eq,half_self,mul_assoc,h]
  simpa [sy.eq] using congrArg Matrix.transpose h

theorem clip_sym (x : V4 F) (a T) : (clip x a T).IsSymm := by
  simp [Matrix.IsSymm,clip,half,mul_assoc,add_comm]

theorem pin_sym : (pin : M4 F).IsSymm := by simp [Matrix.IsSymm,pin]

theorem mirror_two (x : V4 F) : mirror (mirror x) = x := by
  simp only [mirror,tail_put,put_zero,neg_neg,put_tail]

theorem factor_mirror (x : V4 F) : factor (tail (mirror x)) = factor (tail x) := by
  simp [factor,mirror,tail_put]

theorem z_mirror (x : V4 F) : z (mirror x) = z x := by rw [z,factor_mirror]; rfl

theorem mirror_rod (x : V4 F) : flip *ᵥ rod x = rod (mirror x) := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i <;>
    simp [mulVec_diagonal,flip,rod,mirror,tail_put,put_zero,put_succ]

theorem flip_sq : (flip : M4 F) * flip = 1 := by
  rw [flip,diagonal_mul_diagonal,←diagonal_one]
  congr
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [put_zero,put_succ]

theorem flip_id {A : M4 F} : flip * (flip * A) = A := by rw [←mul_assoc,flip_sq,one_mul]

theorem back_two (A : M4 F) : back (back A) = A := by
  simp only [back,mul_assoc,flip_sq,mul_one,flip_id]

theorem back_mul (A B : M4 F) : back (A*B) = back A * back B := by
  simp only [back,mul_assoc,flip_id]

theorem back_trans (A : M4 F) : back (Aᵀ) = (back A)ᵀ := by simp [back,flip,mul_assoc]

theorem back_sym {A : M4 F} (e : A.IsSymm) : (back A).IsSymm := by
  rw [Matrix.IsSymm,←back_trans,e.eq]

theorem back_inv (A : M4 F) : back (A⁻¹) = (back A)⁻¹ := by
  simp only [back,Matrix.mul_inv_rev, inv_eq_right_inv flip_sq,mul_assoc]

theorem pair_back (A T : M4 F) : EE.pair A (back T) = EE.pair (back A) T := by
  simp only [EE.pair,back,flip,mul_diagonal,diagonal_mul]
  congr 1
  funext i
  exact Finset.sum_congr rfl fun j _ => by ring

theorem back_add (A T : M4 F) : back (A+T) = back A + back T := by
  simp only [back,mul_add,add_mul]

theorem back_scale (r : F) (T : M4 F) : back (r • T) = r • back T := by
  rw [back,mul_smul_comm,smul_mul_assoc]
  rfl

theorem shift_mirror (D w) (x : V4 F) :
    Collar.shift D w (mirror x) = back (Collar.shift D w x) := by
  have g : Collar.g (mirror x) = back (Collar.g x) := by
    have : flip * Collar.g x = Collar.g x * flip := by
      simp [flip,Collar.g,mul_comm]
    rw [back,this,mul_assoc,flip_sq,mul_one]
    simp only [Collar.g,factor_mirror]
  have n : spin w (-tail x) = -spin w (tail x) := by
    funext i
    simp only [Pi.neg_apply,spin]
    split_ifs <;> ring
  have t : tilt D w (tail (mirror x)) = back (tilt D w (tail x)) := by
    simp only [tilt,mirror,tail_put,n,neg_neg,back,flip]
    ext i j
    rw [mul_diagonal,diagonal_mul]
    refine Fin.cases ?_ (fun i => ?_) i <;>
      refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [block_succ,put_zero,put_succ]
  simp only [Collar.shift,g,t,back_mul,back_trans]

theorem tilt_col (D : F) (w u) (j : Fin 3) (i : Fin 4) :
    tilt D w u i j.succ = if i = j.succ then 1 else 0 := by
  refine Fin.cases ?_ (fun i => ?_) i <;>
    simp [tilt,block_succ,put_succ,one_apply,Ne.symm j.succ_ne_zero]

theorem pin_charge (D w) (e : z x = 0) :
    EE.pair (Collar.shift D w x).adjugate pin = 1 := by
  have h (A : M4 F) : EE.pair A pin = A 0 0 := by
    simp [EE.pair,pin,single, ite_and]
  have f := sub_eq_zero.mp e
  have s : (Collar.shift D w x).submatrix Fin.succ Fin.succ = 1 := by
    ext i j
    simp [Collar.shift,Collar.g,f,mul_apply,tilt_col,diagonal_apply,one_apply]
    simp only [eq_comm]
  rw [h,adjugate_fin_succ_eq_det_submatrix]
  simp [s]

theorem double_mirror (T : V4 F → M4 F) (x) :
    back (double T (mirror x)) = double T x := by
  simp only [double,mirror_two,half,back_scale,back_add,back_two]
  rw [add_comm]

theorem join_double [CharZero F] (D w) (T : V4 F → M4 F) (x) :
    join (Collar.shift D w) (double T) x =
    double (join (Collar.shift D w) T) x := by
  simp only [join,double,half,shift_mirror,z_mirror,back_add,back_scale,back_two]
  rw [add_add_add_comm _ (_ • T x),smul_add (2:F)⁻¹ (_ + _),
    show (2:F)⁻¹ • (_ + _) = Collar.shift D w x from half_self _]
  rw [←smul_add,smul_comm]

variable [LinearOrder F] [IsStrictOrderedRing F] {ε : F} {move : F → F}

theorem screen_zero (h : 0 < ε) (mv : ∀ u ≤ 0, move u = 0)
    (e : 2*ε ≤ z x) : screen ε move x = 0 :=
  mv _ (sub_nonpos.mpr ((le_div_iff₀ h).mpr e))

theorem denom_screen (h : 0 < ε) (l : 2*ε < 1)
    (mv : ∀ u ≤ 0, move u = 0) (mu : ∀ u, move u ≤ 1)
    (x : V4 F) : denom x (screen ε move x) ≠ 0 := by
  have a : 0 ≤ rod x ⬝ᵥ rod x := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  have b : 0 ≤ 1 - screen ε move x := sub_nonneg.mpr (mu _)
  unfold denom
  rcases a.eq_or_lt with e|e
  · have g : tail x ⬝ᵥ tail x = 0 := by
      rw [←e.symm]
      unfold dotProduct
      rw [Fin.sum_univ_succ (n:=3)]
      simp [rod,put_zero,put_succ]
    have t : z x = 1 := by rw [z,factor,g];norm_num
    rw [←e, screen_zero h mv (t.symm ▸ l.le)]
    norm_num
  · exact (add_pos_of_pos_of_nonneg e b).ne'

end Fold

section Zoom

variable [Environment]
variable [Request] [Design] [Block] [Loom]

variable [LinearTheory] [Ward.KStripTheory] [WAction.Theory]
variable {σ : Speed} {g : LabTen} {x : KV 4}

def mask := screen δ K.smoothTransition

theorem δlt : 2*δ < 1 := by linarith [δshort,monLt]

theorem safe (x) : denom x (mask x) ≠ 0 :=
  denom_screen δpos δlt (fun _ => K.smoothTransition.zero_of_nonpos)
    K.smoothTransition.le_one x

namespace Data

variable (b : Data σ g)
include b

theorem fixed_sheet (hx : x ∈ margin) :
    join (seat σ) (sheet (seat σ) mask (layer σ g) (spark σ g)) x = field σ g x := by
  rw [join, ← b.recombine]
  by_cases e : z x = 0
  · simp [e]
  have eq : layer σ g x = (z x ^ 3)⁻¹ • dif σ g x := FG.stripM_of_ne e
  have sy : (layer σ g x).IsSymm := by
    rw [eq]
    exact ((b.symmetric hx).sub (WAction.SymAt.of_metric (b.ms x)).isSymm).smul _
  have tg (m : mask x ≠ 0) : layer σ g x *ᵥ rod x = 0 := by
    have h : z x < 2*δ := lt_of_not_ge (fun l =>
      m (screen_zero δpos (fun _ => K.smoothTransition.zero_of_nonpos) l))
    rw [eq,smul_mulVec,b.radial_gap hx h,smul_zero]
  rw [sheet,clip_fixed sy tg,correct,b.distribute,charge,sub_self,zero_smul,sub_zero]

theorem fixed (hx : x ∈ margin) :
    project σ.d0 σ.Ω mask (layer σ g) (spark σ g) x = field σ g x := by
  have e : field σ g (mirror x) = back (field σ g x) := b.mirror_field hx
  rw [project,join_double,double]
  change half (join (seat σ) (sheet (seat σ) _ _ _) _) (back (join (seat σ)
    (sheet (seat σ) _ _ _) _)) = _
  rw [b.fixed_sheet hx,b.fixed_sheet (mirror_margin hx),e,back_two,half_self]

end Data
end Zoom

/-! ## Exact raw constraints -/

namespace Ordinary

variable [Environment]
variable {D ε : ℝ} {w : V3 ℝ} {T : V4 ℝ → M4 ℝ} {B : V4 ℝ → ℝ} {x : V4 ℝ}

def gate (ε : ℝ) := screen ε Real.smoothTransition

abbrev base (D w ε T B) := sheet (Collar.shift D w) (gate ε) T B

structure Ready (D : ℝ) (w : V3 ℝ) (ε : ℝ)
    (T : V4 ℝ → M4 ℝ) (B : V4 ℝ → ℝ) : Prop where
  pos : 0 < ε
  short : 2*ε < 1
  valid : 1+D ≠ 0
  smoothT : ContDiff ℝ ∞ T
  smoothB : ContDiff ℝ ∞ B

theorem smoothZ : ContDiff ℝ ∞ (z : V4 ℝ → ℝ) :=
  contDiff_iff_contDiffAt.mpr (fun _ => (Cal.nice_real.mp (nice_z _)).contDiffAt)

namespace Ready
open SmoothBranching.Extensions

variable (r : Ready D w ε T B)
include r

theorem safe (x) : denom x (gate ε x) ≠ 0 :=
  denom_screen r.pos r.short (fun _ => Real.smoothTransition.zero_of_nonpos)
    Real.smoothTransition.le_one _

theorem smooth_gate : ContDiff ℝ ∞ (gate ε) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (smoothZ.div_const ε))

theorem smooth_rod : ContDiff ℝ ∞ (rod (A:=ℝ)) := by
  refine contDiff_pi.mpr (Fin.cases contDiff_const (fun i => ?_))
  simp only [rod,put_succ,tail]
  fun_prop

theorem smooth_denom : ContDiff ℝ ∞ (fun x => denom x (gate ε x)) := by
  have c := r.smooth_gate
  have v := r.smooth_rod
  unfold denom dotProduct
  fun_prop

theorem smooth_lens : ContDiff ℝ ∞ (fun x => lens x (gate ε x)) := by
  have c := r.smooth_gate
  have v := r.smooth_rod
  have j := r.smooth_denom
  simp only [lens]
  exact contDiff_const.sub ((c.div j r.safe).smul
    (contDiff_matrix.mpr fun i k => (contDiff_pi.mp v i).mul (contDiff_pi.mp v k)))

omit r in
theorem times {P Q : V4 ℝ → M4 ℝ} (p : ContDiff ℝ ∞ P) (q : ContDiff ℝ ∞ Q) :
    ContDiff ℝ ∞ (fun x => P x * Q x) :=
  p.matrix_mul q

omit r in
theorem halves {P Q : V4 ℝ → M4 ℝ} (p : ContDiff ℝ ∞ P) (q : ContDiff ℝ ∞ Q) :
    ContDiff ℝ ∞ (fun x => half (P x) (Q x)) := by
  unfold half
  exact (contDiff_const (c:=(2:ℝ)⁻¹)).smul (p.add q)

theorem smooth_clip : ContDiff ℝ ∞ (fun x => clip x (gate ε x) (T x)) := by
  unfold clip
  exact times (times r.smooth_lens.matrix_transpose
    (halves r.smoothT r.smoothT.matrix_transpose)) r.smooth_lens

theorem smooth_shift : ContDiff ℝ ∞ (Collar.shift D w) :=
  contDiff_iff_contDiffAt.mpr (fun _ =>
    (Cal.niceM_real.mp (metric_shift r.valid _ _).nice).contDiffAt)

theorem smooth_base : ContDiff ℝ ∞ (base D w ε T B) := by
  have a (i j) : ContDiff ℝ ∞ (fun x => (Collar.shift D w x).adjugate i j) := by
    simp only [adjugate_apply]
    apply ContDiff.matrix_det
    apply contDiff_matrix.mpr
    intro k l
    by_cases e : k = j
    · simp only [e,updateRow_self]
      exact contDiff_const
    · simp only [updateRow_ne e]
      exact contDiff_matrix.mp r.smooth_shift k l
  unfold base sheet correct EE.pair
  refine r.smooth_clip.sub ((ContDiff.sub ?_ (smoothZ.mul r.smoothB)).smul contDiff_const)
  exact ContDiff.sum (fun i _ => ContDiff.sum (fun j _ =>
    (a i j).mul (contDiff_matrix.mp r.smooth_clip i j)))

theorem smooth_double : ContDiff ℝ ∞ (double (base D w ε T B)) := by
  have h : ContDiff ℝ ∞ (mirror (A:=ℝ)) := by
    apply contDiff_pi.mpr
    refine Fin.cases ?_ (fun i => ?_)
    · exact contDiff_pi.mp contDiff_id 0
    · simp only [mirror, put_succ, Pi.neg_apply, tail]
      fun_prop
  unfold double back
  exact halves r.smooth_base (times (times contDiff_const (r.smooth_base.comp h)) contDiff_const)

theorem sym_input (x) : (base D w ε T B x).IsSymm :=
  (clip_sym ..).sub (pin_sym.smul _)

theorem sym (x) : (double (base D w ε T B) x).IsSymm :=
  ((r.sym_input x).add (back_sym (r.sym_input _))).smul _

theorem tangent_input (h : z x ≤ ε) : base D w ε T B x *ᵥ rod x = 0 := by
  have c : gate ε x = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith [(div_le_one r.pos).mpr h])
  have l := r.safe x
  rw [c] at l
  rw [base,sheet,correct,sub_mulVec,smul_mulVec,pin_tangent,smul_zero,sub_zero,
    c,clip,←mulVec_mulVec,lens_tangent l,mulVec_zero]

theorem tangent (h : z x ≤ ε) : double (base D w ε T B) x *ᵥ rod x = 0 := by
  rw [double,half,smul_mulVec, add_mulVec, r.tangent_input h, zero_add, back,
    ←mulVec_mulVec, mirror_rod, ←mulVec_mulVec,
    r.tangent_input (by rwa [z_mirror]), mulVec_zero, smul_zero]

theorem trace_input (h : z x = 0) :
    EE.pair (Collar.shift D w x)⁻¹ (base D w ε T B x) = 0 := by
  rw [inv_def, EE.smul_pair,base,sheet,correct,EE.pair_sub,EE.pair_smul,
    h,zero_mul,sub_zero,pin_charge _ _ h,mul_one,sub_self,mul_zero]

theorem trace_zero (h : z x = 0) :
    EE.pair (Collar.shift D w x)⁻¹ (double (base D w ε T B) x) = 0 := by
  rw [double,half,EE.pair_smul,EE.pair_add,r.trace_input h,pair_back,back_inv,←shift_mirror,
    r.trace_input (by rwa [z_mirror]),add_zero,mul_zero]

theorem smooth : ContDiff ℝ ∞ (project D w (gate ε) T B) := by
  unfold project join
  exact r.smooth_shift.add ((smoothZ.pow 3).smul r.smooth_double)

theorem symmetric (x) : (project D w (gate ε) T B x).IsSymm :=
  (WAction.SymAt.of_metric (metric_shift r.valid _ _)).isSymm.add ((r.sym x).smul _)

theorem edge (hz : z x = 0) :
    FG.OrderM 4 (WAction.N z (project D w (gate ε) T B)) x := by
  let k := Collar.shift D w
  let f := double (base D w ε T B)
  let h : V4 ℝ → M4 ℝ := fun x => z x ^ 3 • f x
  have nice (y) : Cal.niceM f y :=
    Cal.niceM_real.mpr (.of_contDiff r.smooth_double)
  have m (y) : EE.Spot.IsMetricAt k y := metric_shift r.valid w y
  have d (y) : FG.Radial k y := radial_shift ..
  have o : FG.OrderM 3 h x := .of_factor (nice _) (.refl ..)
  have s : WAction.SymAt h x :=
    ⟨o.nice,.of_forall (fun y => (r.sym y).smul _)⟩
  have l : FG.LeadTF k h x := by
    refine ⟨o,.of_forall fun y e => ?_⟩
    rw [FG.stripM_factor (nice _) (.refl ..), (d y).sharp e (m y).det_ne]
    refine ⟨?_,r.trace_zero e⟩
    change f y *ᵥ -rod y = 0
    rw [mulVec_neg]
    exact neg_eq_zero.mpr (r.tangent (e.le.trans r.pos.le))
  have t := (FG.Theory.lead_order hz (.of_metric (m x))
    (.of_forall fun y e => (d y).unitNormal e (m y).det_ne)
    (.of_sym s) l .ric (Cal.nice_const 0)).2
  change FG.OrderM 4 (WAction.N z (k + h) - WAction.N z k) x at t
  rw [show WAction.N z k = 0 from funext (N_shift r.valid w),sub_zero] at t
  exact t

theorem gloss [Request] [Design] [Moment] (l : d ^ c 158 ≤ ε) :
    Puffer.Gloss D w (project D w (gate ε) T B) where
  smooth := r.smooth
  symm := r.symmetric
  flip x := by
    have e : -eta 4 = flip := by
      ext i j
      by_cases h : i = j
      · subst j
        refine Fin.cases ?_ (fun i => ?_) i <;> simp [eta,flip,put_zero,put_succ]
      · simp [eta,flip,h]
    rw [e,pull,show flipᵀ = (flip : M4 ℝ) by simp [flip]]
    change back (project D w (gate ε) T B (mirror x)) = _
    rw [project,join_double,join_double,double_mirror]
  factor := ⟨_,r.smooth_double, fun _ _ => rfl⟩
  radial x _ h := by
    change (Collar.shift D w x + z x ^ 3 • double (base D w ε T B) x - bg x) *ᵥ rod x = 0
    rw [add_sub_right_comm,add_mulVec,smul_mulVec,r.tangent (h.trans l),smul_zero,add_zero]
    exact radial_shift D w x

end Ready
end Ordinary

end Bind
end

/-! ## Part: Render -/

section

open Filter ZoomCalc Ext
open scoped Matrix ZFast

open Matrix
namespace Bind

open scoped ContDiff Matrix.Norms.Elementwise
sb_fix_matrix

open Ultra
open Collar hiding shift g co

variable [TransferTheory] [FilterTheory]

variable [Environment]
variable [Request] [Design] [Block] [Loom]

variable [LinearTheory] [Ward.KStripTheory] [WAction.Theory]
variable {σ : Speed} {g : LabTen} {x : KV 4}

variable {D : Hy ℝ} {w : Hy (V3 ℝ)}

namespace Draw

theorem two : DrawsAt (fun _ => (2:K)) (fun _ => 2) x := .const (.ofNat _)
theorem three : DrawsAt (fun _ => (3:K)) (fun _ => 3) x := .const (.ofNat _)
theorem six : DrawsAt (fun _ => (6:K)) (fun _ => 6) x := .const (.ofNat _)

theorem sp : DrawsAt tail tail x :=
  .pi (fun i => DrawsAt.id.apply i.succ)

theorem rod' : DrawsAt rod rod x := by
  refine .pi (Fin.cases DrawsAt.zero (fun i => ?_))
  simp only [rod,put_succ]
  exact sp.apply i

theorem mirror' : DrawsAt mirror mirror x := by
  refine .pi (Fin.cases (DrawsAt.id.apply 0) (fun i => ?_))
  simp only [mirror,put_succ]
  exact (sp.apply i).neg

theorem factor' : DrawsAt (fun x => factor (tail x)) (fun x => factor (tail x)) x := by
  unfold factor dotProduct
  exact two.div (.add .one (.sum (fun i _ => (sp.apply i).mul (sp.apply i))))
    (KSph.one_add_dot_pos _).ne'

theorem zed : DrawsAt z z x := factor'.sub .one

open Real in
theorem move_bound (n : ℕ) : ∃ C, ∀ x, ‖iteratedFDeriv ℝ n smoothTransition x‖ ≤ C := by
  by_cases h : n = 0
  · refine ⟨1,fun x => ?_⟩
    rw [h,norm_iteratedFDeriv_zero,Real.norm_eq_abs,abs_of_nonneg (smoothTransition.nonneg _)]
    exact smoothTransition.le_one x
  have m : ContDiff ℝ n smoothTransition := by
    exact smoothTransition.contDiff (n:=n)
  obtain ⟨C,c⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn
    (m.continuous_iteratedFDeriv le_rfl).continuousOn
  have p := (norm_nonneg _).trans (c 0 ⟨le_rfl,zero_le_one⟩)
  refine ⟨C,fun x => ?_⟩
  have fix (a : ℝ) (e : smoothTransition =ᶠ[nhds x] fun _ => a) :
      ‖iteratedFDeriv ℝ n smoothTransition x‖ ≤ C := by
    rw [(e.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_const_of_ne h]; simpa
  rcases lt_or_ge x 0 with l|l
  · exact fix 0 ((gt_mem_nhds l).mono (fun _ q => smoothTransition.zero_of_nonpos q.le))
  rcases lt_or_ge 1 x with u|u
  · exact fix 1 ((lt_mem_nhds u).mono (fun _ q => smoothTransition.one_of_one_le q.le))
  exact c x ⟨l,u⟩

theorem move (a) : DrawsAt K.smoothTransition Real.smoothTransition a := by
  refine ⟨Set.univ,.univ,fun _ _ _ e => e.smoothTransition,?_⟩
  intro _ _ y _ n
  refine ⟨.of_forall (Real.smoothTransition.contDiff (n:=n)).contDiffAt,?_⟩
  obtain ⟨C,h⟩ := move_bound n
  exact (Moderate.const C).of_bound (.of_le (.of_forall (norm_nonneg _)) (.of_forall (h _)))

theorem δread : Reads δ (d ^ c 158) :=
  (Reads.mon _).congr (.of_forall (by intro; rw [stepR_eq,Block.zoom_eps,Real.rpow_natCast]))

theorem cut : DrawsAt mask (Ordinary.gate (d ^ c 158)) x :=
  (move _).comp (two.sub (zed.div (.const δread) δpos.ne'))

theorem eye : DrawsAt (fun _ => (1:M4 K)) (fun _ => (1:M4 ℝ)) x := by
  apply DrawsAt.matrix
  intro i j
  simp only [one_apply]
  split_ifs
  · exact .one
  · exact .zero

theorem lens' :
    DrawsAt (fun x => lens x (mask x)) (fun x => lens x (Ordinary.gate (d ^ c 158) x)) x := by
  have e : DrawsAt (fun x => denom x (mask x))
      (fun x => denom x (Ordinary.gate (d ^ c 158) x)) x := by
    unfold denom dotProduct
    exact .add (.sum (fun i _ => (rod'.apply i).mul (rod'.apply i))) (.sub .one cut)
  unfold lens
  exact eye.sub ((cut.div e (safe x)).smul (.matrix (fun i j =>
    (rod'.apply i).mul (rod'.apply j))))

section
variable {G T : V4 K → M4 K} {J U : Hy Rep}

theorem times (f : DrawsAt G J x) (g : DrawsAt T U x) :
    DrawsAt (fun x => G x * T x) (fun x => J x * U x) x :=
  f.matrix_mul g

theorem halves (f : DrawsAt G J x) (g : DrawsAt T U x) :
    DrawsAt (fun x => half (G x) (T x)) (fun x => half (J x) (U x)) x :=
  (two.inv (by norm_num)).smul (f.add g)

theorem clip' (g : DrawsAt T U x) :
    DrawsAt (fun x => clip x (mask x) (T x))
      (fun x => clip x (Ordinary.gate (d ^ c 158) x) (U x)) x :=
  times (times lens'.transpose (halves g g.transpose)) lens'

theorem pin' : DrawsAt (fun _ => pin (F:=K)) (fun _ => pin (F:=ℝ)) x := by
  apply DrawsAt.matrix
  intro i j
  simp only [pin, single, of_apply]
  split_ifs
  · exact .one
  · exact .zero

theorem flip' : DrawsAt (fun _ => flip (F:=K)) (fun _ => flip) x := by
  apply DrawsAt.matrix
  intro i j
  by_cases e : i=j
  · subst j
    simp only [flip,diagonal_apply_eq]
    refine Fin.cases DrawsAt.one (fun i => ?_) i
    simp only [put_succ]
    exact .neg .one
  · simp only [flip,diagonal_apply_ne _ e]
    exact .zero

theorem correct' {b : V4 K → K} {B : Hy (V4 ℝ → ℝ)}
    (f : DrawsAt G J x) (g : DrawsAt T U x) (h : DrawsAt b B x) :
    DrawsAt (fun x => correct x (G x) (T x) (b x))
      (fun x => correct x (J x) (U x) (B x)) x :=
  g.sub (((f.adjugate.pair_ee g).sub (zed.mul h)).smul pin')

theorem double' (f : DrawsAt T U x) (g : DrawsAt T U (mirror x)) :
    DrawsAt (double T) (double U) x :=
  halves f (times (times flip' (g.comp mirror')) flip')

end

theorem ground : DrawsAt Collar.g Collar.g x := by
  apply DrawsAt.matrix
  intro i j
  simp only [Collar.g,diagonal_apply]
  split_ifs
  · exact .neg .one
  · exact factor'.pow 2
  · exact .zero

theorem shift' (hd : Reads σ.d0 D) (hw : Reads σ.Ω w) :
    DrawsAt (seat σ) (Collar.shift D w) x := by
  have p (i j : Fin 3) : DrawsAt (fun x => σ.Ω i * tail x j) (fun x => w i * tail x j) x :=
    .mul (.const (hw.apply i)) (sp.apply j)
  have e : DrawsAt (fun x => tilt σ.d0 σ.Ω (tail x)) (fun x => tilt D w (tail x)) x := by
    apply DrawsAt.matrix
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;>
      refine Fin.cases ?_ (fun j => ?_) j <;>
      simp only [tilt,block_zero,block_succ,put_zero,put_succ,Pi.neg_apply,spin,one_apply]
    · exact .add .one (.const hd)
    · exact .zero
    · split_ifs <;> exact .neg ((p ..).sub (p ..))
    · split_ifs
      · exact .one
      · exact .zero
  exact times (times e.transpose ground) e

/-! ## Compact defect -/

open WAction
variable {G : V4 K → M4 K} {J : Hy Rep}

theorem dz' (i) :
    DrawsAt (fun x => dz K z x i) (fun x => dz ℝ z x i) x :=
  zed.spot_D i

theorem ddz' (i j) :
    DrawsAt (fun x => ddz K z x i j) (fun x => ddz ℝ z x i j) x :=
  (dz' j).spot_D i

theorem weighted_one (f : DrawsAt G J x) :
    DrawsAt (fun x => (wjet z G x).2.1) (fun x => (wjet z J x).2.1) x :=
  .pi (fun i => (zed.smul (f.spot_dm.apply i)).sub ((two.mul (dz' i)).smul f))

theorem weighted_two (f : DrawsAt G J x) :
    DrawsAt (fun x => (wjet z G x).2.2) (fun x => (wjet z J x).2.2) x :=
  let d := f.spot_dm
  .pi (fun i => .pi (fun j =>
    (((zed.pow 2).smul ((f.spot_ddm.apply i).apply j)).sub
      ((two.mul zed).smul ((((ddz' i j).smul f).add
        ((dz' j).smul (d.apply i))).add ((dz' i).smul (d.apply j))))).add
    (((six.mul (dz' i)).mul (dz' j)).smul f)))

theorem defect (f : DrawsAt G J x) (n : (G x).det ≠ 0) :
    DrawsAt (WAction.N z G) (WAction.N z J) x :=
  ((f.matrix_inv n).ricci_ee (weighted_one f) (weighted_two f)).add (three.smul f)

end Draw

/-! ## Lift and fold -/

structure Binding (σ : Speed) (g : LabTen) (D : Hy ℝ) (w : Hy (V3 ℝ)) (G : Hy Rep) :
    Prop where
  draws (x : KV 4) : x ∈ margin → DrawsAt (field σ g) G x
  gloss : Ev (Puffer.Gloss D w G)
  edge : Ev (∀ x, z x = 0 → FG.OrderM 4 (WAction.N z G) x)

theorem disk (hx : x ∈ margin) : disc p x ⊆ margin := by
  obtain ⟨y,h,w⟩ := hx
  exact fun _ z => ⟨y,h,kBall_trans z w⟩

theorem marginNear (hx : x ∈ margin) : NearZ x margin := ⟨_,disk hx⟩

theorem Data.bind (b : Data σ g) (hd : Reads σ.d0 D) (hw : Reads σ.Ω w) :
    ∃ G : Hy Rep, Binding σ g D w G := by
  obtain ⟨T,t₁,t₂,t₃⟩ := b.layerReg.lifts.exists_smooth
    (fun x h => ⟨disk h,b.layerReg.thick.hol x h⟩)
  obtain ⟨B,b₁,b₂,b₃⟩ := b.sparkReg.lifts.exists_smooth
    (fun x h => ⟨disk h,b.sparkReg.thick.hol x h⟩)
  have ready : Ev (Ordinary.Ready D w (d ^ c 158) T B) := by
    filter_upwards [Reads.zero.ev_lt (Reads.one.add hd) b.fit.pos,
      ((Reads.ofNat 2).mul Draw.δread).ev_lt .one δlt]
    intro _ e l
    exact ⟨pow_pos d_pos _,l,e.ne',t₃.1,b₃.1⟩
  refine ⟨project D w (Ordinary.gate (d ^ c 158)) T B, ?_, ready.mono (fun r => r.gloss le_rfl),
    ready.mono (fun r _ => r.edge)⟩
  have s (x) (hx : x ∈ margin) : DrawsAt
      (sheet (seat σ) mask (layer σ g) (spark σ g))
      (Ordinary.base D w (d ^ c 158) T B) x :=
    Draw.correct' (Draw.shift' hd hw) (Draw.clip' (t₁.drawsAt t₂ (marginNear hx)))
      (b₁.drawsAt b₂ (marginNear hx))
  intro x hx
  apply DrawsAt.congr _ (((mem_nhdsZ.mpr (marginNear hx))).mono (fun _ h => (b.fixed h).symm))
  exact (Draw.shift' hd hw).add ((Draw.zed.pow 3).smul
    (Draw.double' (s x hx) (s _ (mirror_margin hx))))

/-! ## Interior control on the raw defect -/

namespace Spill

def horizon [UIdx] := 40 / m

def inside [UIdx] (x : V4 ℝ) := 0 ≤ z x ∧ |x 0| ≤ horizon

def price := mon (Block.s 800)

theorem mread : Reads price m :=
  (Reads.mon _).congr (.of_forall (by intro; rw [stepR_eq,Block.zoom_eps]; rfl))

theorem price_pos : 0 < price := mon_pos _

theorem ticket (k : ℕ) {C : ℝ} (h : 0 < C) :
    ∃ a : K, 0 < a ∧ Reads a (m^k / C) := by
  have c : 0 < K.real C := lt_of_le_of_ne ((Reads.real C).nonneg (.of_forall h.le))
    (Ne.symm ((map_ne_zero _).mpr h.ne'))
  exact ⟨_, div_pos (pow_pos price_pos _) c, (mread.pow k).div (.real _) c.ne'⟩

theorem reads_inside {y : Hy (V4 ℝ)} (e : Ev (inside y)) :
    ∃ x ∈ core, Reads x y := by
  have h : ∀ i, ∃ a : K, Reads a (y i) := by
    intro i
    apply Moderate.exists_value
    cases i using Fin.cases with
    | zero =>
      have b : Moderate horizon :=
        ((Reads.ofNat 40).div mread price_pos.ne').moderate
      exact b.of_bound (.of_abs_le (e.mono fun hy => hy.2.trans (le_abs_self _)))
    | succ i =>
      apply (Moderate.const 1).of_bound
      apply Budget.Bound.of_abs_le
      filter_upwards [e] with _ h
      let v := tail y
      have l : 0 ≤ 2/(1 + v ⬝ᵥ v) - 1 := h.1
      have s : v i * v i ≤ v ⬝ᵥ v := Finset.single_le_sum (f:=fun j => v j * v j)
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
      have p : 0 < 1 + v ⬝ᵥ v := by nlinarith
      rw [sub_nonneg,le_div_iff₀ p] at l
      change |v i| ≤ _
      rw [abs_one,abs_le]
      constructor <;> nlinarith
  choose x hx using h
  have r : Reads x y := reads_pi_iff.mpr hx
  have l : 0 ≤ z x := (Draw.zed.reads r).nonneg (e.mono fun h => h.1)
  exact ⟨x,⟨krad_nonneg _, z_nonneg.mp l⟩,r⟩

variable {G : Hy Rep}

theorem flat_jet (Y : Hy Rep) (h : DrawsAt (fun _ => (0:M4 K)) Y x)
    {y : Hy (V4 ℝ)} (e : Reads x y) (i : ℕ) :
    Reads (0:K) ‖iteratedFDeriv ℝ i Y y‖ := by
  have t : DrawsAt (fun _ => (0:M4 K)) (fun [UIdx] => (0:Rep)) x := .zero
  obtain ⟨_,u,f,m⟩ := h
  obtain ⟨_,v,g,n⟩ := t
  apply reads_zero_iff.mpr
  simpa only [iteratedFDeriv_zero,Pi.zero_apply, sub_zero] using f.flat_iter_sub m u e g n v e i

theorem nonsingular (b : Data σ g) (r : Binding σ g D w G) :
    Ev (∀ y, inside y → (G y).det ≠ 0) := by
  refine ev_forall.mpr (fun y => ev_imp.mpr (fun h => ?_))
  obtain ⟨x,hx,e⟩ := reads_inside h
  have t := (r.draws x (subset_kThick hx)).det.reads e
  rcases lt_or_gt_of_ne (b.mf hx).det_ne with l|l
  · exact (t.ev_lt .zero l).mono (fun l => l.ne)
  · exact (Reads.zero.ev_lt t l).mono (fun l => l.ne')

theorem cost (b : Data σ g) (r : Binding σ g D w G)
    (j k : ℕ) {C : ℝ} (hc : 0 < C) :
    Ev (∀ y, inside y → jnorm j (WAction.N z G) y ≤ m^k/C) := by
  refine ev_forall.mpr (fun y => ev_imp.mpr (fun h => ?_))
  obtain ⟨x,hx,e⟩ := reads_inside h
  have t := (Draw.defect (r.draws x (subset_kThick hx)) (b.mf hx).det_ne).congr (b.empty hx).symm
  obtain ⟨a,l,p⟩ := ticket k hc
  have u (i : ℕ) := (flat_jet _ t e i).ev_lt p l
  have v : Ev (∀ i : Fin (j+1), ‖iteratedFDeriv ℝ (i:ℕ) (WAction.N z G) y‖ < m^k/C) :=
    eventually_all.mpr (fun i => u i)
  exact v.mono (fun h => jnorm_le_iff.mpr (fun i l => (h ⟨i,Nat.lt_succ_of_le l⟩).le))

def error (G : Rep) : Rep := FG.stripM 4 (WAction.N z G)

section Raw

variable [UIdx]

structure Safe (Y : Rep) : Prop where
  smooth : ContDiff ℝ ∞ Y
  symmetric (x : V4 ℝ) : (Y x).IsSymm
  edge (x : V4 ℝ) : z x = 0 → FG.OrderM 4 (WAction.N z Y) x
  det (x : V4 ℝ) : inside x → (Y x).det ≠ 0

theorem positive : 0 < horizon := div_pos (by norm_num) m_pos

theorem active_time {y} (a : Puffer.active y) : |y 0| ≤ horizon/2 :=
  a.1.trans (le_of_eq (by unfold horizon; ring))

theorem sub {y} (a : Puffer.active y) (e : 0 ≤ z y) : inside y :=
  ⟨e,(active_time a).trans (by linarith [positive])⟩

namespace Safe

variable {Y : Rep} (r : Safe Y) {y : V4 ℝ}
include r

theorem metric (a : inside y) : EE.Spot.IsMetricAt Y y :=
  ⟨Cal.niceM_real.mpr (.of_contDiff r.smooth), .of_forall r.symmetric,r.det y a⟩

theorem order (a : inside y) : FG.OrderM 4 (WAction.N z Y) y := by
  by_cases e : z y = 0
  · exact r.edge y e
  · exact .of_ne e (WAction.nice_N (nice_z _) (r.metric a).nice (r.det y a)) 4

theorem smooth_error (a : inside y) : ContDiffAt ℝ ∞ (error Y) y :=
  (Cal.niceM_real.mp (r.order a).strip).contDiffAt

theorem result : Puffer.WithError Y (error Y) where
  smooth _ a e := r.smooth_error (sub a e)
  solves x hx e := by
    have a := sub hx e.le
    have h := WAction.Theory.interior (Fintype.card_fin _) (nice_z x) (r.metric a) e.ne'
    have t := h.phys_N
    have eq : WAction.N z Y x = z x ^ 4 • error Y x := (r.order a).eqn.eq_of_nhds
    rw [eq, EE.Spot.ricci_real h.phys_metric.nice h.phys_metric.det_ne,
      show z x ^ 4 = z x ^ 2 * z x ^ 2 by ring, mul_smul] at t
    exact smul_right_injective _ (pow_ne_zero _ e.ne') t.symm

end Safe

/-! ### Localizing the strip estimate to a time interval -/

def ratio (x : V4 ℝ) := x 0 / horizon

def tuck (x : V4 ℝ) : V4 ℝ :=
  put (Real.smoothTransition (2 - 2 * ratio x ^ 2) * x 0) (tail x)

theorem tuck_smooth : ContDiff ℝ ∞ tuck := by
  apply contDiff_pi.mpr
  refine Fin.cases ?_ (fun i => ?_)
  · simp only [tuck, ratio, put_zero]
    fun_prop
  · simp only [tuck,put_succ,tail]
    fun_prop

theorem tuck_z (x) : z (tuck x) = z x := by simp only [z,tuck,tail_put]

open Real in
theorem tuck_mem (x) (h : x ∈ tube) : inside (tuck x) := by
  have l := positive
  refine ⟨by rw [tuck_z]; exact Strip.tube_iff.mp h, ?_⟩
  rw [tuck,put_zero,abs_mul,abs_of_nonneg (smoothTransition.nonneg _)]
  rcases le_or_gt |x 0| horizon with e|e
  · exact (mul_le_of_le_one_left (abs_nonneg _) (smoothTransition.le_one _)).trans e
  have a : 1 < |ratio x| := by rwa [ratio, abs_div,abs_of_pos l,one_lt_div l]
  rw [smoothTransition.zero_of_nonpos (by nlinarith [sq_abs (ratio x)]), zero_mul]
  exact l.le

theorem skip (j) (F : Rep) {x} (e : |x 0| ≤ horizon / 2) :
    jnorm j (F ∘ tuck) x = jnorm j F x := by
  have a : |ratio x| ≤ 1/2 := by
    rw [ratio, abs_div,abs_of_pos positive, div_le_iff₀ positive]
    linarith
  have c : Continuous (fun y => 2 - 2 * ratio y ^ 2) := by unfold ratio; fun_prop
  apply jnorm_congr
  have l : 1 < 2 - 2 * ratio x ^ 2 := by nlinarith [(abs_le.mp a).1,(abs_le.mp a).2]
  filter_upwards [c.continuousAt.eventually (lt_mem_nhds l)] with y h
  rw [Function.comp_apply,tuck,Real.smoothTransition.one_of_one_le h.le, one_mul,put_tail]

end Raw

theorem euler (b : Data σ g) (r : Binding σ g D w G) : Puffer.Euler G := by
  have event : Ev (Safe G) := by
    filter_upwards [r.gloss, r.edge, nonsingular b r] with _ h l d using
      ⟨h.smooth,h.symm,l,d⟩
  refine ⟨error G, event.mono (fun s => s.result),?_⟩
  intro j k
  obtain ⟨C,hc,Q⟩ := exists_jnorm_strip 4 j (M4 ℝ)
  filter_upwards [event, cost b r (j+4) k hc] with _ s fee x hx e
  have a := active_time hx
  rw [←skip j _ a, ← mul_div_cancel₀ (m^k) hc.ne']
  refine Q ((WAction.N z G) ∘ tuck) _ ?_ ?_ ?_ x (Strip.tube_iff.mpr e) _ ?_
  · intro y h
    exact (((Cal.niceM_real.mp (s.order (tuck_mem y h)).nice).contDiffAt).comp y
      tuck_smooth.contDiffAt).of_le (WithTop.coe_le_coe.mpr le_top)
  · intro y h
    exact ((s.smooth_error (tuck_mem y h)).comp y tuck_smooth.contDiffAt).of_le
      (WithTop.coe_le_coe.mpr le_top)
  · intro y h
    rw [show defZ y = z (tuck y) from (tuck_z y).symm]
    exact (s.order (tuck_mem y h)).eqn.eq_of_nhds.symm
  · intro y h t
    rw [skip _ _ (by rwa [t])]
    exact fee y ⟨Strip.tube_iff.mp h, by rw [t]; linarith [positive]⟩

end Spill

end Bind

open Weigh.Bind
open scoped Matrix.Norms.Elementwise

theorem realization [Environment] [TransferTheory] [FilterTheory] [LinearTheory]
    [Ward.KStripTheory] [WAction.Theory] :
    RealizeTheory where
  realize {_ _ _ _ σ g} speed fit clean vac reg rad wall _ _ hd ho := by
    have b : Data σ g := ⟨speed,fit,clean,vac,reg,rad,wall⟩
    obtain ⟨G,r⟩ := b.bind hd ho
    exact ⟨(b.regular.thick.mono band_sub).weaken pnarrow.le, G,
      modelsOn_of_drawsAt (fun _ h => r.draws _ (band_sub h)),
      tameZ_of_drawsAt (fun _ h => r.draws _ (band_sub h)),
      r.gloss, Spill.euler b r⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Lab.Weigh.realization

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.Weigh
