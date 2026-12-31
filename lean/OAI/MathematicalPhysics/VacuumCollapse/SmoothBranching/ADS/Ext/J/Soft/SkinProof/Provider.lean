module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.SkinProof.Ground
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Ribbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Fabric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Key
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Surface and edge toolkit II: Green, traces, half seam
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.SkinProof

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped XPay

open ZoomCalc ProfileProof
open scoped ComplexConjugate Matrix

-- Internal lemmas here share assumptions for convenience.

set_option linter.unusedSectionVars false

variable [Zoom] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
  [Cal.ZoomTheory] [EE.Theory]

local notation "ι" => Fin 4
local notation "M" => Matrix ι ι KC

/-!
## Green and torque identities in torus average

Crossed character version; specializes both to fast-periodic fields
on fast-periodic backgrounds, and to opposite profiles on valid
rests. We prove the displacement-adjoint rule (torque) under a
local vacuum assumption on the background. In the Green identity
use a Lie derivative in the second slot. By Bianchi and integration
by parts the bulk side is another surface term. Taper the vector so
that both surface terms vanish at a nearby radial point, obtaining
torque at the original point.
-/

section Torque

variable {G : Rest}

variable [IntegrationTheory] [GenericTheory]
  [WAction.Theory] [WAction.Skin.Theory]

open EE.Spot

local notation "VF" => K4 → ι → KC

variable {d : K4} {c e : KC} {h k : MF} {Z : VF}

/-! ### Characters under lattice translations -/

def Hue {A : Type} [SMul KC A] (d : K4) (c : KC) (f : K4 → A) :=
  ∀ X, f (X+d) = c • f X

theorem hue_one {A : Type} [MulAction KC A] {f : K4 → A}
    (h : ∀ X, f (X+d) = f X) : Hue d 1 f :=
  fun X => (h X).trans (one_smul KC _).symm

theorem hue_D {f : K4 → KC} (r : Reg f) (p : Hue d c f) (i) :
    Hue d c (Cal.D i f) := by
  intro X
  refine Eq.trans (difZ_congr_line (.of_forall fun t => ?_))
    (Cal.D_const_mul c (r.nice X) i)
  rw [add_right_comm X d]
  exact p _

theorem hue_jet (r : Reg h) (p : Hue d c h) : Hue d c (jet4 h) :=
  fun X => funext fun a => (jet4_induction (fun u => Reg u ∧ Hue d c u)
    (fun i j => ⟨r.entry i j, fun Y => congrArg (fun m : M => m i j) (p Y)⟩)
    (fun hu i => ⟨hu.1.D i, hue_D hu.1 hu.2 i⟩) a).2 X

structure Shift (G : Rest) (d : K4) : Prop where
  face : Face G
  g : ∀ X, G.gc (X+d) = G.gc X

namespace Shift
variable (s : Shift G d)
include s

theorem mu (X) : G.mu (X+d) = G.mu X := by
  have h : G.g (X+d) = G.g X := Matrix.ext fun i j =>
    KC.ofK_injective (congrArg (fun m : M => m i j) (s.g X))
  rw [Rest.mu, Rest.mu, vol, vol, h]

theorem jet (X) : jet4 G.gc (X+d) = jet4 G.gc X :=
  (hue_jet (reg_gc (live s.face)) (hue_one s.g) X).trans (one_smul ..)

theorem base (X) : G.base (X+d) = G.base X := by
  funext a
  cases a with
  | metric a => exact congrFun (s.jet X) a
  | vol => exact s.mu X
  | di => exact congrArg (fun g : M => g.det⁻¹) (s.g X)
  | lam | aux => rfl

theorem act (X) : actB G (X+d) = actB G X := by
  have e : actState G (X+d) = actState G X :=
    Prod.ext (congrArg pack (s.jet X)) (Prod.ext (congrArg Inv.inv (s.g X)) (s.mu X))
  refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
  rw [actB_apply, actB_apply, e]

theorem L (r : Reg h) (p : Hue d c h) : Hue d c (G.L h) := by
  intro X
  have e : opLin G (X+d) = opLin G X := by
    refine LinearMap.ext fun u => Matrix.ext fun i j => ?_
    rw [opLin_apply, opLin_apply, s.base]
  rw [L_op (live s.face), L_op (live s.face), hue_jet r p X, e, map_smul]

theorem cur (hr : Reg h) (kr : Reg k) (hp : Hue d c h) (kp : Hue d e k)
    (z : c*e = 1) (X) : G.cur h k (X+d) = G.cur h k X := by
  rw [cur_eq, cur_eq, s.act, hue_jet hr hp X, hue_jet kr kp X,
    map_smul (actB G X), map_smul (actB G X),
    LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul,
    smul_smul, smul_smul, mul_comm e c, z, one_smul, one_smul]

theorem lie (zr : Reg Z) (p : Hue d c Z) : Hue d c (lieCov Z G.gc) := by
  intro X
  have dg : dm G.gc (X+d) = dm G.gc X :=
    funext fun i => Matrix.ext fun a b => congrFun (s.jet X) (.d i a b)
  have dz (i j) : dv Z (X+d) i j = c * dv Z X i j :=
    hue_D (zr.apply j) (fun Y => congrFun (p Y) j) i X
  rw [lieCov, lieCov, p X, s.g X, dg]
  ext i j : 1
  simp [EE.lieCov, dz, Finset.mul_sum, mul_add, mul_assoc]

end Shift

theorem reg_lie (hg : Face G) (zr : Reg Z) : Reg (lieCov Z G.gc) := by
  apply Reg.matrix
  intro i j
  have g := (reg_gc (live hg)).entry
  simp only [lieCov, EE.lieCov, Matrix.of_apply]
  exact .fun_sum fun a _ => .fun_add (.fun_add
    ((zr.apply a).fun_mul ((g i j).D a))
    (((zr.apply a).D i).fun_mul (g a j)))
    (((zr.apply a).D j).fun_mul (g i a))

/-! ### Corner currents -/

open WAction.Skin (dCorner divergence)

def curlCorner (G : Rest) (h k : MF) : VF :=
  dCorner G.mu G.gc radial h k

def cord (μ : KC) (u h k : M) : ι → KC :=
  let P := u - N
  (2 * EE.linVol μ u h) • ((P*k) *ᵥ n) +
  (2 * μ) • ((EE.linInv P h * k) *ᵥ n +
    (P*k) *ᵥ EE.linInv u h *ᵥ n)

open WAction.Skin in
theorem corner_eq (hg : Face G) (h k X) :
    curlCorner G h k X = cord (G.mu X) (G.gc X)⁻¹ (h X) (k X) := by
  rw [curlCorner, dCorner, corner, dTangent, tangent_eq hg,
    (u_gauss hg X).split, w_eq hg]
  rfl

theorem reg_pair (hr : Reg h) (kr : Reg k) : Reg (fun X => EE.pair (h X) (k X)) :=
  .fun_sum fun i _ => .fun_sum fun j _ => (hr.entry i j).fun_mul (kr.entry i j)

theorem reg_corner (hg : Face G) (hr : Reg h) (kr : Reg k) : Reg (curlCorner G h k) := by
  have m := reg_mu (live hg)
  have u := reg_inv (live hg)
  have P := u.sub (.const N)
  have v := ((Reg.const EE.half).mul m).mul (reg_pair u hr)
  have y := P.matMul kr
  have w := ((u.matMul hr).matMul u).neg
  have g := ((((P.matMul hr).matMul P).neg.matMul kr).mulVec (.const n)).add
    (y.mulVec (w.mulVec (.const n)))
  rw [funext (corner_eq hg h k)]
  exact (((Reg.const 2).mul v).smul (y.mulVec (.const n))).add (((Reg.const 2).mul m).smul g)

theorem cord_pair (μ u h k) (z : c*e = 1) : cord μ u (c • h) (e • k) = cord μ u h k := by
  have v : 2 * EE.linVol μ u (c • h) = (2 * EE.linVol μ u h)*c := by
    rw [EE.linVol, EE.pair_smul, EE.linVol]; ring
  have iw (w : M) : EE.linInv w (c • h) = c • EE.linInv w h :=
    (EE.linInv_linear ..).map_smul ..
  simp only [cord, v, iw, smul_mul_assoc, mul_smul_comm,
    Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
    mul_assoc, z, show e*c = 1 from mul_comm e c |>.trans z,
    mul_one, one_smul]

theorem Shift.corner (s : Shift G d) (hp : Hue d c h) (kp : Hue d e k)
    (z : c*e = 1) (X) : curlCorner G h k (X+d) = curlCorner G h k X := by
  rw [corner_eq s.face, corner_eq s.face, s.g, s.mu, hp X, kp X, cord_pair _ _ _ _ z]

theorem corner_tan (hg : Face G) (h k X) : curlCorner G h k X 2 = 0 := by
  rw [← n_dot (curlCorner G h k X)]
  exact (skin_facts hg X).dCorner_tan h k

/-! ### Green -/

def bulk (G : Rest) (h k : MF) (X : K4) : KC :=
  EE.pair (G.L h X) (k X) - EE.pair (G.L k X) (h X)

def total (a : K) (G : Rest) (h k : MF) (x : K) : KC :=
  meanFast a x (flux G h k)

def defect (G : Rest) (h k : MF) : VF :=
  curlCorner G k h - curlCorner G h k

variable {a b : K}

def Crossed {A B : Type} [SMul KC A] [SMul KC B] (a b : K) (h : K4 → A) (k : K4 → B) :=
  ∀ y u t, IntK t → IntK (a*y / (2*K.pi) + b*t) →
    ∃ c e : KC, c*e = 1 ∧ Hue (shift4 y u t) c h ∧ Hue (shift4 y u t) e k

structure Lattice (a b : K) (G : Rest) : Prop where
  ne : a ≠ 0
  face : Face G
  fast : Fast a b G.gc

theorem Lattice.shift (r : Lattice a b G) {y t} (u)
    (ht : IntK t) (hp : IntK (a*y / (2*K.pi) + b*t)) :
    Shift G (shift4 y u t) :=
  ⟨r.face, fun _ => r.fast _ _ _ _ ht hp⟩

section
variable (r : Lattice a b G)
  (hr : Reg h) (kr : Reg k) (hs : SymF h) (ks : SymF k) (pair : Crossed a b h k)
include r hr kr hs ks pair

theorem surface_total (x) :
    total a G h k x = meanFast a x (fun X => G.cur k h X 2) := by
  let V := defect G h k
  have eq (X) : flux G h k X = G.cur k h X 2 - divergence V X := by
    apply eq_sub_of_add_eq
    rw [← n_dot (G.cur k h X)]
    exact ((skin_facts r.face X).green_general (h := k) (k := h)
      ⟨kr.niceM X, .of_forall ks⟩ ⟨hr.niceM X, .of_forall hs⟩).symm
  have rv : Reg V := (reg_corner r.face kr hr).sub (reg_corner r.face hr kr)
  have fv : Fast a b V := by
    intro X y u t ht hp
    obtain ⟨c,e,z,ph,pk⟩ := pair y u t ht hp
    have s := r.shift u ht hp
    exact congrArg₂ (· - ·) (s.corner pk ph ((mul_comm ..).trans z) X)
      (s.corner ph pk z X)
  have van (X) : V X 2 = 0 := sub_eq_zero.mpr
    ((corner_tan r.face k h X).trans (corner_tan r.face h k X).symm)
  rw [total, funext eq, meanFast_sub, div_null r.ne rv fv van, sub_zero]

theorem reg_total : Reg (total a G h k) := by
  rw [funext (surface_total r hr kr hs ks pair)]
  exact reg_meanFast ((reg_cur (live r.face) kr hr).apply 2) a

theorem green (x) : HasDifZ (total a G h k) x 1 (meanFast a x (bulk G h k)) := by
  have p : Fast a b (G.cur k h) := by
    intro X y u t ht hp
    obtain ⟨c,e,z,ph,pk⟩ := pair y u t ht hp
    exact (r.shift u ht hp).cur kr hr pk ph ((mul_comm ..).trans z) X
  have e : divergence (G.cur k h) = bulk G h k := by
    funext X
    rw [bulk, EE.pair_comm _ (k X), EE.pair_comm _ (h X)]
    exact div_cur (live r.face) kr hr ks hs X
  rw [funext (surface_total r hr kr hs ks pair), ← e]
  exact dif_div r.ne (reg_cur (live r.face) kr hr) p x

end

/-! ### Displacement fields -/

def testU (G : Rest) (h : MF) (Z : VF) (X : K4) : ι → KC :=
  (2 : KC) • (G.L h X *ᵥ G.gc X *ᵥ Z X)

theorem testU_row (G : Rest) (h Z X) :
    testU G h Z X 2 = row G h X ⬝ᵥ Z X := by
  rw [testU, Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    row, mul_assoc]

theorem reg_test (hg : Face G) (hr : Reg h) (zr : Reg Z) :
    Reg (testU G h Z) :=
  .smul (.const 2) ((reg_L (live hg) hr).mulVec ((reg_gc (live hg)).mulVec zr))

variable [PlaneTheory]
variable {p : ℝ} {x : K}

open Filter

theorem near_hood {X : K4} (hx : X 2 ∈ disc p x) :
    ∀ᶠ Y in nhdsZ X, Y 2 ∈ disc p x :=
  (show ∀ᶠ Y in nhdsZ X, Y ∈ disc p X from disc_mem_nhdsZ p).mono fun _ => stay hx

theorem lie_vac (hg : Face G) (zr : Reg Z)
    (v : ∀ Y, Y 2 ∈ disc p x → G.Vacuum Y)
    {X : K4} (hx : X 2 ∈ disc p x) :
    G.L (lieCov Z G.gc) X = 0 := by
  have z Y hy := density_zero (live hg) (v Y hy)
  have d : dm (density (G.lam : KC) G.mu G.gc) X = 0 := by
    refine funext fun i => Matrix.ext fun j a => ?_
    refine (difZ_congr ?_ _).trans (Cal.D_const (x := X) i (0 : KC))
    exact (near_hood hx).mono fun Y hy => congrArg (fun m : M => m j a) (z Y hy)
  rw [L_lie (live hg) zr, lieDen, d, z X hx]
  ext i j : 1
  simp [EE.lieDen]

theorem test_div (hg : Face G) (hr : Reg h) (hs : SymF h) (zr : Reg Z)
    (v : ∀ Y, Y 2 ∈ disc p x → G.Vacuum Y)
    {X : K4} (hx : X 2 ∈ disc p x) :
    bulk G h (lieCov Z G.gc) X = divergence (testU G h Z) X := by
  have m := live hg
  have t := reg_L m hr
  have rt := t.mulVec ((reg_gc m).mulVec zr)
  have e := (metricAt_c m X).pair_lieCov (symmAt t (sym_L m hr hs) X) (zr.niceV X)
  rw [bulk, lie_vac hg zr v hx, EE.zero_pair, sub_zero, e,
    div_L m hr hs (v X hx), zero_dotProduct, sub_zero, EE.Spot.div, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (Cal.D_const_mul 2 ((rt.apply i).nice X) i).symm

/-- Difference of surface terms. -/
def gap (a : K) (G : Rest) (h : MF) (Z : VF) (x : K) : KC :=
  meanFast a x (fun X => testU G h Z X 2) - total a G h (lieCov Z G.gc) x

theorem gap_constant (r : Lattice a b G) (hr : Reg h) (hs : SymF h)
    (zr : Reg Z) (pair : Crossed a b h Z)
    (v : ∀ Y, Y 2 ∈ disc p x → G.Vacuum Y)
    {y} (hy : Set.uIcc x y ⊆ disc p x) :
    gap a G h Z y = gap a G h Z x := by
  have ur := reg_test r.face hr zr
  have up : Fast a b (testU G h Z) := by
    intro X y u t ht hp
    obtain ⟨c,e,z,ph,pk⟩ := pair y u t ht hp
    have s := r.shift u ht hp
    rw [testU, s.g, s.L hr ph X, pk X, Matrix.smul_mulVec, Matrix.mulVec_smul,
      Matrix.mulVec_smul, smul_smul c, z, one_smul]
    rfl
  have kr := reg_lie r.face zr
  have ks := sym_lie (live r.face) Z
  have w : Crossed a b h (lieCov Z G.gc) := by
    intro y u t ht hp
    obtain ⟨c,e,z,ph,pk⟩ := pair y u t ht hp
    exact ⟨c,e,z,ph,(r.shift u ht hp).lie zr pk⟩
  have reg : Reg (gap a G h Z) :=
    (reg_meanFast (ur.apply 2) a).sub (reg_total r hr kr hs ks w)
  refine const_interval reg.lifts (fun t ht => ?_)
  have e := meanFast_eq (x := t)
    (fun X hx => test_div r.face hr hs zr v (hx.symm ▸ (hy ht))) a
  have d := (dif_div r.ne ur up t).sub (green r hr kr hs ks w t)
  rwa [e, sub_self] at d

/-! ### Localizing the displacement -/

variable {X : K4} {Y : VF}

theorem lie_eq (h : Z =ᶠ[nhdsZ X] Y) :
    lieCov Z G.gc X = lieCov Y G.gc X := by
  have e : dv Z X = dv Y X :=
    funext fun i => funext fun a =>
      difZ_congr (h.mono fun _ p => congrFun p a) (Pi.single i 1)
  rw [lieCov, lieCov, eq_of_eventuallyEq_nhdsZ h, e]

theorem dmom_local (hg : Face G) (p : h =ᶠ[nhdsZ X] k) :
    dmom G h X = dmom G k X := by
  have e : dm h X = dm k X :=
    funext fun i => Matrix.ext fun j a =>
      difZ_congr (p.mono fun _ w => congrArg (fun m : M => m j a) w) (Pi.single i 1)
  rw [dmom_eq hg, dmom_eq hg, eq_of_eventuallyEq_nhdsZ p, e]

theorem gap_eq (hg : Face G) (h a)
    (p : ∀ X, X 2 = x → Z =ᶠ[nhdsZ X] Y) :
    gap a G h Z x = gap a G h Y x := by
  unfold gap total
  apply congrArg₂ (· - ·) <;> refine meanFast_eq (fun X hx => ?_) a
  · rw [testU_row, testU_row, eq_of_eventuallyEq_nhdsZ (p X hx)]
  · rw [flux, flux, lie_eq (p X hx),
      dmom_local hg ((eventually_eventually_nhdsZ (p X hx)).mono fun _ w => lie_eq w)]

theorem total_zero (hg : Face G) (a h x) : total a G h 0 x = 0 := by
  refine (meanFast_eq (fun X _ => ?_) a).trans (meanFast_zero _ x)
  rw [flux, dmom_zero hg, Pi.zero_apply, EE.zero_pair, EE.pair_zero, sub_self]

theorem gap_zero (hg : Face G) (a h x) : gap a G h 0 x = 0 := by
  have z : lieCov 0 G.gc = 0 := by
    ext X i j : 2
    have d (a b : ι) : dv (0 : VF) X a b = 0 := Cal.D_const (x := X) a (0 : KC)
    simp [lieCov, EE.lieCov, d]
  rw [gap, z, total_zero hg, sub_zero]
  refine (meanFast_eq (fun X _ => ?_) a).trans (meanFast_zero _ x)
  rw [testU_row, Pi.zero_apply, dotProduct_zero]

/-- Taper the displacement to zero at a nearby edge. -/
theorem torque_gap (r : Lattice a b G) (hr : Reg h) (hs : SymF h)
    (zr : Reg Z) (pair : Crossed a b h Z)
    (v : ∀ Y, Y 2 ∈ disc p x → G.Vacuum Y) :
    gap a G h Z x = 0 := by
  let d := mon (p+1)
  have cost : ExactPrice (p+1) d := .mon _
  have sub : Set.uIcc x (x+d) ⊆ disc p x := by
    rw [Set.uIcc_of_le (le_add_of_nonneg_right (mon_pos _).le)]
    intro t ht
    exact (cost.price.of_le (sub_nonneg.mpr ht.1)
      (sub_le_iff_le_add'.mpr ht.2)).high (lt_add_one p)
  let cut (t : K) := 1 - K.smoothTransition ((t-x)/d)
  let Y : VF := fun X => cut (X 2) • Z X
  have yr : Reg Y := by
    have rc : Reg cut := by
      simp only [cut, div_eq_inv_mul, sub_eq_add_neg]
      exact (Reg.const 1).add (((Reg.smoothTransition.pre_linear
        (LinearMap.mulLeft K d⁻¹)).translate (-x)).neg)
    exact (rc.pre_linear (LinearMap.proj (φ := fun _ : ι => K) 2)).smul zr
  have yp : Crossed a b h Y := by
    intro y u t ht hp
    obtain ⟨c,e,z,ph,pk⟩ := pair y u t ht hp
    refine ⟨c,e,z,ph,fun X => ?_⟩
    unfold Y
    rw [pk X, Pi.add_apply, show shift4 y u t 2 = 0 from rfl, add_zero, smul_comm]
  have near (X : K4) (t) (hx : X 2 = t) :
      ∀ᶠ U in nhdsZ X, High 0 ((U 2 - t)/d) := by
    have e : X 2 ∈ disc (p+1) t := hx.symm ▸ mem_disc_self
    exact (near_hood e).mono fun _ hu =>
      ((mem_disc.mp hu).div cost.low).mono (by simp)
  calc
    _ = gap a G h Y x := gap_eq r.face h a fun X hx =>
      (near X _ hx).mono fun U hu => by
        unfold Y cut
        rw [K.smoothTransition.zero_of_small hu, sub_zero, one_smul]
    _ = gap a G h Y (x+d) := (gap_constant r hr hs yr yp v sub).symm
    _ = gap a G h 0 (x+d) := gap_eq r.face h a fun X hx =>
      (near X _ hx).mono fun U hu => by
        have w : High 0 (1 - (U 2 - x)/d) := by
          rw [show 1 - (U 2 - x)/d = -((U 2 - (x+d))/d) by
            have := cost.ne_zero; field_simp; ring]
          exact hu.neg
        unfold Y cut
        rw [K.smoothTransition.one_of_small w, sub_self, zero_smul, Pi.zero_apply]
    _ = 0 := gap_zero r.face ..

theorem torque (r : Lattice a b G) (hr : Reg h) (hs : SymF h)
    (zr : Reg Z) (pair : Crossed a b h Z)
    (v : ∀ Y, Y 2 ∈ disc p x → G.Vacuum Y) :
    meanFast a x (fun X => row G h X ⬝ᵥ Z X) = total a G h (lieCov Z G.gc) x := by
  have e := torque_gap r hr hs zr pair v
  simpa only [gap, testU_row, sub_eq_zero] using e

/-- Fast torque in a coordinate direction. -/
theorem torque_const (r : Lattice a b G) (hr : Reg h) (hs : SymF h)
    (p' : Fast a b h) (v : ∀ Y, Y 2 ∈ disc p x → G.Vacuum Y) (j) :
    meanFast a x (fun X => row G h X j) = total a G h (Cal.D j G.gc) x := by
  have f : Crossed a b h (eVec j) := fun y u t ht hp =>
    ⟨1,1,one_mul _,hue_one (fun X => p' X y u t ht hp),hue_one (fun _ => rfl)⟩
  have w := torque (Z := eVec j) r hr hs (.const _) f v
  have e : lieCov (eVec j) G.gc = Cal.D j G.gc := by
    rw [lie_eVec]
    exact funext fun X => dm_eq (reg_gc (live r.face)) X j
  rw [e] at w
  simpa [eVec] using w

theorem fast_torque (hg : Face G) : FastTorque G where
  torque ne p hr hs ph v := torque_const ⟨ne,hg,p⟩ hr hs ph v 0

/-! ### Opposite characters -/

variable {l : Label}

theorem crossed {A : Type} [SMul KC A] {Y : K4 → A} (f : Flo l h) (g : Flo (-l) Y) :
    Crossed 1 0 h Y :=
  fun y u t ht _ => ⟨_, _, by rw [← ph_add, add_neg_cancel, ph_zero],
    fun X => f X y u t ht, fun X => g X y u t ht⟩

theorem still_pair {m} (f : Flo l h) (g : Flo m k) (e : l+m = 0) :
    Still (fun X => EE.pair (h X) (k X)) := by
  intro X y u t ht; beta_reduce
  rw [f _ _ _ _ ht, g _ _ _ _ ht, EE.smul_pair, EE.pair_smul, ← mul_assoc,
    ← ph_add, e, ph_zero, one_mul]

variable (hg : G.Valid) (ga : G.Gaussian)
include hg

theorem flo_row (hr : Reg h) (f : Flo l h) : Flo l (row G h) := by
  intro X y u t ht
  ext j : 1
  rw [Pi.smul_apply, smul_eq_mul, row, row, flo_L hg hr f X y u t ht,
    still_gc hg.still X y u t ht, smul_mul_assoc, Matrix.smul_apply, smul_eq_mul, mul_left_comm]

theorem mean_bulk (hr : Reg h) (kr : Reg k) (f : Flo l h) (g : Flo (-l) k) (x) :
    meanFast 1 x (bulk G h k) = mean (fun u => bulk G h k (section4 x u)) :=
  meanFast_change ((still_pair (flo_L hg hr f) g (add_neg_cancel _)).sub
    (still_pair (flo_L hg kr g) f (neg_add_cancel _))) _ _

include ga

theorem total_eq (hr : Reg h) (kr : Reg k) (f : Flo l h) (g : Flo (-l) k) (x) :
    total 1 G h k x = mean (fun u => flux G h k (section4 x u)) :=
  let df := dmom_flo (face hg ga) hg.still hr f
  let dg := dmom_flo (face hg ga) hg.still kr g
  meanFast_change ((still_pair dg f (neg_add_cancel _)).sub
    (still_pair df g (add_neg_cancel _))) _ _

theorem lattice : Lattice 1 0 G :=
  ⟨one_ne_zero, face hg ga, fun X y u t ht _ => still_gc hg.still X y u t ht⟩

theorem flo_lie (zr : Reg Z) (f : Flo l Z) : Flo l (lieCov Z G.gc) :=
  fun X y u t ht =>
    (Shift.mk (face hg ga) (fun _ => still_gc hg.still _ y u t ht)).lie zr
      (fun _ => f _ _ _ _ ht) X

theorem torque_flo (hr : Reg h) (hs : SymF h) (zr : Reg Z)
    (f : Flo l h) (g : Flo (-l) Z)
    (v : ∀ Y, Y 2 ∈ disc p x → G.Vacuum Y) :
    mean (fun u => let Y := section4 x u; row G h Y ⬝ᵥ Z Y) =
      total 1 G h (lieCov Z G.gc) x := by
  rw [← torque (lattice hg ga) hr hs zr (crossed f g) v, meanFast_change]
  intro X y u t ht; beta_reduce
  rw [flo_row hg hr f X y u t ht, g X y u t ht, smul_dotProduct, dotProduct_smul, smul_smul,
    ← ph_add, add_neg_cancel, ph_zero, one_smul]

theorem toric_mean (hr : Reg h) (hs : SymF h) (s : Still h)
    (v : ∀ Y, Y 2 ∈ disc p x → G.Vacuum Y)
    (j) (hj : j = 0 ∨ j = 1) : mean (fun u => tuneRow G x h u j) = 0 := by
  have z : Cal.D j G.gc = 0 := by
    funext X
    have f := (still_gc hg.still).flo
    rcases hj with rfl | rfl
    · simpa [show Label.b 0 = 0 from rfl] using f.D_Y X
    · simpa [show Label.q 0 = 0 from rfl] using f.D_U X
  have e := torque_const (lattice hg ga) hr hs (fun _ _ _ _ ht _ => s _ _ _ _ ht) v j
  rw [z, total_zero (face hg ga), meanFast_change ((flo_row hg hr s.flo).still.apply j)] at e
  exact e

end Torque

/-!
## Darboux track

Fourier analysis of the tangential metric and conjugate momentum
at an edge. Towards `Edge` and `Surface` (ADS jbelt).
-/

section Track

variable {G : Rest}

variable [IntegrationTheory] [GenericTheory] [PlaneTheory]
  [WAction.Theory] [WAction.Skin.Theory] [RoundKit]

open scoped ZoomCalc.Tablet

variable {x : K} {l : Label} {h k : MF}

/-! ### The twelve channels -/

def channel (G : Rest) (x : K) (h : MF) (a : Pair) (b : Bool) (u : K) : KC :=
  slot G h (section4 x u) a b

theorem track_apply (l G x h z) :
    track l G x h z = coeff l.ell (channel G x h z.pair z.pol) z.key := rfl

theorem reg_angle {f : K4 → KC} (r : Reg f) (x) : Reg (fun u => f (section4 x u)) := by
  simpa using ((r.sec.translate (x,0)).pre_linear (LinearMap.inr K K K))

theorem reg_channel (hg : Face G) (r : Reg h) (x a b) : Reg (channel G x h a b) := by
  cases b
  · exact reg_angle (r.entry a.i a.j) x
  · exact (Reg.const a.weight).fun_mul
      (reg_angle ((dmom_reg hg r).entry a.i a.j) x)

theorem round_scalar {f : K4 → KC} (r : Reg f) (p : Flo l f) (x) :
    Round l.ell (fun u => f (section4 x u)) := by
  refine ⟨reg_angle r x, fun u i hi => ?_⟩
  rw [show section4 x (u + 2*K.pi*i) = section4 x u + shift4 0 0 i by
    funext j; fin_cases j <;> simp [section4, shift4], p _ _ _ _ hi]
  simp [ph, KC.wave]

theorem round_channel (hg : G.Valid) (ga : G.Gaussian) (r : Reg h)
    (f : Flo l h) (x a b) : Round l.ell (channel G x h a b) := by
  cases b
  · exact round_scalar (r.entry a.i a.j) (f.entry _ _) x
  · have rr := dmom_reg (face hg ga) r
    have ff := dmom_flo (face hg ga) hg.still r f
    refine round_scalar ((Reg.const a.weight).fun_mul (rr.entry a.i a.j)) ?_ x
    intro X y u k e
    beta_reduce
    rw [ff X y u k e, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-! ### Linearity and local dependence -/

theorem track_add (hg : Face G) (hr : Reg h) (kr : Reg k) (l x) :
    track l G x (h+k) = track l G x h + track l G x k := by
  have e (a b) : channel G x (h+k) a b = channel G x h a b + channel G x k a b := by
    funext u
    cases b <;> simp [channel, slot, dmom_add hg hr kr, mul_add]
  funext z
  rw [track_apply, e, coeff_add]; rfl

theorem track_smul (hg : Face G) (hr : Reg h) (l x) (c : KC) :
    track l G x (c • h) = c • track l G x h := by
  have e (a b) : channel G x (c • h) a b = c • channel G x h a b := by
    funext u
    cases b <;> simp [channel, slot, dmom_smul hg c hr, mul_left_comm]
  funext z
  rw [track_apply, e, coeff_smul]; rfl

theorem track_local (hg : Face G) {p : ℝ}
    (s : ∀ X, X 2 ∈ disc p x → h X = k X) (l) :
    track l G x h = track l G x k := by
  have e (a b) : channel G x h a b = channel G x k a b := by
    funext u
    have hx : section4 x u 2 ∈ disc p x := mem_disc_self
    rw [channel, channel, slot, slot, s _ hx,
      dmom_local hg ((near_hood hx).mono (fun Y hy => s Y hy))]
  funext z; rw [track_apply, track_apply, e]

/-! ### Involutions -/

theorem track_bar (hg : Face G) (hr : Reg h) (l x) :
    track (-l) G x (bar h) = conjR (track l G x h) := by
  have w (a : Pair) : conj a.weight = a.weight := by
    unfold Pair.weight; split
    · exact map_one _
    · exact map_ofNat ..
  have e (a b u) : channel G x (bar h) a b u = conj (channel G x h a b u) := by
    cases b
    · rfl
    · simp only [channel, slot, dmom_bar hg hr, ↓reduceIte, map_mul, w]
      rfl
  funext z
  rw [track_apply, conjR, track_apply, show (-l).ell = -l.ell from rfl,
    coeff, coeff, ← mean_conj]
  refine congrArg mean (funext (fun u => ?_))
  simp only [e, KC.smul_def, map_mul, KC.conj_ofK, KC.conj_phase, neg_mul, neg_neg]

theorem channel_rev (hg : Face G) (revG : G.Reversible) (hr : Reg h) (x a b u) :
    channel G x (revF h) a b u = channel G x h a b (-u) := by
  have r : rev (section4 x u) = section4 x (-u) := by
    funext i; fin_cases i <;> simp [rev_apply, section4, weight]
  have s : revWeight a.i * revWeight a.j = 1 := by
    have i : a.i ≠ 2 := by fin_cases a <;> decide
    have j : a.j ≠ 2 := by fin_cases a <;> decide
    simp [weight, i, j]
  simp only [channel, slot, dmom_rev hg revG hr, revF_apply, s, r, one_smul]

def parity (z : Zed) : K := if z.val < 0 then -1 else 1

theorem harmonic_neg (z : Zed) (u) :
    harmonic z (-u) = parity z * harmonic z u := by
  by_cases e : z.val = 0
  · simp [harmonic, parity, e]
  · unfold harmonic parity
    simp only [ite_eq_right e]
    split <;> simp only [mul_neg, K.sin_neg, K.cos_neg, neg_one_mul, one_mul]

theorem solo_refl (m : K) (z u) :
    solo m z u = parity z • solo (-m) z (-u) := by
  have h := harmonic_neg z (-u)
  rw [neg_neg] at h
  rw [solo, solo, h, neg_mul_neg, mul_smul]

theorem track_rev (hg : G.Valid) (ga : G.Gaussian) (revG : G.Reversible)
    (hr : Reg h) (f : Flo l h) (x) :
    track (-l) G x (revF h) = revR (track l G x h) := by
  funext z
  have c := round_channel hg ga hr f x z.pair z.pol
  have s := (RoundKit.solo (-l.ell) z.key).round
  rw [track_apply, revR, track_apply, coeff_eq_mean, coeff_eq_mean,
    show (-l).ell = -l.ell from rfl, neg_neg]
  simp only [channel_rev (face hg ga) revG hr, solo_refl l.ell,
    smul_mul_assoc, mean_smul]
  rw [mean_reflect (c.periodic_mul s) (s.reg.lifts.mul c.reg.lifts)]
  unfold parity; split <;> simp

/-! ### Retiming -/

theorem coeff_phase {f g : K → KC} {m m'}
    (e : ∀ u, g u = KC.phase ((m'-m)*u) * f u) :
    coeff m' g = coeff m f := by
  funext z
  simp only [coeff, e, ← mul_assoc, ← KC.phase_add,
    show ∀ u, -m'*u + (m'-m)*u = -m*u from fun _ => by ring]

theorem retime (hg : Face G) (hr : Reg h) (t : ∀ X, X 2 = x → Tan (h X))
    (l l' : Label) (b q : K) :
    track l' G x
        (fun X => KC.phase (b * X 0 + q * X 1 + (l'.ell - l.ell) * X 3) • h X)
      = track l G x h := by
  let c (X : K4) := KC.phase (b * X 0 + q * X 1 + (l'.ell - l.ell) * X 3)
  have cr : Reg c := by
    let d (i : ι) : K4 →ₗ[K] K := LinearMap.proj i
    exact Reg.phase.pre_linear (b • d 0 + q • d 1 + (l'.ell - l.ell) • d 3)
  have cd (X) : Cal.D 2 c X = 0 := by
    refine Eq.trans (difZ_congr_line (.of_forall fun a => ?_))
      (Cal.D_const (x := X) 2 (c X))
    simp [c]
  have cp (u) : c (section4 x u) = KC.phase ((l'.ell-l.ell)*u) := by
    simp [c, section4]
  change track _ _ _ (fun X => c X • h X) = _
  funext z
  rw [track_apply, track_apply]
  refine congrFun (coeff_phase (fun u => ?_)) _
  rw [channel, channel, slot, slot, dmom_multiply hg hr cr (cd _) (t _ rfl), cp]
  split
  · exact mul_left_comm ..
  · rfl

/-! ### Families -/

variable {w : ℝ}

section

variable {D R : Type} [Reps D R] {U : Set D}
  {X : D → K4} {f : D → MF}

theorem lifts_momentum (hg : Face G) (lx : LiftsOn X U) (lf : Rows f U)
    (hol : ∀ d ∈ U, Hol (f d) (disc w (X d))) :
    LiftsOn (fun d => dmom G (f d) (X d)) U := by
  refine lifts_dmom hg lx (lf.eval lx) (fun i j k => ?_)
  exact .difZ_family ((lf.rentry j k).mono (fun d h => ⟨h.1, trivial⟩))
    (fun d hd => (hol d hd).entryZ j k) lx (.const (Pi.single i 1))

theorem channel_rows (hg : Face G) {x : D → K} (lx : LiftsOn x U)
    (lf : Rows f U) (hf : ∀ d ∈ U, Around w (x d) (f d)) (a b) :
    Rows (fun d => channel G (x d) (f d) a b) U := by
  have ld : LiftsOn Prod.fst (U ×ˢ (Set.univ : Set K)) := .fst .id
  have ld' : Set.MapsTo Prod.fst (U ×ˢ (Set.univ : Set K)) U := fun _ p => p.1
  have l := liftsOn_section (lx.comp ld ld') (.snd .id)
  cases b
  · exact (lf.evalOn ld l ld').entry a.i a.j
  · have e := lifts_momentum hg l (lf.pull ld ld')
      (fun p hp => hf p.1 hp.1 _ rfl)
    exact (LiftsOn.const a.weight).mul (e.entry a.i a.j)

theorem select_channel {z : D → Mark} (lz : LiftsOn z U)
    {c : D → Pair → Bool → KC} (lc : ∀ a b, LiftsOn (fun d => c d a b) U) :
    LiftsOn (fun d => c d (z d).pair (z d).pol) U := by
  have p (b) : LiftsOn (fun d => c d (z d).pair b) U :=
    LiftsOn.index (p := fun d a => c d a b) (.pi (fun a => lc a b)) lz.snd.fst
  exact ((liftsOn_pol lz).if_then_else (p true) (p false)).congr
    (fun d _ => by beta_reduce; cases (z d).pol <;> rfl)

theorem track_rows (hg : Face G) {x : D → K} {l : D → Label}
    (ll : LiftsOn l U) (lx : LiftsOn x U)
    (lf : Rows f U) (hf : ∀ d ∈ U, Around w (x d) (f d)) :
    Rows (fun d => track (l d) G (x d) (f d)) U :=
  select_channel (c := fun (p : D × Mark) a b =>
    coeff (l p.1).ell (channel G (x p.1) (f p.1) a b) p.2.key) (.snd .id)
    (fun a b => (RoundKit.family.coeff ll.snd (channel_rows hg lx lf hf a b)).evalOn
      (.fst .id) (.fst (.snd .id)) (fun _ h => h.1))

end

/-! ### Pads -/

def Angular (w : ℝ) (x : K) (h : MF) :=
  ∀ i j, UniformZ w (fun u => h (section4 x u) i j)

theorem track_pad (hg : G.Valid) (ga : G.Gaussian)
    (hr : Reg h) (f : Flo l h)
    (hw : 0 ≤ w) (p : Price (-w) l.ell)
    (u : Angular w x h) (v : Angular w x (dmom G h)) :
    Pad w (track l G x h) := by
  have b (a b) : Bars w (coeff l.ell (channel G x h a b)) := by
    refine (RoundKit.coeff (round_channel hg ga hr f x a b)).bars hw p ?_
    cases b
    · exact u a.i a.j
    · exact ⟨(LiftsOn.const a.weight).mul (v a.i a.j).lifts,
        fun t => (Hol.const a.weight).mul ((v a.i a.j).hol t)⟩
  exact ⟨select_channel (c := fun z a b => coeff l.ell (channel G x h a b) z.key) .id
    (fun a t => LiftsOn.id.fst.post (b a t).lifts), fun z => (b z.pair z.pol).freq z.key⟩

theorem hol_slice_fixed {A : Type} [Arcs A] {b w : ℝ}
    {f : K × K → A} {t : K} (p : Hol f (disc b x ×ˢ disc w t)) :
    Hol (fun u => f (x,u)) (disc w t) :=
  p.comp ((Hol.const x).pair .id) (fun _ he => ⟨mem_disc_self, he⟩)

theorem angular_of_slice (hr : Reg h) {b}
    (u : ∀ t, Hol (onSlice h) (disc b x ×ˢ disc w t)) :
    Angular w x h := by
  intro i j
  refine ⟨(reg_angle (hr.entry i j) x).lifts, fun t => ?_⟩
  exact (hol_slice_fixed (u t)).entryZ i j

theorem angular_of_around (hr : Reg h) (u : Around w x h) :
    Angular w x h :=
  angular_of_slice hr (fun _ => hol_slice_of_disc (u _ rfl))

theorem around (hg : Face G) (g : UniformZ w G.g) (u : Around w x h) :
    Around w x (dmom G h) :=
  fun X hx => dmom_hol hg (.disc ..) (g.hol X) (u X hx)

theorem pad (hg : G.Valid) (ga : G.Gaussian)
    (hr : Reg h) (f : Flo l h)
    (hw : 0 ≤ w) (p : Price (-w) l.ell)
    (g : UniformZ w G.g) (u : Around w x h) :
    Pad w (track l G x h) :=
  let r := face hg ga
  track_pad hg ga hr f hw p (angular_of_around hr u)
    (angular_of_around (dmom_reg r hr) (around r g u))

theorem track_rules (hg : G.Valid) (ga : G.Gaussian) : TrackRules G where
  add l x hr kr := track_add (face hg ga) hr kr l x
  smul c l x hr := track_smul (face hg ga) hr l x c
  conjugate l x hr := track_bar (face hg ga) hr l x
  rev := track_rev hg ga
  local_eq l _ _ e := track_local (face hg ga) e l
  retime l l' b q hr hs t :=
    retime (face hg ga) hr (fun X hx => ⟨hs X,t X hx⟩) l l' b q
  rows := track_rows (face hg ga)
  pad hw g u f p := pad hg ga ⟨_,u⟩ f hw p g (fun X _ => u.hol X)

/-! ### Momentum costs -/

variable {b p δ : ℝ} {H : Rest}

theorem price_weight (a : Pair) : Price 0 a.weight := by
  unfold Pair.weight; split
  · exact Price.one
  · exact Price.ofNat 2

theorem track_price (hg : Face G) (hr : Reg h)
    (ph : along p b x h) (pm : along p b x (dmom G h)) (l) :
    Price p (track l G x h) := by
  have v (a c) : Price p (channel G x h a c) := by
    intro u
    cases c
    · exact (ph (section4 x u) mem_disc_self).entry ..
    · exact ((price_weight a).mul ((pm (section4 x u) mem_disc_self).entry a.i a.j)).mono
        (by rw [zero_add])
  exact fun z => (price_coeff _ (reg_channel hg hr x z.pair z.pol).lifts (v _ _)).apply z.key

theorem track_gap (hg : Face G) (hk : Face H) (hr : Reg h)
    (pm : along p b x (dmom G h - dmom H h)) (l) :
    Price p (track l G x h - track l H x h) := by
  have v (a c) : Price p (channel G x h a c - channel H x h a c) := by
    intro u
    cases c
    · change Price p (h _ _ _ - h _ _ _)
      rw [sub_self]; exact Price.zero
    · change Price p (a.weight * _ - a.weight * _)
      rw [← mul_sub]
      exact ((price_weight a).mul ((pm (section4 x u) mem_disc_self).entry a.i a.j)).mono
        (by rw [zero_add])
  intro z
  have c := price_coeff l.ell ((reg_channel hg hr x z.pair z.pol).sub
    (reg_channel hk hr x z.pair z.pol)).lifts (v _ _)
  rw [coeff_sub] at c
  exact c.apply z.key

theorem momentum (hg : Face G) : Momentum G where
  normal := dmom_normal hg
  reg := dmom_reg hg
  add := dmom_add hg
  smul c := dmom_smul hg c
  flo s := dmom_flo hg s
  uniform := dmom_uniform hg
  around g _ := around hg g
  price hr hb g u ph :=
    let pm := price hg hb g u ph
    ⟨pm, track_price hg hr
      (fun _ hx => (ph _ hx).mono (sub_le_self _ (by positivity))) pm⟩
  price_local _ hb g hx :=
    price_local hg hb g (by rw [hx]; exact mem_disc_self)
  lip hr hb g u ph _ _ hk k d :=
    let pm := lip hg hk hb g k d u ph
    ⟨pm, track_gap hg hk hr pm⟩

/-! ### Canonical form on channels -/

theorem play_coeff {m : K} {f} (r : Round m f) (u) :
    play 0 (coeff m f) u = KC.phase (-m*u) * f u := by
  let g (u : K) := KC.phase (-m*u) * f u
  have e : coeff 0 g = coeff m f :=
    coeff_phase (fun u => by rw [zero_sub])
  have s : Round 0 g := by
    refine ⟨(Reg.phase.pre_linear (LinearMap.mulLeft K (-m))).fun_mul r.reg,
      fun t i hi => ?_⟩
    unfold g
    rw [r.twist _ _ hi, zero_mul, KC.wave_zero, one_mul, ← mul_assoc, KC.wave,
      ← KC.phase_add]
    congr 2
    ring
  exact congrFun (e ▸ (RoundKit.coeff s).play : play 0 (coeff m f) = g) u

theorem play_cross {m : K} {f g} (r : Round m f) (s : Round (-m) g) (u) :
    play 0 (coeff m f) u * play 0 (coeff (-m) g) u = f u * g u := by
  rw [play_coeff r, play_coeff s, mul_mul_mul_comm, neg_neg,
    ← KC.phase_add, neg_mul, neg_add_cancel, KC.phase_zero, one_mul]

theorem play_cross_neg {m : K} {f g} (r : Round m f) (s : Round (-m) g) (u) :
    play 0 (coeff m f) u * play 0 (-coeff (-m) g) u = -(f u * g u) := by
  rw [← coeff_neg, play_cross r s.neg, Pi.neg_apply, mul_neg]

theorem sum_pairs (f : ι → ι → KC) (s : ∀ i j, f i j = f j i) (t : ∀ j, f 2 j = 0) :
    ∑ i, ∑ j, f i j = ∑ a : Pair, a.weight * f a.i a.j := by
  have col (i) : f i 2 = 0 := (s i 2).trans (t i)
  rw [Fin.sum_univ_six]
  change _ = 1 * f 0 0 + 2 * f 0 1 + 1 * f 1 1 + 2 * f 3 1 + 1 * f 3 3 + 2 * f 3 0
  simp only [Fin.sum_univ_four, t, col, one_mul, add_zero,
    s 1 0, s 0 3, s 1 3, two_mul]
  abel

theorem pair_channel (hg : Face G) (hr : Reg h)
    (hs : SymF h) (ks : SymF k) (x u) :
    EE.pair (dmom G h (section4 x u)) (k (section4 x u)) =
    ∑ a : Pair, channel G x h a true u * channel G x k a false u := by
  let X := section4 x u
  have t := dmom_normal hg hr hs
  rw [EE.pair, sum_pairs]
  · exact Finset.sum_congr rfl (fun _ _ => (mul_assoc ..).symm)
  · exact fun _ _ => congrArg₂ _ ((t.sym X).apply ..) ((ks X).apply ..)
  · intro j; simp [t.row]

variable (hg : G.Valid) (ga : G.Gaussian)
include hg ga

section
variable (hr : Reg h) (kr : Reg k) (hs : SymF h) (ks : SymF k)
    (f : Flo l h) (g : Flo (-l) k)
include hr kr hs ks f g

theorem canonical (x) :
    mean (fun u => flux G h k (section4 x u)) = trackFlux G l h k x := by
  have r a b := round_channel hg ga hr f x a b
  have s a b : Round (-l.ell) (channel G x k a b) :=
    round_channel hg ga kr g x a b
  have z := face hg ga
  unfold trackFlux omega dot mean
  simp only [← integralZ_sum]
  refine congrArg _ (funext (fun t => ?_))
  generalize 2 * K.pi * t = u
  rw [flux, pair_channel z hr hs ks, pair_channel z kr ks hs, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_bool, mul_comm (channel G x k a true u), sub_eq_add_neg]
  exact (add_comm ..).trans (congrArg₂ _
    (play_cross_neg (r a true) (s a false) u).symm
    (play_cross (r a false) (s a true) u).symm)

theorem total_track :
    total 1 G h k = trackFlux G l h k :=
  funext fun x => (total_eq hg ga hr kr f g x).trans
    (canonical hg ga hr kr hs ks f g x)

theorem track_flux_law : TrackFluxLaw G l h k := by
  have r := lattice hg ga
  have p := crossed f g
  have a := reg_total r hr kr hs ks p
  have d := green r hr kr hs ks p
  have t := total_track hg ga hr kr hs ks f g
  refine ⟨canonical hg ga hr kr hs ks f g, ?_, ?_⟩
  · rw [← t]
    refine ⟨a, fun x => ?_⟩
    have e := d x
    rw [mean_bulk hg hr kr f g] at e
    exact e
  · rw [← t]
    intro D sd zh zk x hx
    refine const_slab sd a.lifts (fun y hy => ?_) hx
    have e : meanFast 1 y (bulk G h k) = 0 := by
      refine (meanFast_eq (fun X hX => ?_) 1).trans (meanFast_zero ..)
      rw [bulk, zh X (hX.symm ▸ hy), zk X (hX.symm ▸ hy), EE.zero_pair, EE.zero_pair, sub_self]
    exact e ▸ d y

end

theorem torque_law : TorqueLaw G where
  torque hr zr hs f g v := by
    rw [torque_flo hg ga hr hs zr f g v, total_track hg ga hr
      (reg_lie (face hg ga) zr) hs (sym_lie hg.live _) f (flo_lie hg ga zr g)]
  toric_mean := toric_mean hg ga

end Track

/-!
## Estimates at MID

Towards `Edge` and `Surface`. Momentum prices are angular means of
first-order quantities, evaluated on the edge. The metric itself
there is cheap in the rescaled coordinates by the tape estimate.
-/

section Mid

variable {G : Rest}

variable [IntegrationTheory] [GenericTheory] [PlaneTheory]
  [WAction.Theory] [WAction.Skin.Theory] [RoundKit]

variable [Request] [Design] [Forecast] [ProfileTheory]
variable {s : Stage}

variable {w p δ : ℝ} {H : Rest}

theorem cheap_dil (s : Stage) (i) : Price 0 (dilWeight s.α i) := by
  have h := (exactPrice_alpha s).price.mono (shrink_pos s).le
  fin_cases i
  · exact h
  · exact (h.pow 2).mono (by simp)
  · exact h
  · exact Price.one

theorem priced_pen (s : Stage) (i j) :
    Price (-2*shrink s) (dilWeight s.α i * dilWeight s.α j / s.α^2) :=
  (((cheap_dil s i).mul (cheap_dil s j)).div ((exactPrice_alpha s).pow 2).low).mono
    (by simp)

theorem pilot_gap (s : Stage) (d : ClosePilot G H δ) :
    Price (δ - 2*shrink s) ((pen s G).g - (pen s H).g) := by
  rw [Rest.pen_g, Rest.pen_g, ← penF_sub]
  intro X i j
  rw [penF_apply]
  exact ((priced_pen s i j).smul ((d.1.apply _).entry i j)).mono (by rw [sub_eq_add_neg, neg_mul, add_comm])

variable (h : Calm s G)
include h

theorem valid : (pen s G).Valid :=
  h.timber.valid.field.pen (alpha_pos s).ne'

theorem gaussian : (pen s G).Gaussian :=
  h.timber.valid.field.pen_gaussian h.timber.gaussian (alpha_pos s).ne'

theorem face_pen : Face (pen s G) :=
  face (valid h) (gaussian h)

theorem uniform (thin : Thin s G w) : UniformZ w (pen s G).g := by
  refine ⟨(valid h).reg.lifts, fun X => hol_matrix_iffZ.mpr (fun i j => ?_)⟩
  have m : Set.MapsTo (dil s.α) (disc w X) (disc w (dil s.α X)) := by
    intro Y hy
    rw [mem_disc, high_pi_iff]
    intro i
    rw [Pi.sub_apply, dil, dil, ← mul_sub]
    exact ((cheap_dil s i).mul_high ((mem_disc.mp hy).apply i)).mono (by simp)
  have e : Hol (fun Y => G.g (dil s.α Y) i j) (disc w X) :=
    ((thin.1.hol _).entryZ i j).comp (Hol.id.linear (dilLin s.α)) m
  simp only [Rest.pen_g, penF_apply]
  exact (Hol.const _).smul e

variable (hs : s.Valid)
include hs

theorem uniform_mid : UniformZ s.bandN (pen s G).g :=
  uniform h (h.thin hs)

theorem marked : Marked (pen s G) s.bandN 0 := by
  refine ⟨fun X hx => ?_, fun X _ => (uniform_mid h hs).hol X⟩
  have k : High s.bandN (X 2) := by simpa only [mem_disc, sub_zero] using hx
  have r := (bandN_pos s).le
  have tape := (h.thin_min hs).2.fieldTape.tape_pen h.timber (exactPrice_alpha s)
    le_rfl (R := 0) le_rfl (by xpay s.weight_pos [])
    (X := X) (k.price.mono (by simpa using r))
  exact tape.g.plus.mono (by simpa using r)

variable {i : Beat} {f : MF}

theorem pad_mid (hi : Tick s i) (r : Reg f) (u : Around s.bandN 0 f)
    (fl : Flo (lab s i) f) :
    Pad s.bandN (mid s G i f) :=
  pad (valid h) (gaussian h) r fl (bandN_pos s).le (hi.price hs).snd (uniform_mid h hs) u

/-- For narrower angular pads, estimate width on the edge, using
finite jets and a mixed width for the field. -/
theorem pad_thin (thin : Thin s G w) (le : w ≤ s.bandN)
    (p : Price (-w) (lab s i)) (fl : Flo (lab s i) f) (r : Reg f)
    (u : ∀ t, Hol (onSlice f) (disc s.bandN 0 ×ˢ disc w t)) :
    Pad w (mid s G i f) := by
  have hg := face_pen h
  refine track_pad (valid h) (gaussian h) r fl thin.nonneg p.snd
    (angular_of_slice r u)
    (angular_of_slice (b := s.bandN) (dmom_reg hg r) (fun t => ?_))
  let widths : ι → ℝ := ![w,w,s.bandN,w]
  have sub : box widths (section4 0 t) ⊆ disc w (section4 0 t) := by
    intro X hx
    rw [mem_disc, high_pi_iff]
    intro i
    have d : High (widths i) _ := hx i
    exact d.mono (by fin_cases i <;> first | exact le | exact le_rfl)
  exact hol_slice_of_box (w := widths) (dmom_hol hg (.box ..)
    (((uniform h thin).hol _).mono sub) (fl.hol_box (u t) p.fst.fst p.fst.snd))

omit hs h in
theorem along_of (p : ℝ) (z : ∀ X, High s.bandN (X 2) → Price p (f X)) :
    along p s.bandN 0 f :=
  fun X hx => z X (by simpa only [mem_disc, sub_zero] using hx)

theorem price_mid (r : Reg f) (u : Around s.bandN 0 f)
    (pf : ∀ X, High s.bandN (X 2) → Price p (f X)) (i) :
    Price (p - 100*s.bandN) (mid s G i f) :=
  ((momentum (face_pen h)).price r (bandN_pos s).le (marked h hs) u (along_of _ pf)).2 _

theorem mid_rules : MidRules s G where
  around hi f := f.around hs hi
  pad hi fl r u := pad_mid h hs hi r u fl
  pad_thin := pad_thin h hs
  price r u pf := (price_mid h hs r u pf _).mono
    (sub_le_sub_left (by xpay s.weight_pos []) _)
  lip r u pf _ k d :=
    let b := (momentum (face_pen h)).lip r (bandN_pos s).le (marked h hs) u (along_of _ pf)
      (face_pen k) (marked k hs) (fun X _ => (pilot_gap s d).apply X)
    (b.2 _).mono (by
      rw [← add_sub_assoc, sub_sub]
      exact sub_le_sub_left (by xpay s.weight_pos []) _)

end Mid

/-!
## Half Green estimate

Final part of `Surface`. A priori comparison between bounded
quantities requires careful signs at the seam. We apply Green on
a half belt, accounting for known tangential equation accuracy
against the test, and replace the form by the pairing of the free
coordinates, accounting for the known residual pins.
-/

section Half
open scoped RealArith

variable {G : Rest}

variable [IntegrationTheory] [GenericTheory] [PlaneTheory]
  [WAction.Theory] [WAction.Skin.Theory] [RoundKit]

variable [Request] [Design] [Forecast] [ProfileTheory]
variable {s : Stage}

variable [Fourier]
open scoped ZoomCalc.Tablet

variable {i : Beat}

/-! ### Reduction in Darboux coordinates -/

theorem split_product {v : Ribbon} (z : pins s (-i) v = 0) (u : Ribbon) (a : Mark) :
    u a * spin v a =
      keep s i u a * spin (sight s (-i) v) a + pins s i u a * spin v a := by
  have vanish := (pins_eq_zero_iff s _).mp z
  rw [pin_neg] at vanish
  by_cases h : Pin s i a
  · have nf : ¬Free s i a := fun t => t.1 h
    rw [keep, pins, mask_neg_hit nf, mask_pos h, zero_mul, zero_add]
  rw [pins, mask_neg_hit h, zero_mul, add_zero]
  by_cases k : Pin s i a.flip
  · have nf : ¬Free s i a := fun t => t.2 k
    rw [keep, mask_neg_hit nf, zero_mul, spin, vanish _ k]
    simp
  have f : Free s i a := ⟨h,k⟩
  have inv : a.flip.flip = a := by
    rcases a with ⟨_,_,b⟩; cases b <;> rfl
  rw [keep, mask_pos f, spin, spin, sight_mask, pin_neg,
    mask_pos (a := a.flip) (P := fun b => ¬ Pin s i b.flip) (by simpa only [inv] using h)]

theorem split_omega {b : ℝ} {u v} (hu : Pad b u) (hv : Pad b v)
    (p : pins s (-i) v = 0) :
    omega u v = omega (keep s i u) (sight s (-i) v) + omega (pins s i u) v := by
  obtain ⟨z,hz⟩ := exists_cover b
  have sum {u v} (hu : Pad b u) (hv : Pad b v) :
      omega u v = ∫ᶻ a : Mark.box z, u a * spin v a ∂(tabZ _) :=
    Fourier.ribbon.sum z hu.padded hv.spin.padded
      (fun a h => mul_eq_zero_of_left (hu.trunc hz a h) _)
  rw [sum hu hv, sum (hu.keep s i) (hv.sight s _), sum (hu.pins s i) hv,
    ← integralZ_add]
  exact integralZ_congr' (fun a _ => split_product p u a)

/-! ### Integrating on one side -/

variable {o : K} {c : ℝ}

/-- Choose ordered endpoints, with zero on the appropriate side.
Here `T` measures the positive length. -/
structure Piece (c : ℝ) (o l r T : K) : Prop where
  le : l ≤ r
  in_side : ∀ x ∈ Set.uIcc l r, 0 ≤ o*x
  cover : ∀ x, 0 ≤ o*x → Price (-c) x → x ∈ Set.uIcc l r
  mass : Price (-2*c) (r-l)
  far : ¬ Price (-c) (o*T)
  boundary (F : K → KC) : F (o*T) = 0 → F r - F l = -(o • F 0)

theorem piece_exists (hc : 0 < c) (ho : Sign o) :
    ∃ l r T, Piece c o l r T := by
  let T := mon (-2*c)
  have p : ExactPrice (-2*c) T := .mon _
  have t : 0 < T := mon_pos _
  have lt (x : K) (hx : Price (-c) x) : |x| < T :=
    ((hx.high (by rarith [hc])).abs_lt p.low).trans_eq (abs_of_pos t)
  rcases ho with rfl | rfl
  · refine ⟨0, T, T, t.le, ?_, ?_, (sub_zero T).symm ▸ p.price, ?_, ?_⟩
    · rw [Set.uIcc_of_le t.le]
      exact fun x h => by rw [one_mul]; exact h.1
    · rw [Set.uIcc_of_le t.le]
      exact fun x h hx => ⟨by simpa using h,(abs_lt.mp (lt x hx)).2.le⟩
    · intro h
      have z := lt _ h
      rw [one_mul, abs_of_pos t] at z
      exact lt_irrefl _ z
    · simp
  · have le := neg_nonpos.mpr t.le
    refine ⟨-T, 0, T, le, ?_, ?_, by simpa using p.price, ?_, ?_⟩
    · rw [Set.uIcc_of_le le]
      exact fun x h => by simpa using h.2
    · rw [Set.uIcc_of_le le]
      exact fun x h hx => ⟨(abs_lt.mp (lt x hx)).1.le, by simpa using h⟩
    · intro h
      have z := lt _ h
      rw [neg_one_mul, abs_neg, abs_of_pos t] at z
      exact lt_irrefl _ z
    · simp

def tab (f : K4 → KC) (x : K) := mean (fun u => f (section4 x u))

theorem lifts_tab {f} (hr : Reg f) : Lifts (tab f) :=
  Rows.mean (v := fun x u => f (section4 x u))
    ((hr.sec).lifts.mono (Set.subset_univ _))

theorem pave_tab {f} (hr : Reg f) (hs : Short f) :
    pave f = integralZ volumeZ (tab f) :=
  pave_swap hr.lifts hs

theorem couple_piece {l r T} (piece : Piece c o l r T)
    {f n : MF} (fr : Reg f) (nr : Reg n)
    (support : ∀ X, f X ≠ 0 → Price (-c) (X 2))
    (side : ∀ X, o * X 2 < 0 → n X = 0) :
    couple f n = integralZ (boxZ l r) (tab (fun X => EE.pair (f X) (n X))) := by
  have pf (X) (h : EE.pair (f X) (n X) ≠ 0) := support X (fun e =>
    h (by rw [e, EE.zero_pair]))
  rw [couple, pave_tab (reg_pair fr nr) ⟨_,pf⟩]
  refine volumeZ_eq_boxZ (lifts_tab (reg_pair fr nr)) (fun _ => piece.le) ?_
  intro x hx
  rw [boxZ_set_k]
  by_contra w
  have e (X : K4) (e : X 2 = x) : EE.pair (f X) (n X) = 0 := by
    subst x
    rcases lt_or_ge (o * X 2) 0 with t | t
    · rw [side X t, EE.pair_zero]
    · exact of_not_not fun h => w (piece.cover _ t (pf X h))
  exact hx (by simp only [tab, fun u => e (section4 x u) rfl, mean_const])

theorem flux_far {f : MF} (support : ∀ X, f X ≠ 0 → Price (-c) (X 2))
    {x : K} (far : ¬ Price (-c) x) (hg : Face G) (h) :
    tab (flux G h f) x = 0 := by
  have van (Y : K4) (hy : Y 2 ∈ disc (-c) x) : f Y = 0 := by
    by_contra p
    have k := (support Y p).sub (mem_disc.mp hy).price
    rw [sub_sub_cancel] at k
    exact far k
  have e (X : K4) (hx : X 2 ∈ disc (-c) x) : flux G h f X = 0 := by
    rw [flux, van X hx,
      dmom_local hg (k := 0) ((near_hood hx).mono (fun Y hy => van Y hy)),
      dmom_zero hg, Pi.zero_apply, EE.zero_pair, EE.pair_zero, sub_self]
  simp only [tab, fun u => e (section4 x u) mem_disc_self, mean_const]

theorem add_tab (f g : K4 → KC) :
    tab (f+g) = fun x => tab f x + tab g x :=
  funext fun _ => mean_add _ _

variable {p q : ℝ}

theorem price_tab {f} (r : Reg f) {x : K}
    (h : ∀ X, X 2 = x → Price p (f X)) :
    Price p (tab f x) :=
  price_mean (reg_angle r x).lifts (fun _ => h _ rfl)

variable {h f n : MF}

/-- Half estimate before reducing coordinates. -/
theorem raw_estimate (hg : Face G)
    {l} (law : TrackFluxLaw G l h f)
    (hr : Reg h) (fr : Reg f)
    (support : ∀ X, f X ≠ 0 → Price (-c) (X 2))
    (nr : Reg n)
    (side : ∀ X, o * X 2 < 0 → n X = 0)
    (ho : Sign o) (hc : 0 < c)
    (err : ∀ X, 0 ≤ o * X 2 → Price p (bulk G h f X + EE.pair (f X) (n X))) :
    Price (-2*c + p) (o • trackFlux G l h f 0 - couple f n) := by
  have rb : Reg (bulk G h f) :=
    (reg_pair (reg_L (live hg) hr) fr).sub (reg_pair (reg_L (live hg) fr) hr)
  obtain ⟨a,b,T,t⟩ := piece_exists hc ho
  have far : trackFlux G l h f (o*T) = 0 :=
    (law.mean_flux _).symm.trans (flux_far support t.far hg h)
  have e : integralZ (boxZ a b) (tab (bulk G h f)) = -(o • trackFlux G l h f 0) :=
    (integralZ_eq_sub
      (law.green.1.lifts.mono (Set.subset_univ _))
      ((lifts_tab rb).mono (Set.subset_univ _))
      (fun x _ => law.green.2 x)).trans (t.boundary _ far)
  have r := rb.add (reg_pair fr nr)
  have m : Price (-2*c) (boxZ a b).mass := by rw [boxZ_mass_k]; exact t.mass
  have z := price_integralZ_finite (q := p) m
    ((lifts_tab r).mono (Set.subset_univ _)) (fun x hx =>
      price_tab r (fun X e => err X (t.in_side _ (by rw [boxZ_set_k] at hx; rwa [e]))))
  rw [add_tab, integralZ_add, e, ← couple_piece t fr nr support side] at z
  rw [← neg_neg (_ - _), neg_sub, sub_eq_add_neg, add_comm (couple f n)]
  exact z.neg

theorem price_residual (G : Rest)
    (bh : Belt s i h) (nf : NormalF f) (pf : Price q f)
    (vac : ∀ X ∈ core s, G.L f X = 0)
    {X} (pL : Price p (keepOff 2 (G.L h + n) X)) :
    Price (p+q) (bulk G h f X + EE.pair (f X) (n X)) := by
  have van : EE.pair (G.L f X) (h X) = 0 := by
    by_cases hx : X ∈ core s
    · rw [vac X hx, EE.zero_pair]
    · rw [bh.van hx, EE.pair_zero]
  have t : Tan (f X) := ⟨nf.sym X,nf.row X⟩
  rw [bulk, van, sub_zero, EE.pair_comm (f X), ← EE.add_pair, pair_tan _ t]
  exact Price.sum fun i _ => Price.sum fun j _ =>
    (pL.entry i j).mul ((pf.apply X).entry i j)

theorem tick_neg (hi : Tick s i) : Tick s (-i) :=
  ⟨fun h => by rw [Prod.snd_neg, hi.1 h, neg_zero], hi.2.neg⟩

theorem collar_cost (s : Stage) : 0 < collar s ∧ 2*collar s ≤ fee s / 2 := by
  constructor <;> xpay s.weight_pos []

theorem width_cost (s : Stage) : 101*s.bandN ≤ fee s / 2 := by xpay s.weight_pos []

theorem reduce_estimate (ho : Sign o) {u v}
    (hu : Pad s.bandN u) (hv : Pad s.bandN v)
    (z : pins s (-i) v = 0)
    (pu : Price p (pins s i u))
    (pv : Price (q - 100*s.bandN) v)
    {a : KC} (r : Price (-2*collar s + (p+q)) (o • omega u v - a)) :
    Price (p+q - fee s / 2)
      (o • omega (keep s i u) (sight s (-i) v) - a) := by
  have po : Price 0 o := by
    rcases ho with rfl | rfl
    · exact Price.one
    · exact Price.one.neg
  have e : Price (p+q - fee s / 2) (o • omega (pins s i u) v) :=
    (po.smul (Fourier.ribbon.price (bandN_pos s).le (hu.pins s i)
      hv.spin.padded pu (price_spin pv))).mono (by rarith [width_cost s])
  rw [split_omega hu hv z, smul_add, add_sub_right_comm] at r
  have t := (r.mono (by rarith [(collar_cost s).2])).sub e
  rwa [add_sub_cancel_right] at t

theorem half_green (hs : s.Valid) (hg : Calm s G) : HalfGreen s G where
  green {i h f n o p q} hi bf nf pf support z v bh sh pin ho nr _ side err := by
    have hi' : Tick s i := neg_neg i ▸ tick_neg hi
    have af := bf.around hs hi
    have uf := pad_mid hg hs hi bf.reg af bf.flo
    have uh := pad_mid hg hs hi' bh.reg (bh.toBand.around hs hi') bh.flo
    refine reduce_estimate ho uh uf z pin (price_mid hg hs bf.reg af
      (fun X _ => pf.apply X) (-i)) ?_
    have law := track_flux_law (valid hg) (gaussian hg) bh.reg bf.reg sh nf.sym bh.flo
      (by rw [← lab_neg]; exact bf.flo)
    unfold mid
    rw [lab_neg]
    exact raw_estimate (face_pen hg) law bh.reg bf.reg support nr side ho (collar_cost s).1
      (fun X hx => price_residual (pen s G) bh nf pf v (err X hx))

end Half

end

/-! ### Assembly -/

open ZoomCalc

theorem edge
    [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
    [Cal.ZoomTheory] [EE.Theory]
    [IntegrationTheory] [GenericTheory] [PlaneTheory]
    [WAction.Theory] [WAction.Skin.Theory] [RoundKit] [ProfileTheory] : Edge where
  generic := track_rules
  mid := fun hs hg => mid_rules hg hs

theorem surface
    [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
    [Cal.ZoomTheory] [EE.Theory]
    [IntegrationTheory] [GenericTheory] [PlaneTheory]
    [WAction.Theory] [WAction.Skin.Theory] [RoundKit] [ProfileTheory] [Fourier] : Surface where
  brick := brick_rules
  row := row_facts
  momentum := momentum
  fast := fast_torque
  torque := torque_law
  flux hg ga := track_flux_law hg ga
  half := half_green

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.J.Soft.SkinProof.edge
  SmoothBranching.ADS.Ext.J.Soft.SkinProof.surface

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.SkinProof
