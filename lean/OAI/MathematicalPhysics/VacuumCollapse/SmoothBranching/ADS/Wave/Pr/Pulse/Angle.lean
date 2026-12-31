module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mist.FreqTip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.OnRing.WaveWBaseActionBlock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry

/-!
# Spherical primitive for precession

Angular identities and a short route to the pole formula. At zero
temporal frequency, the precession dipole pairs against an exact
radial derivative after spherical averaging (`Dipole` below).
This uses the stationary mixed Einstein equation.

We work in the disk spatial coordinates; all exact, before passing
to flat scaling.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Pulse

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal lemmas in the provider use a common ambient API context.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open Mist
open Filter WAction
open ZoomCalc Ext Pack KSpin Screen Cal WCart
open scoped ComplexConjugate Matrix FastAdd ZFast
open Collar (put tail V4 M4 z)
open FG (Disk)

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
  [Hyp.API] [Hyp.ZoomAPI]
  [Collar.Theory] [KmanTheory] [KBridgeTheory] [ZoomTheory] [Zoom]

abbrev X3 := Fin 3
abbrev X4 := Fin 4
abbrev radiusSet := Set.Icc (0:K) 1

/-- Spacetime point in polar coordinates with disk radius r. -/
def point (t r : K) (n : KS2) := ktx t (r • n.val)

variable {t r : K} {y : KV 4} {p : ℝ}

theorem point_mem (m : r ∈ radiusSet) (t) (n) : point t r n ∈ kTube := by
  change ksp (ktx _ _) ⬝ᵥ ksp (ktx _ _) ≤ 1
  rw [ksp_ktx, ← krad_sq, krad_smul,KSph.krad_val,mul_one,sq_abs]
  exact (pow_le_pow_left₀ m.1 m.2 2).trans (by simp)

/-- Tangent derivative of normalization. Cf. also
`ang_dir` in Screen.Tip.Harmonics for rotations. -/
theorem pivot {x v : KV 3} (h : 0 < krad x) (e : x ⬝ᵥ v = 0) :
    HasDifZ (fun y => (KSph.toSph y).val) x v ((krad x)⁻¹ • v) := by
  have a : HasDifZ (fun y => y) x v v := .id
  have d : HasDifZ krad x v 0 := by
    rw [show @krad _ 3 = _ from funext krad_def]
    have b : HasDifZ (fun y => y ⬝ᵥ y) x v 0 := by
      have m := HasDifZ.sum (s := Finset.univ) (fun i _ => (a.apply i).mul (a.apply i))
      rwa [Finset.sum_add_distrib, ← dotProduct, ← dotProduct, dotProduct_comm v, e, add_zero] at m
    simpa using b.sqrt (by rw [← krad_sq]; positivity)
  have b : HasDifZ (fun y => (krad y)⁻¹ • y) x v _ := (d.inv h.ne').smul a
  simp only [neg_zero, zero_div, zero_smul, zero_add] at b
  refine b.congr_line (Eventually.of_forall fun s => ?_)
  refine (KSph.val_toSph ?_).symm
  intro n
  have : x ⬝ᵥ (x+s • v) = x ⬝ᵥ (0:KV 3) := by rw [n]
  rw [dotProduct_add,dotProduct_smul,e,smul_zero,add_zero,dotProduct_zero,← krad_sq] at this
  exact (pow_pos h _).ne' this

theorem p_r (m : r ∈ radiusSet) : Price 0 r :=
  Price.of_le (by zprice []) m.1 m.2

/-- Regularity on a family of concentric spheres. -/
theorem rings {A R : Type} [Reps A R] [Arcs A] {f : KV 4 → A}
    (h : RegularZ p f kTube) (hp : 0 ≤ p) (t) :
    RegularZ p (fun x : K × KS2 => f (point t x.1 x.2)) (radiusSet ×ˢ Set.univ) := by
  refine h.comp (reg_ktx (.const t) (.smul RegularZ.id'.fst ?_))
    (fun x m => point_mem m.1 _ _) ?_
  · exact ((tightZ_ksph_val _).regularZ hp).comp RegularZ.id'.snd (fun _ _ => trivial)
      fun _ _ _ e => (mem_kBall_prod.mp e).2
  · intro x m y e
    obtain ⟨a,b⟩ := mem_kBall_prod.mp e
    change High p (ktx _ _ - ktx _ _)
    rw [← ktx_sub, sub_self,
      show y.1 • y.2.val - x.1 • x.2.val =
        (y.1 - x.1) • y.2.val + x.1 • (y.2.val - x.2.val) by rw [sub_smul,smul_sub]; abel]
    change High p (y.1 - x.1) at a
    change High p (y.2.val - x.2.val) at b
    refine High.ktx ?_ ?_
    · exact .zero
    · zprice [a,b,p_r m.1,exactPrice_ksph_val y.2]

def stitch : K × KV 3 →ₗ[K] KV 4 where
  toFun x := ktx x.1 x.2
  map_add' _ _ := ktx_add ..
  map_smul' _ _ := ktx_smul ..

theorem d_ktx {A : Type} [AddCommGroup A] [Module K A]
    {x v : A} {t : A → K} {f : A → KV 3} {b a}
    (h : HasDifZ t x v b) (k : HasDifZ f x v a) :
    HasDifZ (fun y => ktx (t y) (f y)) x v (ktx b a) :=
  (h.pair k).linear stitch

abbrev mean (f : KS2 → K) := integralZ kProb2 f

abbrev dir (f : KV 4 → K) (y : KV 4) (v : KV 3) := difZ f y (ktx 0 v)
abbrev part (i : X4) (f : KV 4 → K) (y) := difZ f y (Pi.single i 1)
abbrev op (i : X3) := part i.succ

variable {f : KV 4 → K}

theorem dir_sum (a : HolAt f y) (v) : dir f y v = ∑ i, v i * op i f y := by
  rw [dir,show ktx 0 v = ∑ i, v i • (Pi.single i.succ 1 : KV 4) by
        ext j
        cases j using Fin.cases <;> simp [Finset.sum_apply, Pi.single_apply],
      a.difZ_dir_sum]
  simp_rw [a.difZ_dir_smul]
  rfl

theorem room (h : RegularZ p f kTube) (d : y ∈ kTube) : HolAt f y := ⟨_,h.hol _ d⟩

theorem turn_mean (h : RegularZ p f kTube) (hp : 0 ≤ p) (m : r ∈ radiusSet) (t) (i : X3) :
    mean (fun n => dir f (point t r n) (r • kRframe i n)) = 0 := by
  let g n := f (point t r n)
  have a : RegularZ p g Set.univ :=
    (rings h hp t).comp (.pair (.const r) .id') (fun _ _ => ⟨m,trivial⟩)
      (fun n _ w e => mem_kBall_prod.mpr ⟨mem_kBall, e⟩)
  have b : mean (kRderiv i g) = 0 := by
    rw [mean,kProb_integral (a.op _ hp).liftsOn, kArea2_kRderiv i a.smoothZ,smul_zero]
  rw [← b]
  refine congrArg mean (funext fun n => ?_)
  have d := pivot (x:=n.val) (v:=kRframe i n) (by rw [KSph.krad_val]; norm_num)
    (dot_kcross3_right _ _)
  rw [KSph.krad_val,inv_one,one_smul] at d
  have e := d_ktx (.const t) (d.const_smul r)
  have b := (e.comp (room h (point_mem m t (KSph.toSph n.val)))).difZ
  rw [KSph.toSph_val_self] at b
  exact b.symm

theorem mean_neg {A R : Type} [AddCommGroup A] [Module K A]
    [Prices A] [Arcs A] [Cart A] [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {g : KS2 → A} (l : Lifts g) :
    (∫ᶻ n, g (-n) ∂kProb2) = integralZ kProb2 g := by
  rw [kProb_integral _,kProb_integral l,kArea_neg l]
  exact l.comp ((tightZ_ksph_neg _).regularZ le_rfl).liftsOn (fun _ _ => trivial)

theorem mean_val_mul (i) (b : K) : mean (fun n => n.val i * b) = 0 := by
  have l : Lifts (fun n : KS2 => n.val i * b) :=
    ((((tightZ_ksph_val _).regularZ le_rfl).apply _).liftsOn).mul (.const _)
  have e := mean_neg l
  change (∫ᶻ n, -(n.val i) * b ∂kProb2) = _ at e
  simp_rw [neg_mul,integralZ_neg] at e
  unfold mean; linarith

/-- Spacetime derivative with a transverse weight. -/
def partWeight (f : KV 4 → K) (t r : K) (i j : X3) :=
  mean (fun n => n.val i * op j f (point t r n))

theorem torque (h : RegularZ p f kTube) (hp : 0 ≤ p) (m : r ∈ radiusSet) (t) (i j : X3) :
    partWeight f t r i j = partWeight f t r j i := by
  rcases eq_or_ne r 0 with e|e
  · simp [e,partWeight,point,mean_val_mul]
  have u (a : X3) : partWeight f t r a (a+1) = partWeight f t r (a+1) a := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show r * _ = 0 from ?_)).resolve_left e
    rw [partWeight,partWeight,mean, mean, ← integralZ_sub,
      ← integralZ_const_mul, ← turn_mean h hp m t (a+2)]
    refine congrArg (integralZ kProb2) (funext fun n => ?_)
    rw [dir_sum (room h (point_mem m t n)),kRframe]
    fin_cases a <;> simp +decide [X3,Fin.sum_univ_succ,cross3] <;> ring
  rcases (show ∀ a b : X3, a = b ∨ b = a+1 ∨ a = b+1 by decide) i j with rfl|rfl|rfl
  · rfl
  · exact u _
  · exact (u _).symm

@[simp] theorem polar_coord (t r n) (j : X3) :
    point t r n j.succ = r * n.val j := by simp [point]

theorem weighted_op (h : HolAt f y) (i j : X3) :
    op i (fun x => x j.succ * f x) y =
      (if i=j then f y else 0) + y j.succ * op i f y := by
  rw [op,part, ((HasDifZ.id.apply j.succ).mul (h.hasDifZ _)).difZ]
  by_cases b : i=j
  · subst j; simp
  · simp [b,Ne.symm b]

theorem radial_force (h : RegularZ p f kTube) (hp : 0 ≤ p) (m : r ∈ radiusSet) (t) (i : X3) :
    mean (fun n =>
      let y := point t r n
      r * op i f y - n.val i * (2 * f y + r * dir f y n.val)) = 0 := by
  let g (j : X3) x := x j.succ * f x
  have a : ∑ j, (partWeight (g j) t r j i - partWeight (g j) t r i j) = 0 :=
    Finset.sum_eq_zero fun j _ =>
      sub_eq_zero.mpr (torque ((RegularZ.id'.apply j.succ).mul h) hp m t j i)
  simp_rw [partWeight,mean, ← integralZ_sub] at a
  rw [← a, ← integralZ_sum]
  refine congrArg (integralZ kProb2) (funext fun n => ?_)
  dsimp only [g]
  have d := room h (point_mem m t n)
  simp_rw [weighted_op d,dir_sum d,polar_coord]
  have u : ∑ j, n.val j * n.val j = 1 := by rw [← dotProduct,← krad_sq,KSph.krad_val,one_pow]
  simp_rw [Finset.sum_sub_distrib, mul_add,Finset.sum_add_distrib]
  simp
  rw [Fin.sum_univ_three] at u; simp only [Fin.sum_univ_three]
  linear_combination -r * op i f (point t r n) * u

theorem d_radius (h : RegularZ p f kTube) (m : r ∈ radiusSet) (t n) :
    HasDifZ (fun s => f (point t s n)) r 1 (dir f (point t r n) n.val) := by
  have e : HasDifZ (fun s => point t s n) r 1 (ktx 0 n.val) := by
    simpa [point] using d_ktx (.const t) ((HasDifZ.id (x:=r) (v:=1)).smul (.const n.val))
  exact e.comp (room h (point_mem m t n))

theorem mean_primitive {a b : K} (e : a ≤ b) {f : K → KS2 → K} {g : K → K}
    (h : RegularZ p (Function.uncurry f) (Set.Icc a b ×ˢ Set.univ))
    (l : LiftsOn g (Set.Icc a b))
    (d : ∀ r ∈ Set.Ioo a b, mean (fun n => difZ (fun s => f s n) r 1) = g r) :
    integralZ (boxZ a b) g = mean (f b) - mean (f a) := by
  apply integralZ_eq_sub (f := fun x => mean (f x))
  · rw [Set.uIcc_of_le e]
    exact .integralZ_finite h.liftsOn
  · rwa [Set.uIcc_of_le e]
  · rw [Set.uIoo_of_le e]
    intro r t
    rw [← d r t]
    refine hasDifZ_integralZ_finite_hol ?_ ?_ (.disc p r) _
    · intro n m
      exact (h.hol (r,n) ⟨Set.Ioo_subset_Icc_self t,m⟩).comp (.pair .id (.const _))
        fun _ a => mem_kBall_prod.mpr ⟨a,mem_kBall⟩
    · intro s u
      exact h.lifts.comp (.pair (.const s) .id)
        fun n m => ⟨(r,n),⟨Set.Ioo_subset_Icc_self t,m⟩,
          mem_kBall_prod.mpr ⟨u,mem_kBall⟩⟩

theorem reg_direction (hp : 0 ≤ p) (S : Set K) :
    RegularZ p (fun x : K × KS2 => x.2.val) (S ×ˢ Set.univ) :=
  ((tightZ_ksph_val _).regularZ hp).comp RegularZ.id'.snd (fun _ _ => trivial)
    fun _ _ _ e => (mem_kBall_prod.mp e).2

def Hush (g : KS2 → K) : Prop := mean g = 0

theorem Hush.sub {f g} (h : Hush f) (a : Hush g) : Hush (fun n => f n - g n) := by
  unfold Hush mean at *
  rw [integralZ_sub,h,a,sub_zero]

theorem Hush.scale {f} (h : Hush f) (c : K) : Hush (fun n => c * f n) := by
  unfold Hush mean at *
  rw [integralZ_const_mul,h,mul_zero]

theorem Hush.sum {f : X3 → KS2 → K} (h : ∀ i, Hush (f i)) :
    Hush (fun n => ∑ i, f i n) := by
  unfold Hush mean at *
  rw [integralZ_sum]
  simp [h]

theorem Hush.by {f g} (h : Hush f) (e : ∀ n, g n = f n) : Hush g := funext e ▸ h

theorem hush_torque (h : RegularZ p f kTube) (hp : 0 ≤ p) (m : r ∈ radiusSet) (t i j) :
    Hush (fun n => n.val i * op j f (point t r n) - n.val j * op i f (point t r n)) := by
  rw [Hush,mean,integralZ_sub,sub_eq_zero]
  exact torque h hp m t i j

/-! ## Dipole

Write J for the mixed source of the stationary problem (including
a power of z), v for the shift one-form of the compact metric
variation, F = dv spatially. We have an equation (divergence of F
plus a radial hook into F, with coefficients, gives J).

Then the angular momentum component

  mean (nᵢ Jⱼ − nⱼ Jᵢ)

has an exact radial primitive, the mean of `edge`:

  −A Fᵢⱼ − C (nᵢ vⱼ − nⱼ vᵢ).

This follows by elementary angular identities; `hush_div`,
`hush_force`, `hush_hook` express zero means. In particular
`hush_div` takes advantage of closedness to replace divergence
by radial derivative in this component.

Thus the radial integral of the component reads precisely the
central curl divided by eight.
-/

namespace Pole

abbrev Vector := X3 → KV 4 → K
abbrev Tensor := X3 → Vector

def A (r : K) := (1-r^4) * (1/8)
def B (r : K) := (5-r^2) * (1/4)
def C (r : K) := r * (5+r^2) * (1/4)
def Cd (r : K) := (5+3*r^2) * (1/4)

def div (F : Tensor) (i : X3) (y : KV 4) := ∑ k, op k (F i k) y
def hook (F : Tensor) (n : KS2) (i : X3) (y : KV 4) := ∑ k, n.val k * F i k y
def axial (v : Vector) (i j) (n : KS2) (y : KV 4) := n.val i * v j y - n.val j * v i y
def line (v : Vector) (n : KS2) : Vector := fun i y => dir (v i) y n.val

structure Dipole (p : ℝ) (J v : Vector) (F : Tensor) : Prop where
  cost : 0 ≤ p
  src (i) : RegularZ p (J i) kTube
  shift (i) : RegularZ p (v i) kTube
  curl (i j) : RegularZ p (F i j) kTube
  exact_f (i j y) : F i j y = op i (v j) y - op j (v i) y
  closed (y : _) (d : y ∈ kTube) (i j k) :
    op i (F j k) y - op j (F i k) y = -op k (F i j) y
  wall (t n i) : v i (point t 1 n) = 0
  equation {r : K} (m : r ∈ Set.Ioo 0 1) (t n i) :
    J i (point t r n) = A r * div F i (point t r n) + B r * r * hook F n i (point t r n)

variable {J v : Vector} {F : Tensor}
namespace Dipole
variable (d : Dipole p J v F)
include d

theorem hush_div (m : r ∈ radiusSet) (t i j) :
    Hush (fun n =>
      let y := point t r n
      axial (div F) i j n y + dir (F i j) y n.val) := by
  refine (Hush.sum fun k => (hush_torque (d.curl j k) d.cost m t i k).sub
    (hush_torque (d.curl i k) d.cost m t j k)).by ?_
  intro n
  have b := point_mem m t n
  dsimp only
  rw [axial,div,div,Finset.mul_sum,Finset.mul_sum,dir_sum (room (d.curl _ _) b),
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  linear_combination n.val k * d.closed _ b i j k

theorem hush_force (m : r ∈ radiusSet) (t i j) :
    Hush (fun n =>
      let y := point t r n
      r * F i j y - 2 * axial v i j n y - r * axial (line v n) i j n y) := by
  refine (Hush.sub (radial_force (d.shift j) d.cost m t i)
    (radial_force (d.shift i) d.cost m t j)).by ?_
  intro n
  dsimp only [axial,line]
  rw [d.exact_f]
  ring

theorem hush_hook (m : r ∈ radiusSet) (t i j) :
    Hush (fun n =>
      let y := point t r n
      r * axial (hook F n) i j n y + r * axial (line v n) i j n y + axial v i j n y) := by
  refine (Hush.sum fun k => hush_torque
    ((RegularZ.id'.apply k.succ).mul (d.shift k)) d.cost m t i j).by ?_
  intro n
  let y := point t r n
  have e k := room (d.shift k) (point_mem m t n)
  dsimp only [axial,hook,line]
  rw [dir_sum (e j),dir_sum (e i)]
  have split (k) : v k y = ∑ l, if k=l then v l y else 0 := by simp
  rw [split j,split i]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [weighted_op (e _),weighted_op (e _),polar_coord,d.exact_f,d.exact_f]
  dsimp only [y]
  ring

def edge (v : Vector) (F : Tensor) (t : K) (i j) (r : K) (n) :=
  let y := point t r n;
  -(A r * F i j y) - C r * axial v i j n y

theorem edge_reg (t i j) :
    RegularZ p (Function.uncurry (edge v F t i j)) (radiusSet ×ˢ Set.univ) := by
  have n := reg_direction d.cost radiusSet
  exact (((((RegularZ.const _).sub (RegularZ.id'.fst.pow 4)).mul (.const _)).mul
    (rings (d.curl _ _) d.cost t)).neg).sub
    (((RegularZ.id'.fst.mul ((RegularZ.const _).add (RegularZ.id'.fst.pow 2))).mul
      (.const _)).mul
        (((n.apply i).mul (rings (d.shift _) d.cost t)).sub
          ((n.apply j).mul (rings (d.shift _) d.cost t))))

theorem d_edge (m : r ∈ radiusSet) (t i j n) :
    difZ (fun s => edge v F t i j s n) r 1 =
      let y := point t r n;
      -(-r^3/2 * F i j y + A r * dir (F i j) y n.val) -
      (Cd r * axial v i j n y + C r * axial (line v n) i j n y) := by
  have z : HasDifZ (fun s => s) r 1 1 := .id
  have a : HasDifZ A r 1 (-r^3/2) := by
    convert ((HasDifZ.const 1).sub (z.pow 4)).mul (.const (1/8)) using 1 <;> try rfl
    ring
  have c : HasDifZ C r 1 (Cd r) := by
    convert (z.mul ((HasDifZ.const 5).add (z.pow 2))).mul (.const (1/4)) using 1 <;> try rfl
    unfold Cd
    ring
  exact (((a.mul (d_radius (d.curl i j) m t n)).neg).sub (c.mul
    (((d_radius (d.shift j) m t n).const_smul (n.val i)).sub
      ((d_radius (d.shift i) m t n).const_smul (n.val j))))).difZ

theorem mean_eq (w : r ∈ Set.Ioo 0 1) (t i j) :
    mean (fun n => difZ (fun s => edge v F t i j s n) r 1) =
      mean (fun n => axial J i j n (point t r n)) := by
  have m := Set.Ioo_subset_Icc_self w
  rw [← sub_eq_zero,mean,mean, ← integralZ_sub]
  refine ((((d.hush_force m t i j).scale (r^2/2)).sub
    ((d.hush_div m t i j).scale (A r))).sub ((d.hush_hook m t i j).scale (B r))).by ?_
  intro n
  rw [d.d_edge m]
  have e :
      axial J i j n (point t r n) =
      A r * axial (div F) i j n (point t r n) + B r * r * axial (hook F n) i j n (point t r n) := by
    rw [axial,d.equation w,d.equation w,axial,axial]
    ring
  rw [e]
  dsimp only [C,Cd,B]
  ring

/-- Center curl from an axial integral. -/
theorem center (t i j) :
    (∫ᶻ r in (0:K)..1, mean (fun n => axial J i j n (point t r n))) =
      (1/8) * F i j (ktx t 0) := by
  refine (mean_primitive zero_le_one (d.edge_reg t i j) ?_ (fun _ w => d.mean_eq w t i j)).trans ?_
  · have n := reg_direction d.cost radiusSet
    exact LiftsOn.integralZ_finite
      (((n.apply i).mul (rings (d.src j) d.cost t)).sub
        ((n.apply j).mul (rings (d.src i) d.cost t))).liftsOn
  · have e : edge v F t i j 1 = fun _ => 0 := by
      ext n; simp [edge, axial, A, d.wall]
    have z : edge v F t i j 0 = fun _ => -((1/8) * F i j (ktx t 0)) := by
      ext n; simp [edge,A,C,point]
    rw [e,z,mean,mean,integralZ_zero,integralZ_const,kProb_mass,one_smul,zero_sub,neg_neg]

end Dipole

/-! ## Why the mixed equation holds

We only need the interior. Use compact Ricci for the stationary pair;
this simplifies background calculation compared with the physical metric.
-/

open Ext.EE.Spot
variable [EE.Theory]

section Trace
open scoped DualNumber
open Ext.EE (duo duoV duoM)

variable {g j : Disk K K}

attribute [local instance] Raw.dualRing Raw.dualAlg

theorem conform_mixed (Z : KV 4 → K)
    (hg : IsMetricAt g y) (hj : IsSymmAt j y)
    (hz : (ddz K Z y).IsSymm)
    (z0 : ddz K Z y 0 0 = 0)
    (c0 : ∀ k, christ g y k 0 0 = 0)
    (g0 : g y 0 0 ≠ 0)
    (r0 : ricci g y 0 0 = 0)
    (vac : WAction.N Z g y = 0) (i l) (off : g y i l = 0) :
    dN Z g j y i l = Z y ^ 2 * linRicci g j y i l -
      2 * Z y * ∑ k, linChrist g j y k i l * D k Z y := by
  let μ : K[ε] := (Raw.tangent (data Z 0 g y) (wjet Z j y)).2.2
  have b : (duoM (ddz K Z y) 0).IsSymm := Matrix.IsSymm.ext fun m n => by
    simp only [EE.duoM_apply, Matrix.zero_apply]
    rw [hz.apply]
  have e := OnRing.N_jet (duo (Z y) 0) μ _ (Fintype.card_fin _)
    (dz:=duoV (dz K Z y) 0) b (hg.jet.duo hj.jet)
  rw [EE.inv_duoM hg.jet.isUnit_det, EE.ricci_duo,EE.christ_duo] at e
  have w := Raw.weight_duo (Z y) (dz K Z y) (ddz K Z y) (jet g y) (jet j y)
  dsimp only [Raw.duoJ,jet] at w
  rw [w] at e
  change Raw.T .ric (Raw.tangent (data Z 0 g y) (wjet Z j y)) = _ at e
  rw [Raw.T_tangent] at e
  have eqn : ∃ s : K[ε], ∀ p q, duo (WAction.N Z g y p q) (dN Z g j y p q) =
      duo (Z y) 0 ^ 2 * duo (ricci g y p q) (linRicci g j y p q) +
      2 * duo (Z y) 0 *
        (duo (ddz K Z y p q) 0 -
          ∑ k, duo (christ g y k p q) (linChrist g j y k p q) * duo (D k Z y) 0) +
      s * duo (g y p q) (j y p q) :=
    ⟨_,fun p q => congrFun (congrFun e p) q⟩
  obtain ⟨s,hs⟩ := eqn
  simp_rw [EE.duo_mul,EE.sum_duo] at hs
  have a := congrArg TrivSqZeroExt.fst (hs 0 0)
  have d := congrArg TrivSqZeroExt.snd (hs i l)
  simp [vac,r0,z0,c0] at a
  have zf : s.fst = 0 := a.resolve_right g0
  have two : (2:K[ε]) = duo 2 0 := by
    rw [show (2:K[ε]) = 1+1 by ring,EE.one_duo, EE.duo_add, one_add_one_eq_two,zero_add]
  simpa [two,off,zf,sub_eq_add_neg] using d

end Trace

variable [FG.Theory]

theorem metric (y) : IsMetricAt kBg y := Hyp.isMetric_g _

abbrev Λ := lam
def L (y : KV 4) (i) := D i Λ y / Λ y
def gain (y : KV 4) := (Λ y)⁻¹ ^ 2 * (1/2)

theorem lambda_z : Λ = fun y => z y + 1 := by
  ext y; exact (sub_add_cancel _ _).symm

theorem nz (y) : Λ y ≠ 0 := factor_ne _

theorem nice_lambda (y) : nice Λ y := by
  rw [lambda_z]
  exact .add (Collar.nice_z _) (nice_const _)

theorem d_lambda (y i) : D i Λ y = Hyp.v y i := by
  rw [lambda_z, D_add (Collar.nice_z _) (nice_const _),D_const, add_zero,Hyp.D_z]

theorem d_L (y i) : D i Λ y = L y i * Λ y :=
  (div_mul_cancel₀ _ (nz y)).symm

@[simp] theorem L_time (y) : L y 0 = 0 := by
  rw [L,d_lambda]; exact zero_div _

theorem nice_gain (y) : nice gain y :=
  .mul (.pow (.inv (nice_lambda _) (nz y)) _) (nice_const _)

theorem d_gain (y i) : D i gain y = -2*L y i*gain y := by
  have a := (nice_lambda _).inv (nz y)
  unfold gain
  rw [D_mul (a.pow _) (nice_const _),D_const,D_pow a,D_inv (nice_lambda _) (nz y), d_L]
  have := nz y
  norm_num
  field_simp

theorem bg_inv (y) : (kBg y)⁻¹ =
    Matrix.diagonal fun i => if i=0 then -1 else (Λ y)⁻¹ ^ 2 := g_inv _

theorem bg_dm (y i j k) :
    dm kBg y i j k =
      if j = k ∧ j ≠ 0 then 2 * Λ y ^ 2 * L y i else 0 := by
  change D i (fun y => Matrix.diagonal (fun j => if j=0 then (-1:K) else Λ y^2) j k) y = _
  rcases eq_or_ne j k with rfl|h
  · by_cases b : j=0
    · simp [b,D_const]
    simp [b]
    rw [D_pow (nice_lambda y),d_L]
    norm_num; ring
  · simp [D_const,h]

@[simp] theorem bg_static (y i j) : dm kBg y 0 i j = 0 := by simp [bg_dm]
@[simp] theorem bg_fixed (y i j) : dm kBg y i 0 j = 0 := by simp [bg_dm]
@[simp] theorem bg_fixed' (y i j) : dm kBg y i j 0 = 0 := by simp [bg_dm]

theorem bg_christ (y) (u : M4 K) (i j) :
    EE.christ u (dm kBg y) i 0 j = 0 := by simp [EE.christ]

@[simp] theorem empty_time (y i j) : christ kBg y i 0 j = 0 := bg_christ ..

@[simp] theorem empty_down (y i j) : christ kBg y i j 0 = 0 := by
  simp [christ,EE.christ]
@[simp] theorem empty_up (y i j) : christ kBg y 0 i j = 0 := Hyp.christ_g_time ..

theorem space_christ (y) (i : X3) (dg : X4 → M4 K) (j k) :
    EE.christ (kBg y)⁻¹ dg i.succ j k =
      gain y * (dg j k i.succ + dg k j i.succ - dg i.succ j k) := by
  rw [EE.christ,bg_inv]
  simp [Matrix.diagonal_apply,EE.half,gain]
  ring

theorem empty_space (y) (i j k : X3) :
    christ kBg y i.succ j.succ k.succ =
      (if k=i then L y j.succ else 0) + (if j=i then L y k.succ else 0) -
        (if j=k then L y i.succ else 0) := by
  have e b : gain y * (2*Λ y^2 * b) = b := by
    unfold gain; have := nz y; field_simp
  simp [christ,space_christ,bg_dm,mul_sub,mul_add,e]

def wind (j : Disk K K) : Vector := fun i y => j y 0 i.succ
def shear (j : Disk K K) : Tensor := fun i k y => op i (wind j k) y - op k (wind j i) y

variable {j : Disk K K}

theorem shear_skew (j y i k) : shear j k i y = -shear j i k y := (neg_sub ..).symm

@[simp] theorem shear_diag (j y i) : shear j i i y = 0 := sub_self _

theorem shear_closed (hj : niceM j y) (i a b) :
    op i (shear j a b) y - op a (shear j i b) y = -op b (shear j i a) y := by
  have h k : nice (wind j k) y := hj ..
  change D i.succ (fun x => D a.succ (wind j b) x - D b.succ (wind j a) x) y -
    D a.succ (fun x => D i.succ (wind j b) x - D b.succ (wind j i) x) y =
    -D b.succ (fun x => D i.succ (wind j a) x - D a.succ (wind j i) x) y
  rw [D_sub ((h b).diff _) ((h a).diff _),D_sub ((h b).diff _) ((h i).diff _),
    D_sub ((h a).diff _) ((h i).diff _)]
  rw [D_comm (h b), D_comm (h a), D_comm (h i)]
  ring

theorem nice_shear (hj : niceM j y) (i a) : nice (shear j i a) y :=
  .sub ((hj 0 a.succ).diff _) ((hj 0 i.succ).diff _)

theorem mixed (y j) (i k : X3) :
    linChrist kBg j y k.succ 0 i.succ =
      gain y * (dm j y 0 i.succ k.succ + shear j i k y) := by
  rw [linChrist,EE.linChrist]
  simp only [Pi.add_apply, bg_christ, add_zero,space_christ,add_sub_assoc]
  rfl

structure Still (j : Disk K K) (y : KV 4) : Prop where
  symm : IsSymmAt j y
  stop : ∀ᶠ x in hood y, dm j x 0 = 0

namespace Still
variable (hj : Still j y)
include hj

theorem at_zero : dm j y 0 = 0 := by have t := hood_self hj.stop; exact t

omit hj in
theorem dd_static {g : Disk K K} (hg : niceM g y) (m : ∀ᶠ x in hood y, dm g x 0 = 0) :
    ddm g y 0 = 0 := by
  ext i a b
  change D 0 (D i (fun x => g x a b)) y = 0
  rw [D_comm (hg a b), D_congr ((hg a b).diff 0) (g:=fun _ => 0)
    (m.mono fun x e => congrFun (congrFun e a) b),D_const]

theorem linD_static (a b c) : linDChrist kBg j y 0 a b c = 0 := by
  have m x : dm kBg x 0 = 0 := Matrix.ext fun _ _ => bg_static ..
  rw [linDChrist,EE.linDChrist,
    dd_static (metric y).nice (.of_forall m),
    dd_static hj.symm.nice hj.stop,m,hj.at_zero]
  simp [EE.linChrist, EE.christ, EE.linRaise, EE.linInv, EE.raise]

theorem form (a i : X3) :
    linChrist kBg j y a.succ 0 i.succ = gain y * shear j i a y := by
  rw [mixed,hj.at_zero,Matrix.zero_apply,zero_add]

theorem d_form (l a i : X3) :
    linDChrist kBg j y l.succ a.succ 0 i.succ =
      gain y * (op l (shear j i a) y - 2*L y l.succ * shear j i a y) := by
  have m := metric y
  rw [← m.D_linChrist hj.symm.nice, D_congr (m.nice_linChrist hj.symm.nice ..)
    (g:=fun x => gain x * shear j i a x) (hj.stop.mono fun x e => by
      dsimp only
      rw [mixed,e,Matrix.zero_apply,zero_add]),
      D_mul (nice_gain _) (nice_shear hj.symm.nice ..),d_gain]
  change _ = _ * (D l.succ (shear j i a) y - _)
  ring

theorem curve (l i : X4) :
    linRiemannUp kBg j y l i l 0 =
      linDChrist kBg j y l l 0 i -
      (∑ k, linChrist kBg j y l 0 k * christ kBg y k l i) +
      (∑ k, christ kBg y l l k * linChrist kBg j y k 0 i) := by
  change EE.curl (linDChrist kBg j y) l i l 0 +
    EE.wedge (linChrist kBg j y) (christ kBg y) _ _ _ _ +
    EE.wedge (christ kBg y) (linChrist kBg j y) _ _ _ _ = _
  simp [EE.curl,hj.linD_static,EE.wedge,sub_eq_add_neg]

theorem cv_zero (i) : linRiemannUp kBg j y 0 i 0 0 = 0 := by
  simp [hj.curve,hj.linD_static]

def S (j : Disk K K) (y : KV 4) (i) := ∑ k, L y k.succ * shear j i k y

theorem trace_term (a i : X3) :
    (∑ k, christ kBg y a.succ a.succ k * linChrist kBg j y k 0 i.succ) =
      gain y * S j y i := by
  rw [Fin.sum_univ_succ,empty_down,zero_mul,zero_add,S,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [empty_space,hj.form,ite_eq_left rfl]
  simp only [eq_comm (a:=a) (b:=k)]
  ring

theorem cross_term (a i : X3) :
    (∑ k, linChrist kBg j y a.succ 0 k * christ kBg y k a.succ i.succ) =
      gain y * (L y a.succ * shear j i a y + if a=i then S j y a else 0) := by
  rw [Fin.sum_univ_succ,empty_up,mul_zero,zero_add]
  simp_rw [hj.form,empty_space,mul_assoc,← Finset.mul_sum]
  congr 1
  simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp
  rw [show (∑ x, shear j x a y * L y x.succ) = -S j y a by
        rw [S,← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [shear_skew]; ring]
  split <;> ring

theorem curl_law (i : X3) :
    linRicci kBg j y i.succ 0 = gain y * (div (shear j) i y - S j y i) := by
  change ∑ a, linRiemannUp kBg j y a i.succ a 0 = _
  rw [Fin.sum_univ_succ,hj.cv_zero,zero_add]
  simp_rw [hj.curve,hj.trace_term,hj.cross_term,hj.d_form,mul_assoc]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  simp
  unfold div S
  ring

omit hj in
theorem dz_L (y i) : D i z y = L y i * Λ y := by rw [← d_L,d_lambda,Hyp.D_z]

theorem source (i : X3) :
    dN z kBg j y i.succ 0 =
      z y * (z y * gain y * div (shear j) i y - (z y + 2*Λ y) * gain y * S j y i) := by
  have q :
      (∑ k, linChrist kBg j y k i.succ 0 * D k z y) =
        Λ y * gain y * S j y i := by
    rw [Fin.sum_univ_succ,dz_L,L_time,zero_mul,mul_zero,zero_add,S,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show linChrist kBg j y k.succ i.succ 0 = linChrist kBg j y k.succ 0 i.succ from
          EE.linChrist_symm _ (metric y).jet.d_symm _ hj.symm.jet.d_symm ..,
        hj.form,dz_L]
    ring
  rw [conform_mixed _ (metric y) hj.symm,hj.curl_law,q]
  · ring
  · exact Matrix.IsSymm.ext fun a b => D_comm (Collar.nice_z y) _ _
  · change D 0 (D 0 z) y = 0
    rw [show (D 0 z : KV 4 → K) = fun _ => 0 by
          ext; rw [dz_L,L_time,zero_mul], D_const]
  · exact fun _ => empty_time ..
  · simp [kBg]
  · rw [show kBg = Collar.g by rfl,Hyp.ricci_g]; simp [Hyp.h,Collar.g]
  · exact FG.Theory.N_base (E:=K) y
  · simp [kBg]

end Still

theorem lambda_point (t r n) : Λ (point t r n) = 2/(1+r^2) := by
  unfold Λ lam Collar.factor
  rw [show tail (point t r n) = r • n.val from ksp_ktx _ _, ← krad_sq, krad_smul,KSph.krad_val,mul_one,sq_abs]

theorem z_point (t r n) : z (point t r n) = 2/(1+r^2) - 1 :=
  congrArg (· - 1) (lambda_point ..)

theorem z_pos (m : r ∈ Set.Ioo 0 1) (t n) : 0 < z (point t r n) := by
  rw [z_point, sub_pos,lt_div_iff₀ (by positivity)]
  nlinarith [m.1,m.2]

theorem L_space (y : KV 4) (i : X3) : L y i.succ = -Λ y * y i.succ := by
  rw [L,d_lambda]
  change ((-Λ y ^ 2) * y i.succ) / Λ y = _
  have := nz y; field_simp

theorem source_point (t r n) (h : Still j (point t r n)) (i : X3) :
    dN z kBg j (point t r n) i.succ 0 =
      z (point t r n) * (A r * div (shear j) i (point t r n) +
        B r * r * hook (shear j) n i (point t r n)) := by
  have a : Still.S j (point t r n) i =
      -Λ (point t r n) * r * hook (shear j) n i (point t r n) := by
    rw [Still.S,hook,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [L_space,polar_coord]
    ring
  rw [h.source,a]
  congr 1
  rw [gain,A,B,z_point,lambda_point]
  field_simp
  ring

/-! ## Zero temporal mode -/

abbrev loop := boxZ (-K.pi) K.pi
abbrev sweep {E} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
    (f : KV 4 → E) (y) :=
  ∫ᶻ t, f (y + slide t) ∂loop

theorem sweep_batch {E R} [Reps E R] [Arcs E] {f : KV 4 → E}
    (h : RegularZ p f kTube) :
    Batch p loop.set kTube (fun t y => f (y + slide t)) := by
  have a (t : K) (x : KV 4) : Set.MapsTo (· + slide t) (kBall p x) (kBall p (x + slide t)) :=
    fun y e => by
      change High p (_ - _)
      rwa [add_sub_add_right_eq_sub]
  constructor
  · exact fun _ _ => h.comp (RegularZ.id'.add (.const _)) (fun _ d => slide_tube d _)
      fun x _ => a _ x
  · exact h.lifts.comp (.add (.snd .id) (lifts_ktx (.fst .id) (.const _))) fun _ m =>
      let ⟨_,d,e⟩ := m.2; ⟨_,slide_tube d _,a _ _ e⟩

theorem d_sweep (h : RegularZ p f kTube) (d : y ∈ kTube) (i) :
    D i (sweep f) y = sweep (D i f) y := by
  change difZ _ _ _ = _
  rw [sweep, (sweep_batch h).commute d]
  exact integralZ_congr fun t _ => difZ_congr_line (.of_forall fun _ => by
    simp only [add_right_comm y _ (slide t)])

theorem reg_D (h : RegularZ p f kTube) (i) : RegularZ p (D i f) kTube :=
  h.difZ_self (.const _)

/-- FTC and periodicity show the temporal average is stationary. -/
theorem stop (h : RegularZ p f kTube) (d : y ∈ kTube)
    (e : f (y + slide K.pi) = f (y + slide (-K.pi))) :
    D 0 (sweep f) y = 0 := by
  rw [d_sweep h d]
  have l {g : KV 4 → K} (a : RegularZ p g kTube) :
      Lifts (fun t => g (y + slide t)) :=
    a.liftsOn.comp (.add (.const _) (lifts_ktx .id (.const _))) (fun _ _ => slide_tube d _)
  rw [sweep,loop,integralZ_eq_sub ((l h).restrict _) ((l (reg_D h 0)).restrict _), e,sub_self]
  intro x _
  have b : HasDifZ (fun t => y + slide t) x 1 (Pi.single 0 1) := by
    nth_rw 1 [show (Pi.single 0 1 : KV 4) = 0 + ktx 1 0 from by
      ext i; cases i using Fin.cases <;> simp]
    exact .add (.const _) (d_ktx .id (.const _))
  exact b.comp (room h (slide_tube d _))

variable [FluxTheory] [TT.KTheory] [Diamond.ZoomAPI] [InstallTheory] [WallMotionTheory]
  [DiracTheory] [WAction.Theory] [Ward.KStripTheory]

theorem dd_sweep (h : RegularZ p f kTube) (d : y ∈ kTube) (m : z y ≠ 0) (i l) :
    D i (D l (sweep f)) y = sweep (D i (D l f)) y :=
  (show D i (D l (sweep f)) y = D i (sweep (D l f)) y from
    difZ_congr ((hood_tube d m).mono fun _ d => d_sweep h d l) _).trans
    (d_sweep (reg_D h l) d i)

theorem integral_entry {α : Type} (μ : MeasureZ α) (g : α → M4 K) (i j) :
    integralZ μ g i j = (∫ᶻ x, g x i j ∂μ) := by
  exact map_integralZ μ g (Matrix.entryLinearMap K K i j)
theorem entry_sweep (j : Disk K K) (y a b) :
    sweep j y a b = sweep (fun x => j x a b) y := by
  exact integral_entry ..

theorem sweep_jet (h : RegularZ p j kTube) (d : y ∈ kTube) (m : z y ≠ 0) :
    jet (sweep j) y = sweep (jet j) y := by
  change jet (sweep j) _ = ∫ᶻ t, jet j (y + slide t) ∂loop
  simp only [jet,integralZ_pair]
  exact Prod.ext rfl (Prod.ext (by
    dsimp only
    ext i a b
    rw [integralZ_apply,integral_entry]
    change D i (fun x => sweep j x a b) y = _
    simp_rw [entry_sweep]
    exact d_sweep (h.entry _ _) d i)
    (by
      dsimp only
      ext i l a b
      rw [integralZ_apply,integralZ_apply,integral_entry]
      change D i (D l (fun x => sweep j x a b)) y = _
      simp_rw [entry_sweep]
      exact dd_sweep (h.entry _ _) d m i l))

def Constant {E : Type} (g : KV 4 → E) := ∀ y t, g (y + slide t) = g y

theorem Constant.partial (h : Constant f) (i) : Constant (D i f) :=
  fun _ _ => difZ_congr_line (.of_forall fun _ => by rw [add_right_comm,h])

theorem constant_sp : Constant ksp := fun _ _ => by rw [ksp_add,show ksp (slide _) = 0 from ksp_ktx _ _,add_zero]

theorem constant_z : Constant z :=
  fun _ _ => congrArg (fun x => Collar.factor x - 1) (constant_sp ..)

theorem constant_d : Constant (dz K z) :=
  fun _ _ => funext fun i => constant_z.partial i _ _

theorem constant_dd : Constant (ddz K z) :=
  fun _ _ => Matrix.ext fun i j => (constant_z.partial j).partial i _ _

theorem constant_bg : Constant kBg :=
  fun _ _ => congrArg (fun x => Matrix.diagonal (fun i : X4 =>
    if i=0 then (-1:K) else Collar.factor x ^ 2)) (constant_sp ..)

theorem constant_jet : Constant (jet kBg) := by
  intro y t
  have h a b : Constant (fun x => kBg x a b) := fun _ _ => by dsimp only; rw [constant_bg]
  exact Prod.ext (constant_bg ..) (Prod.ext
    (funext fun i => Matrix.ext fun a b => (h a b).partial i _ _)
    (funext fun i => funext fun j => Matrix.ext fun a b => ((h a b).partial j).partial i _ _))

theorem constant_data : Constant (data z 0 kBg) := by
  intro y t
  rw [data,data,wjet,wjet,constant_z,constant_bg,constant_d,constant_dd,constant_jet]
  rfl

theorem sweep_N (h : RegularZ p j kTube) (d : y ∈ kTube) (m : z y ≠ 0) :
    dN z kBg (sweep j) y = sweep (dN z kBg j) y := by
  unfold dN dT wjet
  rw [sweep_jet h d m]
  let q : Raw.MJ X4 K →ₗ[K] M4 K :=
    (IsLinearMap.mk' _ (Raw.dT_linear .ric (data z 0 kBg y))).comp
      (IsLinearMap.mk' _ (Raw.weight_linear (z y) (dz K z y) (ddz K z y)))
  refine (map_integralZ loop (fun t => jet j (y + slide t)) q).trans ?_
  refine integralZ_congr fun t _ => ?_
  dsimp only
  rw [constant_data,constant_z,constant_d,constant_dd]
  rfl

def current (H : Disk K K) : Vector :=
  fun i y => z y ^ 3 * H y 0 i.succ

theorem mirror_mix (y a) (i : X3) :
    mirrorRic y a i.succ 0 = a i.succ 0 := by
  have w : kBg y i.succ 0 = 0 := by simp [kBg]
  simp [mirrorRic,EE.rev,w]

structure Buoy (p : ℝ) (j H : Disk K K) : Prop extends FedBy j H where
  cost : 0 ≤ p
  reg : RegularZ p j kTube
  reg_src : RegularZ p H kTube

variable {H : Disk K K}

theorem buoy (h : FedBy j H) : ∃ p, Buoy p j H := by
  obtain ⟨p,a⟩ := h.normal.smooth
  obtain ⟨q,b⟩ := h.source.smooth
  exact ⟨max 0 (max p q), h, le_max_left ..,
    a.weaken (le_max_of_le_right (le_max_left ..)),
    b.weaken (le_max_of_le_right (le_max_right ..))⟩

theorem line_add (t u x) : ktx t x + slide u = ktx (t+u) x := by
  change ktx _ _ + ktx _ _ = _
  rw [← ktx_add,add_zero]

namespace Buoy

variable (a : Buoy p j H)
include a

theorem driven (d : y ∈ kTube) (i : X3) :
    dN z kBg j y i.succ 0 = z y * current H i y := by
  rw [← mirror_mix y (dN z kBg j y),← ric_d y (a.normal.symm _ d),a.eqn y d,
    Matrix.smul_apply,smul_eq_mul,current,(a.source.symm _ d).apply]
  ring

theorem regular : RegularZ p (sweep j) kTube := (sweep_batch a.reg).integrate

theorem nice (d : y ∈ kTube) : niceM (sweep j) y :=
  fun i k => room (a.regular.entry i k) d

theorem stagnant (d : y ∈ kTube) : dm (sweep j) y 0 = 0 := by
  have e : j (y + slide K.pi) = j (y + slide (-K.pi)) := by
    have b := a.normal.period (y 0 + -K.pi) (ksp y) d 1 .one
    rw [show y 0 + -K.pi + 2*K.pi*1 = y 0 + K.pi by ring, ← line_add, ← line_add, ktx_ksp] at b
    exact b
  ext i k
  change D 0 (fun x => sweep j x i k) y = 0
  simp_rw [entry_sweep]
  exact stop (a.reg.entry _ _) d (congrFun (congrFun e i) k)

theorem still (d : y ∈ kTube) (m : z y ≠ 0) : Still (sweep j) y where
  symm := ⟨a.nice d, (hood_tube d m).mono fun x t => Matrix.IsSymm.ext fun i k => by
    rw [entry_sweep,entry_sweep]
    exact integralZ_congr fun r _ => (a.normal.symm _ (slide_tube t r)).apply ..⟩
  stop := (hood_tube d m).mono fun _ q => a.stagnant q

theorem current_reg (i) : RegularZ p (current H i) kTube := by
  have l := (Road.deck_id a.cost).boundary.mono (show kTube ⊆ deck from subset_kThick)
  exact (l.pow 3).mul (a.reg_src.entry 0 i.succ)

theorem wall (t) (n : KS2) : j (ktx t n.val) = 0 := by
  have u : n.val ⬝ᵥ n.val = 1 := by rw [← krad_sq,KSph.krad_val,one_pow]
  have e := (a.normal.quiet t n).vanish u
    (fun i k => room (a.reg.entry _ _) (wall_tube t u)) 0 (by decide)
  ext i k
  have s := congrFun (congrFun e i) k
  rwa [FG.rayCoefM,Matrix.of_apply,FG.rayCoef,coeff_zero,FG.pt_zero] at s

theorem dipole : Dipole p (fun i => sweep (current H i)) (wind (sweep j)) (shear (sweep j)) where
  cost := a.cost
  src _ := (sweep_batch (a.current_reg _)).integrate
  shift _ := a.regular.entry _ _
  curl _ _ := (reg_D (a.regular.entry _ _) _).sub (reg_D (a.regular.entry _ _) _)
  exact_f _ _ _ := rfl
  closed _ d := shear_closed (a.nice d)
  wall t n i := by
    simp [wind,point,entry_sweep]
    simp [sweep,line_add,a.wall,integralZ_zero]
  equation m t n i := by
    have d := point_mem (Set.Ioo_subset_Icc_self m) t n
    have z₀ := (z_pos m t n).ne'
    apply mul_left_cancel₀ z₀
    rw [← source_point _ _ _ (a.still d z₀), sweep_N a.reg d z₀, entry_sweep]
    unfold sweep
    rw [← integralZ_const_mul]
    refine integralZ_congr fun _ _ => ?_
    dsimp only
    rw [a.driven (slide_tube d _),constant_z]

omit a in
theorem center_tube (t) : slide t ∈ kTube := by
  change ksp (ktx _ _) ⬝ᵥ ksp (ktx _ _) ≤ 1
  simp

omit a in
@[simp] theorem center_z (t) : z (slide t) = 1 := by
  change Collar.factor (ksp (ktx _ _)) - 1 = _
  rw [ksp_ktx, Collar.factor,dotProduct_zero]
  norm_num

omit a in
theorem center_dz (t i) : D i z (slide t) = 0 := by
  rw [Still.dz_L]
  cases i using Fin.cases
  · simp
  · rw [L_space]
    simp [show slide t = ktx t 0 by rfl]

omit a in
theorem phys_center (g : Disk K K) (t) : phys z g (slide t) = g (slide t) := by
  simp [phys]

omit a in
theorem phys_deriv {g : Disk K K} (h : niceM g (slide t)) :
    dm (phys z g) (slide t) = dm g (slide t) := by
  ext i b c
  change D i (fun x => (z x ^ 2)⁻¹ * g x b c) (slide t) = _
  have n : z (slide t) ^ 2 ≠ 0 := by simp
  have l := Collar.nice_z (slide t)
  rw [D_mul ((l.pow _).inv n) (h b c), D_inv (l.pow _) n, D_pow l,center_z,center_dz]
  simp; rfl

abbrev glyph (j : Disk K K) (t : K) :=
  linChrist (phys z kBg) (phys z j) (slide t)

theorem center_connection (t) (i k : X3) :
    glyph j t k.succ 0 i.succ =
    (1/8) * (dm j (slide t) 0 i.succ k.succ + shear j i k (slide t)) := by
  have h : niceM j (slide t) := fun _ _ => room (a.reg.entry _ _) (center_tube t)
  have e : glyph j t = linChrist kBg j (slide t) := by
    unfold glyph linChrist
    rw [phys_center,phys_center,phys_deriv h,phys_deriv (metric _).nice]
  rw [e,mixed,gain,lambda_z]
  norm_num

theorem center_dm (l i k) :
    (∫ᶻ t, dm j (slide t) l i k ∂loop) = dm (sweep j) (slide 0) l i k := by
  change _ = D l (fun x => sweep j x i k) (slide 0)
  simp_rw [entry_sweep]
  rw [d_sweep (a.reg.entry _ _) (center_tube _),sweep,slide_zero]
  simp_rw [zero_add]; rfl

theorem read_cell (i k : X3) :
    (∫ᶻ t, glyph j t k.succ 0 i.succ ∂loop) =
      ∫ᶻ r in (0:K)..1, mean (fun n =>
        ∫ᶻ t, axial (current H) i k n (point t r n) ∂loop) := by
  simp_rw [a.center_connection]
  rw [integralZ_const_mul,integralZ_add,a.center_dm,a.stagnant (center_tube _),
      Matrix.zero_apply,zero_add]
  change (1/8) * (∫ᶻ t, dm j (slide t) i.succ 0 k.succ -
    dm j (slide t) k.succ 0 i.succ ∂loop) = _
  rw [integralZ_sub,a.center_dm,a.center_dm]
  refine (a.dipole.center 0 i k).symm.trans (integralZ_congr fun r _ =>
    integralZ_congr fun n _ => ?_)
  simp only [axial,sweep,point,line_add,zero_add,
    integralZ_sub,integralZ_const_mul]

abbrev periodScale := (2*K.pi)⁻¹

omit a in
theorem charge (H : Disk K K) (u i k : X3)
    (rule : ∀ x y : KV 3, cross3 x y u = x i * y k - x k * y i) (r t n) :
    let y := point t r n
    z y ^ 3 / (2*K.pi) * cross3 n.val (tail (H y 0)) u =
      periodScale * axial (current H) i k n y := by
  dsimp only [axial,current]
  rw [rule]
  change _ * (_ * H _ 0 k.succ - _ * H _ 0 i.succ) = _
  unfold periodScale
  ring

theorem slot (u i k : X3)
    (rule : ∀ x y : KV 3, cross3 x y u = x i * y k - x k * y i) :
    periodScale * (∫ᶻ t, glyph j t k.succ 0 i.succ ∂loop) =
      poleH H u := by
  rw [a.read_cell,poleH]
  simp_rw [integralZ_apply]
  simp_rw [mean, ← integralZ_const_mul]
  refine integralZ_congr fun r _ => integralZ_congr fun n _ => integralZ_congr fun t _ => ?_
  exact (charge H u i k rule r t n).symm

end Buoy

/-- The precession reading is an axial dipole integral. -/
theorem precession (a : FedBy j H) : linPole j = poleH H := by
  obtain ⟨_,b⟩ := buoy a
  ext i
  rw [linPole, Pi.smul_apply,integralZ_apply]
  fin_cases i
  · exact b.slot 0 1 2 (fun _ _ => rfl)
  · exact b.slot 1 2 0 (fun _ _ => rfl)
  · exact b.slot 2 0 1 (fun _ _ => rfl)

end Pole

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Pulse
