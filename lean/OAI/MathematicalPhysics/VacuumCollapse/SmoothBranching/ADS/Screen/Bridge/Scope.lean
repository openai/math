module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge.Cloud
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.BridgeFrame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Trim
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Item
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Collar.CommonEmptyGeoShiftAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoZoomAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Curvature from local tests

A little library for computing with the optics in ADS screening.

1. Locality, covariance and bounds on the optic readings.
2. Central frame and background identities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
open ZoomCalc Ext Ext.EE.Spot Wave Wave.Lab Echo Filter
open scoped Matrix

section

variable [Zoom]

abbrev Field4 := KV 4 → KMat 4 4
abbrev Four := Fin 4 → Fin 4 → Fin 4 → Fin 4 → K

/-! ## Locality -/

variable {x : KV 4} {g h : Field4} {Λ : K}

theorem spot {A : Type} {f g : KV 4 → A} (e : f =ᶠ[nhdsZ x] g) : f x = g x :=
  mem_of_mem_nhdsZ (S := {y | f y = g y}) e

theorem dm_eq (e : g =ᶠ[nhdsZ x] h) : dm g x = dm h x :=
  funext (fun _ => Matrix.ext (fun i j =>
    difZ_congr (e.mono fun _ t => congrArg (fun m => m i j) t) _))

theorem ddm_eq (e : g =ᶠ[nhdsZ x] h) : ddm g x = ddm h x :=
  funext (fun i => funext fun j => congrFun
    (dm_eq ((eventually_eventually_nhdsZ e).mono fun _ t => congrFun (dm_eq t) j)) i)

theorem christ_eq (e : g =ᶠ[nhdsZ x] h) : christ g x = christ h x := by
  rw [christ, christ, spot e, dm_eq e]

theorem riemann_eq (e : g =ᶠ[nhdsZ x] h) : riemann g x = riemann h x := by
  rw [riemann, riemann, spot e, dm_eq e, ddm_eq e]

theorem ricci_eq (e : g =ᶠ[nhdsZ x] h) : ricci g x = ricci h x := by
  rw [ricci, ricci, spot e, dm_eq e, ddm_eq e]

theorem curv_eq (e : g =ᶠ[nhdsZ x] h) : Optic.curv Λ g x = Optic.curv Λ h x := by
  funext i j k l
  rw [Optic.curv, Optic.curv, spot e, riemann_eq e]

variable {V W : KV 4 → Four}

theorem nabla_eq (e : g =ᶠ[nhdsZ x] h) (w : V =ᶠ[nhdsZ x] W) :
    nablaFour g V x = nablaFour h W x := by
  have d : dFour V x = dFour W x := by
    funext b i j k l
    exact difZ_congr (w.mono fun _ t => congrArg (fun v => v i j k l) t) _
  rw [nablaFour, nablaFour, spot w, d, christ_eq e]

theorem second_eq (e : g =ᶠ[nhdsZ x] h) (w : V =ᶠ[nhdsZ x] W) :
    secondFour g V x = secondFour h W x := by
  funext a b i j k l
  have n : (fun y => nablaFour g V y b) =ᶠ[nhdsZ x] (fun y => nablaFour h W y b) :=
    ((eventually_eventually_nhdsZ e).and (eventually_eventually_nhdsZ w)).mono fun _ t =>
      congrFun (nabla_eq t.1 t.2) b
  rw [secondFour, secondFour, nablaFive, nablaFive, nabla_eq e n, christ_eq e, nabla_eq e w]

theorem hess_eq (e : g =ᶠ[nhdsZ x] h) : Optic.hess Λ g x = Optic.hess Λ h x :=
  second_eq e ((eventually_eventually_nhdsZ e).mono fun _ t => curv_eq t)

theorem nabla_zero : nablaFour g 0 x = 0 := by
  funext b i j k l
  simp only [nablaFour, EE.nablaFour, dFour, Pi.zero_apply, Cal.D_zoom,
    difZ_const, mul_zero, add_zero, Finset.sum_const_zero, sub_zero]

theorem hess_zero (h : Optic.curv Λ g =ᶠ[nhdsZ x] 0) : Optic.hess Λ g x = 0 := by
  rw [Optic.hess, second_eq (EventuallyEq.refl _ g) h]
  funext a b i j k l
  simp only [secondFour, nablaFive, nabla_zero, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, sub_zero]
  rw [show (fun _ : KV 4 => (0 : Four)) = 0 from rfl, nabla_zero]
  rfl

/-! ## Covariance -/

-- Using `Cal.Jac` as standard matrix.

def pulled (f : KV 4 → KV 4) (g : Field4) : Field4 :=
  fun x => (Cal.Jac f x)ᵀ * g (f x) * Cal.Jac f x

theorem pulled_eq (f : KV 4 → KV 4) (g : Field4) : pulled f g = EE.Spot.pull f g := by
  funext x
  rw [pulled, EE.Spot.pull, jac_self]; rfl

theorem curv_kul :
    Optic.curv Λ g x = riemann g x + (Λ/2) • EE.kul (g x) (g x) := by
  funext i j k l
  simp only [Optic.curv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, EE.kul]
  ring

variable [Cal.ZoomTheory] [EE.Theory] {f : KV 4 → KV 4}

theorem curv_pulled (hf : IsChartAt f x) (hg : IsMetricAt g (f x)) :
    Optic.curv Λ (pulled f g) x = EE.pullFour (Cal.Jac f x) (Optic.curv Λ g (f x)) := by
  rw [pulled_eq, curv_kul, hf.riemann_pull hg, curv_kul, EE.pullFour_add, EE.pullFour_smul,
    EE.Spot.pull, EE.kul_pull, jac_self]

theorem hess_pulled (hf : IsChartAt f x) (hg : IsMetricAt g (f x)) :
    Optic.hess Λ (pulled f g) x = EE.pullSix (Cal.Jac f x) (Optic.hess Λ g (f x)) := by
  rw [← jac_self]
  apply hf.secondFour_pull hg
  · exact fun i j k l => (hg.nice_riemann i j k l).add
      ((Cal.nice_const _).mul (((hg.nice _ _).mul (hg.nice _ _)).sub
        ((hg.nice _ _).mul (hg.nice _ _))))
  · rw [pulled_eq]
  · refine (hf.eventually.and
      ((Cal.tendsto_hood hf.nice).eventually hg.eventually)).mono fun _ hy => ?_
    rw [curv_pulled hy.1 hy.2, ← jac_self]

end

section
variable [Zoom]

theorem basis_price {ι : Type} [DecidableEq ι] (i : ι) :
    Price 0 (Pi.single i 1 : ι → K) := by
  intro j
  rw [Pi.single_apply]
  split
  · exact .one
  · exact .zero

theorem exact_num (n : ℕ) [n.AtLeastTwo] : ExactPrice 0 (ofNat(n) : K) := by
  rw [← map_ofNat K.real]
  exact .real Nat.ofNat_pos.ne'

theorem price_num_inv (n : ℕ) [n.AtLeastTwo] : Price 0 ((ofNat(n) : K)⁻¹) := by
  simpa only [neg_zero] using (exact_num n).low.inv

theorem half : (EE.half : K) = 2⁻¹ := by rw [EE.half, map_inv₀, map_ofNat]

/-! ## Curvature bounds -/

variable {X R : Type} [Reps X R]

namespace Bench

variable {p q w : ℝ}

namespace Fee

variable {B : Bench X}

theorem four {f : X → Four} (h : B.Fee p f) (i j k l : Fin 4) :
    B.Fee p (fun x => f x i j k l) :=
  (((h.apply i).apply j).apply k).apply l

theorem mk_four {f : X → Four} (h : ∀ i j k l, B.Fee p (fun x => f x i j k l)) :
    B.Fee p f :=
  .pi (fun i => .pi fun j => .pi fun k => .pi (h i j k))

theorem christ_aux {u : X → KMat 4 4} {d : X → Fin 4 → KMat 4 4}
    (h : B.Fee p u) (k : B.Fee q d) (a b c) :
    B.Fee (p+q) (fun x => EE.christ (u x) (d x) a b c) :=
  (const (by rw [half]; exact price_num_inv 2)).unit_mul
    (sum (fun _ _ => (h.entry _ _).mul
      ((((k.apply _).entry _ _).add ((k.apply _).entry _ _)).sub ((k.apply _).entry _ _))))

variable [ArcTheory] {B : Bench (X × KV 4)}

theorem dm {h : X × KV 4 → KMat 4 4}
    (k : B.Fee p h) (hw : B.Width w) :
    B.Fee (p-w) (fun u => dm (fun y => h (u.1,y)) u.2) :=
  .pi (fun i => matrix (fun j l => (k.entry j l).dif hw (basis_price i)))

theorem jac {f : X × KV 4 → KV 4}
    (h : B.Fee p f) (hw : B.Width w) :
    B.Fee (p-w) (fun u => Cal.Jac (fun y => f (u.1,y)) u.2) :=
  .matrix (fun i j => (h.apply i).dif hw (basis_price j))

end Fee

/-- Local estimate setup for a metric. We don't need symmetry for the
bounds alone. -/
structure Sharp (B : Bench (X × KV 4)) (w : ℝ) (g : X → Field4) : Prop where
  width : B.Width w
  fee : B.Fee 0 (fun u => g u.1 u.2)
  low (u) : u ∈ B.dom → Low 0 (g u.1 u.2).det

theorem Fee.slice [ArcTheory] {Y S A T : Type} [Reps Y S] [AddCommGroup Y]
    [Module K Y] [Prices Y] [Arcs Y] [Cart Y] [AddCommGroup A] [Module K A] [Prices A]
    [Arcs A] [Cart A] [Reps A T]
    {B : Bench (X × Y)} {g : X → Y → A} (h : B.Fee p (fun u => g u.1 u.2))
    (hw : B.Width w) {a x} (hu : (a,x) ∈ B.dom) :
    HolAt (g a) x :=
  h.holAt hw hu

variable [ArcTheory] {B : Bench (X × KV 4)} {g : X → Field4}

namespace Sharp

theorem holAt (h : B.Sharp w g) {a x} (hu : (a,x) ∈ B.dom) :
    HolAt (g a) x :=
  h.fee.slice h.width hu

theorem inv (h : B.Sharp w g) :
    B.Fee 0 (fun u => (g u.1 u.2)⁻¹) :=
  h.fee.matrix_inv h.low

theorem dm (h : B.Sharp w g) :
    B.Fee (-w) (fun u => dm (g u.1) u.2) := by
  simpa only [zero_sub] using h.fee.dm h.width

theorem ddm (h : B.Sharp w g) :
    B.Fee (-w + -w) (fun u => ddm (g u.1) u.2) :=
  .pi (fun i => .pi fun j => by
    rw [← sub_eq_add_neg]
    exact ((h.dm.apply j).dm h.width).apply i)

theorem christ (h : B.Sharp w g) (i j k) :
    B.Fee (-w) (fun u => christ (g u.1) u.2 i j k) :=
  (h.inv.christ_aux h.dm i j k).mono (by rw [zero_add])

theorem dChrist (h : B.Sharp w g) (a i j k) :
    B.Fee (-w + -w) (fun u => dChrist (g u.1) u.2 a i j k) :=
  .add ((h.inv.christ_aux (h.ddm.apply a) i j k).mono (by rw [zero_add]))
    ((((h.inv.unit_matMul (h.dm.apply a)).matMul_unit h.inv).neg).christ_aux h.dm i j k)

theorem riemannUp (h : B.Sharp w g) (i j k l) :
    B.Fee (-w + -w) (fun u => riemannUp (g u.1) u.2 i j k l) :=
  .add ((h.dChrist _ _ _ _).sub (h.dChrist _ _ _ _))
    (.sum fun _ _ => ((h.christ _ _ _).mul (h.christ _ _ _)).sub
      ((h.christ _ _ _).mul (h.christ _ _ _)))

theorem ricci (h : B.Sharp w g) :
    B.Fee (-w + -w) (fun u => ricci (g u.1) u.2) :=
  .matrix (fun j l => .sum (s := Finset.univ) fun i _ => h.riemannUp i j i l)

theorem riemann (h : B.Sharp w g) :
    B.Fee (-w + -w) (fun u => riemann (g u.1) u.2) :=
  .mk_four (fun i j k l => .sum (s := Finset.univ) fun a _ =>
    (h.fee.entry i a).unit_mul (h.riemannUp a j k l))

theorem curv (h : B.Sharp w g) (hw : 0 ≤ w) :
    B.Fee (-w + -w) (fun u => Optic.curv 1 (g u.1) u.2) :=
  .mk_four (fun i j k l => (h.riemann.four i j k l).add (Fee.one.unit_mul
    ((((h.fee.entry _ _).unit_mul (h.fee.entry _ _)).sub
      ((h.fee.entry _ _).unit_mul (h.fee.entry _ _))).mono
      (add_nonpos (neg_nonpos.mpr hw) (neg_nonpos.mpr hw)))))

theorem nabla (h : B.Sharp w g) {f : X × KV 4 → Four}
    (k : B.Fee p f) (b) :
    B.Fee (-w+p) (fun u => nablaFour (g u.1) (fun y => f (u.1,y)) u.2 b) :=
  .mk_four (fun i j l m => .sub
    (((k.four i j l m).dif h.width (basis_price b)).mono (by rw [add_comm, sub_eq_add_neg]))
    (.sum (fun _ _ => ((((h.christ _ _ _).mul (k.four _ _ _ _)).add
        ((h.christ _ _ _).mul (k.four _ _ _ _))).add
        ((h.christ _ _ _).mul (k.four _ _ _ _))).add
        ((h.christ _ _ _).mul (k.four _ _ _ _)))))

theorem hess (h : B.Sharp w g) (hw : 0 ≤ w) :
    B.Fee (-4*w) (fun u => Optic.hess 1 (g u.1) u.2) := by
  have n := h.nabla (h.curv hw)
  rw [show -4*w = -w + (-w + (-w + -w)) by ring]
  exact .pi (fun a => .pi fun b => .mk_four fun i j k l =>
    ((h.nabla (n b) a).four i j k l).sub
      (.sum fun c _ => (h.christ c a b).mul ((n c).four i j k l)))

end Sharp

end Bench

theorem low_near {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι K}
    (h : Price 0 A) (l : Low 0 A.det) (d : High 0 (B-A)) : Low 0 B.det :=
  ((show ExactPrice 0 A.det from ⟨h.det_unit,l⟩).also (h.det_via d)).low

namespace Bench

/-! ## Small perturbations

Let a metric vary on an extra scalar parameter disc. Then Cauchy bounds
apply to all the readings above with their stated losses.
-/

def air (B : Bench (X × KV 4)) : Bench ((X × K) × KV 4) where
  dom := {u | (u.1.1,u.2) ∈ B.dom ∧ u.1.2 ∈ delta}
  paths x := B.paths (fun t => ((x t).1.1,(x t).2)) ∧ Arc (fun t => (x t).1.2)

variable {B : Bench (X × KV 4)} {p q w : ℝ}

-- no ties needed on air

theorem Fee.air {A T : Type} [Reps A T] [Prices A] [Arcs A]
    {f : X × KV 4 → A} (h : B.Fee p f) :
    B.air.Fee p (fun u => f (u.1.1,u.2)) where
  price _ hu := h.price hu.1
  lifts := h.lifts.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) (fun _ hu => hu.1)
  arc hp := h.arc ⟨fun _ ht => (hp.mem ht).1,hp.rule.1⟩
  eq hp := by cases hp.rule; rfl

theorem air_z : B.air.Fee 0 (fun u => u.1.2) where
  price _ hu := (mem_delta.mp hu.2).price
  lifts := LiftsOn.id.fst.snd
  arc hp := hp.rule.2
  eq hp := by cases hp.rule; rfl

theorem Width.air (h : B.Width w) : B.air.Width w where
  add hv := {
    mem := fun _ hu => ⟨(h.add hv).mem hu.1,hu.2⟩
    lifts := LiftsOn.id.fst.pair (LiftsOn.id.snd.add (.const _))
    paths := fun hp => ⟨(h.add hv).paths ⟨fun _ ht => (hp.mem ht).1,hp.rule.1⟩,hp.rule.2⟩
    ties := fun hp => by cases hp.rule; rfl
  }
  lines {u _} hu hv := ⟨h.lines hu.1 hv,.const u.1.2⟩

theorem air_line (hw : B.Width w) {u} (hu : u ∈ B.dom) :
    B.air.Path (fun z => ((u.1,z),u.2)) where
  mem _ hz := ⟨hu,hz⟩
  rule := ⟨by simpa only [smul_zero, add_zero] using hw.lines hu Price.zero, .id⟩

variable {g f : X → Field4}

theorem Sharp.perturb (h : B.Sharp w g)
    (d : B.Fee p (fun u => f u.1 u.2 - g u.1 u.2)) (hp : 0 < p) :
    B.Sharp w f where
  width := h.width
  fee := by simpa only [sub_add_cancel] using (d.mono hp.le).add h.fee
  low u hu := low_near (h.fee.price hu) (h.low _ hu) ((d.price hu).high hp)

theorem Sharp.air (h : B.Sharp w g)
    (d : B.Fee 0 (fun u => f u.1 u.2)) :
    B.air.Sharp w (fun a => g a.1 + a.2 • f a.1) where
  width := h.width.air
  fee := h.fee.air.add (air_z.unit_smul d.air)
  low u hu := low_near (h.fee.price hu.1) (h.low _ hu.1) (by
    rw [Pi.add_apply, add_sub_cancel_left]
    exact ((mem_delta.mp hu.2).smul_price (d.price hu.1)).mono (by rw [zero_add]))

/-- Lipschitz rule from a priori estimates for a local quantity. -/
theorem Sharp.difference [ArcTheory] {A T : Type} [Reps A T] [Prices A] [Arcs A]
    [AddCommGroup A] [Module K A] [Cart A] (h : B.Sharp w g)
    (d : B.Fee p (fun u => f u.1 u.2 - g u.1 u.2)) (hp : 0 < p)
    (L : Field4 → KV 4 → A)
    (est : ∀ G, B.air.Sharp w G → B.air.Fee q (fun v => L (G v.1) v.2))
    {u} (hu : u ∈ B.dom) :
    Price (q+p) (L (f u.1) u.2 - L (g u.1) u.2) := by
  let F : X → Field4 := fun a => (mon p)⁻¹ • (f a - g a)
  have d' : B.Fee 0 (fun u => F u.1 u.2) :=
    ((Fee.const (ExactPrice.mon _).low.inv).smul d).mono (by rw [neg_add_cancel])
  have k := est _ (h.air d')
  have l := air_line h.width hu
  have e := (k.arc l).price_sub (fun _ ht => k.price (l.mem ht))
    ((Price.mon _).high hp) zero_mem_delta (by rw [sub_zero]; exact .mon p)
  simpa only [zero_smul, add_zero, F, smul_inv_smul₀ (mon_pos p).ne', add_sub_cancel] using e

end Bench
end

/-! ## Central frames -/

open Collar (block block_zero block_succ put_zero put_succ)
local macro "brow" : tactic =>
  `(tactic| simp only [block_zero, block_succ, put_zero, put_succ])

section
variable [Zoom]

abbrev Trip := K × KMat 3 3 × KMat 3 3

def axis (t : K) : KV 4 := ktx t 0

/-- Pieces determining the central gauge. The last piece has the
spatial differentiating index *second*. -/
def jet (g : Field4) (t : K) : Trip :=
  (g (axis t) 0 0,
    Matrix.of (fun i j => g (axis t) i.succ j.succ),
    Matrix.of (fun i j => dm g (axis t) j.succ i.succ 0))

variable {g : Field4} {t : K}

theorem axis_zero : axis 0 = 0 := ktx_zero_zero

theorem axis_time (t) : axis t 0 = t := rfl
theorem axis_space (t) : ksp (axis t) = 0 := ksp_ktx ..

theorem jet_eq {h : Field4} (e : g =ᶠ[nhdsZ (axis t)] h) : jet g t = jet h t := by
  rw [jet, jet, spot e, dm_eq e]

def flipX (x : KV 4) : KV 4 := ktx (x 0) (-ksp x)

theorem flip_axis (t) : flipX (axis t) = axis t := by
  rw [flipX, axis_time, axis_space, neg_zero, axis]

def sgn (i : Fin 4) : K := if i = 0 then 1 else -1

theorem mir_diag : mirDisk = Matrix.diagonal sgn := by
  unfold mirDisk
  congr 1
  funext i
  cases i using Fin.cases
  · rfl
  · simp only [Fin.cons_succ, Pi.neg_apply, Pi.one_apply, sgn, Fin.succ_ne_zero,
      ↓reduceIte]

theorem mir_entry (A : KMat 4 4) (i j) :
    (mirDisk * A * mirDisk) i j = sgn i * A i j * sgn j := by
  rw [mir_diag, Matrix.mul_diagonal, Matrix.diagonal_mul]

structure Still (g : Field4) (t : K) : Prop extends IsSymmAt g (axis t) where
  parity : ∀ᶠ x in nhdsZ (axis t), g (flipX x) = mirDisk * g x * mirDisk

private theorem annihilate {x : K} (e : x = -x) : x = 0 := by linarith only [e]
theorem Still.value (h : Still g t) :
    g (axis t) = block (jet g t).1 0 0 (jet g t).2.1 := by
  have e := spot h.parity
  rw [flip_axis] at e
  ext i j
  have p := congrArg (fun m => m i j) e
  simp only [mir_entry, sgn] at p
  cases i using Fin.cases <;> cases j using Fin.cases <;> brow
  · rfl
  · apply annihilate
    simpa only [Fin.succ_ne_zero, ↓reduceIte, one_mul, mul_neg_one] using p
  · apply annihilate
    simpa only [Fin.succ_ne_zero, ↓reduceIte, neg_one_mul, mul_one] using p
  · rfl

theorem axis_add (t s) : axis t + s • (Pi.single 0 1 : KV 4) = axis (t + s) := by
  funext i
  cases i using Fin.cases <;> simp only [axis, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Pi.single_apply, ↓reduceIte, Fin.succ_ne_zero, ktx_zero, ktx_succ,
    mul_one, mul_zero, add_zero]

theorem d_time (f : KV 4 → K) (t) :
    Cal.D 0 f (axis t) = difZ (fun u => f (axis u)) t 1 :=
  difZ_congr_line (Eventually.of_forall fun s => by rw [axis_add, smul_eq_mul, mul_one])

theorem flip_spatial (t s : K) (i : Fin 3) :
    flipX (axis t + s • (Pi.single i.succ 1 : KV 4)) =
      axis t + s • (-(Pi.single i.succ 1 : KV 4)) := by
  funext j
  cases j using Fin.cases
  · rw [flipX, ktx_zero]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.single_eq_of_ne
      (Ne.symm (Fin.succ_ne_zero _)), neg_zero]
  · simp only [flipX, ksp, ktx_succ, axis, Pi.add_apply, Pi.smul_apply,
      Pi.neg_apply, Pi.zero_apply, zero_add, smul_neg]

theorem d_even [ArcTheory] {f : KV 4 → K}
    (h : HolAt f (axis t)) (p : ∀ᶠ x in nhdsZ (axis t), f (flipX x) = f x)
    (i : Fin 3) : Cal.D i.succ f (axis t) = 0 := by
  let v : KV 4 := Pi.single i.succ 1
  change h.difZLinear v = 0
  apply annihilate
  rw [← map_neg]
  exact difZ_congr_line (((limZ_line _ v).tendsto.eventually p).mono fun _ hs =>
    hs.symm.trans (congrArg f (flip_spatial ..)))

theorem Still.dx [ArcTheory] [Cal.ZoomTheory] (h : Still g t) (i : Fin 3) :
    dm g (axis t) i.succ =
      block 0 ((jet g t).2.2.col i) ((jet g t).2.2.col i) 0 := by
  have s := dm_isSymm h.nice h.eventually_isSymm i.succ
  ext j k
  cases j using Fin.cases <;> cases k using Fin.cases <;> brow
  · exact d_even (Cal.nice_zoom.mp (h.nice 0 0)) (h.parity.mono fun _ e => by
      simp only [e, mir_entry, sgn, ↓reduceIte, one_mul, mul_one]) i
  · rw [s.apply]; rfl
  · rfl
  · exact d_even (Cal.nice_zoom.mp (h.nice _ _)) (h.parity.mono fun _ e => by
      simp only [e, mir_entry, sgn, Fin.succ_ne_zero, ↓reduceIte, neg_one_mul,
        mul_neg_one, neg_neg]) i

def wall (ℓ : K) : KMat 4 4 := Matrix.diagonal ![-(ℓ ^ 2), 4, 4, 4]

def wind (A : KV 3) (i : Fin 3) : KMat 4 4 :=
  let T : KV 4 := Pi.single 0 1
  let x := ktx 0 ((skewAxle A).col i)
  (4 : K) • (Matrix.vecMulVec T x + Matrix.vecMulVec x T)

def calm (ℓ : K) (A : KV 3) : Trip :=
  (-(ℓ^2), (4:K) • 1, (4:K) • skewAxle A)

structure Round (g : Field4) (ℓ : K) (A : KV 3) : Prop where
  value (t : K) : g (axis t) = wall ℓ
  dt (t : K) : dm g (axis t) 0 = 0
  dx (t : K) (i : Fin 3) : dm g (axis t) i.succ = wind A i

variable {ℓ : K} {A : KV 3}

theorem wall_vec (ℓ : K) (i : Fin 3) : ![-(ℓ^2),4,4,4] i.succ = 4 := by
  fin_cases i <;> rfl

theorem wall_eq (ℓ : K) :
    wall ℓ = block (-(ℓ^2)) 0 0 ((4:K) • 1) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> brow
  · rw [wall, Matrix.diagonal_apply_eq]; rfl
  · rw [wall, Matrix.diagonal_apply_ne _ (Ne.symm (Fin.succ_ne_zero _))]; rfl
  · rw [wall, Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero _)]; rfl
  · rw [wall, Matrix.diagonal_apply, wall_vec, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    simp only [Fin.succ_inj, mul_ite, mul_one, mul_zero]

theorem wind_eq (A : KV 3) (i : Fin 3) :
    wind A i =
      block 0 (((4:K) • skewAxle A).col i) (((4:K) • skewAxle A).col i) 0 := by
  ext j k
  cases j using Fin.cases <;> cases k using Fin.cases <;> brow <;>
    simp only [wind, Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
      Pi.single_apply, ↓reduceIte, Fin.succ_ne_zero, ktx_zero, ktx_succ, zero_mul,
      mul_zero, add_zero, smul_zero, zero_add, one_mul, mul_one, Matrix.zero_apply,
      Matrix.col_apply]

theorem round [ArcTheory] [Cal.ZoomTheory]
    (h : ∀ t, Still g t) (e : ∀ t, jet g t = calm ℓ A) :
    Round g ℓ A := by
  have v t : g (axis t) = wall ℓ := by rw [(h t).value, e t, wall_eq, calm]
  refine ⟨v, ?_, ?_⟩
  · intro t
    ext i j
    rw [dm, Matrix.of_apply, d_time]
    simp only [v, difZ_const, Matrix.zero_apply]
  · intro t i
    rw [(h t).dx, e, wind_eq, calm]

theorem Round.record (h : Round g ℓ A) (t) : jet g t = calm ℓ A := by
  simp only [jet, h.value, h.dx, wall_eq, wind_eq, calm,
    block_zero, block_succ, put_zero, put_succ, Matrix.col_apply]
  rfl

theorem wall_inv (l : ℓ ≠ 0) :
    (wall ℓ)⁻¹ = Matrix.diagonal (fun i => (![-(ℓ^2),4,4,4] i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [wall, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  apply mul_inv_cancel₀
  cases i using Fin.cases
  · exact neg_ne_zero.mpr (pow_ne_zero _ l)
  · rw [wall_vec]; norm_num

def vee (A : KMat 3 3) : KV 3 := ![A 2 1, A 0 2, A 1 0]

theorem axle (x : KV 3) :
    skewAxle x = !![0, -x 2, x 1; x 2, 0, -x 0; -x 1, x 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewAxle, cross3, Pi.single_apply]

theorem axle_skew (x : KV 3) (i j) : skewAxle x i j = -skewAxle x j i := by
  rw [axle]
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact (neg_zero (G := K)).symm | exact (neg_neg _).symm

theorem vee_axle (x : KV 3) : vee (skewAxle x) = x := by
  rw [axle]
  funext i
  fin_cases i <;> rfl

theorem axle_vee {A : KMat 3 3} (h : Aᵀ = -A) : skewAxle (vee A) = A := by
  rw [axle]
  ext i j
  have e : A i j = -A j i := congrArg (fun m => m j i) h
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact e.symm | exact (annihilate e).symm

theorem Round.conn (h : Round g ℓ A) (l : ℓ ≠ 0) (t) (i j : Fin 3) :
    christ g (axis t) i.succ 0 j.succ = skewAxle A i j := by
  rw [christ, EE.christ, h.value, wall_inv l]
  simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, wall_vec, h.dt, Matrix.zero_apply, zero_add, h.dx, wind_eq,
    block_zero, put_succ, Matrix.col_apply, Matrix.smul_apply, smul_eq_mul]
  rw [axle_skew A j i, half]
  ring

end

section
variable [Request] [Design] [Block] [Loom]
  {g : LabTen} {ℓ : K} {A : KV 3}

theorem of_centered (h : Centered g) :
    Round (centerMetric g) (lapse g) (centerConn g) :=
  ⟨h.value, h.dt, h.dx⟩

theorem Round.lapse_eq (h : Round (centerMetric g) ℓ A) (l : 0 ≤ ℓ) :
    lapse g = ℓ := by
  rw [lapse, ← axis_zero, h.value, wall, Matrix.diagonal_apply_eq]
  change K.sqrt (- -(ℓ^2)) = _
  rw [neg_neg, K.sqrt_sq l]

theorem Round.centerConn_eq (h : Round (centerMetric g) ℓ A) (l : ℓ ≠ 0) :
    centerConn g = A := by
  rw [centerConn, ← axis_zero]
  let m := Matrix.of (fun i j : Fin 3 =>
    christ (centerMetric g) (axis 0) i.succ 0 j.succ)
  change vee m = _
  rw [show m = skewAxle A from Matrix.ext (h.conn l _), vee_axle]

theorem Round.centered (h : Round (centerMetric g) ℓ A) (l : 0 < ℓ) : Centered g :=
  ⟨by rwa [h.lapse_eq l.le], fun t => by rw [h.lapse_eq l.le]; exact h.value t,
    h.dt, fun t i => by rw [h.centerConn_eq l.ne']; exact h.dx t i⟩

end

/-! ## Background with speed -/

section
variable [Zoom]

def model (d : K) (ω : KV 3) (x : KV 4) : KMat 4 4 :=
  (kZ x ^ 2)⁻¹ • Collar.shift d ω x

theorem z_eq (x : KV 4) : kZ x = Collar.factor (ksp x) - 1 := rfl

theorem factor_zero : Collar.factor (0 : KV 3) = 2 := by
  rw [Collar.factor, dotProduct_zero, add_zero, div_one]

theorem z_axis (t) : kZ (axis t) = 1 := by
  rw [z_eq, axis_space, factor_zero]; norm_num

theorem space_flipX (x) : ksp (flipX x) = -ksp x := ksp_ktx ..

theorem factor_neg (x : KV 3) : Collar.factor (-x) = Collar.factor x := by
  simp only [Collar.factor, dotProduct_neg, neg_dotProduct, neg_neg]

theorem z_flipX (x) : kZ (flipX x) = kZ x := by
  rw [z_eq, space_flipX, factor_neg, z_eq]

theorem spin_zero (ω : KV 3) : Collar.spin ω 0 = 0 := by
  funext i
  simp only [Collar.spin, Pi.zero_apply, mul_zero, sub_self, ite_self]

theorem spin_neg (ω x : KV 3) : Collar.spin ω (-x) = -Collar.spin ω x := by
  funext i
  simp only [Pi.neg_apply, Collar.spin, mul_neg]
  split_ifs <;> abel

theorem spin_neg' (ω x : KV 3) : Collar.spin (-ω) x = -Collar.spin ω x := by
  funext i
  simp only [Pi.neg_apply, Collar.spin, neg_mul]
  split_ifs <;> abel

theorem disk_block (x : KV 4) :
    Collar.g x = block (-1) 0 0 (Collar.factor (ksp x) ^ 2 • 1) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> brow <;>
    simp only [Collar.g, Matrix.diagonal_apply, Fin.succ_ne_zero,
      Ne.symm (Fin.succ_ne_zero _), ↓reduceIte, Fin.succ_inj, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Pi.zero_apply]
  rfl

theorem shift_eq (d : K) (ω x) :
    Collar.shift d ω x =
      let f := Collar.factor (ksp x) ^ 2
      let v := Collar.spin (-ω) (ksp x)
      block (-(1+d)^2 + f*(v ⬝ᵥ v)) (f • v) (f • v) (f • 1) := by
  rw [Collar.shift, Collar.tilt, Collar.block_transpose, disk_block]
  change
    block (1+d) (-Collar.spin ω (ksp x)) 0 (Matrix.transpose 1) *
        block (-1) 0 0 (Collar.factor (ksp x) ^ 2 • 1) *
        block (1+d) 0 (-Collar.spin ω (ksp x)) 1 = _
  rw [← spin_neg']
  simp [Collar.block_mul, Matrix.vecMul_smul, Matrix.smul_mulVec, smul_dotProduct,
    -neg_add_rev, neg_mul, sq]

theorem spin_smul (ω x : KV 3) (s : K) :
    Collar.spin ω (s • x) = s • Collar.spin ω x := by
  funext i
  simp only [Collar.spin, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem mir_block (a : K) (b c d) :
    mirDisk * block a b c d * mirDisk = block a (-b) (-c) d := by
  ext i j
  rw [mir_entry]
  cases i using Fin.cases <;> cases j using Fin.cases <;> brow <;>
    simp only [sgn, Fin.succ_ne_zero, ↓reduceIte, Pi.neg_apply, neg_one_mul,
      mul_neg_one, mul_one, one_mul, neg_neg]

theorem shift_flipX (d : K) (ω x) :
    Collar.shift d ω (flipX x) = mirDisk * Collar.shift d ω x * mirDisk := by
  simp only [shift_eq, mir_block, space_flipX, factor_neg, spin_neg, smul_neg,
    dotProduct_neg, neg_dotProduct, neg_neg]

theorem model_flipX (d : K) (ω x) :
    model d ω (flipX x) = mirDisk * model d ω x * mirDisk := by
  rw [model, model, z_flipX, shift_flipX, Matrix.mul_smul, Matrix.smul_mul]

theorem model_axis (d : K) (ω t) :
    model d ω (axis t) = wall (1+d) := by
  simp only [model, z_axis, one_pow, inv_one, one_smul, shift_eq, axis_space, factor_zero,
    spin_zero, dotProduct_zero, mul_zero, add_zero, smul_zero, wall_eq]
  norm_num

theorem model_i0 (d : K) (ω x) (i : Fin 3) :
    model d ω x i.succ 0 = model d ω x i.succ i.succ * Collar.spin (-ω) (ksp x) i := by
  simp only [model, shift_eq, Matrix.smul_apply, block_succ, put_zero, put_succ,
    Matrix.one_apply_eq, Pi.smul_apply, smul_eq_mul, mul_one, mul_assoc]

theorem model_d [Cal.ZoomTheory] {d : K} {ω t}
    (h : Cal.niceM (model d ω) (axis t)) (i j : Fin 3) :
    dm (model d ω) (axis t) j.succ i.succ 0 = 4 * skewAxle (-ω) i j := by
  let v := skewAxle (-ω) i j
  let X := axis t
  let U : KV 4 := Pi.single j.succ 1
  have k (s : K) : ksp (X + s • U) = s • (Pi.single j 1 : KV 3) := by
    rw [ksp_add, axis_space, zero_add]
    funext l
    simp only [U, ksp, Pi.smul_apply, Pi.single_apply, Fin.succ_inj]
  apply Eq.trans (b := Cal.D j.succ (fun y =>
    model d ω y i.succ i.succ * (y j.succ * v)) X)
  · apply difZ_congr_line (Eventually.of_forall ?_)
    intro s
    change model d ω (X + s • U) i.succ 0 = _
    rw [model_i0, k s, spin_smul]
    congr 1
    rw [show (X + s • U) j.succ = s by
      change ksp (X + s • U) j = _
      rw [k, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]]
    rfl
  · rw [Cal.D_mul (h _ _) ((Cal.nice_proj _).mul (Cal.nice_const v)),
      Cal.D_mul (Cal.nice_proj _) (Cal.nice_const v), Cal.D_proj, Cal.D_const]
    simp only [model_axis, wall, Matrix.diagonal_apply_eq, wall_vec]
    simp only [axis, ktx_succ, Pi.zero_apply, zero_mul, mul_zero,
      ↓reduceIte, one_mul, add_zero, zero_add]
    rfl

theorem tiny_dot {x : KV 3} (h : High 0 x) : High 0 (x ⬝ᵥ x) := by
  rw [← krad_sq, sq]
  simpa only [zero_add] using h.krad.mul_price h.krad.price

theorem tiny_den {x : KV 3} (h : High 0 x) : ExactPrice 0 (1 + x ⬝ᵥ x) :=
  ExactPrice.one.also (by rw [add_sub_cancel_left]; exact tiny_dot h)

theorem tiny_factor {x : KV 3} (h : High 0 x) : ExactPrice 0 (Collar.factor x) := by
  simpa only [sub_zero] using! (exact_num 2).div (tiny_den h)

theorem tiny_z {x : KV 4} (h : High 0 (ksp x)) : ExactPrice 0 (kZ x) := by
  let a := ksp x ⬝ᵥ ksp x
  have k : ExactPrice 0 (1 + -a) :=
    ExactPrice.one.also (by rw [add_sub_cancel_left]; exact (tiny_dot h).neg)
  rw [z_eq, Collar.factor, div_sub_one (tiny_den h).low.ne_zero,
    show 2 - (1 + a) = 1 + -a by ring]
  simpa only [sub_zero] using k.div (tiny_den h)

theorem near_axis (t) : ∀ᶠ x in nhdsZ (axis t), High 0 (ksp x) :=
  ⟨0,fun _ hx => by simpa only [ksp_sub, axis_space, sub_zero] using! (mem_disc.mp hx).ksp⟩

variable [Cal.ZoomTheory] [Hyp.ZoomAPI] [Collar.ShiftAPI]
  {d : K} {ω : KV 3} {x : KV 4}

theorem model_pull (d : K) (ω) : model d ω = pulled (Collar.screw d ω) Hyp.G := by
  funext x
  rw [pulled, model, Hyp.G, Matrix.mul_smul, Matrix.smul_mul, Collar.pull_screw,
    Collar.z_screw]
  rfl

theorem screw_chart (l : 1+d ≠ 0) : IsChartAt (Collar.screw d ω) x :=
  ⟨Collar.nice_screw _ _ _, by rw [Collar.det_screw]; exact l⟩

variable [Hyp.API]

theorem model_metric (l : 1+d ≠ 0) (z : kZ x ≠ 0) : IsMetricAt (model d ω) x := by
  rw [model_pull, pulled_eq]
  exact (Hyp.isMetric_G (by rwa [Collar.z_screw])).pull (screw_chart l)

theorem model_round [ArcTheory] (l : 1+d ≠ 0) (ω : KV 3) :
    Round (model d ω) (1+d) (-ω) := by
  have h t : IsMetricAt (model d ω) (axis t) :=
    model_metric l (by rw [z_axis]; exact one_ne_zero)
  refine round (fun t => ⟨(h t).isSymmAt, Eventually.of_forall (model_flipX _ _)⟩) ?_
  intro t
  simp only [jet, model_d (h t).nice, model_axis, wall_eq, block_zero, put_zero,
    block_succ, put_succ, calm]
  rfl

variable [EE.Theory]

theorem model_curv (l : 1+d ≠ 0) (z : kZ x ≠ 0) :
    Optic.curv 1 (model d ω) x = 0 := by
  let y := Collar.screw d ω x
  have hz : Collar.z y ≠ 0 := by unfold y; rwa [Collar.z_screw]
  have e : Optic.curv 1 Hyp.G y = 0 := by
    funext i j k t
    simp only [Optic.curv, Hyp.riemann_G hz, Pi.zero_apply]
    ring
  rw [model_pull, curv_pulled (screw_chart l) (Hyp.isMetric_G hz), e]
  funext i j k t
  simp only [EE.pullFour, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

theorem model_axis_curv (l : 1+d ≠ 0) (ω : KV 3) (t) :
    Optic.curv 1 (model d ω) (axis t) = 0 :=
  model_curv l (by rw [z_axis]; exact one_ne_zero)

theorem model_axis_hess (l : 1+d ≠ 0) (ω : KV 3) (t) :
    Optic.hess 1 (model d ω) (axis t) = 0 :=
  hess_zero ((near_axis t).mono fun _ hx => model_curv l (tiny_z hx).low.ne_zero)

end

variable [Request] [Design] [Block] [Loom]

theorem bg_metric (σ : Speed) : centerMetric (bgT σ) = model σ.d0 σ.Ω := rfl

variable [ArcTheory] [Cal.ZoomTheory] [EE.Theory]
  [Hyp.API] [Hyp.ZoomAPI] [Collar.ShiftAPI]

theorem frame_bg (σ : Speed) (l : 0 < 1 + σ.d0) :
    (∀ x, 0 < kZ x → Optic.curv 1 (centerMetric (bgT σ)) x = 0) ∧
    centerConn (bgT σ) = -σ.Ω ∧ lapse (bgT σ) = 1 + σ.d0 ∧
    Centered (bgT σ) ∧ lamp (bgT σ) = 0 := by
  have r : Round (centerMetric (bgT σ)) (1 + σ.d0) (-σ.Ω) :=
    model_round l.ne' _
  refine ⟨fun _ z => model_curv l.ne' z.ne', r.centerConn_eq l.ne', r.lapse_eq l.le,
    r.centered l, ?_⟩
  have e : optic (bgT σ) = 0 := by
    funext t
    simp only [optic, bg_metric, show ktx t 0 = axis t from rfl,
      model_axis_curv l.ne', model_axis_hess l.ne',
      Pi.zero_apply, zero_div]
    rfl
  rw [lamp, e, smul_zero]

end

/-!
## Central bounds for the two backgrounds in play

This finishes the estimates on observations (ADS screening). We compare
with the solving background (`Speed`) to save any width losses in curvature
estimates. Separately, we compare with the central matching background (set by
the *observed* lapse and connection) for quadratic vanishing.
-/

open ZoomCalc Ext Ext.EE.Spot Wave Wave.Lab Echo Filter
open scoped Matrix

variable {X R : Type}

section

variable [Zoom] [Reps X R] {B : Bench X} {p q : ℝ}

namespace Bench.Fee

open Collar

theorem block {a : X → K} {b c : X → KV 3} {d : X → KMat 3 3}
    (ha : B.Fee p a) (hb : B.Fee p b) (hc : B.Fee p c) (hd : B.Fee p d) :
    B.Fee p (fun x => block (a x) (b x) (c x) (d x)) := by
  apply matrix
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [block_zero, block_succ, put_zero, put_succ]
  · exact ha
  · exact hb.apply _
  · exact hc.apply _
  · exact hd.entry _ _

theorem spin {a b : X → KV 3} (ha : B.Fee p a) (hb : B.Fee q b) :
    B.Fee (p+q) (fun x => spin (a x) (b x)) := by
  apply pi
  intro i
  unfold Collar.spin
  split_ifs <;> exact ((ha.apply _).mul (hb.apply _)).sub ((ha.apply _).mul (hb.apply _))

theorem ident {ι : Type} [DecidableEq ι] : B.Fee 0 (fun _ => (1 : Matrix ι ι K)) := by
  apply matrix
  intro i j
  simp only [Matrix.one_apply]
  split
  · exact one
  · exact zero

variable [ArcTheory]

theorem factor {a : X → KV 3} (ha : B.Fee 0 a)
    (h : ∀ x ∈ B.dom, Low 0 (1 + a x ⬝ᵥ a x)) :
    B.Fee 0 (fun x => factor (a x)) := by
  simpa only [Collar.factor, sub_zero] using
    (const (.ofNat 2)).div (one.add ((ha.dot ha).mono (by rw [zero_add]))) h

theorem shift_model {d : X → K} {a : X → KV 3} {y : X → KV 4}
    (hd : B.Fee 0 d) (ha : B.Fee 0 a) (hy : B.Fee 0 (fun x => ADS.ksp (y x)))
    (h : ∀ x ∈ B.dom, Low 0 (1 + ADS.ksp (y x) ⬝ᵥ ADS.ksp (y x))) :
    B.Fee 0 (fun x => Collar.shift (d x) (a x) (y x)) := by
  simp only [shift_eq]
  have f := (hy.factor h).unit_pow 2
  have v := (ha.neg.spin hy).mono (show 0 ≤ 0+0 by rw [zero_add])
  exact block ((((one.add hd).unit_pow 2).neg).add
    (f.mul_unit ((v.dot v).mono (by rw [zero_add]))))
    (f.unit_smul v) (f.unit_smul v) (f.unit_smul ident)

end Bench.Fee

end

variable [Request] [Design] [Block] [Loom]

variable [Reps X R] {F : Family X} {p : ℝ}

/-! ### The estimates near the cloud -/

theorem sky_high (h : F.Valid) {u} (hu : u ∈ (sky F).dom) :
    High 0 (ksp u.2) :=
  Cloud.high (h.plan _ hu.1) hu.2

section
variable [ArcTheory]

theorem sky_z (h : F.Valid) :
    (sky F).Fee 0 (fun u => kZ u.2) :=
  ((sky_space h).factor (fun _ hu => (tiny_den (sky_high h hu)).low)).sub .one

theorem sky_invz (h : F.Valid) :
    (sky F).Fee 0 (fun u => (kZ u.2 ^ 2)⁻¹) :=
  ((sky_z h).unit_pow 2).unit_inv (fun _ hu =>
    (((tiny_z (sky_high h hu)).pow 2).low.mono (by rw [mul_zero])))

theorem sky_shift (h : F.Valid) {d a}
    (hd : (sky F).Fee 0 d) (ha : (sky F).Fee 0 a) :
    (sky F).Fee 0 (fun u => Collar.shift (d u) (a u) u.2) :=
  hd.shift_model ha (sky_space h) (fun _ hu => (tiny_den (sky_high h hu)).low)

theorem sky_model (h : F.Valid) {d a}
    (hd : (sky F).Fee 0 d) (ha : (sky F).Fee 0 a) :
    (sky F).Fee 0 (fun u => model (d u) (a u) u.2) :=
  (sky_invz h).unit_smul (sky_shift h hd ha)

end

section
variable {A T : Type} [Prices A] [Arcs A] [Reps A T] {f : X → A}

private theorem Route.item (h : F.Item p f) {t μ ψ q}
    (r : Route F t μ ψ q) : Arc (fun z => f (μ z)) := by
  cases r with
  | stay => exact .const _
  | slide hp => exact h.arc hp

theorem sky_item (h : F.Item p f) :
    (sky F).Fee p (fun u => f u.1) where
  price _ hu := h.price _ hu.1
  lifts := h.lifts.comp LiftsOn.id.fst (fun _ hu => hu.1)
  arc hp :=
    let ⟨_,_,_,_,r,_⟩ := hp.rule
    r.item h
  eq hp := congrArg f hp.rule.1.1.symm

theorem clock_item (h : (clock F).Fee p (fun u => f u.1))
    (v : F.Valid) : F.Item p f where
  price _ hx := h.price (x := (_,0)) ⟨hx,Set.mem_univ _⟩
  lifts := h.lifts.comp (LiftsOn.id.pair (.const 0)) (fun _ hx => ⟨hx,Set.mem_univ _⟩)
  arc hp := (h.rings v).arc hp 0

end

variable {k : ℝ} {P : Plan} {v : ℝ}

theorem cloud_eq [PaletteTheory] {σ g} (hP : P.Valid k)
    (h : P.Metric k σ v g) {x} (hx : Cloud P.s x) (θ) :
    g θ x = g 0 x :=
  sub_left_inj.mp (show _ - bgT σ 0 x = _ from (cloud_neutral hP h.bulk hx θ))

theorem bg_deck (σ : Speed) : DeckT (bgT σ) kTube := by
  intro _ t x _
  simp only [bgT, shift_eq, ksp_ktx]

theorem eventually_cloud (hP : P.Valid k) {x} (hx : Cloud P.s x) :
    ∀ᶠ y in nhdsZ x, Cloud P.s y :=
  ⟨_,fun _ => hx.of_disc hP⟩

section
variable [PaletteTheory] {k₁ k₂ : ℝ} {P₁ P₂ : Plan} {σ₁ σ₂ : Speed} {g₁ g₂ : LabTen}
  {v₁ v₂ : ℝ}

theorem cloud_agree {r}
    (a : P₁.Valid k₁) (b : P₂.Valid k₂)
    (m₁ : P₁.Metric k₁ σ₁ v₁ g₁) (m₂ : P₂.Metric k₂ σ₂ v₂ g₂)
    (h : AgreeT r g₁ g₂ kTube) (n : ∃ θ φ, r θ φ)
    {x} (c : Cloud P₁.s x) (d : Cloud P₂.s x) :
    centerMetric g₁ x = centerMetric g₂ x := by
  obtain ⟨θ,φ,e⟩ := n
  rw [centerMetric, centerMetric, ← cloud_eq a m₁ c θ, ← cloud_eq b m₂ d φ,
    h e (c.tube a)]

theorem axis_agree {r}
    (a : P₁.Valid k₁) (b : P₂.Valid k₂)
    (m₁ : P₁.Metric k₁ σ₁ v₁ g₁) (m₂ : P₂.Metric k₂ σ₂ v₂ g₂)
    (h : AgreeT r g₁ g₂ kTube) (n : ∃ θ φ, r θ φ) (t) :
    centerMetric g₁ =ᶠ[nhdsZ (axis t)] centerMetric g₂ :=
  ((eventually_cloud a (cloud_ktx ..)).and (eventually_cloud b (cloud_ktx ..))).mono
    fun _ k => cloud_agree a b m₁ m₂ h n k.1 k.2

end

theorem obs_eq {g₁ g₂ : LabTen}
    (h : ∀ t, centerMetric g₁ =ᶠ[nhdsZ (axis t)] centerMetric g₂) :
    centerConn g₁ = centerConn g₂ ∧ lapse g₁ = lapse g₂ ∧ lamp g₁ = lamp g₂ := by
  have e := h 0
  rw [axis_zero] at e
  have l : lapse g₁ = lapse g₂ := by rw [lapse, lapse, spot e]
  have o : optic g₁ = optic g₂ := by
    funext t
    simp only [optic, show ktx t 0 = axis t from rfl,
      curv_eq (h t), hess_eq (h t), l]
  exact ⟨by rw [centerConn, centerConn, christ_eq e], l, by rw [lamp, lamp, o]⟩

/-- A metric on a cold family. -/
structure Clear (F : Family X) (v : ℝ) (σ : X → Speed) (g : X → LabTen) : Prop
    extends Cold F where
  speed : F.Item v σ
  metric : F.Metric σ v g
  buffer : reserve F.k ≤ v

variable [ArcTheory] [Cal.ZoomTheory] [Collar.ShiftAPI] [Hyp.ZoomAPI]

omit [Loom] [ArcTheory] in
theorem model_zero (x) : model 0 0 x = (kZ x ^ 2)⁻¹ • kBg x := by
  rw [model, Collar.shift_zero]; rfl

theorem sky_clear (h : F.Valid) :
    (sky F).Sharp (2*F.k) (fun _ => model 0 0) where
  width := sky_width h
  fee := sky_model h .zero .zero
  low _ hu := by
    rw [model_zero, Matrix.det_smul]
    have t := sky_high h hu
    have e := (((tiny_z t).pow 2).inv.pow (Fintype.card (Fin 4))).mul
      (Trim.kBg_crate t.price).det
    simpa only [mul_zero, neg_zero, zero_add] using e.low

variable [PaletteTheory] [Box.StepTheory]

-- Grouping hypotheses for the remainder of the frame proof

set_option linter.unusedSectionVars false

namespace Clear
variable {σ : X → Speed} {g : X → LabTen}
  (h : Clear F v σ g)

include h

theorem le : 1000*F.k < v := by price [h.valid.lower, h.buffer]

theorem pos : 0 < v := by price [h.valid.lower, h.buffer]

theorem diff : (sky F).Fee v
    (fun u => centerMetric (g u.1) u.2 - model 0 0 u.2) := by
  have d := sky_fee h.toCold h.metric.bulk (fun a ha => by
    intro θ t x hx
    have k := (h.metric.ready _ ha).deck
    rw [Trim.shell_full] at k
    exact congrArg₂ (· - ·) (k θ _ _ hx) (bg_deck (σ a) θ _ _ hx))
  simp only [Pi.sub_apply, Family.bg] at d
  have m := h.speed.mono h.pos.le
  have b : (sky F).Fee 0 (fun u => centerMetric (g u.1) u.2) :=
    (sky_invz h.valid).unit_smul (by
      have k : (sky F).Fee 0 (fun u => bgT (σ u.1) 0 u.2) :=
        sky_shift h.valid (sky_item m.d0) (sky_item m.Ω)
      simpa only [sub_add_cancel] using (d.mono h.pos.le).add k)
  apply (b.sub (sky_clear h.valid).fee).reprice
  intro u hu
  rw [centerMetric, model_zero, ← smul_sub]
  exact (((sky_invz h.valid).price hu).smul ((d.price hu).sub_trans
    (Trim.bg_price (h.speed.price _ hu.1) h.pos.le _ (sky_high h.valid hu).price))).mono
      (by rw [zero_add])

theorem sharp :
    (sky F).Sharp (2*F.k) (fun a => centerMetric (g a)) :=
  (sky_clear h.valid).perturb h.diff h.pos

theorem still {a} (ha : a ∈ F.dom) (t) :
    Still (centerMetric (g a)) t := by
  have hu : (a,axis t) ∈ (sky F).dom := ⟨ha,cloud_ktx ..⟩
  have ex : ∀ᶠ x in nhdsZ (axis t), x ∈ shell 0 1 := by
    have v := h.valid.plan a ha
    rw [Trim.shell_full]
    exact (eventually_cloud v (cloud_ktx ..)).mono fun _ hx => hx.tube v
  have k := h.metric.ready a ha
  refine ⟨⟨Cal.niceM_zoom.mpr (h.sharp.holAt hu),
    ex.mono (fun x hx => ?_)⟩, ex.mono (fun x hx => ?_)⟩
  · rw [centerMetric, Matrix.IsSymm, Matrix.transpose_smul, (k.symm 0 _ hx).eq]
  · have e : g a 0 (flipX x) = mirDisk * g a 0 x * mirDisk := by
      simpa only [flipX, ktx_ksp] using k.invt 0 (x 0) (ksp x) (by rwa [ktx_ksp])
    rw [centerMetric, centerMetric, e, z_flipX, Matrix.mul_smul, Matrix.smul_mul]

variable [Hyp.API]

-- Deviation of the jet, retaining all estimates.

theorem costed : (clock F).Fee (v - 2*F.k)
    (fun u => jet (centerMetric (g u.1)) u.2 - calm 1 0) := by
  have b := sky_clear h.valid
  have d : (sky F).Fee (v - 2*F.k)
      (fun u => dm (centerMetric (g u.1)) u.2 - dm (model 0 0) u.2) :=
    (h.sharp.dm.sub b.dm).reprice (fun _ hu => by
      rw [sub_eq_add_neg, add_comm]
      exact b.difference (f := fun a => centerMetric (g a)) h.diff h.pos (fun g x => dm g x) (fun _ h => h.dm) hu)
  have e t : jet (model 0 0) t = calm 1 0 := by
    simpa only [add_zero, neg_zero] using (model_round (d := 0) (by norm_num) 0).record t
  have k := (h.diff.mono (show v - 2*F.k ≤ v by price [h.valid.lower])).comp clock_axis
  have k' : (clock F).Fee (v - 2*F.k)
      (fun u => jet (centerMetric (g u.1)) u.2 - jet (model 0 0) u.2) :=
    .pair (k.entry 0 0)
      (.pair (.matrix fun i j => k.entry i.succ j.succ)
        (.matrix fun i j => ((d.comp clock_axis).apply j.succ).entry i.succ 0))
  simpa only [e] using k'

variable (r : ∀ a ∈ F.dom, Centered (g a))
include r

theorem lapse_sq {a} (ha : a ∈ F.dom) : Low 0 (lapse (g a) ^ 2) := by
  have e := (h.costed.price (x := (a,0)) ⟨ha,Set.mem_univ _⟩).fst
  rw [(of_centered (r a ha)).record] at e
  change Price _ (-(lapse (g a)^2) - -(1^2)) at e
  exact (ExactPrice.one.also (by
    rw [one_pow, neg_sub_neg] at e
    exact e.sub_symm.high (by price [h.valid.lower,h.buffer]))).low

theorem clock_square : (clock F).Fee 0 (fun u => lapse (g u.1)^2) := by
  apply (((h.sharp.fee.comp clock_axis).entry 0 0).neg).congr
  intro u hu
  change -(centerMetric (g u.1) (axis u.2) 0 0) = _
  rw [(of_centered (r _ hu.1)).value, wall, Matrix.diagonal_apply_eq]
  exact neg_neg _

theorem clock_lapse [ElemTheory] : (clock F).Fee 0 (fun u => lapse (g u.1)) := by
  have b := (h.clock_square r).sqrt (fun _ hu => h.lapse_sq r hu.1)
  rw [zero_div] at b
  exact b.congr fun _ hu => K.sqrt_sq (r _ hu.1).lapse_pos.le

theorem clock_skew : (clock F).Fee 0 (fun u => skewAxle (centerConn (g u.1))) := by
  have d := h.costed.snd.snd.mono (show 0 ≤ v - 2 * F.k by price [h.valid.lower,h.buffer])
  apply ((Bench.Fee.const (price_num_inv 4)).unit_smul d).congr
  intro u hu
  have e : skewAxle 0 = 0 := by
    ext i j
    change Collar.spin 0 _ i = 0
    simp [Collar.spin]
  dsimp only
  rw [(of_centered (r _ hu.1)).record]
  simp only [calm, Prod.snd_sub, e, smul_zero, sub_zero,
    inv_smul_smul₀ (by norm_num : (4 : K) ≠ 0)]

theorem clock_conn : (clock F).Fee 0 (fun u => centerConn (g u.1)) := by
  have k := h.clock_skew r
  have f : (clock F).Fee 0 (fun u => vee (skewAxle (centerConn (g u.1)))) := by
    apply Bench.Fee.pi
    intro i
    fin_cases i
    · exact k.entry 2 1
    · exact k.entry 0 2
    · exact k.entry 1 0
  simpa only [vee_axle] using f

section

omit r
variable [EE.Theory]

theorem clock_curv :
    (clock F).Fee 0 (fun u => Optic.curv 1 (centerMetric (g u.1)) (axis u.2)) :=
  have w : 0 ≤ 2 * F.k := by price [h.valid.lower]
  ((h.sharp.curv w).comp clock_axis).reprice fun _ hu => by
    have k := (sky_clear h.valid).difference (f := fun a => centerMetric (g a))
      h.diff h.pos (Optic.curv 1) (fun _ h => h.curv w) (clock_axis.mem hu)
    simpa only [show ∀ t, Optic.curv 1 (model 0 0) (ktx t 0) = 0
      from model_axis_curv (by norm_num) _, sub_zero] using
      k.mono (show 0 ≤ _ by price [h.valid.lower, h.buffer])

theorem clock_hess :
    (clock F).Fee 0 (fun u => Optic.hess 1 (centerMetric (g u.1)) (axis u.2)) :=
  have w : 0 ≤ 2 * F.k := by price [h.valid.lower]
  ((h.sharp.hess w).comp clock_axis).reprice fun _ hu => by
    intro i j
    have k := (sky_clear h.valid).difference (f := fun a => centerMetric (g a))
      h.diff h.pos (fun g x => Optic.hess 1 g x i j)
      (fun _ h => ((h.hess w).apply i).apply j) (clock_axis.mem hu)
    simp only [show ∀ t, Optic.hess 1 (model 0 0) (ktx t 0) = 0
      from model_axis_hess (by norm_num) _, Pi.zero_apply, sub_zero] at k
    exact k.mono (by price [h.valid.lower, h.buffer])

include r

theorem clock_optic : (clock F).Fee 0 (fun u => optic (g u.1) u.2) := by
  have i := (h.clock_square r).unit_inv (fun _ hu => h.lapse_sq r hu.1)
  have a := i.unit_mul (.const (price_num_inv 4))
  have b := i.unit_mul (.const (price_num_inv 16))
  simp only [optic, div_eq_mul_inv, mul_inv_rev]
  exact .pair
    (.matrix fun i j => (h.clock_curv.four i.succ 0 j.succ 0).unit_mul a)
    (.pi fun k => .pi fun l => .matrix fun i j =>
      (((h.clock_hess.apply k.succ).apply l.succ).four i.succ 0 j.succ 0).unit_mul b)

theorem motion [ElemTheory] : MovingFrame F g where
  conn := clock_item (h.clock_conn r) h.valid
  lapse := clock_item (h.clock_lapse r) h.valid
  lamp := ((Bench.Fee.const (Price.mon _)).smul_unit (h.clock_optic r)).rings h.valid

end

end Clear

/-! ### Matching the observed background -/

theorem price_two {g : Field4} {x : KV 4} {w p q : ℝ}
    (h : Hol g (disc w x)) (b : ∀ y ∈ disc w x, Price p (g y))
    {y} (hy : y ∈ disc w x) (d : Price q (y-x)) :
    Price (p + 2 * (q - w)) (g y - g x - ∑ i, (y-x) i • dm g x i) := by
  intro i j
  have f : Hol (fun y => g y i j) (disc w x) := fun _ ha hm => h ha hm i j
  have n := Cal.nice_zoom.mpr (show HolAt (fun y => g y i j) x from ⟨_,f⟩)
  have e := f.price_sub_difZ_disc (fun y hy => b y hy i j) hy d
  rw [Cal.difZ_eq_sum_D n] at e
  simpa only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, dm, Matrix.of_apply] using! e

private theorem match_two {g m : Field4} {ℓ A} (cg : Round g ℓ A) (cm : Round m ℓ A)
    {t w q} (hg : Hol g (disc w (axis t))) (hm : Hol m (disc w (axis t)))
    (bg : ∀ y ∈ disc w (axis t), Price 0 (g y)) (bm : ∀ y ∈ disc w (axis t), Price 0 (m y))
    {x} (hx : x ∈ disc w (axis t)) (d : Price q (x - axis t)) :
    Price (2 * (q - w)) (g x - m x) := by
  have s : dm g (axis t) = dm m (axis t) := by
    funext i
    cases i using Fin.cases
    · rw [cg.dt, cm.dt]
    · rw [cg.dx, cm.dx]
  simpa only [s, cg.value, cm.value, zero_add, sub_sub_sub_cancel_right] using
    (price_two hg bg hx d).sub (price_two hm bm hx d)

variable [Hyp.API] [EE.Theory] [ElemTheory]

namespace Clear
variable {σ : X → Speed} {g : X → LabTen}

private theorem sky_match_two (v : F.Valid) {g m : X → Field4}
    (bg : (sky F).Fee 0 (fun u => g u.1 u.2)) (bm : (sky F).Fee 0 (fun u => m u.1 u.2))
    {a} (ha : a ∈ F.dom)
    {ℓ A} (cg : Round (g a) ℓ A) (cm : Round (m a) ℓ A)
    {t x q}
    (hx : x ∈ disc (ray (F.plan a) t) (axis t)) (d : Price q (x - axis t)) :
    Price (2 * (q - ray (F.plan a) t)) (g a x - m a x) := by
  have c : Cloud (F.strip a) (axis t) := cloud_ktx ..
  have mem y (hy : y ∈ disc (ray (F.plan a) t) (axis t)) : (a,y) ∈ (sky F).dom :=
    ⟨ha,c.of_disc (v.plan _ ha) hy⟩
  exact match_two cg cm (bg.hol_sky v ha c) (bm.hol_sky v ha c)
    (fun y hy => bg.price (mem y hy))
    (fun y hy => bm.price (mem y hy)) hx d

theorem matched (h : Clear F v σ g)
    {ℓ : X → K} {A : X → KV 3} (hl : F.Item 0 ℓ) (ha' : F.Item 0 A)
    {a} (ha : a ∈ F.dom) (l : 0 < ℓ a) (cg : Round (centerMetric (g a)) (ℓ a) (A a))
    {t x q}
    (hx : x ∈ disc (ray (F.plan a) t) (axis t)) (d : Price q (x - axis t)) :
    Price (2 * (q - ray (F.plan a) t))
      (centerMetric (g a) x - model (ℓ a - 1) (-A a) x) := by
  let m : X → Field4 := fun b => model (ℓ b - 1) (-A b)
  have bm : (sky F).Fee 0 (fun u => m u.1 u.2) :=
    sky_model h.valid ((sky_item hl).sub .one) (sky_item ha').neg
  have cm : Round (m a) (ℓ a) (A a) := by
    simpa only [add_sub_cancel, neg_neg] using!
      model_round (d := ℓ a - 1) (by rw [add_sub_cancel]; exact l.ne') (-A a)
  exact sky_match_two h.valid (g := fun a => centerMetric (g a)) (m := m)
    h.sharp.fee bm ha cg cm hx d

end Clear

theorem frame_near {σ g}
    (hp : P.Run k σ) (cold : P.heat = none)
    (m : P.Metric k σ (reserve k) g) (c : Centered g)
    (θ x) (h : High P.p (krad (ksp x) / P.s.L (x 0))) :
    Price 0 (((mon P.p * P.s.L (x 0)) / krad (ksp x)) ^ 2 •
          (g θ x - Collar.shift (lapse g - 1) (-centerConn g) x)) := by
  by_cases z : krad (ksp x) = 0
  · rw [z, div_zero, sq, zero_mul, zero_smul]; exact .zero
  let t := x 0
  have e : x - axis t = ktx 0 (ksp x) := by
    rw [axis, ← ktx_ksp x, ksp_ktx, ← ktx_sub]
    simp only [t, sub_self, sub_zero]
  have s := exact_scale hp.valid.strip t
  have hx : x ∈ disc (ray P t) (axis t) := by
    rw [mem_disc,e]
    rw [s.div_high_iff, high_krad_iff] at h
    exact .ktx .zero h
  have cx : Cloud P.s x := Cloud.of_disc hp.valid (cloud_ktx ..) hx
  obtain ⟨q,p⟩ := exists_exact z
  have d : Price q (x - axis t) := by
    rw [e]; exact .ktx .zero (price_krad_iff.mp p.price)
  have H : Clear (Family.singleton P k) (reserve k) (fun _ => σ) (fun _ => g) :=
    ⟨cold_singleton hp.valid cold, hp.single.speed, m.single, le_rfl⟩
  have M := H.motion fun _ _ => c
  have b : Price (2 * (q - ray P t))
      (centerMetric g x - model (lapse g - 1) (-centerConn g) x) :=
    H.matched M.lapse M.conn (Set.mem_univ ()) c.lapse_pos (of_centered c) hx d
  rw [centerMetric, model, ← smul_sub] at b
  have zz := (tiny_z (cx.high hp.valid)).pow 2
  rw [mul_zero] at zz
  have y := zz.price.smul b
  rw [smul_inv_smul₀ zz.low.ne_zero, zero_add] at y
  rw [cloud_eq hp.valid m cx θ]
  have r : ExactPrice (ray P t) (mon P.p * P.s.L t) := (ExactPrice.mon _).mul s
  exact (((r.div p).pow 2).price.smul y).mono (le_of_eq (by push_cast; ring))

theorem mkFrameTheory : FrameTheory where
  motion h c m r := Clear.motion ⟨⟨h.valid,c⟩, h.speed,m, le_rfl⟩ r
  agree a b m₁ m₂ h n := obs_eq (axis_agree a b m₁ m₂ h n)
  near := frame_near
  bg := frame_bg
  conn c := (of_centered c).conn c.lapse_pos.ne'

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Bridge.mkFrameTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge
