module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalPClosedExterior
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasConstruct
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasChart
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas.SobBundleFoundation
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Geometry of closed charts and tensor bundles

Some conveniences for closed manifolds (open chart boxes everywhere),
including charts with affinely changed coordinates; smoothness of the
bundles needed from `Exterior`; their algebraic properties.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive
open Filter Topology

section

variable {d : ℕ} {M : Atlas d}

/-- Availability of a chart reparametrized by `z + Bx`. -/
theorem ClosedPrep.affineChart (hM : M.ClosedConn)
    {c : Chart d M} (hc : c ∈ M.charts) (z : X d) {B : Mat d} (hB : B.det ≠ 0)
    {s : Set (X d)} (hs : IsOpen s) (hm : ∀ x ∈ s, z + B.mv x ∈ c.box) :
    ∃ b ∈ M.charts, b.box = s ∧
      (∀ x ∈ s, b.pt x = c.pt (z + B.mv x)) ∧
      (∀ p ∈ b.dom, b.jac p = B.inv.mm (c.jac p)) := by
  let f := fun x => z + B.clm x
  let g := fun y => B.inv.mv (y - z)
  have hl : Set.LeftInvOn g f s := fun x _ => by
    show B.inv.mv (z + B.mv x - z) = x
    rw [add_sub_cancel_left, Mat.inv_mv_mv hB]
  have hr k x : CAt k f x :=
    contDiffAt_const.add B.clm.contDiff.contDiffAt
  have hj x : jac f x = B := by
    change Mat.ofCLM (fderiv ℝ f x) = _
    have h : HasFDerivAt f B.clm x := B.clm.hasFDerivAt.const_add z
    rw [h.fderiv, Mat.ofCLM_clm]
  have hb := (hM.good.isChart hc).reparam_open (φ := f) hM.good hs (fun x hx => hm x hx)
    hl (fun x _ => hr _ x) (fun x _ => by rwa [hj])
  refine ⟨_, hM.full _ hb hs, rfl, fun _ _ => rfl, fun p hp => ?_⟩
  change (eJac s f ((c.reparam s f g).coord p)).inv.mm _ = _
  rw [eJac_of_cAt (thick_of_isOpen hs) (hb.maps hp) (hr _ _), hj]

namespace Atlas
namespace Closed

variable (h : M.Closed) {c b : Chart d M} {x : X d} {p : M}
include h

lemma mem (p : M) : p ∈ M.pts := h.pts ▸ Set.mem_univ _

lemma chart (p : M) : M.chart p ∈ M.charts := h.good.chart_mem (h.mem p)
lemma dom (p : M) : p ∈ (M.chart p).dom := h.good.chart_dom (h.mem p)

lemma valid (hc : c ∈ M.charts) : c.Valid M.pts := h.good.valid hc

lemma box (hc : c ∈ M.charts) (hx : x ∈ c.box) : c.box ∈ 𝓝 x := (h.isOpen c hc).mem_nhds hx

lemma maps (hc : c ∈ M.charts) (hp : p ∈ c.dom) : c.coord p ∈ c.box :=
  (h.valid hc).maps hp

lemma into (hc : c ∈ M.charts) (hx : x ∈ c.box) : c.pt x ∈ c.dom :=
  (h.valid hc).inv_maps hx

lemma left (hc : c ∈ M.charts) (hp : p ∈ c.dom) : c.pt (c.coord p) = p :=
  (h.valid hc).left hp

lemma right (hc : c ∈ M.charts) (hx : x ∈ c.box) : c.coord (c.pt x) = x :=
  (h.valid hc).right hx

lemma det (hc : c ∈ M.charts) (hp : p ∈ c.dom) : (c.jac p).det ≠ 0 := (h.valid hc).det p hp

lemma det_pt (hc : c ∈ M.charts) (hx : x ∈ c.box) : (c.jac (c.pt x)).det ≠ 0 :=
  h.det hc (h.into hc hx)

lemma overlap_open (hc : c ∈ M.charts) (hb : b ∈ M.charts) : IsOpen (c.overlap b) :=
  ((h.valid hc).overlap_relOpen (h.valid hb)).isOpen (h.isOpen c hc)

lemma overlap (hc : c ∈ M.charts) (hp : p ∈ c.dom) (hq : p ∈ b.dom) :
    c.coord p ∈ c.overlap b :=
  (h.valid hc).coord_mem_overlap hp hq

lemma trans_cOn (hc : c ∈ M.charts) (hb : b ∈ M.charts) :
    COn ⊤ (b.coord ∘ c.pt) (c.overlap b) :=
  fun _ hx => h.compat_at hc hb hx.1 hx.2

lemma trans_jac (hc : c ∈ M.charts) (hb : b ∈ M.charts) (hx : x ∈ c.overlap b) :
    jac (b.coord ∘ c.pt) x = c.transJac b x := by
  rw [← (h.good.compat hc hb).jac_box (h.valid hc) hx]
  apply (eJac_of_cAt (h.valid hc).thick hx.1 _).symm
  exact (h.trans_cOn hc hb x hx).of_le (WithTop.coe_le_coe.mpr le_top)

lemma trans_det (hc : c ∈ M.charts) (hb : b ∈ M.charts) (hx : x ∈ c.overlap b) :
    (c.transJac b x).det ≠ 0 :=
  (h.valid hc).transJac_det (h.valid hb) hx

lemma transJac_cOn (hc : c ∈ M.charts) (hb : b ∈ M.charts) :
    COn ⊤ (c.transJac b) (c.overlap b) := by
  have hcb : c.Compat b (⊤+1) := by
    rw [top_add]
    exact h.good.compat hc hb
  exact (hcb.transJac_reg (h.valid hc) (h.valid hb)).cOn (h.overlap_open hc hb)

lemma tensor {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r : Mat d → V →L[ℝ] V}
    (one : ∀ v, r (Mat.one d) v = v)
    (mul : ∀ A B v, r (A.mm B) v = r A (r B v))
    (reg : ∀ A : Mat d, A.det ≠ 0 → CAt ⊤ r A) : (M.tensorBundle r).Good where
  closed := h
  left c hc p hp v := by
    show r (c.jac p).inv (r (c.jac p) v) = _
    rw [← mul, Mat.inv_mm_self (h.det hc hp), one]
  right c hc p hp v := by
    show r (c.jac p) (r (c.jac p).inv v) = _
    rw [← mul, Mat.mm_inv (h.det hc hp), one]
  smooth c hc b hb p hp hq := by
    have : (M.tensorBundle r).trans c b = r ∘ c.transJac b := by
      ext x v
      exact (mul _ _ v).symm
    rw [this]
    have hx := h.overlap hc hp hq
    exact (reg _ (h.trans_det hc hb hx)).comp _ (h.transJac_cOn hc hb _ hx)

lemma vec : M.vecBundle.Good := by
  apply h.tensor Mat.one_mv Mat.mm_mv
  exact fun _ _ => Mat.clmEquiv.contDiff.contDiffAt

omit h in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas.pull_apply (A g : Mat d) : pullMap A g = g.pull A := rfl

omit h in
private lemma pull (A : Mat d) : CAt ⊤ pullMap A :=
  ContDiff.contDiffAt (contDiff_clm_apply_iff.mpr fun _ =>
    Mat.smooth_pull.comp (contDiff_const.prodMk contDiff_id))

lemma cov2 : M.cov2Bundle.Good := by
  refine h.tensor (fun g => ?_) (fun A B g => ?_) (fun A hA => ?_)
  · rw [Mat.inv_one, pull_apply, Mat.pull_one]
  · rw [pull_apply, pull_apply, pull_apply, Mat.inv_mm, Mat.pull_mm]
  · exact (pull _).comp A (CAt.matInv contDiffAt_id hA)

lemma contra2 : M.contra2Bundle.Good := by
  refine h.tensor (fun g => ?_) (fun A B g => ?_) (fun A _ => ?_)
  · rw [Mat.tp_one, pull_apply, Mat.pull_one]
  · rw [pull_apply, pull_apply, pull_apply, Mat.tp_mm, Mat.pull_mm]
  · exact (pull _).comp A (CAt.tp contDiffAt_id)

omit h in
private lemma det2 (A B : Mat d) :
    (A.mm B).inv.det ^ 2 = A.inv.det ^ 2 * B.inv.det ^ 2 := by
  rw [Mat.inv_mm, Mat.det_mm, mul_pow, mul_comm]

omit h in
private lemma twist {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : Mat d} {f : Mat d → V} (hA : A.det ≠ 0) (hf : CAt ⊤ f A) :
    CAt ⊤ (fun B => B.inv.det ^ 2 • f B) A :=
  ((CAt.matInv contDiffAt_id hA).det.pow 2).smul hf

lemma dens : M.densityBundle.Good := by
  refine h.tensor (fun g => ?_) (fun A B g => ?_) (fun A hA => ?_)
  · rw [Mat.inv_one, Mat.det_one, one_pow, one_smul]; rfl
  · simp only [smul_apply, ContinuousLinearMap.id_apply, det2, mul_smul]
  · exact twist hA contDiffAt_const

lemma dens2 : M.density2Bundle.Good := by
  refine h.tensor (fun g => ?_) (fun A B g => ?_) (fun A hA => ?_)
  · rw [Mat.inv_one, Mat.det_one, one_pow, one_smul, Mat.tp_one, pull_apply, Mat.pull_one]
  · simp only [smul_apply, det2, mul_smul, pull_apply, Mat.tp_mm,
      Mat.pull_mm, Mat.smul_pull]
  · exact twist hA ((pull _).comp A (CAt.tp contDiffAt_id))

end Closed

section
variable (c : Chart d M) (p : M)

lemma vec_jac (v) :
    M.vecBundle.jac c p v = (c.jac p).mv v := rfl

lemma vec_ijac (v) :
    M.vecBundle.ijac c p v = (c.jac p).inv.mv v := rfl

lemma dens_jac (v) :
    M.densityBundle.jac c p v = ((c.jac p).inv.det ^ 2) * v := rfl

lemma dens_ijac (v) :
    M.densityBundle.ijac c p v = ((c.jac p).inv.inv.det ^ 2) * v := rfl

lemma dens2_jac (v) :
    M.density2Bundle.jac c p v = ((c.jac p).inv.det ^ 2) • v.pull (c.jac p).tp := rfl

lemma dens2_ijac (v) :
    M.density2Bundle.ijac c p v = ((c.jac p).inv.inv.det ^ 2) • v.pull (c.jac p).inv.tp := rfl

lemma contra2_jac (v) :
    M.contra2Bundle.jac c p v = v.pull (c.jac p).tp := rfl

lemma contra2_ijac (v) :
    M.contra2Bundle.ijac c p v = v.pull (c.jac p).inv.tp := rfl

lemma cov2_jac (v) :
    M.cov2Bundle.jac c p v = v.pull (c.jac p).inv := rfl

lemma cov2_ijac (v) :
    M.cov2Bundle.ijac c p v = v.pull (c.jac p).inv.inv := rfl

lemma cov2_coord (g : M → Mat d) : M.cov2Bundle.coord c g = c.metric g := rfl

end

namespace Bundle

/-- A smooth bundle of forms respecting transpose and positive definiteness. -/
structure Form (B : M.Bundle (Mat d)) : Prop extends B.Good where
  tp (c p v) : (B.jac c p v).tp = B.jac c p v.tp
  pos : ∀ ⦃c⦄, c ∈ M.charts → ∀ ⦃p⦄, p ∈ c.dom →
    ∀ {v}, v.PosDef → (B.jac c p v).PosDef
  ipos : ∀ ⦃c⦄, c ∈ M.charts → ∀ ⦃p⦄, p ∈ c.dom →
    ∀ {v}, v.PosDef → (B.ijac c p v).PosDef

namespace Form
variable {B : M.Bundle (Mat d)} (hB : B.Form) {c : Chart d M} {x : X d} {p : M}
  {v : Mat d} {f : M → Mat d}
include hB

lemma symm (hv : v.Symm) : (B.jac c p v).Symm := by
  rw [Mat.symm_iff_tp, hB.tp, hv.tp_eq]

lemma symm_iff (hc : c ∈ M.charts) (hp : p ∈ c.dom) :
    (B.jac c p v).Symm ↔ v.Symm := by
  have hi : Function.LeftInverse (B.ijac c p) (B.jac c p) := hB.left hc hp
  rw [Mat.symm_iff_tp, Mat.symm_iff_tp, hB.tp, hi.injective.eq_iff]

lemma symm_coord (hf : ∀ q, (f q).Symm) : (B.coord c f x).Symm :=
  hB.symm (hf _)

lemma pos_iff (hc : c ∈ M.charts) (hp : p ∈ c.dom) :
    (B.jac c p v).PosDef ↔ v.PosDef :=
  ⟨fun hv => hB.left hc hp v ▸ hB.ipos hc hp hv, hB.pos hc hp⟩

lemma pos_coord (hc : c ∈ M.charts) (hx : x ∈ c.box) (hf : ∀ q, (f q).PosDef) :
    (B.coord c f x).PosDef :=
  hB.pos hc (hB.closed.into hc hx) (hf _)

lemma pos_at (hc : c ∈ M.charts) (hp : p ∈ c.dom) :
    (B.coord c f (c.coord p)).PosDef ↔ (f p).PosDef := by
  rw [hB.at_coord hc hp, hB.pos_iff hc hp]

lemma symm_paste (hc : c ∈ M.charts) {u : X d → Mat d}
    (hu : ∀ x ∈ c.box, (u x).Symm) : (B.paste c u p).Symm := by
  by_cases hp : p ∈ c.dom
  · rw [← hB.symm_iff hc hp, B.paste_of_mem hp, hB.right hc hp]
    exact hu _ (hB.closed.maps hc hp)
  · rw [B.paste_of_notMem hp]; exact Mat.Symm.zero

end Form
end Bundle

namespace Closed
variable (h : M.Closed)
include h

omit h in
private lemma dInv {A : Mat d} (ha : A.det ≠ 0) : A.inv.det ≠ 0 := by
  rw [Mat.det_inv]
  exact inv_ne_zero ha

lemma covForm : M.cov2Bundle.Form where
  toGood := h.cov2
  tp _ _ v := Mat.tp_pull v _
  pos _ hc _ hp _ hv := hv.pull (dInv (h.det hc hp))
  ipos _ hc _ hp _ hv := hv.pull (dInv (dInv (h.det hc hp)))

lemma contraForm : M.contra2Bundle.Form where
  toGood := h.contra2
  tp _ _ v := Mat.tp_pull v _
  pos _ hc _ hp _ hv := hv.pull (by rw [Mat.det_tp]; exact h.det hc hp)
  ipos _ hc _ hp _ hv := hv.pull (by rw [Mat.det_tp]; exact dInv (h.det hc hp))

lemma densForm : M.density2Bundle.Form where
  toGood := h.dens2
  tp c p v := by rw [dens2_jac, Mat.tp_smul, Mat.tp_pull, dens2_jac]
  pos _ hc _ hp _ hv :=
    (h.contraForm.pos hc hp hv).smul (sq_pos_of_ne_zero (dInv (h.det hc hp)))
  ipos _ hc _ hp _ hv :=
    (h.contraForm.ipos hc hp hv).smul (sq_pos_of_ne_zero (dInv (dInv (h.det hc hp))))

end Closed
end Atlas

end

open ClosedPrep Global Global.HK

variable {M : Atlas 3}

lemma Atlas.Closed.y (h : M.Closed) : (yBundle M).Good := h.dens.prod h.vec

namespace ClosedPrep

lemma y_jac (c : Chart 3 M) (p : M) (v : Y) :
    (yBundle M).jac c p v = ((c.jac p).inv.det ^ 2 * v.1, (c.jac p).mv v.2) := rfl

lemma y_ijac (c : Chart 3 M) (p : M) (v : Y) :
    (yBundle M).ijac c p v = ((c.jac p).inv.inv.det ^ 2 * v.1, (c.jac p).inv.mv v.2) := rfl

lemma ecoord_fst (c : Chart 3 M) (v : CData M) :
    (ecoord M c v).1 = M.density2Bundle.coord c v.1 := rfl

lemma ecoord_snd (c : Chart 3 M) (v : CData M) :
    (ecoord M c v).2 = M.contra2Bundle.coord c v.2 := rfl

private def eLin (c : Chart 3 M) : CData M →ₗ[ℝ] CData (X 3) :=
  (M.density2Bundle.coordLinear c).prodMap (M.contra2Bundle.coordLinear c)

variable (c : Chart 3 M)

lemma ecoord_zero : ecoord M c 0 = 0 := map_zero (eLin c)

lemma ecoord_add (u v : CData M) :
    ecoord M c (u+v) = ecoord M c u + ecoord M c v := map_add (eLin c) u v

lemma ecoord_sub (u v : CData M) :
    ecoord M c (u-v) = ecoord M c u - ecoord M c v := map_sub (eLin c) u v

lemma ecoord_smul (r : ℝ) (u : CData M) :
    ecoord M c (r • u) = r • ecoord M c u := map_smul (eLin c) r u

lemma ecoord_sum {ι : Type*} (s : Finset ι) (f : ι → CData M) :
    ecoord M c (∑ i ∈ s, f i) = ∑ i ∈ s, ecoord M c (f i) := map_sum (eLin c) f s

end ClosedPrep

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
