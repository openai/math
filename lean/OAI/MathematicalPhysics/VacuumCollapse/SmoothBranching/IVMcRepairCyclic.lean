module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVSquareTube
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabHaBasic
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.ClipAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringAct
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegLocalBoot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierPeriodic
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Cyclic calculus: composition, jets, and products
-/

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set SmoothBranching.Ground Stabilization.Branching.Ground Filter SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg
open scoped FastInstances Topology ContDiff Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix

@[expose] public section

section Composition
open SmoothBranching.Ultra Stabilization.Branching.Ultra

theorem Gauge.Valid.box_bound_from {E : Type} [AddCommGroup E] [Module ℝ E]
    {p : Gauge E} (hp : p.Valid) {x : E} (hx : p.mem x)
    {B : Hy Box} {y : HC E} (hy : y - x ≺₀g[p.box B] 1) :
    y ≲g[p.box B] 1 := by
  have pv := hp.evValid
  exact ((pv.box B).add hy.bound ((hp.bound_const hx).const_box pv B)).congr
    (.of_forall (by exact sub_add_cancel _ _))

namespace Ground

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {P : ℝ} {k d : ℕ} {f : E → F} {u : Ground E}

theorem smoothNear_iso_of_closure [FiniteDimensional ℝ E]
    (hf : ∀ x ∈ closure (range u.uncurry), ContDiffAt ℝ (d+k : ℕ) f x)
    (hu : (Iso k univ).mem u) :
    (Iso k univ).SmoothNear (Iso k univ) d (fun v t x => f (v t x)) u := by
  refine Gauge.SmoothNear.of_ultra Iso_valid Iso_valid hu fun B hd v ht => ?_
  have hv := Iso_valid.box_bound_from hu ht
  let S := closure (range u.uncurry)
  have hc : IsCompact S := by
    obtain ⟨C,hC⟩ := hu
    refine ((Metric.isBounded_closedBall (x := (0:E)) (r := C)).subset ?_).isCompact_closure
    rintro _ ⟨z,rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Iso_eval hC trivial _
  have op : IsOpen {x | ContDiffAt ℝ (d+k : ℕ) f x} :=
    isOpen_iff_mem_nhds.mpr fun _ h => ContDiffAt.eventually h
      (fun h => ENat.natCast_ne_top _ (WithTop.coe_injective h))
  obtain ⟨r,pos,sub⟩ := hc.exists_cthickening_subset_open op hf
  refine hv.box_iso_comp hd hc.cthickening ?_ (fun _ h => sub h)
  filter_upwards [(Iso_evValid.box B).little_one.mp ht r pos] with _ h
  intro _ hs t _ x
  refine Metric.mem_cthickening_of_dist_le _ (u t x) r S
    (subset_closure ⟨_,uncurry_tx ..⟩) ?_
  rw [dist_eq_norm]
  exact Iso_eval (Gauge.box_vertex h hs) trivial x

omit [NormedSpace ℝ E] in
theorem op_cyclic_iso :
    ((Cyclic (E := E) P k).op (Iso k univ)).mem id := by
  exact ⟨1,zero_le_one,fun _ _ h => by rw [one_mul]; exact h.2⟩

theorem smoothNear_cyclic_of_closure [FiniteDimensional ℝ E]
    (hf : ∀ x ∈ closure (range u.uncurry), ContDiffAt ℝ (d+k : ℕ) f x)
    (hu : (Cyclic P k).mem u) :
    (Cyclic P k).SmoothNear (Cyclic P k) d (fun v t x => f (v t x)) u := by
  refine ((smoothNear_iso_of_closure hf (cyclic_mem.mp hu).2.2).change_src
    cyclic_valid hu op_cyclic_iso).pullOn cyclic_valid ?_
  filter_upwards [cyclic_valid.around_mem hu] with v hv
  obtain ⟨a,b,_⟩ := cyclic_mem.mp hv
  refine ⟨fun t _ x n => congrArg f (a t trivial x n), fun t => ?_⟩
  simp only [b t]

omit [NormedSpace ℝ E] in
theorem isCompact_range_cyclic (hu : (Cyclic P k).mem u) (hp : 0 < P)
    (hc : Continuous u.uncurry) : IsCompact (range u.uncurry) := by
  obtain ⟨a,b,_⟩ := cyclic_mem.mp hu
  let D := Icc 0 (0+P) ×ˢ Icc 0 ((0:V 3)+1)
  have eq : range u.uncurry = u.uncurry '' (txCLE 3 '' D) := by
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨z,rfl⟩
    obtain ⟨t,ht,h⟩ := (b.image_Icc hp 0).symm.subset (mem_range_self (z 0))
    obtain ⟨x,hx,e⟩ := ((a (z 0) trivial).range_eq 0).subset (mem_range_self (sp z))
    refine ⟨_, ⟨(t,x), ⟨ht,hx⟩, rfl⟩, ?_⟩
    rw [txCLE_apply, uncurry_tx, h]
    exact e
  rw [eq]
  exact ((isCompact_Icc.prod isCompact_Icc).image (txCLE 3).continuous).image hc

theorem smoothNear_cyclic_of_range [FiniteDimensional ℝ E] (hp : 0 < P)
    (hf : ∀ t x, ContDiffAt ℝ (d+k : ℕ) f (u t x)) (hu : (Cyclic P k).mem u)
    (hc : Continuous u.uncurry) :
    (Cyclic P k).SmoothNear (Cyclic P k) d (fun v t x => f (v t x)) u := by
  refine smoothNear_cyclic_of_closure ?_ hu
  rw [(isCompact_range_cyclic hu hp hc).isClosed.closure_eq]
  rintro _ ⟨z,rfl⟩
  exact hf _ _

theorem smoothNear_cyclic [FiniteDimensional ℝ E] (hf : ContDiff ℝ ∞ f)
    (hu : (Cyclic P k).mem u) :
    (Cyclic P k).SmoothNear (Cyclic P k) d (fun v t x => f (v t x)) u :=
  smoothNear_cyclic_of_closure (fun _ _ => (hf.of_le (WithTop.coe_le_coe.mpr
    (show ((d+k : ℕ):ℕ∞) ≤ ⊤ from le_top))).contDiffAt) hu

end Ground
end Composition

namespace Gauge

/-- A map linear and bounded on the gauge domain is smooth there, regardless of
its behavior elsewhere. -/
theorem SmoothNear.linearOn {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {p : Gauge E} {q : Gauge F} {x : E} {d : ℕ}
    (hp : p.Valid) (hq : q.Valid) (hx : p.mem x) (L : E → F)
    (ha : ∀ ⦃x y⦄, p.mem x → p.mem y → L (x+y) = L x + L y)
    (hc : ∀ (c : ℝ) ⦃x⦄, p.mem x → L (c • x) = c • L x)
    (hm : (p.op q).mem L) :
    p.SmoothNear q d L x := by
  let M : hp.Space →ₗ[ℝ] F :=
    { toFun := fun x => L x.val
      map_add' := fun x y => ha x.mem y.mem
      map_smul' := fun c x => hc c x.mem }
  obtain ⟨C, pos, h⟩ := hm
  let x' : hp.Space := ⟨x, hx⟩
  exact (hp.smoothNear_src_iff (x := x')).mpr
    (.linear ofNorm_valid hq ⟨‖x'‖, le_rfl⟩ M
      ⟨C, pos, fun _ _ h' => h (Valid.Space.ball_iff.mpr h')⟩)

end Gauge
namespace Ground

variable {P : ℝ} {k : ℕ}

theorem cyclic_class {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : Ground E} (h : (Cyclic P k).mem u) {j : ℕ} (hj : j < k) :
    u.Class j univ :=
  let ⟨_, h⟩ := (cyclic_mem.mp h).2.2
  Iso_class (Iso_of_le h hj) isOpen_univ

theorem cyclic_continuous {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : Ground E} (h : (Cyclic P k).mem u) (hk : 1 ≤ k) : Continuous u.uncurry :=
  continuous_iff_continuousAt.mpr fun _ =>
    ((cyclic_class h (j := 0) hk).at trivial).continuousAt

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.SmoothNear.lower_cyclic
    {E F : Type} [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : Gauge E} {d : ℕ} {f : E → Ground F} {x : E}
    (h : p.SmoothNear (Cyclic P k) d f x) {j : ℕ} (hj : j ≤ k) :
    p.SmoothNear (Cyclic P j) d f x :=
  h.change_tgt cyclic_valid ⟨1, zero_le_one, fun _ r h => (one_mul r).symm ▸ cyclic_of_le h hj⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {r : ℝ} {u v : Ground E} {d : ℕ}

theorem cyclic_j1 (hk : 1 ≤ k) (hu : Cyclic P (k+1) u r) :
    Cyclic P k u.j1 r :=
  ⟨⟨fun _ _ => Ha.tper_j1 (fun _ => hu.1.1 _ trivial) _, Ha.periodic_j1 hu.1.2⟩,
   Iso_j1 hu.2 (cyclic_class (k := k+1) ⟨_, hu⟩ (by omega)) .univ⟩

theorem cyclic_j1_add (hu : (Cyclic P k).mem u) (hv : (Cyclic P k).mem v) (hk : 1 < k) :
    (u+v).j1 = u.j1 + v.j1 :=
  funext fun _ => ((cyclic_class hu hk).j1_add (cyclic_class hv hk)) trivial

theorem smoothNear_cyclic_j1 (hk : 1 ≤ k) (hu : (Cyclic P (k+1)).mem u) :
    (Cyclic P (k+1)).SmoothNear (Cyclic P k) d j1 u :=
  .linearOn cyclic_valid cyclic_valid hu _
    (fun _ _ h h' => cyclic_j1_add h h' (by omega))
    (fun a _ _ => j1_smul a _)
    ⟨1, zero_le_one, fun _ r h => (one_mul r).symm ▸ cyclic_j1 hk h⟩

theorem cyclic_j2 (hk : 1 ≤ k) (hu : Cyclic P (k+2) u r) :
    Cyclic P k u.j2 r :=
  ⟨⟨fun _ _ => Ha.tper_j2 (fun _ => hu.1.1 _ trivial) _, Ha.periodic_j2 hu.1.2⟩,
   Iso_j2 hu.2 (cyclic_class (k := k+2) ⟨_, hu⟩ (by omega)) .univ⟩

theorem cyclic_j2_add (hu : (Cyclic P k).mem u) (hv : (Cyclic P k).mem v) (hk : 2 < k) :
    (u+v).j2 = u.j2 + v.j2 :=
  funext fun _ => ((cyclic_class hu hk).j2_add (cyclic_class hv hk)) trivial

theorem smoothNear_cyclic_j2 (hk : 1 ≤ k) (hu : (Cyclic P (k+2)).mem u) :
    (Cyclic P (k+2)).SmoothNear (Cyclic P k) d j2 u :=
  .linearOn cyclic_valid cyclic_valid hu _
    (fun _ _ h h' => cyclic_j2_add h h' (by omega))
    (fun a _ _ => j2_smul a _)
    ⟨1, zero_le_one, fun _ r h => (one_mul r).symm ▸ cyclic_j2 hk h⟩

end Ground

variable {P : ℝ} {k : ℕ}
  {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

theorem Ground.cyclic_prod {u : Ground E} {v : Ground F} {r : ℝ}
    (hu : Cyclic P k u r) (hv : Cyclic P k v r) :
    Cyclic P k (fun t x => (u t x, v t x)) r := by
  refine ⟨⟨fun _ ht _ _ => Prod.ext (hu.1.1 _ ht ..) (hv.1.1 _ ht ..), ?_⟩, ?_⟩
  · intro t
    simp only [hu.1.2 t, hv.1.2 t]
  · change Iso k univ (fun t x => (u t x, v t x)) r
    rw [← IsoOn_univ, IsoOn_prod_iff, IsoOn_univ, IsoOn_univ]
    exact ⟨hu.2, hv.2⟩

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

theorem Gauge.SmoothNear.pair_cyclic
    {A : Type} [AddCommGroup A] [Module ℝ A] {p : Gauge A} {d : ℕ} {a : A}
    {f : A → Ground E} {g : A → Ground F}
    (hf : p.SmoothNear (Cyclic P k) d f a) (hg : p.SmoothNear (Cyclic P k) d g a) :
    p.SmoothNear (Cyclic P k) d (fun b t x => (f b t x, g b t x)) a :=
  (hf.pair hg).map cyclic_valid
    { toFun := fun uv t x => (uv.1 t x, uv.2 t x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ⟨1, zero_le_one, fun _ r h => (one_mul r).symm ▸ cyclic_prod h.1 h.2⟩

end

/-!
## Readiness in a cyclic neighborhood
-/

section

variable {k : ℕ} {P : ℝ} {γ : ℕ} {u : Ground (Ten ℝ)} [ClipAPI]

/-- Uniform readiness in the cyclic topology. -/
public theorem Ha.Ready.around_cyclic (h : Ready γ univ u)
    (hu : (Cyclic P k).mem u) (hp : 0 < P) (hk : 1 ≤ k) :
    ∀ᶠ v in (Cyclic P k).around u, Ready γ univ v := by
  have hc := cyclic_continuous hu hk
  obtain ⟨r, hr, sub⟩ := (isCompact_range_cyclic hu hp hc).exists_cthickening_subset_open
    (ClipAPI.isOpen_safe γ) (by rintro _ ⟨_, rfl⟩; exact h _ _ trivial)
  filter_upwards [cyclic_valid.around_ball (x := u) hr] with v hv t x _
  apply sub
  refine Metric.mem_cthickening_of_dist_le _ (u t x) _ _ ⟨_, uncurry_tx ..⟩ ?_
  rw [dist_eq_norm]
  exact Iso_eval hv.2 trivial x

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
