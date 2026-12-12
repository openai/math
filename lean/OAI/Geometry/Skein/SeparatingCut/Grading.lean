import OAI.CategoryTheory.BigradedDG.Cochain
import OAI.Geometry.Skein.ConnectedComplement
import OAI.Geometry.Skein.SeparatingCut.Cutting
import OAI.Geometry.Skein.SeparatingCut.IndexedComparison

/-!
An additive invariant of the exterior surface determines a grading compatible with gluing and ball
substitution.
-/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

def ballSurface {m} {l : Fin m → FramedLink} {o : FramedLink} (D : BallDiagram l o) :=
  D.exteriorSurface ∩ closedDisk 4

/-- Images of compacta. -/
def homeoImage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {s : Set X} {f : X → Y}
    (h : IsCompact s) (hi : InjOn f s) (hc : ContinuousOn f s) :
    s ≃ₜ f '' s :=
  let e := Equiv.Set.imageOfInjOn f s hi
  letI := isCompact_iff_compactSpace.mp h
  show ↥s ≃ₜ ↥(f '' s) from
    Continuous.homeoOfEquivCompactToT2 (f := e)
      (Topology.IsInducing.subtypeVal.continuous_iff.mpr (ContinuousOn.domRestrict hc))

variable {S : Ambient}

inductive LinkSet : Set S.X → Prop where
  | void : LinkSet ∅
  | inY (L : Link S) {s} (_ : Nonempty (L.sheet.support ≃ₜ (s : Set S.X))) : LinkSet s
  | boundaryLink (L : FramedLink) {s} (_ : Nonempty (L.sheet.support ≃ₜ (s : Set S.X))) : LinkSet s

namespace Substitution
variable (P : Substitution S)

def patch := P.port.chart '' ballSurface P.ball

lemma patch_sub : P.patch ⊆ P.port.body :=
  image_mono inter_subset_right

def patchHomeo : (ballSurface P.ball : Type) ≃ₜ (P.patch : Type) :=
  homeoImage P.ball.compact_exterior (P.port.chart.injOn_source.mono
      (inter_subset_right.trans P.port.disk_subset_source))
    (P.port.chart.continuousOn.mono (inter_subset_right.trans P.port.disk_subset_source))

private def emb : ThreeSphere → S.X := fun y => P.port.chart y

private lemma sub : MapsTo ((↑) : ThreeSphere → AmbientSpace)
    P.output.sheet.support P.port.chart.source :=
  fun z _ => P.port.disk_subset_source (Metric.sphere_subset_closedBall z.prop)

def outputLinkHomeo :
    (P.output.sheet.support : Type) ≃ₜ (emb P '' P.output.sheet.support : Type) :=
  homeoImage P.output.closed.isCompact
    (P.port.chart.injOn_source.comp (Subtype.val_injective.injOn) P.sub)
    (P.port.chart.continuousOn.comp continuous_subtype_val.continuousOn P.sub)

lemma voids_disk : P.ball.ballInteriors ⊆ disk 4 :=
  iUnion_subset fun i => (P.ball.ball i).inside_sub.trans (P.ball.interior i)

lemma holes_eq : holes P.children = P.port.chart '' P.ball.ballInteriors := by
  ext x
  simp only [mem_holes, children, List.mem_ofFn, PuncturedSurface.ballInteriors, image_iUnion,
      mem_iUnion]
  have e (i) : (P.child i).port.inside = P.port.chart '' (P.ball.ball i).inside :=
    EmbeddedBall.place_inside _ _ P.port.preserves_orientation
      ((P.ball.interior i).trans (Metric.ball_subset_closedBall.trans P.port.disk_subset_source))
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, h⟩
    exact ⟨i, e i ▸ h⟩
  rintro ⟨i, h⟩
  exact ⟨_, ⟨i, rfl⟩, (e i).symm ▸ h⟩

lemma patch_mem_inside {x} (hx : x ∈ P.port.inside) :
    x ∈ P.patch ↔ P.insert.frame x ≠ 0 ∧ x ∉ holes P.children := by
  obtain ⟨z, hz, rfl⟩ := hx
  have g := Metric.ball_subset_closedBall hz
  rw [insert, FramedSubmanifold.frame_ne, FramedSubmanifold.mem_pushforward_apply _ _
      (P.port.disk_subset_source g),
    holes_eq, patch]
  have i := P.port.chart.injOn_source
  rw [show P.port.chart z ∈ P.port.chart '' ballSurface P.ball ↔ z ∈ _ from
    (i.mem_image_iff (inter_subset_right.trans P.port.disk_subset_source) (P.port.disk_subset_source g)),
    show P.port.chart z ∈ P.port.chart '' P.ball.ballInteriors ↔ z ∈ _ from
    (i.mem_image_iff ((P.voids_disk.trans Metric.ball_subset_closedBall).trans P.port.disk_subset_source)
      (P.port.disk_subset_source g))]
  exact and_iff_left g

lemma ne_zero_of_mem_sphere {z : AmbientSpace} (h : z ∈ unitSphere 4) : z ≠ 0 := by
  rintro rfl; simp [unitSphere] at h

private lemma trace (y : ThreeSphere) :
    P.port.chart y ∈ P.patch ↔ y ∈ P.output.sheet.support := by
  have g := Metric.sphere_subset_closedBall y.prop
  have d : (y : AmbientSpace) ∉ disk 4 := fun h => (le_of_eq y.prop.symm).not_gt h
  have ss : ballSurface P.ball ⊆ P.port.chart.source :=
    inter_subset_right.trans P.port.disk_subset_source
  rw [patch, P.port.chart.injOn_source.mem_image_iff ss (P.port.disk_subset_source g)]
  have h : (y : AmbientSpace) ∈ ballSurface P.ball ↔ (y : AmbientSpace) ∈ P.ball.surface.support :=
    (and_iff_left g).trans (and_iff_left (mt (fun h => P.voids_disk h) d))
  rw [h, ← FramedSubmanifold.frame_ne, (P.ball.outer_collar _ d).self_of_nhds,
      FramedSubmanifold.frame_ne]
  simpa using P.output.cone_radial 0 y

lemma trace_of_match {p} (h : P.parent.Matches p) (y : ThreeSphere) :
    p.frame (P.port.chart y) ≠ 0 ↔ y ∈ P.output.sheet.support := by
  have g := Metric.sphere_subset_closedBall y.prop
  have e := (h.collar y g (ne_zero_of_mem_sphere y.prop)).self_of_nhds
  have v := (P.port.chart.tangentIso (P.port.disk_subset_source g)).surjective
  have d : (y : AmbientSpace) ∈ P.output.cone.support ↔ y ∈ P.output.sheet.support := by
    simpa using P.output.cone_radial 0 y
  rw [← d, ← FramedSubmanifold.frame_ne]
  change (p.frame (P.port.chart y)).comp (P.port.chart.tangent y) = P.output.cone.frame y at e
  rw [← e]
  constructor
  · intro c he
    apply c
    ext u : 1
    obtain ⟨i, rfl⟩ := v u
    exact DFunLike.congr_fun he i
  · intro c he
    exact c (by rw [he, ContinuousLinearMap.zero_comp])

end Substitution

namespace RelativeFilling
variable {a b c : Boundary S}
section
variable {F G : RelativeFilling a b}

/-- Actual compact surface. -/
def exteriorSurface (F : RelativeFilling a b) := exteriorSupport a b F.slots F.sheet

lemma mem_exteriorSurface (F : RelativeFilling a b) (x : S.X) :
    x ∈ F.exteriorSurface ↔ F.frame x ≠ 0 ∧ x ∈ S.slab a.time b.time ∧ x ∉ holes F.slots :=
  and_congr F.frame_ne.symm Iff.rfl

namespace PlugAt
variable (h : PlugAt F G)

def others := holes (h.l ++ h.r)

lemma others_disj : Disjoint h.P.port.body h.others := by
  have t : (h.P.parent :: (h.l ++ h.r)).Pairwise Slot.Apart :=
    (F.valid.perm (h.first ▸ List.perm_middle)).apart
  apply Set.disjoint_left.mpr
  rintro x u w
  obtain ⟨s, g, k⟩ := (mem_holes _).mp w
  exact disjoint_left.mp ((List.pairwise_cons.mp t).1 s g) u (s.port.inside_sub k)

lemma fst_holes : holes F.slots = h.P.port.inside ∪ h.others := by
  rw [h.first,others,holes_append,holes_cons,holes_append, union_left_comm]
  rfl

lemma snd_holes : holes G.slots = holes h.P.children ∪ h.others := by
  rw [h.second, others, holes_append, holes_append, holes_append, union_left_comm]

lemma parent_mem : h.P.parent ∈ F.slots := by rw [h.first]; simp

lemma fst_on_body {x : S.X} (hx : x ∈ h.P.port.body) :
    x ∈ F.exteriorSurface ↔ F.frame x ≠ 0 ∧ x ∉ h.P.port.inside := by
  have a := S.gap_subset_slab (F.valid.fits _ h.parent_mem hx)
  rw [mem_exteriorSurface, and_iff_right a, fst_holes, mem_union, not_or, and_iff_left
    (Set.disjoint_left.mp h.others_disj hx)]

private lemma outside {x} (e : x ∉ h.P.port.inside) :
    x ∈ G.exteriorSurface ↔ x ∈ F.exteriorSurface := by
  have w : x ∉ holes h.P.children := by
    rw [h.P.holes_eq]
    exact fun k => e (image_mono h.P.voids_disk k)
  rw [mem_exteriorSurface, mem_exteriorSurface, h.fst_holes, h.snd_holes, mem_union, mem_union,
    not_or, not_or, and_iff_right e, and_iff_right w]
  refine and_congr_left_iff.mpr fun v => ?_
  exact by rw [h.unchange ⟨v.1, e⟩]

lemma patch_trace_body {x} (hx : x ∈ h.P.port.body) (e : x ∉ h.P.port.inside) :
    x ∈ F.exteriorSurface ↔ x ∈ Substitution.emb h.P '' h.P.output.sheet.support := by
  have m := F.valid.matchSlots _ h.parent_mem
  rw [h.fst_on_body hx, and_iff_left e]
  refine ⟨?_, fun v => ?_⟩
  · rw [h.P.port.body_eq] at hx
    obtain ⟨z, k, rfl⟩ := hx.resolve_left e
    exact fun h0 => ⟨⟨z, k⟩, (h.P.trace_of_match m ⟨z, k⟩).mp h0, rfl⟩
  obtain ⟨y, k, eq⟩ := v
  rw [← eq]
  exact (h.P.trace_of_match m _).mpr k

private lemma trace {x} (e : x ∉ h.P.port.inside) :
    x ∈ h.P.patch ↔ x ∈ Substitution.emb h.P '' h.P.output.sheet.support := by
  refine ⟨?_, fun ⟨y, w, eq⟩ => eq ▸ (Substitution.trace h.P y).mpr w⟩
  intro w
  have hx := h.P.patch_sub w
  rw [h.P.port.body_eq] at hx
  obtain ⟨z, k, rfl⟩ := hx.resolve_left e
  exact ⟨⟨z, k⟩, (Substitution.trace h.P ⟨z, k⟩).mp w, rfl⟩

lemma exteriorSurface : G.exteriorSurface = F.exteriorSurface ∪ h.P.patch := by
  ext x
  rw [mem_union]
  by_cases e : x ∈ h.P.port.inside
  · have g := h.P.port.inside_sub e
    have y := S.gap_subset_slab (F.valid.fits _ h.parent_mem g)
    rw [h.P.patch_mem_inside e, h.within e, mem_exteriorSurface, and_iff_right y, h.snd_holes,
      mem_union, not_or, and_iff_left (Set.disjoint_left.mp h.others_disj g), h.fst_on_body g]
    simp [e]
  rw [h.outside e, iff_self_or]
  intro w
  exact (h.patch_trace_body (h.P.patch_sub w) e).mpr ((h.trace e).mp w)

lemma overlap : LinkSet (F.exteriorSurface ∩ h.P.patch) := by
  rw [show F.exteriorSurface ∩ h.P.patch = Substitution.emb h.P '' h.P.output.sheet.support from ?_]
  · exact .boundaryLink _ ⟨h.P.outputLinkHomeo⟩
  ext x
  constructor
  · rintro ⟨f, w⟩
    exact (h.trace ((h.fst_on_body (h.P.patch_sub w)).mp f).2).mp w
  intro i
  have b : x ∈ h.P.port.boundary := by
    obtain ⟨y, _, rfl⟩ := i
    exact ⟨_, y.prop, rfl⟩
  have e := Set.disjoint_right.mp h.P.port.inside_disj_boundary b
  exact ⟨(h.patch_trace_body (h.P.port.boundary_sub b) e).mpr i, (h.trace e).mpr i⟩

end PlugAt

lemma agree_exteriorSurface (h : holes F.slots = holes G.slots)
    (e : EqOn F.frame G.frame (exterior a b F.slots)) : F.exteriorSurface = G.exteriorSurface := by
  ext x
  rw [mem_exteriorSurface, mem_exteriorSurface, ← h]
  exact and_congr_left_iff.mpr fun t => by rw [e t]

lemma Reparam.exteriorSurface (h : F.Reparam G) : F.exteriorSurface = G.exteriorSurface :=
  agree_exteriorSurface h.holes_eq h.frame

lemma push_exteriorSurface (F : RelativeFilling a b)
    (m : PositiveDiffeomorph S) (e : m.SupportedIn (S.gap a.time b.time)) :
    (F.push m e).exteriorSurface = m.f '' F.exteriorSurface :=
  push_exteriorSupport _ _ e _

end

variable (F : RelativeFilling b c) (G : RelativeFilling a b)

private lemma bounds (d : Boundary S) : d.time ∈ Icc (-3 : ℝ) 3 := by
  rcases d.levels_or_end with ⟨g,k⟩ | h
  · exact ⟨le_of_lt ((show (-3 : ℝ) < -1 by norm_num).trans g), k.le.trans (by norm_num)⟩
  rcases h.1 with e|e <;> simp only [e, mem_Icc] <;> norm_num

include F G in
lemma middle_level : b.time ∈ levels := by
  rcases b.levels_or_end with h|h
  · exact h
  exfalso
  rcases h.1 with e|e
  · exact G.valid.lt.not_ge (e ▸ (bounds a).1)
  exact F.valid.lt.not_ge (e ▸ (bounds c).2)

private def atHeight (u : ℝ) := fun y : S.Y => S.collar (u, y)

private lemma trace_atHeight (t : Cut S) (y : S.Y) :
    t.face.frame (atHeight t.time y) ≠ 0 ↔ y ∈ t.link.sheet.support := by
  rw [← FramedSubmanifold.frame_ne]
  have e := t.face.frame_apply (p := (t.time, y)) (t.in_collar y)
  constructor
  · intro h u
    apply h
    ext v : 1
    obtain ⟨i, rfl⟩ := (S.collar.tangentIso (t.in_collar y)).surjective v
    exact (e i).trans (DFunLike.congr_fun u i.2)
  intro h u
  apply h
  ext v : 1
  exact (e (0, v)).symm.trans (DFunLike.congr_fun u _)

lemma glue_exteriorSurface : (F.glue G).exteriorSurface = F.exteriorSurface ∪ G.exteriorSurface :=
  gluedExterior F G

lemma glue_overlap : LinkSet (F.exteriorSurface ∩ G.exteriorSurface) := by
  let t : Cut S := ⟨b.time, b.link, middle_level F G⟩
  have ht (x : S.X) (hx : S.height x = b.time) :
      x ∈ F.exteriorSurface ∩ G.exteriorSurface ↔ t.face.frame x ≠ 0 := by
    have ef : F.frame x = t.face.frame x := (F.valid.floor x hx).self_of_nhds
    have eg : G.frame x = t.face.frame x := (G.valid.ceiling x hx).self_of_nhds
    have af : x ∈ S.slab b.time c.time := ⟨hx.ge, hx.le.trans F.valid.lt.le⟩
    have ag : x ∈ S.slab a.time b.time := ⟨G.valid.lt.le.trans hx.ge, hx.le⟩
    have hf : x ∉ holes F.slots := fun h => (F.valid.holes_subset_gap h).1.ne' hx
    have hg : x ∉ holes G.slots := fun h => (G.valid.holes_subset_gap h).2.ne hx
    simp only [mem_inter_iff, mem_exteriorSurface, ef, eg, af, ag, hf, hg, not_false_eq_true,
        and_true,
      and_self]
  have e : F.exteriorSurface ∩ G.exteriorSurface = atHeight t.time '' t.link.sheet.support := by
    ext x
    constructor
    · intro g
      have hx := g.2.2.1.2.antisymm g.1.2.1.1
      have p : x ∈ S.collar.target := S.collar_target ▸ by
        rw [mem_preimage, hx]; exact t.wide
      have v : atHeight t.time (S.collar.symm x).2 = x := by
        show S.collar (b.time, _) = x
        rw [← (S.height_symm p).trans hx, Prod.mk.eta, S.collar.apply_symm_apply p]
      exact ⟨(S.collar.symm x).2, (trace_atHeight t _).mp (by rw [v]; exact (ht x hx).mp g), v⟩
    rintro ⟨y, q, rfl⟩
    exact (ht _ (S.collar_height _ (t.in_collar y))).mpr ((trace_atHeight t y).mpr q)
  rw [e]
  have g : MapsTo (fun y => (t.time, y)) t.link.sheet.support S.collar.source :=
    fun y _ => t.in_collar y
  exact .inY _ ⟨homeoImage t.link.closed.isCompact
    (S.collar.injOn_source.comp (fun _ _ _ _ e => congrArg Prod.snd e) g)
    (S.collar.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn g)⟩

end RelativeFilling

end

end OAI.Geometry.Skein.SeparatingCut

/-! ## Exterior degree shifts -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

structure GradingRule (S : Ambient) where
  quantumScale : ℤ
  surfaceInvariant : ∀ (A : Type) [TopologicalSpace A], ℤ
  homeo_invariant : ∀ {A B} [TopologicalSpace A] [TopologicalSpace B],
    A ≃ₜ B → surfaceInvariant A = surfaceInvariant B
  admissible : Set S.X → Prop
  surfaces {a b} (F : RelativeFilling a b) : admissible F.exteriorSurface
  ball (P : Substitution S) : admissible P.patch
  void : admissible ∅ ∧ surfaceInvariant (∅ : Set S.X) = 0
  torus {P : Set S.X} : Torus ≃ₜ P → admissible P ∧ surfaceInvariant P = 0
  union {P T : Set S.X} : admissible P → admissible T → LinkSet (P ∩ T) →
    admissible (P ∪ T) ∧ surfaceInvariant (↥(P ∪ T)) = surfaceInvariant P + surfaceInvariant T
  ball_ok : ∀ {r} {L : Fin r → FramedLink} {K} (D : BallDiagram L K),
    surfaceInvariant (ballSurface D) = quantumScale * S.ballData.qShift D

namespace GradingRule
variable {S : Ambient} {a b : Boundary S} (Q : GradingRule S)

def scale : Bidegree →+ Bidegree :=
  { toFun := fun i => (i.1, Q.quantumScale*i.2)
    map_zero' := by simp
    map_add' := fun i j => by simp [mul_add] }

/-- Surface shift. -/
def shift (F : RelativeFilling a b) := Q.surfaceInvariant F.exteriorSurface

def deg (F : RelativeFilling a b) := Q.scale (F.slots.map Slot.deg).sum + (0, Q.shift F)

lemma shift_push (F : RelativeFilling a b)
    (m : PositiveDiffeomorph S) (w : m.SupportedIn (S.gap a.time b.time)) :
    Q.shift (F.push m w) = Q.shift F := by
  rw [shift, F.push_exteriorSurface]
  exact Q.homeo_invariant (Homeomorph.image m.f.toHomeomorph F.exteriorSurface).symm

lemma deg_push (F : RelativeFilling a b) (m : PositiveDiffeomorph S)
    (w : m.SupportedIn (S.gap a.time b.time)) :
    Q.deg F = Q.deg (F.push m w) := by
  rw [deg, deg, Q.shift_push, RelativeFilling.push_slots, List.map_map]
  rfl

variable {F G : RelativeFilling a b}

lemma shift_perm (p : F.slots.Perm G.slots)
    (h : EqOn F.frame G.frame (S.slab a.time b.time)) : Q.shift F = Q.shift G := by
  have e := RelativeFilling.agree_exteriorSurface (F := F) (G := G)
    (by simp [holes, p.mem_iff]) (fun _ v => h v.1)
  rw [shift, shift, e]

lemma deg_perm (p : F.slots.Perm G.slots)
    (h : EqOn F.frame G.frame (S.slab a.time b.time)) : Q.deg F = Q.deg G := by
  rw [deg, deg, (p.map Slot.deg).sum_eq, Q.shift_perm p h]

lemma deg_swap (h : F.SwapAt G) : Q.deg F = Q.deg G := by
  have p : F.slots.Perm G.slots := by
    rw [h.first,h.second];exact (List.Perm.swap _ _ _).append_left _
  exact Q.deg_perm p h.fg

lemma deg_mix {c d} {K : RelativeFilling a b} (h : RelativeFilling.LinearAt c d F G K) :
    Q.deg F = Q.deg G ∧ Q.deg F = Q.deg K := by
  have e := RelativeFilling.agree_exteriorSurface (F := F) (G := G)
    (by simp [h.first,h.second]) (fun _ v => h.fg v.1)
  have k := RelativeFilling.agree_exteriorSurface (F := F) (G := K)
    (by simp [h.first,h.third]) (fun _ v => h.fk v.1)
  unfold deg shift
  rw [← e,← k,h.first,h.second,h.third]
  simp

lemma shift_reparam (h : F.Reparam G) : Q.shift F = Q.shift G := by
  rw [shift, h.exteriorSurface]; rfl

lemma deg_reparam (h : F.Reparam G) : Q.deg F = Q.deg G := by
  suffices e : F.slots.map Slot.deg = G.slots.map Slot.deg by rw [deg,deg,e,Q.shift_reparam h]
  have g := h.slots
  generalize F.slots = l, G.slots = u at g ⊢
  induction g with
  | nil => rfl
  | cons a _ ih => rw [List.map_cons,List.map_cons,ih,congrArg Slot.deg a.choose_spec.2]

lemma shift_plug (h : F.PlugAt G) :
    Q.shift G = Q.shift F + Q.quantumScale * S.ballData.qShift h.P.ball := by
  unfold shift
  rw [h.exteriorSurface, (Q.union (Q.surfaces F) (Q.ball h.P) h.overlap).2,
    ← Q.homeo_invariant h.P.patchHomeo, Q.ball_ok]

lemma deg_plug (h : F.PlugAt G) : Q.deg F = Q.deg G := by
  rw [deg,deg,Q.shift_plug h,h.first,h.second]
  simp only [Substitution.children, List.map_append, List.map_cons, List.sum_cons, List.sum_append,
    List.map_ofFn, List.sum_ofFn, map_add, Substitution.parent, outputDegree]
  rw [show Slot.deg ∘ h.P.child = h.P.deg from rfl,
    show (0, Q.shift F + Q.quantumScale*S.ballData.qShift h.P.ball) =
        (0, Q.shift F) + Q.scale (0, S.ballData.qShift h.P.ball) from rfl]
  abel

lemma deg_glue {c} (F : RelativeFilling b c) (G : RelativeFilling a b) :
    Q.deg (F.glue G) = Q.deg F + Q.deg G := by
  have e : Q.shift (F.glue G) = Q.shift F + Q.shift G := by
    unfold shift
    rw [F.glue_exteriorSurface, (Q.union (Q.surfaces _) (Q.surfaces _) (F.glue_overlap G)).2]
  unfold deg
  rw [F.glue_slots, List.map_append, List.sum_append, map_add, e,
    show (0, Q.shift F + Q.shift G) = ((0, Q.shift F) : Bidegree) + (0, Q.shift G) from rfl]
  abel

end GradingRule

end

end OAI.Geometry.Skein.SeparatingCut

/-! ## Graded ordinary relative modules -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open OAI.Algebra.BigradedComplex
variable {S : Ambient} {a b : Boundary S}

namespace GradingRule
variable (Q : GradingRule S)

private def onDeg (i : Degree) (F : RelativeFilling a b) := if Q.deg F = i then F.cls else 0

private lemma respects (i : Degree) :
    RelativeFilling.Respects (Q.onDeg i : RelativeFilling a b → _) where
  linear h := by
    unfold onDeg; rw [← (Q.deg_mix h).2, ← (Q.deg_mix h).1]
    split
    · exact RelativeFilling.cls_linear h
    simp
  swap h := by
    unfold onDeg; rw [Q.deg_swap h]
    split
    · exact RelativeFilling.cls_swap h
    simp
  reparam h := by unfold onDeg; rw [Q.deg_reparam h,RelativeFilling.cls_reparam h]
  move F m h := by unfold onDeg; rw [RelativeFilling.cls_move F m h,Q.deg_push F m h.within]
  plug h := by unfold onDeg; rw [Q.deg_plug h,RelativeFilling.cls_plug h]

def project (i : Degree) : RelativeModule a b →ₗ[ℂ] RelativeModule a b :=
  RelativeModule.lift (Q.respects i)

lemma project_cls (i : Degree) (F : RelativeFilling a b) :
    Q.project i F.cls = if Q.deg F = i then F.cls else 0 :=
  RelativeModule.lift_cls ..

variable (a b) in
def quotientGrading : Grading.Generators ℂ (RelativeModule a b) where
  proj := project Q
  IsGenerator i x := ∃ F : RelativeFilling a b, Q.deg F = i ∧ ∃ c : ℂ, x = c • F.cls
  spans p z add one x := by
    suffices ∀ t : ℂ, p (t • x) by simpa only [one_smul] using this 1
    induction x using RelativeModule.induction with
    | z => simpa
    | add _ _ h j => intros; rw [smul_add]; exact add _ _ (h _) (j _)
    | smul u y h => exact fun t => (smul_smul t u y).symm ▸ h (t*u)
    | gen F => exact fun t => one _ _ ⟨_,rfl,_,rfl⟩
  proj_eq_self := by rintro i _ ⟨F,rfl,c,rfl⟩; rw [map_smul,project_cls,ite_eq_left rfl]
  proj_eq_zero := by rintro i j _ ⟨F,rfl,c,rfl⟩ h; rw [map_smul,project_cls,ite_eq_right h.symm,smul_zero]

variable (a b) in
/-- Grading, h first. -/
def grading : Grading ℂ (RelativeModule a b) := (Q.quotientGrading a b).grading

lemma cls_mem (F : RelativeFilling a b) : F.cls ∈ (Q.grading a b).component (Q.deg F) :=
  (Q.quotientGrading a b).mem_component ⟨_, rfl, 1, (one_smul _ _).symm⟩

end GradingRule

end

end OAI.Geometry.Skein.SeparatingCut

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open IndexedComparison Filling
namespace GradingRule
variable {S : Ambient} (Q : GradingRule S) {n} {l : Fin n → FramedLink}

open OAI.Algebra.BigradedComplex

section
variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

def along (e : M ≃ₗ[ℂ] N) (P : Grading ℂ N) : Grading ℂ M where
  proj i := e.symm.toLinearMap ∘ₗ P.proj i ∘ₗ e.toLinearMap
  proj_idempotent := by simp [P.proj_idempotent]
  proj_orthogonal i j x n := by simp [P.proj_orthogonal i j _ n]
  spans p a h x := by
    suffices p (e.symm (e x)) from by simpa
    exact P.spans (fun y => p (e.symm y)) (by
      intro i j hi hj; rw [map_add]; apply a hi hj) (fun i y t =>
      h i _ (by simp [t])) (e x)

lemma along_mem (e : M ≃ₗ[ℂ] N) (P : Grading ℂ N) {i x} :
    x ∈ (along e P).component i ↔ e x ∈ P.component i := by
  rw [Grading.mem_component, Grading.mem_component, ← e.symm.injective.eq_iff, along]
  simp

end

def ordinaryGrading : Grading ℂ (LasagnaModule.ModuleOf S.orientation S.ballData) :=
  along (ordinaryEquiv S) (Q.grading S.lo S.hi)

lemma ordinaryGrading_mem {x i} :
    x ∈ Q.ordinaryGrading.component i ↔ ordinaryEquiv S x ∈ (Q.grading S.lo S.hi).component i :=
  along_mem ..

end GradingRule

end

end OAI.Geometry.Skein.SeparatingCut
