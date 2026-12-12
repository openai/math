import OAI.Geometry.ExoticSphere.DiskSubstitution.DiskLayouts

/-!
Compatible charts on a layout and its sublayouts compute the composite operation by substitution.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace DiskSubstitution
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.TangleCategory Skein.FramedFamily Diagram
open Skein.EnhancedSewing Skein.PhasedTangle Disk.Barrel Disk.Matching

variable {J L : Type} {M : J → Type} {r : ∀ j, M j → L}
variable {c : J → Inset} {e : ∀ j, M j → Inset} {d : L → Inset}
variable {p : J → Ends} {b : L → Ends} {q : Ends}
variable {w : BarrelFrame} {x : Solid}

/-- Slot charts agree with composition. -/
structure NestedCharts (r : ∀ j, M j → L) (c : J → Inset)
    (e : ∀ j, M j → Inset) (d : L → Inset) : Prop where
  split : InputPartition r
  maps (j i) : MapsTo (e j i).f barrel barrel
  inside (j i) : MapsTo (e j i).f bore bore
  germ (j i) : (c j).f ∘ (e j i).f =ᶠ[𝓝ˢ barrel] (d (r j i)).f

namespace NestedCharts
variable (g : NestedCharts r c e d)
include g

lemma joint (j i) (m : x ∈ barrel) :
    (c j).f ((e j i).f x) = (d (r j i)).f x :=
  ((g.germ j i).filter_mono (nhds_le_nhdsSet m)).eq_of_nhds

lemma read (j i) (w) :
    (e j i).read ((c j).read w) =ᶠ[𝓝ˢ barrel] (d (r j i)).read w :=
  (e j i).read_compare _ _ (g.germ j i)
    (fun _ t => (c j).pos _ ((g.maps j i).image_subset t)) .rfl

lemma area (j i) : (d (r j i)).area ⊆ (c j).area := by
  rintro _ ⟨_, m, rfl⟩
  exact ⟨_, g.maps j i m, g.joint j i m⟩

lemma slot (j i) : (d (r j i)).slot ⊆ (c j).slot := by
  rintro _ ⟨_, m, rfl⟩
  exact ⟨_, g.inside j i m, g.joint j i (bore_subset m)⟩

lemma image_slot (j i) (m : x ∈ barrel) :
    (c j).f x ∈ (d (r j i)).slot ↔ x ∈ (e j i).slot := by
  constructor
  · rintro ⟨y, k, f⟩
    exact ⟨_, k, (c j).inj (g.maps j i (bore_subset k)) m
      ((g.joint j i (bore_subset k)).trans f)⟩
  · rintro ⟨y, k, rfl⟩
    exact ⟨_, k, (g.joint j i (bore_subset k)).symm⟩

lemma subset_exterior : exterior c ⊆ exterior d := by
  intro _ m
  refine exterior_iff.mpr fun l => ?_
  obtain ⟨j, i, rfl⟩ := g.split.cover l
  exact fun k => exterior_iff.mp m j (g.slot j i k)

variable (h : SlotDiagram p q c w)

include h

lemma image_exterior (j) (m : x ∈ barrel) :
    (c j).f x ∈ exterior d ↔ x ∈ exterior (e j) := by
  rw [exterior_iff, exterior_iff]
  refine ⟨fun a i k => a _ ((g.image_slot j i m).mpr k), fun a l => ?_⟩
  obtain ⟨t, i, rfl⟩ := g.split.cover l
  by_cases p : j = t
  · subst t
    exact fun k => a i ((g.image_slot j i m).mp k)
  · exact fun k => disjoint_left.mp (h.disjoint p) ⟨_, m, rfl⟩ (g.slot t i k)

lemma inner (z : SlotDiagram b q d w) (j) :
    SlotDiagram (fun i => b (r j i)) (p j) (e j) ((c j).read w) where
  toTangle := h.jig j
  maps := g.maps j
  inside := g.inside j
  disjoint := by
    intro i i' n
    have n' : r j i ≠ r j i' := fun t => n (by cases (@g.split.1 ⟨j, i⟩ ⟨j, i'⟩ t); rfl)
    apply disjoint_left.mpr
    rintro _ ⟨_, m, rfl⟩ k
    exact disjoint_left.mp (z.disjoint n')
      ⟨_, m, (g.joint j i m).symm⟩ ((g.image_slot j i' (g.maps j i m)).mpr k)
  hems i := (boundaryGerm_congr (g.read j i w)).mpr (z.hems _)

lemma outer (k : ∀ j, SlotDiagram (fun i => b (r j i)) (p j) (e j) ((c j).read w)) :
    SlotDiagram b q d w where
  toTangle := h.toTangle
  maps l := by
    obtain ⟨j, i, rfl⟩ := g.split.cover l
    exact fun _ m => h.area j (g.area j i ⟨_, m, rfl⟩)
  inside l := by
    obtain ⟨j, i, rfl⟩ := g.split.cover l
    exact fun _ m => h.slot j (g.slot j i ⟨_, m, rfl⟩)
  disjoint := by
    intro l l' n
    obtain ⟨j, i, rfl⟩ := g.split.cover l
    obtain ⟨j', i', rfl⟩ := g.split.cover l'
    by_cases p : j = j'
    · subst j'
      have t : i ≠ i' := fun a => n (congrArg _ a)
      apply disjoint_left.mpr
      rintro _ ⟨_, m, rfl⟩ a
      rw [← g.joint j i m, g.image_slot j i' (g.maps j i m)] at a
      exact disjoint_left.mp ((k j).disjoint t) ⟨_, m, rfl⟩ a
    · exact (h.disjoint p).mono (g.area j i) (g.slot j' i')
  hems l := by
    obtain ⟨j, i, rfl⟩ := g.split.cover l
    exact (boundaryGerm_congr (g.read j i w)).mp ((k j).hems _)

variable (z : SlotDiagram b q d w)

include z

lemma subset_exteriorSupport : h.exteriorSupport ⊆ z.exteriorSupport :=
  fun _ m => ⟨m.1, g.subset_exterior m.2⟩

lemma image_exteriorSupport (j) (m : x ∈ barrel) :
    (c j).f x ∈ z.exteriorSupport ↔ x ∈ (g.inner h z j).exteriorSupport := by
  change (_ ∈ h.toTangle.support ∧ _) ↔ _
  rw [h.image_exteriorSupport j m, g.image_exterior h j m]
  rfl

lemma maps_exteriorSupport (j) : MapsTo (c j).f (g.inner h z j).exteriorSupport z.exteriorSupport :=
  fun _ m => (g.image_exteriorSupport h z j m.1.1).mpr m

lemma exteriorSupport_cases (m : x ∈ z.exteriorSupport) :
    x ∈ h.exteriorSupport ∨ ∃ j, x ∈ (c j).f '' (g.inner h z j).exteriorSupport := by
  by_cases a : x ∈ exterior c
  · exact .inl ⟨m.1, a⟩
  obtain ⟨j, y, n, rfl⟩ := mem_iUnion.mp (not_not.mp a)
  exact .inr ⟨j, _, (g.image_exteriorSupport h z j (bore_subset n)).mp m, rfl⟩

lemma actual (j i) :
    (z.jig (r j i)).actual = ((g.inner h z j).jig i).actual := by
  refine DecoratedTangle.unphased_ext (tangle_ext (cut_eq_iff.mpr ?_))
  intro _ m
  exact (((g.read j i w).filter_mono
    (nhds_le_nhdsSet (bore_subset m))).eq_of_nhds).symm

lemma op [Finite J] [Finite L] [∀ j, Finite (M j)] :
    h.op.subst (ports b) g.split (fun j => (g.inner h z j).op) = z.op := by
  apply z.identify
  · intro l x
    obtain ⟨j, i, rfl⟩ := g.split.cover l
    rw [Insertion.placements_subst]
    change chamberCoords ((h.op.placements j).f (((g.inner h z j).op.placements i).f x)) = _
    rw [h.aim, (g.inner h z j).aim, g.joint j i (chamberCoords_barrel x)]
  · change h.op.insert (fun j => (g.inner h z j).op.insert
      (fun i => (z.jig (r j i)).actual)) = h.toTangle.actual
    refine Eq.trans (congrArg h.op.insert (funext fun j => ?_)) h.hit
    exact (congrArg (g.inner h z j).op.insert (funext (g.actual h z j))).trans
      (g.inner h z j).hit

end NestedCharts

variable {a : Prop}

lemma clear_germ {f g : Solid → Solid} (h : Disk.Barrel.PlanarAt f x) (e : f =ᶠ[𝓝 x] g) :
    Disk.Barrel.PlanarAt g x :=
  ⟨e.eq_of_nhds ▸ h.level, by rw [← d_congr e]; exact h.up⟩

lemma clear_comp {f g : Solid → Solid}
    (p : SmoothAt ambientSpace ambientSpace f x) (q : SmoothAt ambientSpace ambientSpace g (f x))
    (u : Disk.Barrel.PlanarAt f x) (v : Disk.Barrel.PlanarAt g (f x)) :
    Disk.Barrel.PlanarAt (g ∘ f) x := by
  obtain ⟨s, h, e⟩ := u.up
  obtain ⟨t, k, j⟩ := v.up
  exact ⟨v.level, s*t, mul_pos h k, by
    rw [q.d_comp p, ContinuousLinearMap.comp_apply, e, map_smul, j, smul_smul]⟩

lemma upward_back {f : Solid → Solid} (u : Disk.Barrel.PlanarAt f x) (w : BarrelFrame) :
    0 < pullFrame ambientSpace (B := ambientSpace) f w x vertical 0 ↔ 0 < w (f x) vertical 0 := by
  obtain ⟨s, h, e⟩ := u.up
  change 0 < (w _ (derivAt ambientSpace ambientSpace f x vertical)) 0 ↔ _
  rw [e, map_smul]
  exact mul_pos_iff_of_pos_left h

lemma push_planarAt {c : Inset} (h : c.Planar) (m : x ∈ barrel)
    (t : DiskSubstitution.PlanarAt a (c.read w) x) :
    DiskSubstitution.PlanarAt a w (c.f x) :=
  ⟨(h _ m t.level).level, fun s => (upward_back (h _ m t.level) _).mp (t.upward s)⟩

structure PreservesPlane (c : Inset) : Prop where
  clear : c.Planar
  pull : ∀ y ∈ barrel, (c.f y).2 = 0 → y.2 = 0

namespace PreservesPlane

lemma planarAt {c : Inset} (g : PreservesPlane c) (m : x ∈ barrel)
    (t : DiskSubstitution.PlanarAt a w (c.f x)) :
    DiskSubstitution.PlanarAt a (c.read w) x :=
  ⟨g.pull _ m t.level, fun s =>
    (upward_back (g.clear _ m (g.pull _ m t.level)) _).mpr (t.upward s)⟩

lemma of_comp {c : Inset} {f : Solid → Solid}
    (g : PreservesPlane c) (p : SmoothAt ambientSpace ambientSpace f x) (h : f x ∈ barrel)
    (u : Disk.Barrel.PlanarAt (c.f ∘ f) x) :
    Disk.Barrel.PlanarAt f x := by
  have t := g.pull _ h u.level
  obtain ⟨r, hr, k⟩ := u.up
  obtain ⟨s, hs, v⟩ := (g.clear _ h t).up
  rw [(c.regular h).smoothAt.d_comp p, ContinuousLinearMap.comp_apply] at k
  exact ⟨t, r/s, div_pos hr hs, (c.regular h).bij.1 (by
    rw [k, map_smul, v, smul_smul, div_mul_cancel₀ _ hs.ne'])⟩

end PreservesPlane

namespace NestedCharts

variable (g : NestedCharts r c e d) (h : SlotDiagram p q c w) (z : SlotDiagram b q d w)

lemma planar (ph : h.Planar a) (pk : ∀ j, (g.inner h z j).Planar a) :
    z.Planar a := by
  constructor
  · intro l
    obtain ⟨j, i, rfl⟩ := g.split.cover l
    intro y m k
    have t := (pk j).clear i y m k
    exact clear_germ (clear_comp ((e j i).regular m).smoothAt
      ((c j).regular (g.maps j i m)).smoothAt t (ph.clear j _ (g.maps j i m) t.level))
      ((g.germ j i).filter_mono (nhds_le_nhdsSet m))
  · intro y k
    rcases g.exteriorSupport_cases h z k with u|⟨j,x,m,rfl⟩
    · exact ph.planarAt _ u
    · exact push_planarAt (ph.clear j) m.1.1 ((pk j).planarAt _ m)

lemma inner_planar (pz : z.Planar a) (j) (mi : PreservesPlane (c j)) :
    (g.inner h z j).Planar a where
  clear i y m n := mi.of_comp ((e j i).regular m).smoothAt (g.maps j i m)
    (clear_germ (pz.clear _ y m n)
      ((g.germ j i).symm.filter_mono (nhds_le_nhdsSet m)))
  planarAt _ m := mi.planarAt m.1.1 (pz.planarAt _ (g.maps_exteriorSupport h z j m))

end NestedCharts
end DiskSubstitution

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace DiskSubstitution
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.TangleCategory Skein.FramedFamily Diagram
open Skein.EnhancedSewing Skein.PhasedTangle Disk.Barrel Disk.Matching

variable {J L : Type} {M : J → Type} {r : ∀ j, M j → L}
variable {c : J → Inset} {e : ∀ j, M j → Inset} {d : L → Inset}
variable {p : J → Ends} {b : L → Ends} {q : Ends}
variable {w : BarrelFrame} {x : Solid}

section Dab

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]

/-- A compact piece parametrizing colors. -/
structure ColorPatch (X : Type) [TopologicalSpace X] (T : Set Y) where
  S : Set X
  compact : IsCompact S
  map : X → Y
  ct : ContinuousOn map S
  maps : MapsTo map S T
  coloring : LocallyConstantColor S

lemma colorPatch_dab {T : Set Y} {I : Type} [Finite I] (m : I → ColorPatch X T)
    (cover : ∀ y ∈ T, ∃ i, y ∈ (m i).map '' (m i).S)
    (glue : ∀ i j, ∀ x ∈ (m i).S, ∀ x' ∈ (m j).S,
      (m i).map x = (m j).map x' →
        (m i).coloring.color x = (m j).coloring.color x') :
    ∃ a : LocallyConstantColor T, ∀ i, ∀ x ∈ (m i).S,
      a.color ((m i).map x) = (m i).coloring.color x := by
  have e (y : Y) :
      ∃ b, ∀ i, ∀ x ∈ (m i).S, (m i).map x = y → b = (m i).coloring.color x := by
    by_cases h : y ∈ T
    · obtain ⟨i, x, g, rfl⟩ := cover y h
      exact ⟨_, fun j z k f => glue i j x g z k f.symm⟩
    · exact ⟨false, fun i _ k f => (h (f ▸ (m i).maps k)).elim⟩
  choose v hv using e
  have ct : ContinuousOn v T := by
    rw [continuousOn_iff_isClosed]
    intro U k
    have part i : IsCompact ((m i).coloring.color ⁻¹' U ∩ (m i).S) := by
      obtain ⟨W, f, g⟩ := continuousOn_iff_isClosed.mp (m i).coloring.continuousOn U k
      rw [g]
      exact (m i).compact.inter_left f
    refine ⟨⋃ i, (m i).map '' ((m i).coloring.color ⁻¹' U ∩ (m i).S),
      isClosed_iUnion_of_finite (fun i => ((part i).image_of_continuousOn
        ((m i).ct.mono inter_subset_right)).isClosed), ?_⟩
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_iUnion]
    constructor
    · rintro ⟨a, b⟩
      obtain ⟨i, x, k, rfl⟩ := cover y b
      exact ⟨⟨i, x, ⟨show (m i).coloring.color x ∈ U from hv _ i _ k rfl ▸ a, k⟩, rfl⟩, b⟩
    · rintro ⟨⟨i, x, ⟨a, b⟩, rfl⟩, k⟩
      exact ⟨by rw [hv _ i _ b rfl]; exact a, k⟩
  exact ⟨LocallyConstantColor.make ct, fun i _ k => (LocallyConstantColor.make_eq ct
        ((m i).maps k)).trans (hv _ i _ k rfl)⟩

end Dab

namespace NestedCharts
variable (g : NestedCharts r c e d) (h : SlotDiagram p q c w) (z : SlotDiagram b q d w)
variable {I : L → Type} (f : ∀ l, Disk.Matching.Coloring (I l))

abbrev combinedColors :=
  h.palette (fun j => (g.inner h z j).palette (fun i => f (r j i)))

structure Agrees (A : (z.palette f).color) (a : (g.combinedColors h z f).color) : Prop where
  color : EqOn A.color a.color h.exteriorSupport
  part (j) : EqOn (A.color ∘ (c j).f) (a.spot j).color (g.inner h z j).exteriorSupport
  spot (j i) : A.spot (r j i) = (a.spot j).spot i

lemma global_unique {A B a}
    (i : g.Agrees h z f A a) (k : g.Agrees h z f B a) :
    A = B := by
  refine Coloring.ext ?_ ?_
  · intro _ m
    rcases g.exteriorSupport_cases h z m with t|⟨j,_,t,rfl⟩
    · exact (i.color t).trans (k.color t).symm
    · exact (i.part j t).trans (k.part j t).symm
  · intro l
    obtain ⟨j, t, rfl⟩ := g.split.cover l
    exact (i.spot ..).trans (k.spot ..).symm

lemma nested_unique {A a b}
    (i : g.Agrees h z f A a) (k : g.Agrees h z f A b) :
    a = b :=
  Coloring.ext (i.color.symm.trans k.color)
    (fun j => Coloring.ext ((i.part j).symm.trans (k.part j))
      (fun _ => (i.spot ..).symm.trans (k.spot ..)))

lemma nest (A : (z.palette f).color) :
    ∃ a, g.Agrees h z f A a := by
  have ct := A.continuousOn.mono (g.subset_exteriorSupport h z)
  have ct' j : ContinuousOn (A.color ∘ (c j).f) (g.inner h z j).exteriorSupport :=
    A.continuousOn.comp (fun _ m => ((c j).regular m.1.1).smoothAt.continuous.continuousWithinAt)
      (g.maps_exteriorSupport h z j)
  let s (j) : ((g.inner h z j).palette (fun i => f (r j i))).color :=
    ⟨LocallyConstantColor.make (ct' j), fun i => A.spot (r j i), fun i t => by
      refine (A.lip _ t).trans (List.ofFn_inj.mpr (funext fun n => ?_))
      exact (congrArg A.color
        (g.joint j i ((b (r j i)).endpoint_rim t n).1).symm).trans
        (LocallyConstantColor.make_eq (ct' j) ((g.inner h z j).boundary_in_skin i t n)).symm⟩
  refine ⟨⟨LocallyConstantColor.make ct, s, ?_⟩, ⟨(LocallyConstantColor.make_eq ct).symm,
        fun j => (LocallyConstantColor.make_eq (ct' j)).symm,
    fun _ _ => rfl⟩⟩
  intro j t
  refine ((g.inner h z j).edge _ _ _).trans (List.ofFn_inj.mpr (funext fun n => ?_))
  exact (LocallyConstantColor.make_eq (ct' j) ((g.inner h z j).seal_exteriorSupport t n)).trans
    (LocallyConstantColor.make_eq ct (h.boundary_in_skin j t n)).symm

private lemma agree_edge (a : (g.combinedColors h z f).color)
    (j) (m : x ∈ barrel) (k : (c j).f x ∈ h.exteriorSupport) :
    (a.spot j).color x = a.color ((c j).f x) := by
  obtain ⟨s, i, rfl⟩ := (h.slot_exteriorSupport j m).mp k
  exact congrFun (List.ofFn_inj.mp
    (((g.inner h z j).edge _ _ _).symm.trans (a.lip j s))) i

private def blend (a : (g.combinedColors h z f).color) :
    Option J → ColorPatch Solid z.exteriorSupport
  | none => ⟨_, h.compact_exteriorSupport, id, continuousOn_id, g.subset_exteriorSupport h z, a.toLocallyConstantColor⟩
  | some j => ⟨_, (g.inner h z j).compact_exteriorSupport, (c j).f,
      fun _ m => ((c j).regular m.1.1).smoothAt.continuous.continuousWithinAt,
      g.maps_exteriorSupport h z j, (a.spot j).toLocallyConstantColor⟩

variable [Finite J]

private lemma splice (a : (g.combinedColors h z f).color) :
    ∃ D : LocallyConstantColor z.exteriorSupport, EqOn D.color a.color h.exteriorSupport ∧
      ∀ j, EqOn (D.color ∘ (c j).f) (a.spot j).color (g.inner h z j).exteriorSupport := by
  obtain ⟨D, t⟩ := colorPatch_dab (g.blend h z f a) (by
    intro y m
    rcases g.exteriorSupport_cases h z m with t|⟨j,t⟩
    · exact ⟨none, y, t, rfl⟩
    · exact ⟨some j,t⟩) (by
    rintro (_|i) (_|j) <;> simp only [blend,id_eq] <;> intro x mx y my
    · rintro rfl; rfl
    · rintro rfl
      exact (g.agree_edge h z f a j my.1.1 mx).symm
    · rintro rfl
      exact g.agree_edge h z f a i mx.1.1 my
    · intro k
      by_cases n : j = i
      · subst j
        rw [(c i).inj mx.1.1 my.1.1 k]
      have s : (c i).f x ∈ h.exteriorSupport := by
        refine ⟨(g.maps_exteriorSupport h z i mx).1,
          (h.image_exterior i mx.1.1).mpr ⟨mx.1.1, fun ix => ?_⟩⟩
        exact disjoint_left.mp (h.disjoint n) ⟨y, my.1.1, rfl⟩ ⟨x, ix, k⟩
      rw [g.agree_edge h z f a i mx.1.1 s, k,
        g.agree_edge h z f a j my.1.1 (k ▸ s)])
  exact ⟨D, fun _ k => t none _ k, fun j _ k => t (some j) _ k⟩

lemma paste (a : (g.combinedColors h z f).color) :
    ∃ A, g.Agrees h z f A a := by
  obtain ⟨D, u, v⟩ := g.splice h z f a
  let s := g.split.assembleFamily (fun l => (f l).color) (fun j i => (a.spot j).spot i)
  have eq (j i) : s (r j i) = (a.spot j).spot i := g.split.pack_apply ..
  refine ⟨⟨D, s, ?_⟩, ⟨u, v, eq⟩⟩
  intro l t
  obtain ⟨j, i, rfl⟩ := g.split.cover l
  rw [eq]
  refine ((a.spot j).lip i t).trans (List.ofFn_inj.mpr (funext fun n => ?_))
  rw [← g.joint j i ((b (r j i)).endpoint_rim t n).1]
  exact (v j ((g.inner h z j).boundary_in_skin i t n)).symm

lemma colors_compatible :
    ((z.palette f).reindex (g.split.marks I)).Similar (g.combinedColors h z f) := by
  choose u eu using g.nest h z f
  choose v ev using g.paste h z f
  refine ⟨⟨⟨u, v, fun A => g.global_unique h z f (ev _) (eu A),
    fun a => g.nested_unique h z f (eu _) (ev a)⟩,
    fun A => List.ofFn_inj.mpr (funext fun i =>
      ((eu A).color (h.seal_exteriorSupport false i)).symm),
    fun A => List.ofFn_inj.mpr (funext fun i =>
      ((eu A).color (h.seal_exteriorSupport true i)).symm),
    ?_⟩⟩
  rintro ⟨j, i, n⟩ A
  exact congrArg ((f _).mark n) ((eu A).spot j i).symm

open OAI.Algebra.BigradedComplex
variable [Finite L] [∀ j, Finite (M j)]
variable {F : TangleOperad} {Q : GradedRealization F} {P : F.OperadLaws}

lemma passes (x : ∀ l, (F.disk (b l)).Dotted (I l)) (t : Degree) :
    Q.Realizes q (z.palette f) (z.pointedEvaluation P x) t ↔
    Q.Realizes q (g.combinedColors h z f) (h.pointedEvaluation P fun j =>
      (g.inner h z j).pointedEvaluation P fun i => x (r j i)) t := by
  have c := P.subst_dotted (indices p) q.index h.op (indices b)
    g.split (fun j => (g.inner h z j).op) x
  rw [show _ = z.op from g.op h z] at c
  have a := g.colors_compatible h z f
  exact ⟨fun k => ((k.reindex _).similar a).copy c, fun k =>
    ((k.copy c.symm).similar a.symm).of_reindex (g.split.marks I).surjective⟩

private lemma sum_nested_degrees (hr : InputPartition r) (s : ℤ) (t : J → ℤ) (a : L → Degree) :
    (0, s) + ∑ᶠ j, ((0, t j) + ∑ᶠ i, a (r j i)) =
    (0, s + ∑ᶠ j, t j) + ∑ᶠ l, a l := by
  let := Fintype.ofFinite J
  let := Fintype.ofFinite L
  let : ∀ j, Fintype (M j) := fun j => Fintype.ofFinite _
  have e := Equiv.sum_comp (Equiv.ofBijective _ hr) a
  rw [Fintype.sum_sigma] at e
  have w : ∑ j, ∑ i, a (r j i) = ∑ l, a l := e
  simp only [finsum_eq_sum_of_fintype, Finset.sum_add_distrib, w, ← add_assoc]
  congr 1
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]

lemma evaluationRule {s : ℤ} {t : J → ℤ}
    (u : h.EvaluationRule Q P s) (v : ∀ j, (g.inner h z j).EvaluationRule Q P (t j)) :
    z.EvaluationRule Q P (s + ∑ᶠ j, t j) := by
  intro I f a x k
  apply (g.passes h z f x _).mpr
  exact (u (fun j => v j (fun i => k (r j i)))).cast (sum_nested_degrees g.split s t a)

lemma hasEvaluation {a : Prop}
    (u : h.HasEvaluation Q P a) (v : ∀ j, (g.inner h z j).HasEvaluation Q P a) :
    z.HasEvaluation Q P a := by
  obtain ⟨_, i, u⟩ := u
  choose t j v using v
  exact ⟨_, g.evaluationRule h z i j, fun k => by simp [u k, fun w => v w k]⟩

end NestedCharts
end DiskSubstitution

end

end OAI.Geometry.ExoticSphere
