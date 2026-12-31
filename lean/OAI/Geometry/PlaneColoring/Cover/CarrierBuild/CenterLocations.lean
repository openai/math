module

public import OAI.Geometry.PlaneColoring.Cover.CarrierBuild.Rules

/-!
# Center locations

Over a wheel vertex the disk's southern region is exactly the region
occupied by the wheel boss. Consequently boss sites still project onto
the wheel after resolving corners, and are connected because they were
connected before and have connected fibers.
-/

@[expose] public section
noncomputable section
open Set
namespace OAI.Geometry.PlaneColoring.Cover.CarrierBuild

variable {H : Cover} {P : Post} {G : H.Surgery P} {δ : ℝ}

lemma vertex_corner [H.Shapes] (W : Wheel H) (i) :
    (W.vert i).x ∈ corners H :=
  corner_of_vertex (Shape.kept_wheel W) (W.vert_mem i)

lemma vertex_in [H.Shapes] (W : Wheel H) (i) : (W.vert i).x ∈ W.K :=
  W.closed.frontier_subset (Shapes.vertex_front _ (W.vert_mem i))

lemma vertex_color [H.SignatureRules] (G : H.Surgery P) (W : Wheel H) (i)
    {a} (ha : a ∈ H.M (W.vert i).x) :
    P.color (G.corner (W.vert i).x a) = a := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := G.wheel_corner W i
  simp only [(W.vert i).crown.mem_iff_pairs,W.narrow,W.wide,
    Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with (rfl|rfl)|(rfl|rfl)
  · rw [h₁,G.boss_color]
  · rw [h₂,G.jump_color]
  · rw [h₄,G.arc_color]
  · rw [h₃,G.arc_color]

namespace Final
variable [H.Shapes] (F : Final G δ) (W : Wheel H) {x v : ℂ}

abbrev atVertex (i) := F.disk (vertex_corner W i)

lemma south (i) : (F.atVertex W i).south = W.center :=
  F.focus W _ (vertex_in W i)

variable [H.SignatureRules]

lemma vertex_read {i} (e : F.radial.proj x = (W.vert i).x)
    {t} (ht : t ∈ F.pal x) :
    P.color t ∈ (F.atVertex W i).pal x ∧
    G.corner (W.vert i).x (P.color t) = t := by
  rw [F.on_disk (vertex_corner W i) e] at ht
  obtain ⟨_,ha,rfl⟩ := ht
  rw [vertex_color G W i (((F.atVertex W i).legal x).subset ha)]
  exact ⟨ha,rfl⟩

omit [H.SignatureRules] in
lemma vertex_write {i a} (ha : a ∈ (F.atVertex W i).pal x) :
    F.radial.proj x = (W.vert i).x ∧ G.corner (W.vert i).x a ∈ F.pal x := by
  have e := (F.hit (vertex_corner W i)).mp ⟨_,ha⟩
  rw [F.on_disk (vertex_corner W i) e]
  exact ⟨e,a,ha,rfl⟩

lemma boss_region {i} :
    (G.boss W ∈ F.pal x ∧ F.radial.proj x = (W.vert i).x) ↔
    W.center ∈ (F.atVertex W i).pal x := by
  constructor
  · rintro ⟨h,e⟩
    exact G.boss_color W ▸ (F.vertex_read W e h).1
  · intro h
    rw [← (G.wheel_corner W i).1]
    exact (F.vertex_write W h).symm

lemma boss_disk (hv : v ∈ corners H) (hw : v ∈ W.K) :
    IsConnected {x | G.boss W ∈ F.pal x ∧ F.radial.proj x = v} := by
  obtain ⟨i,rfl⟩ := wheel_vertex W hv hw
  simp only [F.boss_region W]
  simpa only [F.south] using (F.atVertex W i).connected

omit [H.Shapes] [H.SignatureRules] in
lemma boss_loc (hx : G.boss W ∈ F.pal x) (hv : F.radial.proj x ∈ corners H) :
    F.radial.proj x ∈ W.K :=
  F.proj_disk hv rfl ▸ (G.boss_pos W).mp (F.position hx)

lemma boss_image :
    F.radial.proj '' {x | G.boss W ∈ F.pal x} =
      {y | G.boss W ∈ F.middle.pal y} := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    by_cases h : F.radial.proj x ∈ corners H
    · exact (F.middle.boss_corner W h).mpr (F.boss_loc W hx h)
    · exact (F.off h).subset hx
  · intro y hy
    by_cases h : y ∈ corners H
    · exact (F.boss_disk W h ((F.middle.boss_corner W h).mp hy)).nonempty
    · obtain ⟨x,rfl⟩ := F.radial.onto y
      exact ⟨x,(F.off h).symm.subset hy,rfl⟩

lemma boss_onto : F.proj '' {x | G.boss W ∈ F.pal x} = W.K := by
  rw [proj,image_comp,F.boss_image,F.middle.boss_image]

lemma boss_connected : IsConnected {x | G.boss W ∈ F.pal x} := by
  refine connected_of_image
    (proper_of_close F.radial.continuous F.radial.close).isClosedMap
    (F.closed.preimage (continuous_id.prodMk continuous_const)) ?_ ?_
  · rw [F.boss_image]
    exact F.middle.boss_connected W
  · rw [F.boss_image]
    intro y hy
    by_cases h : y ∈ corners H
    · exact (F.boss_disk W h ((F.middle.boss_corner W h).mp hy)).isPreconnected
    · apply Set.Subsingleton.isPreconnected
      rintro x ⟨_,(e : F.radial.proj x = y)⟩ z ⟨_,(e' : F.radial.proj z = y)⟩
      exact F.radial.unique (e.trans e'.symm) (e ▸ h)

lemma center_connected {c} (hc : P.Center c) : IsConnected {x | c ∈ F.pal x} := by
  obtain ⟨W,rfl⟩ := G.center_range hc
  exact F.boss_connected W

lemma center_pos {c} (hc : P.Center c) {z} (h : P.Pos c z) :
    ∃ x, F.proj x = z ∧ c ∈ F.pal x := by
  obtain ⟨W,rfl⟩ := G.center_range hc
  obtain ⟨x,hx,rfl⟩ := (F.boss_onto W).symm.subset ((G.boss_pos W).mp h)
  exact ⟨x,rfl,hx⟩

end Final
end OAI.Geometry.PlaneColoring.Cover.CarrierBuild
