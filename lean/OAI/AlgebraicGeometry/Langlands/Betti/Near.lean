module

public import OAI.AlgebraicGeometry.Langlands.Betti.LocalExact.Local
public import OAI.AlgebraicGeometry.Langlands.Betti.Form.Soft
public import OAI.AlgebraicGeometry.Langlands.Betti.Flight.Ball
public import OAI.AlgebraicGeometry.Langlands.Betti.Form.Graded
public import OAI.AlgebraicGeometry.Langlands.Betti.Value

/-! Germ version of the Poincaré lemma. -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti

open Filter Topology TopologicalSpace Form

lemma Form.Agree.deg {X : Type} [TopologicalSpace X] [PlotSpace X]
    {a b : Form X} {x} (h : Agree a b x) (i) : Agree (proj i a) (proj i b) x :=
  h.paint _

lemma Form.localPrimitive {X : Type} [TopologicalSpace X] [PlotSpace X] [Nice X]
    {a : Form X} {x} (h : ∀ᶠ y in 𝓝 x, Agree (d a) 0 y) :
    ∃ (b : Form X) (c : ℂ), ∀ᶠ y in 𝓝 x, Agree (d b + c • 1) a y := by
  obtain ⟨s,hs,o,xs⟩ := mem_nhds_iff.mp h
  obtain ⟨U,u,w,⟨H⟩⟩ := Flight.basis (W := ⟨s,o⟩) xs
  have l := localIso_val U.isOpen
  have cl : d (pull l.holo a) = 0 := by
    rw [← pull_d, ← map_zero (pull l.holo), eq_pull _ l]
    exact fun y => hs (w y.property)
  have k := H.d_path (holo_const _) holo_id cl
  rw [pull_id, pull_const, eq_sub_iff_add_eq] at k
  obtain ⟨b,e⟩ := extend_near l Subtype.val_injective (K := {x}) isClosed_singleton
    (Set.singleton_subset_iff.mpr ⟨⟨x,u⟩,rfl⟩)
    (H.path (pull l.holo a))
  let c := valAt (⟨x,u⟩ : U) (pull l.holo a)
  refine ⟨b,c,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr (e x rfl), U.isOpen.mem_nhds u]
    with y hy v
  apply (agree_pull l.holo (l.isoAt (x := ⟨y,v⟩))).mp
  rw [map_add,map_smul,map_one,pull_d]
  refine ((agree_d ?_).add (agree_refl _ _)).trans (show Agree
    (d (H.path (pull l.holo a)) + c • 1) _ _ from ?_)
  · have t : Tendsto Subtype.val (𝓝 (⟨y,v⟩ : U)) (𝓝 y) := continuous_subtype_val.continuousAt
    exact (t.eventually hy).mono fun z hz => hz z rfl
  · change _ + c • 1 = _ at k
    rw [k]; exact agree_refl ..

theorem localExact : LocalExact where
  const ha h := by
    obtain ⟨b,c,e⟩ := localPrimitive h
    refine ⟨c,e.mono fun y hy => ?_⟩
    have k := hy.deg 0
    rwa [map_add,proj_zero_d,zero_add,map_smul,proj_eq one_mem_grade,proj_eq ha] at k
  exact := by
    intro X _ _ _ a n x ha h
    obtain ⟨b,c,e⟩ := localPrimitive h
    refine ⟨_,proj_mem_grade n b,e.mono fun y hy => ?_⟩
    have k := hy.deg (n+1)
    rwa [map_add,proj_d,map_smul,proj_eq_zero one_mem_grade (by omega),smul_zero,
      add_zero,proj_eq ha] at k

end OAI.AlgebraicGeometry.Langlands.Betti
