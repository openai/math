module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.SeamFlat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Cover

/-!
# High twists for a double patch
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology

namespace BSD.P6.PathMark.Fabric

variable {X Z : QP ℚ} {F G H : Fabric X}
  {q : X ⟶ Z} {ℓ : X ⟶ Plane} {j : X ⟶ X}
  {c : Z.space.AffChart} {x : X.space.All}

namespace DoublePatch

/-- Condition over a cover of the base. -/
structure High (d : DoublePatch q ℓ j) (F : Fabric X) : Prop where
  co : F.Co
  cover (z : Z.space.All) : ∃ c : Z.space.AffChart, z ∈ c.region ∧
    ∀ i, (d.view c i).Reaching F

variable {d : DoublePatch q ℓ j}

theorem ultimately_high (d : DoublePatch q ℓ j) (h : F.Co) :
    ∀ᶠ n : ℕ in atTop, d.High (F.twist (twistLine ℓ ^ n)) := by
  have cov : (Set.univ : Set Z.space.All) ⊆ ⋃ c : Z.space.AffChart, c.region := by
    intro z _
    obtain ⟨c,hz,_⟩ := AffChart.exists_region (x := z) (P := fun _ ↦ True) (by simp)
    exact Set.mem_iUnion.mpr ⟨c,hz⟩
  obtain ⟨s,cov⟩ := (qc _).elim_finite_subcover _ AffChart.isOpen_region cov
  filter_upwards [(eventually_all_finite s.finite_toSet).mpr (fun c _ ↦ eventually_all.mpr
    fun i ↦ (d.view c i).eventually_reaching h)] with n hn
  refine ⟨h.twist _,fun z ↦ ?_⟩
  obtain ⟨c,m,hz⟩ := Set.mem_iUnion₂.mp (cov (Set.mem_univ z))
  exact ⟨c,hz,hn c m⟩

namespace High

theorem around (h : d.High F) (x : X.space.All) :
    ∃ c i, x ∈ (d.view c i).d.region ∧ (d.view c i).Reaching F := by
  obtain ⟨c,hx,m⟩ := h.cover (q.hom.allApp x)
  obtain ⟨i,r⟩ := psVal_cover (ℓ.hom.allApp x)
  exact ⟨c,i,((d.view c i).region _).mpr ⟨hx,r⟩,m i⟩

theorem push_co (h : d.High F) : (F.push q).Co :=
  (h.co.push_quasi q).co fun z ↦
    have ⟨c,hz,m⟩ := h.cover z
    ⟨c,hz,(m false).finite (by decide) (m true)⟩

theorem push_pack (h : d.High F) (p : F.Pack) : (F.push q).Pack :=
  h.push_co.pack fun z ↦
    have ⟨c,hz,m⟩ := h.cover z
    ⟨c,hz,View.projective _ _ (by decide) p (m false) (m true)⟩

theorem relative (h : d.High F) : F.Relative q :=
  h.co.relative_of_local fun x ↦
    have ⟨c,i,hx,m⟩ := h.around x
    ⟨c,_,(d.view c i).maps,hx,m.span⟩

theorem push_short (h : d.High F) {f : F ⟶ G} {g : G ⟶ H}
    (k : Short f g) (l : G.Co) :
    Short (f.push q) (g.push q) :=
  k.push_of_local l fun z ↦
    have ⟨c,hz,m⟩ := h.cover z
    ⟨c,hz,View.lift_relative _ (d.view c true) (by decide) (m false) l k⟩

end High

theorem ample (d : DoublePatch q ℓ j) : Ample q :=
  ⟨atTop.map (fun n : ℕ ↦ twistLine ℓ ^ n), inferInstance, {
    bright := fun k ↦ eventually_map.mpr ((d.ultimately_high k).mono
      fun _ h ↦ ⟨h.push_co,h.relative⟩)
    fluent := fun s k ↦ eventually_map.mpr ((d.ultimately_high (s.co k)).mono
      fun _ h ↦ h.push_short (s.twist _) (k.twist _))
  }⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.DoublePatch
