module

public import OAI.NumberTheory.Langlands.AG.DimensionScene

/-! # Geometry on orbits -/

public section
noncomputable section
open CategoryTheory Topology TopologicalSpace
namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [Field k] {X Y Z : Space k}

private lemma refineOpen {W : Type*} [TopologicalSpace W] {s : Set W}
    (hs : IsConstructible s) (b : Set W) :
    ∀ u, IsOpen u → (u ∩ b).Nonempty →
      ∃ v ⊆ u, IsOpen v ∧ (v ∩ b).Nonempty ∧ ((v ∩ b) ⊆ s ∨ (v ∩ b) ⊆ sᶜ) := by
  induction hs using IsConstructible.empty_union_induction with
  | open_retrocompact s o =>
    intro u ou n
    by_cases h : ((u ∩ s) ∩ b).Nonempty
    · exact ⟨_,Set.inter_subset_left,ou.inter o,h,Or.inl fun _ hx => hx.1.2⟩
    · exact ⟨u,subset_rfl,ou,n,Or.inr fun x hx xs => h ⟨x, ⟨hx.1,xs⟩, hx.2⟩⟩
  | union s hs t ht ih jh =>
    intro u ou n
    obtain ⟨v,l,o,h,hv⟩ := ih _ ou n
    obtain ⟨w,l',o',h',hw⟩ := jh _ o h
    refine ⟨_,l'.trans l,o',h',?_⟩
    rcases hw with h|hw
    · exact Or.inl fun _ hx => Or.inr (h hx)
    rcases hv with hv|hv
    · exact Or.inl fun _ hx => Or.inl (hv ⟨l' hx.1,hx.2⟩)
    · exact Or.inr fun _ hx m => m.elim (hv ⟨l' hx.1,hx.2⟩) (hw hx)
  | compl s _ ih =>
    intro u o n
    obtain ⟨v,l,o,h,hv⟩ := ih _ o n
    exact ⟨_,l,o,h, by simpa using hv.symm⟩

lemma constructible_patch {W : Type*} [TopologicalSpace W] {s : Set W}
    (hs : IsConstructible s) (hne : s.Nonempty) :
    ∃ v, IsOpen v ∧ (v ∩ s).Nonempty ∧ (v ∩ closure s) ⊆ s := by
  obtain ⟨v,_,o,⟨x,hx,b⟩,h⟩ := refineOpen hs (closure s) _ isOpen_univ
    (by rw [Set.univ_inter]; exact hne.mono subset_closure)
  obtain ⟨y,hy,ys⟩ := mem_closure_iff.mp b v o hx
  exact ⟨v,o,⟨y,hy,ys⟩, h.resolve_right fun e => e ⟨hy,subset_closure ys⟩ ys⟩

namespace Gr.Ac

variable {G H : Space k} [Gr G] [Gr H] (a : Ac G X) (x : X.BasePts)

/-- k-point stabilizer. -/
@[expose] def kStab : Subgroup G.BasePts where
  carrier := {g | a.act g x = x}
  one_mem' := a.one_act _
  mul_mem' := fun h h' => (a.mul_act ..).trans ((congrArg _ h').trans h)
  inv_mem' := fun {_} h => (congrArg _ h.symm).trans (a.inv_act ..)

lemma trace_stabilizer [IsScheme X] :
    ratPt ⁻¹' a.stabilizerSet x = (a.kStab x : Set _) :=
  Set.ext fun _ => base_mem_stabilizerSet ..

variable [Scene G] [Scene X]

lemma kStab_kSet : KSet (a.kStab x : Set G.BasePts) := by
  rw [← trace_stabilizer]
  exact .trace (Scene.of_closed (a.stabilizerSet_closed x))

variable [SceneAPI k]

lemma orbitSet_constructible : IsConstructible (a.orbitSet x) := by
  rw [orbitSet, ← Set.image_univ]
  exact SceneAPI.image _ .univ

lemma trace_orbit :
    ratPt ⁻¹' a.orbitSet x = (a.orbitMap x).app '' Set.univ := by
  rw [orbitSet, ← Set.image_univ, trace_image _ .univ]
  rfl

lemma orbitSet_locallyClosed : IsLocallyClosed (a.orbitSet x) := by
  have c := a.orbitSet_constructible x
  obtain ⟨u,o,n,h⟩ := constructible_patch c ⟨_,a.base_mem_orbitSet x 1⟩
  let v := ⋃ g, ptMap (a.translate g) ⁻¹' u
  have ov : IsOpen v := isOpen_iUnion fun _ => o.preimage (continuous_ptMap _)
  refine ⟨v,closure (a.orbitSet x),ov,isClosed_closure,?_⟩
  apply Set.Subset.antisymm
  · refine Set.subset_inter (of_trace_sub c (Scene.of_open ov) ?_) subset_closure
    rw [trace_orbit]
    obtain ⟨y,yu,hy⟩ := SceneAPI.enough ((Scene.of_open o).inter c) n
    change y ∈ ratPt ⁻¹' a.orbitSet x at hy
    rw [trace_orbit] at hy
    obtain ⟨g,_,rfl⟩ := hy
    rintro _ ⟨b,_,rfl⟩
    apply Set.mem_iUnion.mpr
    refine ⟨g*b⁻¹, ?_⟩
    rw [Set.mem_preimage,ptMap_ratPt,translate_base, orbitMap_base,mul_act,inv_act]
    rwa [orbitMap_base] at yu
  · rintro y ⟨hy,hc⟩
    obtain ⟨g,hg⟩ := Set.mem_iUnion.mp hy
    have m : Set.MapsTo (ptMap (a.translate g)) (a.orbitSet x) (a.orbitSet x) :=
      fun _ => a.translate_mem _ _
    have q := a.translate_mem x g⁻¹ (h ⟨hg,m.closure (continuous_ptMap _) hc⟩)
    rwa [← ptMap_comp, ← translate_mul, inv_mul_cancel, translate_one, ptMap_id] at q

lemma subgroup_count (S : Subgroup G.BasePts) (hs : KSet (S : Set G.BasePts)) :
    kdim (S : Set G.BasePts) =
      kdim ((a.orbitMap x).app '' (S : Set _)) +
      kdim ((S : Set G.BasePts) ∩ a.kStab x) := by
  apply hs.count
  intro g hg
  apply (hs.inter (a.kStab_kSet x)).bij ((regular G).translate g)
  refine ⟨?_,?_,?_⟩
  · rintro b ⟨hb,e⟩
    rw [translate_base,regular_act]
    refine ⟨S.mul_mem hg hb, ?_⟩
    rw [Set.mem_preimage,orbitMap_base,orbitMap_base,mul_act,show a.act b x = x from e]
    rfl
  · intro b _ b' _ e
    rw [translate_base,translate_base,regular_act,regular_act] at e
    exact mul_left_cancel e
  · rintro b ⟨hb,e⟩
    rw [Set.mem_preimage,Set.mem_singleton_iff,orbitMap_base,orbitMap_base] at e
    refine ⟨g⁻¹*b, ⟨S.mul_mem (S.inv_mem hg) hb, ?_⟩, by simp⟩
    change a.act _ x = x
    rw [mul_act,e,inv_act]

lemma orbit_count :
    dim G = dimSet (a.orbitSet x) + kdim (a.kStab x : Set G.BasePts) := by
  have := a.subgroup_count x ⊤ .univ
  rw [Subgroup.coe_top, kdim_univ, ← trace_orbit, kdim_trace (a.orbitSet_constructible _),
    Set.univ_inter] at this
  exact this

lemma hom_count [Scene H] {f : G ⟶ H} (hf : IsHom f)
    (S : Subgroup G.BasePts) (hs : KSet (S : Set G.BasePts)) :
    kdim (S : Set G.BasePts) =
      kdim (f.app '' (S : Set _)) + kdim ((S : Set G.BasePts) ∩ f.app ⁻¹' {1}) := by
  let b := (regular H).along hf
  have e : (b.kStab 1 : Set G.BasePts) = f.app ⁻¹' {1} := Set.ext fun g => by
    change f.app g * 1 = 1 ↔ f.app g = 1
    rw [mul_one]
  have m : (b.orbitMap 1).app = (f.app : G.BasePts → H.BasePts) := funext fun g => by
    rw [orbitMap_base]; exact mul_one _
  rw [← m] -- both occurrences
  convert b.subgroup_count 1 S hs using 2
  rw [e,m]

variable [Scene Y]

lemma finite_stabilizer_image (f : G ⟶ Y)
    (fin : (f.app '' (a.kStab x : Set G.BasePts)).Finite) :
    (ptMap f '' a.stabilizerSet x).Finite ∧
      ∀ y ∈ ptMap f '' a.stabilizerSet x, IsClosed {y} := by
  have c := Scene.of_closed (a.stabilizerSet_closed x)
  apply finite_of_trace (SceneAPI.image f c)
  rwa [trace_image _ c,trace_stabilizer]

lemma component_stabilizer (f : G ⟶ Y)
    (fin : (f.app '' (a.kStab x : Set G.BasePts)).Finite) :
    connectedComponentIn (a.stabilizerSet x) (ratPt 1) ⊆
      ptMap f ⁻¹' {ratPt (f.app 1)} := by
  let S := ptMap f '' a.stabilizerSet x
  let T := ({ratPt (f.app 1)} : Set Y.Pt)
  obtain ⟨h,c⟩ := a.finite_stabilizer_image x f fin
  have cl : IsClosed (S \ T) := by
    have := (h.subset (Set.sdiff_subset : S \ T ⊆ S)).isClosed_biUnion (fun y hy => c y hy.1)
    rwa [Set.biUnion_of_singleton] at this
  intro g hg
  by_contra n
  have cov : connectedComponentIn (a.stabilizerSet x) (ratPt 1) ⊆
      (ptMap f ⁻¹' T) ∪ (ptMap f ⁻¹' (S \ T)) :=
    fun z hz => or_iff_not_imp_left.mpr fun hz' => ⟨⟨z,connectedComponentIn_subset _ _ hz,rfl⟩,hz'⟩
  have me := mem_connectedComponentIn ((a.base_mem_stabilizerSet x 1).mpr (a.one_act _))
  obtain ⟨_,_,m,_,n⟩ := isPreconnected_closed_iff.mp isPreconnected_connectedComponentIn _ _
    ((isClosed_ratPt _).preimage (continuous_ptMap _)) (cl.preimage (continuous_ptMap _))
    cov ⟨_,me,rfl⟩ ⟨g,hg,(cov hg).resolve_left n⟩
  exact n m

end Gr.Ac
end OAI.NumberTheory.Langlands.AG
