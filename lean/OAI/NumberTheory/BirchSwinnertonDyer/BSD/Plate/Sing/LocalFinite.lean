module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.FiniteType
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

/-!
Global finiteness via local rectangular neighborhoods.

Suppose `f : X → Y` continuous, with compact Hausdorff Y. Suppose locally Y has
a basis of opens closed under intersections, preimages having finite type.
Then X has finite type. Application with f an open embedding.
-/

open Topology Function

section Algebra

variable {A B C D E : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [AddCommGroup D] [AddCommGroup E]

/-- Image finitely generated. -/
private def small (f : A →ₗ[ℤ] B) := (LinearMap.range f).FG

private theorem fg_mono {p q : Submodule ℤ A} (hq : q.FG) (e : p ≤ q) : p.FG :=
  have := Module.Finite.iff_fg.mpr hq
  Module.Finite.iff_fg.mp (.of_injective _ (Submodule.inclusion_injective e))

private theorem via {f : A →ₗ[ℤ] B} {k : C →ₗ[ℤ] D} (h : small k)
    (l : D →ₗ[ℤ] B) (e : ∀ x, ∃ y, f x = l (k y)) :
    small f :=
  fg_mono (Submodule.FG.map l h) (by
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,ey⟩ := e x
    exact ⟨_,⟨_,rfl⟩,ey.symm⟩)

private theorem step (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C) (ex : Exact f g)
    (i : D →ₗ[ℤ] B) (j : B →ₗ[ℤ] E)
    (hi : small (g.comp i)) (hj : small (j.comp f)) :
    small (j.comp i) := by
  suffices small ((g.comp i).prod (j.comp i)) from
    via this (LinearMap.snd ℤ C E) (fun x => ⟨x,rfl⟩)
  refine Submodule.fg_of_fg_map_of_fg_inf_ker (LinearMap.fst ℤ C E) ?_ ?_
  · rw [← LinearMap.range_comp]; exact hi
  · refine fg_mono (Submodule.FG.map (LinearMap.inr ℤ C E) hj) ?_
    rintro _ ⟨⟨x,rfl⟩,hx⟩
    obtain ⟨y,ey⟩ := (ex _).mp hx
    exact ⟨_,⟨y,rfl⟩,Prod.ext hx.symm (congrArg j ey)⟩

end Algebra

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {u v w u' v' : Set X}

private abbrev pc (i : u ⊆ v) := push (continuous_inclusion i)
private abbrev ph (i : u ⊆ v) := (pc i).H.linear_int.map

private theorem pcsq (h : u ⊆ v) (k : v ⊆ w) (h' : u ⊆ v') (k' : v' ⊆ w) (x) :
    pc k (pc h x) = pc k' (pc h' x) := by
  rw [push_push,push_push]

private theorem trans (h : u ⊆ v) (k : v ⊆ w) (x) :
    ph k (ph h x) = ph (h.trans k) x := by
  change (pc k).H ((pc h).H x) = _
  rw [← DG.Hom.comp_apply, ← DG.Hom.H_comp, ← push_comp]
  rfl

private theorem via_subset (i : u ⊆ u') (j : u' ⊆ v') (k : v' ⊆ v)
    (h : small (ph j)) : small (ph (i.trans (j.trans k))) :=
  via h (ph k) (fun x => ⟨ph i x, by rw [trans,trans]⟩)

private theorem self : small (ph (Set.Subset.rfl (s := u))) ↔ FiniteType u := by
  have e (x) : ph (Set.Subset.rfl (s := u)) x = x := by
    change (push continuous_id).H x = x
    rw [push_id,DG.Hom.H_id,DG.id_apply]
  rw [show _ = LinearMap.id from LinearMap.ext e, small, LinearMap.range_id]
  exact Module.finite_def.symm

private theorem combine (ou : IsOpen u) (ov : IsOpen v)
    (ou' : IsOpen u') (ov' : IsOpen v')
    (iu : u ⊆ u') (iv : v ⊆ v') (ju : u' ⊆ w) (jv : v' ⊆ w)
    (hi : small (ph (Set.inter_subset_inter iu iv)))
    (hu : small (ph ju)) (hv : small (ph jv)) :
    small (ph (Set.union_subset (iu.trans ju) (iv.trans jv))) := by
  have s := (MV.union ou ov).ch
  have t := (MV.union ou' ov').ch
  have i := Set.union_subset_union iu iv
  have j := Set.union_subset ju jv
  have k := Set.inter_subset_inter iu iv
  rw [← show (ph j).comp (ph i) = _ from LinearMap.ext (trans i j)]
  refine step ((pc (Set.subset_union_left (t := v'))).H.coprod
    (-(pc Set.subset_union_right).H)).linear_int.map t.δ.linear_int.map t.les.right _ _ ?_ ?_
  · exact via hi LinearMap.id (fun x => ⟨s.δ x,
        s.naturality t (pc k) (pc iu) (pc iv) (pc i)
          (pcsq _ _ _ _) (pcsq _ _ _ _) (pcsq _ _ _ _) (pcsq _ _ _ _) x⟩)
  · refine fg_mono (Submodule.FG.sup hu hv) ?_
    rintro _ ⟨⟨a,b⟩,rfl⟩
    change ph j (ph Set.subset_union_left a + -ph Set.subset_union_right b) ∈ _
    rw [map_add,map_neg,trans,trans, ← map_neg]
    exact Submodule.add_mem_sup ⟨_,rfl⟩ ⟨_,rfl⟩

variable {f : X → Y}

/-- Finitely generated image condition near compact subsets. -/
private def controlled (f : X → Y) (s : Set Y) : Prop :=
  ∀ a ⊆ s, IsCompact a → ∀ w, IsOpen w → a ⊆ w →
    ∃ v, IsOpen v ∧ a ⊆ v ∧ ∃ i : v ⊆ w, small (ph (Set.preimage_mono (f := f) i))

private theorem controlled_union [T2Space Y] (hf : Continuous f) {s t : Set Y}
    (cs : IsClosed s) (ct : IsClosed t) (hs : controlled f s) (ht : controlled f t) :
    controlled f (s ∪ t) := by
  intro a ha ca w ow aw
  let b := a ∩ s
  let c := a ∩ t
  have cb : IsCompact b := ca.inter_right cs
  have cc : IsCompact c := ca.inter_right ct
  obtain ⟨u',ou',bu,ju,hu⟩ := hs b Set.inter_subset_right cb w ow (Set.inter_subset_left.trans aw)
  obtain ⟨v',ov',cv,jv,hv⟩ := ht c Set.inter_subset_right cc w ow (Set.inter_subset_left.trans aw)
  obtain ⟨z,oz,bcz,iz,hz⟩ := hs _ (Set.inter_subset_left.trans Set.inter_subset_right)
    (cb.inter cc) _ (ou'.inter ov') (Set.inter_subset_inter bu cv)
  have d : b ×ˢ c ⊆ {p : Y × Y | p.1 ≠ p.2} ∪ Prod.fst ⁻¹' z := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    by_cases e : x = y
    · subst y; exact .inr (bcz ⟨hx,hy⟩)
    exact .inl e
  obtain ⟨u,v,ou,ov,bu₀,cv₀,d'⟩ := generalized_tube_lemma cb cc
    ((isOpen_ne_fun continuous_fst continuous_snd).union (oz.preimage continuous_fst)) d
  refine ⟨_, (ou.inter ou').union (ov.inter ov'), ?_,
    Set.union_subset (Set.inter_subset_right.trans ju) (Set.inter_subset_right.trans jv), ?_⟩
  · intro x hx
    rcases ha hx with h | h
    · exact .inl ⟨bu₀ ⟨hx,h⟩,bu ⟨hx,h⟩⟩
    · exact .inr ⟨cv₀ ⟨hx,h⟩,cv ⟨hx,h⟩⟩
  · refine combine ((ou.inter ou').preimage hf) ((ov.inter ov').preimage hf)
      (ou'.preimage hf) (ov'.preimage hf)
      (Set.preimage_mono Set.inter_subset_right) (Set.preimage_mono Set.inter_subset_right)
      (Set.preimage_mono ju) (Set.preimage_mono jv) ?_ hu hv
    refine via_subset ?_ (Set.preimage_mono iz) Set.Subset.rfl hz
    intro x hx
    exact (@d' (f x,f x) ⟨hx.1.1,hx.2.1⟩).resolve_left (fun h => h rfl)

private theorem controlled_of {s : Set Y}
    (h : ∀ a ⊆ s, IsCompact a → ∀ w, IsOpen w → a ⊆ w →
      ∃ v, IsOpen v ∧ a ⊆ v ∧ v ⊆ w ∧ FiniteType ↥(f ⁻¹' v)) :
    controlled f s := by
  intro a ha ca w ow aw
  obtain ⟨v,ov,av,vw,g⟩ := h a ha ca w ow aw
  exact ⟨v,ov,av,vw,via_subset Set.Subset.rfl Set.Subset.rfl (Set.preimage_mono vw) (self.mpr g)⟩

theorem FiniteType.of_local_compact [CompactSpace Y] [T2Space Y] (hf : Continuous f)
    (h : ∀ y : Y, ∃ s ∈ 𝓝 y, ∀ a ⊆ s, IsCompact a → ∀ w, IsOpen w → a ⊆ w →
      ∃ v, IsOpen v ∧ a ⊆ v ∧ v ⊆ w ∧ FiniteType ↥(f ⁻¹' v)) :
    FiniteType X := by
  have hc : controlled f (closure Set.univ) := by
    refine isCompact_univ.induction_on (p := fun s => controlled f (closure s)) ?_ ?_ ?_ ?_
    · rw [closure_empty]
      exact controlled_of fun _ ha _ _ _ _ => ⟨_,isOpen_empty,ha,Set.empty_subset _,
        by rw [Set.preimage_empty]; exact FiniteType.subsingleton _⟩
    · exact fun _ _ sub g a ha => g a (ha.trans (closure_mono sub))
    · intro s t hs ht
      rw [closure_union]
      exact controlled_union hf isClosed_closure isClosed_closure hs ht
    · intro y _
      obtain ⟨s,hs,h'⟩ := h y
      obtain ⟨v,hv,cv,vs⟩ := exists_mem_nhds_isClosed_subset hs
      exact ⟨v,mem_nhdsWithin_of_mem_nhds hv,cv.closure_eq.symm ▸
        controlled_of fun a ha => h' a (ha.trans vs)⟩
  obtain ⟨v,_,hv,_,g⟩ := hc _ subset_closure isCompact_univ _ isOpen_univ Set.Subset.rfl
  have : v = Set.univ := Set.univ_subset_iff.mp hv
  subst v
  exact (self.mp g).homeomorph (Homeomorph.Set.univ X)

/-- Local basis with preimages of finite type, closed under intersections. -/
def BoxBasis (f : X → Y) (y : Y) : Prop :=
  ∃ s ∈ 𝓝 y, ∃ p : Set Y → Prop,
    (∀ z ∈ s, ∀ w ∈ 𝓝 z, ∃ v, p v ∧ z ∈ v ∧ v ⊆ w) ∧
    (∀ u v, p u → p v → p (u ∩ v)) ∧
    (∀ v, p v → IsOpen v ∧ FiniteType ↥(f ⁻¹' v))

/-- Global finite type from local boxes. -/
theorem FiniteType.of_boxBasis [CompactSpace Y] [T2Space Y] (hf : Continuous f)
    (h : ∀ y, BoxBasis f y) :
    FiniteType X := by
  refine of_local_compact hf fun y => ?_
  obtain ⟨s,hs,p,b,i,g⟩ := h y
  refine ⟨s,hs,fun a ha ca w ow aw => ?_⟩
  choose u pu bu wu using fun x : a => b x (ha x.2) w (ow.mem_nhds (aw x.2))
  have ou : ∀ x, IsOpen (u x) := fun x => (g _ (pu x)).1
  obtain ⟨t,ht⟩ := ca.elim_finite_subcover u ou (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,bu _⟩)
  refine ⟨_,isOpen_biUnion (fun x _ => ou x),ht,Set.iUnion₂_subset (fun x _ => wu x),?_⟩
  rw [Set.preimage_iUnion₂]
  refine biUnion _ t.finite_toSet (fun x _ => (ou x).preimage hf) ?_
  intro r hr hn
  rw [← Set.preimage_iInter₂]
  refine (g _ ?_).2
  have fr := t.finite_toSet.subset hr
  clear hr
  induction r, fr using Set.Finite.induction_on with
  | empty => simp at hn
  | @insert x r _ _ ih =>
    rw [Set.biInter_insert]
    rcases r.eq_empty_or_nonempty with e | ne
    · simpa [e] using pu x
    · exact i _ _ (pu x) (ih ne)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
