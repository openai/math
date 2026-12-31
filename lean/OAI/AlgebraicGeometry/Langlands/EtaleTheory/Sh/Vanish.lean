module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Patch
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Killed
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BColim

/-! # A skyscraper test for vanishing -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh

open CategoryTheory Site NumberTheory.Langlands.AG Space Function

variable {S : Site} {X : Spc} [S.Spatial] [QcqsScheme X]

public lemma from_union (F : Sh S X) {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (M : ι → F.Subsheaf) (mono : Monotone M)
    (h : ∀ p x, ∃ i, x ∈ (M i).pt p)
    (n) (x : F.H n) : ∃ i, x ∈ Set.range ((M i).ι.H n) := by
  apply (fixed_colim _ (fun i => (M i).ι) _ n).rep x
  · exact fun {i j} e => (M j).lift (M i).ι (fun p y => mono e p y.prop)
  · intro p; refine {
      id _ _ := rfl
      comp _ _ _ := rfl
      w _ _ := rfl
      rep := ?_
      kill := fun {i} x e => ⟨i,𝟙 _,Subtype.ext e⟩
    }
    intro x
    obtain ⟨i,hi⟩ := h p x
    exact ⟨i,⟨x,hi⟩,rfl⟩

public lemma from_patch (F : Sh S X) (p : S.Pt X) (h : Subsingleton (F.pt p))
    (n) (x : F.H n) :
    ∃ Z, PatchClosed Z ∧ p.loc ∉ Z ∧
      x ∈ Set.range ((F.part (Pt.loc ⁻¹' Z)).ι.H n) := by
  let T := {Z // PatchClosed Z ∧ p.loc ∉ Z}
  have : Nonempty T := ⟨∅,.empty,fun e => e⟩
  have : IsDirectedOrder T :=
    ⟨fun i j => ⟨⟨_,i.2.1.union j.2.1,fun e => Or.elim e i.2.2 j.2.2⟩,
      Set.subset_union_left,Set.subset_union_right⟩⟩
  obtain ⟨i,hi⟩ := F.from_union (fun i : T => F.part (Pt.loc ⁻¹' i.1))
    (fun _ _ e => F.part_mono _ (Set.preimage_mono e)) (by
      intro q y
      obtain ⟨Z,hz,m,r⟩ := F.patch_zero p h q y
      exact ⟨⟨Z,hz,m⟩,r⟩) n x
  exact ⟨i.1,i.2.1,i.2.2,hi⟩

/-- Vanishing test in a first potentially nonzero degree. Suppose
each stalk can be detected by mapping to an object with zero cohomology.
Then cohomology vanishes. -/
public theorem single_test (P : Sh S X → Prop)
    (epi : ∀ {F G} (a : F.Hom G), a.Surjective → P F → P G)
    (n : ℕ)
    (low : ∀ i < n, ∀ F, P F → Subsingleton (F.H i))
    (F) (hF : P F)
    (test : ∀ p, ∃ G, P G ∧ Subsingleton (G.H n) ∧
      ∃ a : F.Hom G, Injective (a.pt p)) :
    Subsingleton (F.H n) := by
  -- Left exactness
  have inj {G : Sh S X} (M : G.Subsheaf) (hG : P G) : Injective (M.ι.H n) := by
    cases n with
    | zero => exact M.ses.injective
    | succ i =>
      apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨y,rfl⟩ := (M.ses.exact_left i x).mp hx
      rw [(low i (by omega) _ (epi M.π M.surjective hG)).allEq y 0,map_zero]
  have lift {G H : Sh S X} (a : G.Hom H) (hh : P H) (x) (hx : a.H n x = 0) :
      x ∈ Set.range (a.ker.ι.H n) := by
    apply (a.ses_factor.exact_middle n x).mp
    apply inj a.range hh
    rw [map_zero, ← AddMonoidHom.comp_apply, ← Hom.comp_H]
    exact hx
  suffices ∀ x : F.H n, x = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
  intro x
  let M (Z) := F.part (Pt.loc ⁻¹' Z)
  let T (Z) := x ∈ Set.range ((M Z).ι.H n)
  have use_small (Z) {G : Sh S X} (a : G.Hom F) (y) (hy : a.H n y = x)
      (sm : ∀ p, p.loc ∉ Z → Subsingleton (G.pt p)) : T Z := by
    refine ⟨((M Z).lift a (F.part_maximal _ a sm)).H n y, ?_⟩
    rw [← AddMonoidHom.comp_apply, ← Hom.comp_H]
    exact hy
  have away (z : X.Pt) : ∃ Z, PatchClosed Z ∧ z ∉ Z ∧ T Z := by
    obtain ⟨p,rfl⟩ := S.loc_surjective X z
    obtain ⟨G,hG,h,a,i⟩ := test p
    obtain ⟨y,e⟩ := lift a hG x (h.allEq _ _)
    have hs : Subsingleton (a.ker.obj.pt p) := by
      have z (v : a.ker.obj.pt p) : a.pt p v.1 = 0 := v.2
      exact ⟨fun v w => Subtype.ext (i ((z v).trans (z w).symm))⟩
    obtain ⟨Z,hz,m,w,hw⟩ := from_patch _ p hs n y
    exact ⟨Z,hz,m,use_small Z (a.ker.ι.comp _) w
      (by rw [Hom.comp_H,AddMonoidHom.comp_apply,hw,e])
      (fun q h => part_subsingleton _ _ q h)⟩
  have inter (Z W) (hz : T Z) (hw : T W) : T (Z ∩ W) := by
    obtain ⟨z,e⟩ := hz
    have zero := ((M W).ses.exact_middle n x).mpr hw
    let b := (M W).π.comp (M Z).ι
    obtain ⟨y,ey⟩ := lift b (epi (M W).π (M W).surjective hF) z (by
      rw [Hom.comp_H,AddMonoidHom.comp_apply,e]; exact zero)
    apply use_small _ ((M Z).ι.comp b.ker.ι) y
      (by rw [Hom.comp_H,AddMonoidHom.comp_apply,ey,e])
    intro p hp
    suffices ∀ t : b.ker.obj.pt p, t.1.1 = 0 from
      ⟨fun t u => Subtype.ext (Subtype.ext ((this t).trans (this u).symm))⟩
    intro t
    by_cases h : p.loc ∈ Z
    · obtain ⟨s,hs⟩ := (((M W).ses p).exact t.1.1).mp t.2
      rw [← hs]
      exact F.part_zero _ _ _ s.2 (fun m => hp ⟨h,m⟩)
    · exact F.part_zero _ _ _ t.1.2 h
  have := pt_spectral X
  choose Z c m h using away
  have fin (s : Finset X.Pt) : T (⋂ z ∈ s, Z z) := by
    classical
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ]
      apply use_small _ F.id x (by rw [id_H]; rfl)
      simp
    | @insert z s _ ih =>
      rw [Finset.set_biInter_insert]
      exact inter _ _ (h _) ih
  obtain ⟨s,hs⟩ := @IsCompact.elim_finite_subcover X.Pt (constructibleTopology _) _ _
    PatchClosed.univ.compact (fun z => (Z z)ᶜ)
    (fun z => @IsClosed.isOpen_compl _ (constructibleTopology _) _ (c z))
    (fun z _ => Set.mem_iUnion.mpr ⟨z,m z⟩)
  obtain ⟨y,ey⟩ := fin s
  have e : (M (⋂ z ∈ s, Z z)).ι = 0 := by
    ext p t
    apply F.part_zero _ _ _ t.2
    intro a
    obtain ⟨z,hz,ne⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ p.loc))
    exact ne (Set.mem_iInter₂.mp a z hz)
  rw [← ey,e,Hom.zero_H]; rfl

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh
