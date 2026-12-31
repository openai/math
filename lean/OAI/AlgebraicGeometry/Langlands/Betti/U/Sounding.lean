module

public import OAI.AlgebraicGeometry.Langlands.Betti.U.Shoal

public import OAI.NumberTheory.Langlands.AG.SpaceScheme

/-! Roof via affine bridge and binary MV. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.U
open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space

open TopologicalSpace

variable {X Y : Spc} {U V W : Opens X.Pt}
  {A B C : Coeff X}

lemma shrink (f : Y ⟶ part U) (h : OpenImm f) (x : Y.Pt) :
    ∃ (V : Opens X.Pt) (l : V ≤ U),
      ptMap (inc U) (ptMap f x) ∈ V ∧ ∃ r, r ≫ f = sub l := by
  let V : Opens X.Pt := ⟨_,(h.comp (open_inc U)).isOpen⟩
  have l : V ≤ U := by
    rintro _ ⟨z,rfl⟩
    rw [ptMap_comp]
    exact mem_inc _
  refine ⟨V,l,⟨x,ptMap_comp ..⟩,h.exists_lift _ ?_⟩
  rintro z hz
  obtain ⟨y,e⟩ := (mem_sub _ _).mp hz
  exact ⟨y,(open_inc U).injective (by rwa [← ptMap_comp])⟩

def Germ (f : A.Hom B) := ∀ x, (map f).QINear {x}

lemma germ (f : A.Hom B)
    (h : ∀ (U : Opens X.Pt) (x : (part U).Pt) i a,
      ∃ (Y : Spc) (t : Y ⟶ part U), OpenImm t ∧ x ∈ Set.range (ptMap t) ∧
        ((f.pull (inc U)).fiber.H i).ρ t a = 0) : Germ f := by
  intro x
  rw [Port.Hom.qiNear_iff]
  intro i U u a
  obtain ⟨x,rfl⟩ := Set.ext_iff.mp (range_inc U) _ |>.mpr (u rfl)
  let F := (f.pull (inc U)).fiber.H i
  obtain ⟨Y,t,ht,⟨y,rfl⟩,e⟩ := h U x i a
  obtain ⟨V,l,v,r,w⟩ := shrink t ht y
  refine ⟨V,l,Set.singleton_subset_iff.mpr v,?_⟩
  change F.ρ (sub l) a = 0
  change F.ρ t a = 0 at e
  erw [← F.res_ρ r w,e,map_zero]

lemma germ_unit [Concrete] (A : Coeff X) : Germ (A.unit zariski) := by
  apply germ
  intro U x i a
  obtain ⟨q,rfl⟩ := zariski.loc_surjective _ x
  let g := (A.pull (inc U)).unit zariski
  have s : g.Local zariski := (A.pull (inc U)).local_unit zariski
  obtain ⟨M,e⟩ := ((g.fiber.H i).η_eq_zero zariski q.x a).mp ((s.fiber q i).allEq ..)
  obtain ⟨t⟩ := (Site.probe_point q.probe).1
  refine ⟨M.U,M.u,Concrete.zar M.chart,⟨ptMap M.t t,?_⟩,e⟩
  rw [← ptMap_comp,M.w,q.loc_eq t]

lemma germ_affine [IsScheme X] (f : A.Hom B)
    (h : ∀ (R : Type) [CommRing R] (u : spec R ⟶ X), (f.app u).QI) :
    Germ f := by
  apply germ
  intro U x i a
  have := (open_inc U).scheme
  obtain ⟨R,u,r,y,rfl⟩ := IsScheme.exists_chart x
  have eq : spec R = Spec R := by
    change Spec (@CommAlgCat.of ℤ _ R _ (Ring.toIntAlgebra R)) = _
    rw [Subsingleton.elim (Ring.toIntAlgebra R) (inferInstance : Algebra ℤ R)]
    rfl
  specialize h R
  rw [eq] at h
  have q := (Cx.Hom.qi_fiber _).mp (h (ofPoint u ≫ inc U)) i
  refine ⟨_,ofPoint u,r,⟨(ptSpec _).symm y,by simp [ptMap_ofPoint]⟩, q.allEq _ _⟩

lemma Germ.comp {f : A.Hom B} {g : B.Hom C} (k : Germ g) (h : Germ f) :
    Germ (g.comp f) := by
  intro x
  let u := map f
  let v := map g
  have eq U i a :
      ((map (g.comp f)).app U).H i a = (v.app U).H i ((u.app U).H i a) := by
    change ((v.app U).comp (u.app U)).H i a = _
    rw [Cx.Hom.comp_H]; rfl
  specialize k x
  specialize h x
  constructor
  · intro i U l a e
    rw [eq] at e
    obtain ⟨V,j,p,t⟩ := k.inj i l _ e
    obtain ⟨W,m,w,z⟩ := h.inj i p _ ((u.natH j i a).trans t)
    exact ⟨_,m.trans j,w,((port A).compH j m i a).symm.trans z⟩
  · intro i U l a
    obtain ⟨V,j,p,b,t⟩ := k.surj i l a
    obtain ⟨W,m,w,c,z⟩ := h.surj i p b
    refine ⟨_,m.trans j,w,c,?_⟩
    change (u.app W).H i c = _ at z
    change (v.app V).H i b = _ at t
    rw [eq,z,v.natH,t,Port.compH]

lemma Germ.qi [NoetherianSpace X.Pt] {f : A.Hom B} (h : Germ f)
    (a : (port A).Good) (b : (port B).Good) : f.atX.QI := by
  obtain ⟨j,e⟩ := (open_inc ⊤).exists_lift (𝟙 X) (by rw [range_inc]; exact Set.subset_univ _)
  have q := (map f).qi_noetherian a b h ⊤
  rw [Cx.Hom.qi_fiber] at q ⊢
  intro i
  let F := f.fiber.H i
  refine ⟨fun (x y : F.Ob) => ?_⟩
  have t : F.ρ (inc ⊤) x = F.ρ (inc ⊤) y := (q i).allEq _ _
  simpa only [F.res_ρ,F.ρ_id] using congrArg (F.res j e) t

end OAI.AlgebraicGeometry.Langlands.Betti.U
