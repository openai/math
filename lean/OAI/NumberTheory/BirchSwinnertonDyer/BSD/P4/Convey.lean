module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze.Ticket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Plumb.PortMap


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Category Preadditive Limits
open _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex mappingFiber Strict

variable {ι : Type} {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable {W : C} (F : C ⥤ D) [F.Additive]

namespace Strict.Plumb

/-- The archimedean arrow. -/
abbrev rail (Y : Plumb ι C) : Arrow (CochainComplex C ℤ) := ⟨Y.G, Y.B, Y.arch⟩

abbrev Hom.rail {Y E : Plumb ι C} (f : Y ⟶ E) : Y.rail ⟶ E.rail :=
  Arrow.homMk f.G f.B f.arch

end Strict.Plumb

namespace Glaze

lemma Writes.forward {Y E : Arrow (CochainComplex C ℤ)} {i : Y ⟶ E}
    {x : W ⟶ E.left.X 0} {b : W ⟶ E.right.X 0} {a : W ⟶ center (𝟭 C) Y}
    (h : Writes (𝟭 C) i x b a) :
    Writes F i (F.map x) (F.map b) (F.map a) := by
  obtain ⟨z, hz, h⟩ := h
  simp only [Functor.id_map] at h
  refine ⟨F.map z, ?_, ?_⟩
  · rw [IsRep, ← F.map_comp, ← F.map_comp]
    exact congrArg F.map hz.eq
  · rw [← F.map_comp, h, inscription]
    simp [inscription]


omit [F.Additive] in
/-- The class on forgetting all but the Betti port is relative for this
mark extension. We record the SES (including mono of the arch arrow
in degree zero at the quotient) existentially, along with the chosen
source unit cycle encoded by `Relative`. -/
def Anchored {Y E : Arrow (CochainComplex C ℤ)} (i : Y ⟶ E)
    (b : W ⟶ E.right.X 0) (a : F.obj W ⟶ center F Y) : Prop :=
  ∃ U, ∃ p : E ⟶ U, ArrowSES i p ∧ Mono (U.hom.f 0) ∧ Relative F i p (F.map b) a

lemma Anchored.eq [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {Y E : Arrow (CochainComplex C ℤ)} {i : Y ⟶ E}
    {b : W ⟶ E.right.X 0} {a : F.obj W ⟶ center F Y} (h : Anchored F i b a)
    {c : W ⟶ center (𝟭 C) Y} (w : ∃ x, Writes (𝟭 C) i x b c) :
    a = F.map c := by
  obtain ⟨_, _, s, _, _, _, t⟩ := h
  obtain ⟨_, hw⟩ := w
  exact t.eq_of_writes s (hw.forward F)

variable [Finite ι]
variable {Y E : Plumb ι C} {Y' E' : Plumb ι D}

lemma over_inl (f : (Plumb.map F).obj Y ⟶ Y') (i : ℤ) :
    F.map (inl Y.arch i) ≫ (Plumb.over F f .D).f i =
      f.G.f i ≫ inl Y'.arch i := by
  rw [Plumb.over, Plumb.commD, comp_f, mapOver, comp_f, assoc, inl_comm_f_assoc,
    inl_map_f_assoc, Plumb.Hom.D, inl_map_f, id_f, id_comp]

lemma over_inr (f : (Plumb.map F).obj Y ⟶ Y') :
    F.map (inr Y.arch 1 0 rfl) ≫ (Plumb.over F f .D).f 1 =
      f.B.f 0 ≫ inr Y'.arch 1 0 rfl := by
  rw [Plumb.over, Plumb.commD, comp_f, inr_mapOver_f_assoc, Plumb.Hom.D,
    inr_map_f, id_f]
  exact id_comp _

lemma inscription_over (g : (Plumb.map F).obj E ⟶ E')
    {Z : D} (x : Z ⟶ F.obj (E.G.X 0)) (b : Z ⟶ F.obj (E.B.X 0)) :
    inscription F E.rail x b ≫ (Plumb.over F g .D).f 1 =
      inscription (𝟭 D) E'.rail (x ≫ g.G.f 0) (b ≫ g.B.f 0) := by
  simp only [inscription, Functor.id_map, assoc, sub_comp]
  have e : F.map (E.D.d 0 1) ≫ (Plumb.over F g .D).f 1 =
      (Plumb.over F g .D).f 0 ≫ E'.D.d 0 1 := ((Plumb.over F g .D).comm 0 1).symm
  rw [e, ← assoc (F.map _), over_inl, over_inr, assoc]

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F] {Z : D}

lemma rep_over {K : CochainComplex C ℤ} {L : CochainComplex D ℤ}
    (f : (F.mapHomologicalComplex _).obj K ⟶ L) {i : ℤ}
    {x : Z ⟶ F.obj (K.X i)} {c : Z ⟶ F.obj (K.homology i)}
    (h : IsRep K F i x c) :
    IsRep L (𝟭 D) i (x ≫ f.f i) (c ≫ overH F f i) := by
  obtain ⟨a, rfl, rfl⟩ := h.factors
  rw [assoc, assoc, ← clsHom_iCycles, map_clsHom_overH]
  exact (isRep_clsHom _ (𝟭 D) _ _ _).comp _

lemma Writes.over {i : Y ⟶ E} {j : Y' ⟶ E'}
    {x : Z ⟶ F.obj (E.G.X 0)} {b : Z ⟶ F.obj (E.B.X 0)} {a : Z ⟶ center F Y.rail}
    (h : Writes F i.rail x b a)
    (f : (Plumb.map F).obj Y ⟶ Y') (g : (Plumb.map F).obj E ⟶ E')
    (he : (Plumb.map F).map i ≫ g = f ≫ j) :
    Writes (𝟭 D) j.rail (x ≫ g.G.f 0) (b ≫ g.B.f 0)
      (a ≫ overH F (Plumb.over F f .D) 1) := by
  obtain ⟨z, hz, h⟩ := h
  refine ⟨_, rep_over F _ hz, ?_⟩
  rw [← inscription_over, ← h, assoc, assoc]
  congr 1
  have m := congrArg (Hom.f · 1) (Plumb.over_natural F i j f g he .D)
  exact m.symm

end Glaze
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
