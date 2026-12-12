import OAI.CategoryTheory.DG.DerivedBimodule.MarkedClass
import OAI.CategoryTheory.DG.DerivedBimodule.TensorBaseChange
import OAI.CategoryTheory.HorizontalBar.BarTensor
import OAI.Geometry.ExoticSphere.RestorationSquare.Denominators

/-!
Base change for horizontal composition is compatible with changing both outer algebras and with the
marked regular bimodules.
-/

/-! ## Vertical `DerivedBaseChange` for sewing -/

namespace OAI.CategoryTheory.HorizontalBar

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

section
open _root_.CategoryTheory Category MonoidalCategory DG DG.DerivedBimodule
  OAI.Geometry.ExoticSphere.RestorationSquare Realization
open scoped Whiskering DG.Ho

attribute [local irreducible] functor

variable {A B C D A' B' C' D' : BigradedDG.Morita.DGAlgebra}

def IsBaseChange (s : A ⟶ B) (g : A ⟶ C) (i : B ⟶ D) (t : C ⟶ D) : Prop :=
  ∃ e : s ≫ i = g ≫ t, TwoSidedBaseChange e

namespace IsBaseChange
variable {s : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {t : C ⟶ D}
  {s' : A' ⟶ B'} {g' : A' ⟶ C'} {i' : B' ⟶ D'} {t' : C' ⟶ D'}

lemma comm (h : IsBaseChange s g i t) : s ≫ i = g ≫ t := h.choose

lemma bc (h : IsBaseChange s g i t) : TwoSidedBaseChange h.comm := h.choose_spec

lemma flip (h : IsBaseChange s g i t) : IsBaseChange g s t i :=
  ⟨_, h.bc.flip⟩

lemma paste {E F : BigradedDG.Morita.DGAlgebra} {k : C ⟶ E} {l : D ⟶ F} {u : E ⟶ F}
    (h : IsBaseChange s g i t) (j : IsBaseChange t k l u) :
    IsBaseChange s (g ≫ k) (i ≫ l) u :=
  ⟨_, (baseChange_paste_iff _ _ h.bc).mpr j.bc⟩

lemma cancel {E F : BigradedDG.Morita.DGAlgebra} {k : C ⟶ E} {l : D ⟶ F} {u : E ⟶ F}
    (h : IsBaseChange s g i t)
    (j : IsBaseChange s (g ≫ k) (i ≫ l) u)
    (e : t ≫ l = k ≫ u) : IsBaseChange t k l u :=
  ⟨_, (baseChange_paste_iff _ e h.bc).mp j.bc⟩

lemma vert (hg : WeakEq g) (hi : WeakEq i) (e : s ≫ i = g ≫ t) :
    IsBaseChange s g i t :=
  ⟨e, TwoSidedBaseChange.vert hg hi e⟩

lemma trivial (s : A ⟶ B) : IsBaseChange s (𝟙 _) (𝟙 _) s :=
  ⟨_, baseChange_id s⟩

lemma tensor (h : IsBaseChange s g i t) (h' : IsBaseChange s' g' i' t') :
    IsBaseChange (s ⊗ₘ s') (g ⊗ₘ g') (i ⊗ₘ i') (t ⊗ₘ t') :=
  ⟨_, h.bc.tensor h'.bc⟩

lemma pullLower
    {g' : A ⟶ C'} {i' : B ⟶ D'} (h : IsBaseChange s g' i' t')
    {c : C ⟶ C'} {d : D ⟶ D'}
    (e : s ≫ i = g ≫ t) (wc : WeakEq c) (wd : WeakEq d)
    (hg : g ≫ c = g') (hi : i ≫ d = i') (ht : t ≫ d = c ≫ t') :
    IsBaseChange s g i t := by
  have u : CommCube e h.comm (𝟙 _) (𝟙 _) c d :=
    { top := by simp, left := by rw [hg, id_comp], right := by rw [hi, id_comp], bottom := ht }
  exact ⟨e, (u.baseChange_iff (.id _) (.id _) wc wd).mpr h.bc⟩

lemma unitMap_start {f : A ⟶ B} (w : WeakEq f) :
    IsBaseChange (𝟙 _) (unitMap A) (unitMap B) f :=
  (IsBaseChange.vert (.id _) w (InitialUnit.uniq _ _)).flip

lemma at_inLeft (s : A ⟶ B) {f : C ⟶ D} (w : WeakEq f) :
    IsBaseChange s (inLeft A C) (inLeft B D) (s ⊗ₘ f) := by
  have a : IsBaseChange s (ρ_ _).inv (ρ_ _).inv (s ⊗ₘ 𝟙 (𝟙_ BigradedDG.Morita.DGAlgebra)) :=
    .vert (.iso _) (.iso _) (by monoidal_diagram_light)
  simpa only [inLeft, id_tensorHom] using a.paste ((trivial s).tensor (unitMap_start w))

lemma at_inRight (s : A ⟶ B) {f : C ⟶ D} (w : WeakEq f) :
    IsBaseChange s (inRight C A) (inRight D B) (f ⊗ₘ s) := by
  have a : IsBaseChange s (λ_ _).inv (λ_ _).inv (𝟙 (𝟙_ BigradedDG.Morita.DGAlgebra) ⊗ₘ s) :=
    .vert (.iso _) (.iso _) (by monoidal_diagram_light)
  simpa only [inRight, tensorHom_id] using a.paste ((unitMap_start w).tensor (trivial s))

end IsBaseChange

def PreservesAdNilpotence (f : DerivedHom A B) :=
  Geometry.ExoticSphere.RestorationSquare.PreservesAdNilpotence (quasiFunctorClass f)

namespace PreservesAdNilpotence
variable {f : DerivedHom A B} {g : DerivedHom B C}

lemma comp (h : HorizontalBar.PreservesAdNilpotence f) (k : HorizontalBar.PreservesAdNilpotence g) :
    HorizontalBar.PreservesAdNilpotence (f ≫ g) := by
  rw [HorizontalBar.PreservesAdNilpotence, quasiFunctorClass_comp]
  exact PreservesAdNilpotence.seq h k

lemma iso (f : DerivedHom A B) [IsIso f] : HorizontalBar.PreservesAdNilpotence f :=
  preservesAdNilpotence_iso (quasiFunctorClass_iso f)

lemma cancel (g : DerivedHom B C) [IsIso g] (h : HorizontalBar.PreservesAdNilpotence (f ≫ g)) :
    HorizontalBar.PreservesAdNilpotence f := by
  simpa only [assoc, IsIso.hom_inv_id, comp_id] using h.comp (iso (inv g))

end PreservesAdNilpotence

/-- Realization assumptions discharged separately. -/
class RealizationBaseChange : Prop where
  baseChange_of_degreewise {A B : BigradedDG.Morita.DGAlgebra} {X Y : SimplicialAlgebra}
    (s : A ⟶ B)
    (g : A ⟶ X.obj (simplex 0)) (i : B ⟶ Y.obj (simplex 0))
    (t : X ⟶ Y) :
    (∀ n, IsBaseChange s (g ≫ X.map (degeneracy n)) (i ≫ Y.map (degeneracy n)) (t.app n)) →
    IsBaseChange s (g ≫ includeZero X) (i ≫ includeZero Y) (functor.map t)
  preservesAdNilpotence {A : BigradedDG.Morita.DGAlgebra} {X : SimplicialAlgebra} (g : A ⟶ X.obj (simplex 0)) :
    (∀ n, HorizontalBar.PreservesAdNilpotence (ho (g ≫ X.map (degeneracy n)))) → HorizontalBar.PreservesAdNilpotence (ho (g ≫ includeZero X))
  inLeft_preservesAdNilpotence (A B : BigradedDG.Morita.DGAlgebra) : HorizontalBar.PreservesAdNilpotence (ho (inLeft A B))
  inRight_preservesAdNilpotence (A B : BigradedDG.Morita.DGAlgebra) : HorizontalBar.PreservesAdNilpotence (ho (inRight A B))

end

namespace barTensor
open _root_.CategoryTheory Category MonoidalCategory DG DG.DerivedBimodule
  OAI.Geometry.ExoticSphere.RestorationSquare Realization
open scoped Whiskering DG.Ho

attribute [local irreducible] functor

variable [HasUniversalBars] {A B C A' B' C' : BarAlgebra}
variable (M : Bimodule A B) (N : Bimodule B.rev C)

abbrev vertexBar : SimplicialAlgebra := row (bar M N) 0 0

lemma inLeft_start : barTensor.inLeft M N = bar.placeL M N 0 0 ≫ includeZero (vertexBar M N) :=
  insertLeft_eq M N 0

lemma inRight_start : barTensor.inRight M N = bar.placeR M N 0 0 ≫ includeZero (vertexBar M N) :=
  insertRight_eq M N 0

variable {M N} {M' : Bimodule A' B'} {N' : Bimodule B'.rev C'}
variable {u : ∀ i, M.obj 0 i ⟶ M'.obj 0 i} {v : ∀ j, N.obj j 0 ⟶ N'.obj j 0}
    {w : vertexBar M N ⟶ vertexBar M' N'}

def BaseChangeData (u : ∀ i, M.obj 0 i ⟶ M'.obj 0 i) (v : ∀ j, N.obj j 0 ⟶ N'.obj j 0)
    (w : vertexBar M N ⟶ vertexBar M' N') : Prop :=
  ∀ n i j h,
    w.app (simplex n) ≫ (bar.barPresentation M' N').cut 0 0 i j h =
      (bar.barPresentation M N).cut 0 0 i j h ≫ (u i ⊗ₘ v j)

variable {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'}
    (p : M.HomOver M' a b) (q : N.HomOver N' (BarAlgebra.reverse.map b) c)

lemma baseChangeData :
    BaseChangeData (p.app 0) (fun j => q.app j 0) ((bar.diagramMapOver p q).eval 0 0) :=
  fun _ => (bar.preservesCuts p q).cut 0 0

lemma BaseChangeData.base_inLeft (h : BaseChangeData u v w) :
    bar.placeL M N 0 0 ≫ w.app (simplex 0) =
      u 0 ≫ bar.placeL M' N' 0 0 := by
  have := (bar.universal M' N').iso_zero 0 0
  rw [←cancel_mono ((bar.barPresentation M' N').cut 0 0 0 0 rfl),
    assoc, h, ←assoc, bar.placeL_cut, inLeft_to, assoc, bar.placeL_cut]

lemma BaseChangeData.inLeft_comm (h : BaseChangeData u v w) :
    barTensor.inLeft M N ≫ functor.map w = u 0 ≫ barTensor.inLeft M' N' := by
  rw [inLeft_start, assoc, includeZero_map, ←assoc, h.base_inLeft, assoc, ←inLeft_start]

lemma inLeft_through (M : Bimodule A B) (N : Bimodule B.rev C) (n) :
    (bar.placeL M N 0 0 ≫ (vertexBar M N).map (degeneracy (simplex n))) ≫
      (bar.barPresentation M N).cut 0 0 0 n (Nat.zero_add n) =
      HorizontalBar.inLeft _ _ := by
  rw [fromZero_unique (degeneracy _), assoc]
  exact bar.placeL_fromZero M N n 0 0

lemma preservesAdNilpotence_inLeft [RealizationBaseChange] (M : Bimodule A B)
    (N : Bimodule B.rev C) :
    HorizontalBar.PreservesAdNilpotence (ho (barTensor.inLeft M N)) := by
  rw [inLeft_start]
  apply RealizationBaseChange.preservesAdNilpotence
  rintro ⟨⟨n⟩⟩
  have := ((bar.barPresentation M N).weakEq 0 0 0 n (Nat.zero_add n)).isIso
  apply PreservesAdNilpotence.cancel (ho ((bar.barPresentation M N).cut 0 0 0 n (Nat.zero_add n)))
  erw [←ho_comp, inLeft_through]
  exact RealizationBaseChange.inLeft_preservesAdNilpotence _ _

lemma BaseChangeData.isBaseChange_inLeft [RealizationBaseChange] (h : BaseChangeData u v w)
    (wv : ∀ n, WeakEq (v n)) :
    IsBaseChange (u 0) (barTensor.inLeft M N) (barTensor.inLeft M' N') (functor.map w) := by
  rw [inLeft_start, inLeft_start]
  apply RealizationBaseChange.baseChange_of_degreewise
  rintro ⟨⟨n⟩⟩
  exact (IsBaseChange.at_inLeft (u 0) (wv n)).pullLower
    (by rw [assoc, w.naturality, ←assoc, ←h.base_inLeft, assoc])
    ((bar.barPresentation M N).weakEq 0 0 0 n (Nat.zero_add n))
    ((bar.barPresentation M' N').weakEq 0 0 0 n (Nat.zero_add n))
    (inLeft_through M N n) (inLeft_through M' N' n) (h _ _ _ _)

lemma isBaseChange_inLeft [RealizationBaseChange] (wb : WeakEq b) (wg : WeakEq (q.app 0 0)) :
    IsBaseChange (p.app 0 0) (barTensor.inLeft M N) (barTensor.inLeft M' N') ((map p q).app 0 0) :=
  (baseChangeData p q).isBaseChange_inLeft ((q.left 0).weakEq_app wb wg)

lemma BaseChangeData.base_inRight (h : BaseChangeData u v w) :
    bar.placeR M N 0 0 ≫ w.app (simplex 0) =
      v 0 ≫ bar.placeR M' N' 0 0 := by
  have := (bar.universal M' N').iso_zero 0 0
  rw [←cancel_mono ((bar.barPresentation M' N').cut 0 0 0 0 rfl),
    assoc, h, ←assoc, bar.placeR_cut, inRight_to, assoc, bar.placeR_cut]

lemma inRight_through (M : Bimodule A B) (N : Bimodule B.rev C) (n) :
    (bar.placeR M N 0 0 ≫ (vertexBar M N).map (degeneracy (simplex n))) ≫
      (bar.barPresentation M N).cut 0 0 n 0 rfl =
      HorizontalBar.inRight _ _ := by
  rw [fromZero_unique (degeneracy _), assoc]
  exact bar.placeR_fromZero M N n 0 0

lemma BaseChangeData.isBaseChange_inRight [RealizationBaseChange] (h : BaseChangeData u v w)
    (wv : ∀ n, WeakEq (u n)) :
    IsBaseChange (v 0) (barTensor.inRight M N) (barTensor.inRight M' N') (functor.map w) := by
  rw [inRight_start, inRight_start]
  apply RealizationBaseChange.baseChange_of_degreewise
  rintro ⟨⟨n⟩⟩
  exact (IsBaseChange.at_inRight (v 0) (wv n)).pullLower
    (by rw [assoc, w.naturality, ←assoc, ←h.base_inRight, assoc])
    ((bar.barPresentation M N).weakEq 0 0 n 0 rfl)
    ((bar.barPresentation M' N').weakEq 0 0 n 0 rfl)
    (inRight_through M N n) (inRight_through M' N' n) (h _ _ _ _)

lemma isBaseChange_inRight [RealizationBaseChange] (wb : WeakEq b) (wg : WeakEq (p.app 0 0)) :
    IsBaseChange (q.app 0 0) (barTensor.inRight M N) (barTensor.inRight M' N')
      ((map p q).app 0 0) :=
  (baseChangeData p q).isBaseChange_inRight ((p.right 0).weakEq_app wb wg)

open RegularResolution

lemma regular_leg (M : Bimodule A B) :
    M.legR ≫ ho (barTensor.inLeft M (regular B)) = ho (barTensor.inRight M (regular B)) := by
  have h : M.legR ≫ ho (sectionZero M 0) = (realizeBimodule (diagram M)).legR := by
    have := (weakEq_collapse_app M 0).isIso
    rw [←cancel_mono (ho ((RegularResolution.collapse M).app 0 0)), assoc, ←ho_comp,
        section_collapse,
      ho_id, comp_id, (RegularResolution.collapse M).legR, BarAlgebra.Map.id_app, ho_id, id_comp]
  rw [barTensor.inLeft, ←section_comparison, ho_comp, ←assoc, h, (comparison M).legR,
    BarAlgebra.Map.id_app, ho_id, id_comp, ←legR, regular.legR, id_comp]

/-- `DerivedBaseChange` at the seam. -/
lemma seam [RealizationBaseChange] [HasCofModel BigradedDG.Morita.DGAlgebra] (M : Bimodule A B)
    (N : Bimodule B.rev C) :
    DerivedBaseChange N.legL M.legR (ho (barTensor.inRight M N)) (ho (barTensor.inLeft M N)) := by
  obtain ⟨vac⟩ := N.left_hasUnitLift 0
  let g := vac.regularMap MarkedLength.plain.flip 0
  have moves : ((regular B).leftAction 0).RespectsAction (N.leftAction 0) (𝟙 _) g :=
    vac.regularMap_respectsAction _ 0
  have birth : N.legL = ho (g 0) := by
    have e : (regular B).legL ≫ ho (g 0) = ho (𝟙 _) ≫ N.legL := moves.leg
    rwa [regular.legL, id_comp, ho_id, id_comp, eq_comm] at e

  obtain ⟨w, hw⟩ := (bar.universal M N).exists_row
    (bar.barPresentation M (regular B)) 0 0 (ModuleAction.RespectsAction.id (M.rightAction 0)) moves
  have h : BaseChangeData (fun _ => 𝟙 _) g w := hw

  have := (weakEq_one M).isIso
  rw [birth]
  refine (DerivedBaseChange.strict (h.isBaseChange_inRight (fun _ => .id _)).bc).pre (.refl _)
    ⟨asIso (ho (barTensor.inLeft M (regular B))), .refl _, ?_⟩ ?_ ?_
  · change _ ≫ 𝟙 _ = ho _ ≫ ho _
    rw [←ho_comp, h.inLeft_comm, id_comp, comp_id]
  · exact (regular_leg M).trans (id_comp _).symm
  · exact (comp_id _).trans (id_comp _).symm

end barTensor

end

end OAI.CategoryTheory.HorizontalBar

namespace OAI.CategoryTheory.HorizontalBar

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
open scoped Whiskering DG.Ho

variable {A B C D A' B' C' D' : BarAlgebra}
variable {X Y Z W X' Y' Z' W' : BigradedDG.Morita.DGAlgebra}
attribute [local irreducible] Realization.functor
variable [HasUniversalBars]

def twoSidedTensor (M : Bimodule A B) (L : Bimodule A.rev C) (R : Bimodule B.rev D) :
    Bimodule C D :=
  (barTensor (barTensor M R).swap L).swap

namespace twoSidedTensor
variable (M : Bimodule A B) (L : Bimodule A.rev C) (R : Bimodule B.rev D)

def center : M.vertex ⟶ (twoSidedTensor M L R).vertex :=
  barTensor.inLeft M R ≫ barTensor.inLeft (barTensor M R).swap L

def boundaryMap : L.vertex ⊗ R.vertex ⟶ (twoSidedTensor M L R).vertex :=
  (β_ _ _).hom ≫ barTensor.inRight M R ▷ₘ _ ≫ barTensor.jointMap (barTensor M R).swap L 0 0

lemma left : inLeft _ _ ≫ boundaryMap M L R = barTensor.inRight (barTensor M R).swap L := by
  rw [boundaryMap, ←assoc]
  have h : inLeft L.vertex R.vertex ≫ (β_ _ _).hom = inRight _ _ := by
    unfold inLeft inRight
    monoidal_diagram_light
  rw [h, ←assoc, ←tensorHom_id, inRight_to, id_comp]
  rfl

lemma right : inRight _ _ ≫ boundaryMap M L R =
    barTensor.inRight M R ≫ barTensor.inLeft (barTensor M R).swap L := by
  rw [boundaryMap, ←assoc]
  have h : inRight L.vertex R.vertex ≫ (β_ _ _).hom = inLeft _ _ := by
    unfold inLeft inRight
    monoidal_diagram_light
  rw [h, ←assoc, ←tensorHom_id, inLeft_to, assoc]
  rfl

variable {M L R} {M' : Bimodule A' B'} {L' : Bimodule A'.rev C'} {R' : Bimodule B'.rev D'}
variable {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'} {d : D ⟶ D'}
variable (m : M.HomOver M' a b)
    (l : L.HomOver L' (BarAlgebra.reverse.map a) c)
    (r : R.HomOver R' (BarAlgebra.reverse.map b) d)

def map : (twoSidedTensor M L R).HomOver (twoSidedTensor M' L' R') c d :=
  (barTensor.map (barTensor.map m r).swap l).swap

abbrev vertexMap : (twoSidedTensor M L R).vertex ⟶ (twoSidedTensor M' L' R').vertex :=
  (map m l r).app 0 0

omit [HasUniversalBars] in
private lemma zig
    {x : X ⟶ Y} {y : Y ⟶ Z} {x' : X' ⟶ Y'} {y' : Y' ⟶ Z'}
    {r : X ⟶ X'} {o : Y ⟶ Y'} {w : Z ⟶ Z'}
    (h : x ≫ o = r ≫ x') (k : y ≫ w = o ≫ y') :
    (x ≫ y) ≫ w = r ≫ x' ≫ y' := by
  rw [assoc, k, ←assoc, h, assoc]

lemma center_map :
    center M L R ≫ vertexMap m l r = m.app 0 0 ≫ center M' L' R' :=
  zig (barTensor.inLeft_map m r) (barTensor.inLeft_map (barTensor.map m r).swap l)

omit [HasUniversalBars] in
private lemma square
    {x : Y ⟶ Z} {y : Z ⊗ X ⟶ W}
    {x' : Y' ⟶ Z'} {y' : Z' ⊗ X' ⟶ W'}
    {l : X ⟶ X'} {r : Y ⟶ Y'} {o : Z ⟶ Z'} {w : W ⟶ W'}
    (h : x ≫ o = r ≫ x') (k : y ≫ w = (o ⊗ₘ l) ≫ y') :
    ((β_ _ _).hom ≫ x ▷ₘ _ ≫ y) ≫ w =
      (l ⊗ₘ r) ≫ (β_ _ _).hom ≫ x' ▷ₘ _ ≫ y' := by
  monoidal_diagram_light [k, h]

lemma boundaryMap_map :
    boundaryMap M L R ≫ vertexMap m l r =
      (l.app 0 0 ⊗ₘ r.app 0 0) ≫ boundaryMap M' L' R' :=
  square (barTensor.inRight_map m r) (barTensor.jointMap_map (barTensor.map m r).swap l 0 0)

lemma map_comp
    {A'' B'' C'' D'' : BarAlgebra}
    {M'' : Bimodule A'' B''} {L'' : Bimodule A''.rev C''} {R'' : Bimodule B''.rev D''}
    {a' : A' ⟶ A''} {b' : B' ⟶ B''} {c' : C' ⟶ C''} {d' : D' ⟶ D''}
    (m' : M'.HomOver M'' a' b')
    (l' : L'.HomOver L'' (BarAlgebra.reverse.map a') c')
    (r' : R'.HomOver R'' (BarAlgebra.reverse.map b') d')
    {a'' : A ⟶ A''} {b'' : B ⟶ B''} {c'' : C ⟶ C''} {d'' : D ⟶ D''}
    (m'' : M.HomOver M'' a'' b'')
    (l'' : L.HomOver L'' (BarAlgebra.reverse.map a'') c'')
    (r'' : R.HomOver R'' (BarAlgebra.reverse.map b'') d'')
    (hm : ∀ i j, m.app i j ≫ m'.app i j = m''.app i j)
    (hl : ∀ i j, l.app i j ≫ l'.app i j = l''.app i j)
    (hr : ∀ i j, r.app i j ≫ r'.app i j = r''.app i j) :
    vertexMap m l r ≫ vertexMap m' l' r' = vertexMap m'' l'' r'' :=
  barTensor.map_comp (barTensor.map m r).swap l (barTensor.map m' r').swap l'
    (barTensor.map m'' r'').swap l''
    (fun i j => barTensor.map_comp m r m' r' m'' r'' hm hr j i) hl _ _

variable [RealizationBaseChange]

lemma isBaseChange_left
    (wa : WeakEq a) (wb : WeakEq b) (wm : WeakEq (m.app 0 0)) (wr : WeakEq (r.app 0 0)) :
    IsBaseChange (l.app 0 0 ⊗ₘ r.app 0 0) (boundaryMap M L R) (boundaryMap M' L' R')
      (vertexMap m l r) := by
  refine (IsBaseChange.at_inLeft (l.app 0 0) wr).cancel ?_ (boundaryMap_map m l r).symm
  rw [left, left]
  exact barTensor.isBaseChange_inRight (barTensor.map m r).swap l wa
    (barTensor.map_weakEq m r wb wm wr)

lemma isBaseChange_right
    (wa : WeakEq a) (wb : WeakEq b) (wm : WeakEq (m.app 0 0)) (wl : WeakEq (l.app 0 0)) :
    IsBaseChange (l.app 0 0 ⊗ₘ r.app 0 0) (boundaryMap M L R) (boundaryMap M' L' R')
      (vertexMap m l r) := by
  refine (IsBaseChange.at_inRight (r.app 0 0) wl).cancel ?_ (boundaryMap_map m l r).symm
  rw [right, right]
  exact (barTensor.isBaseChange_inRight m r wb wm).paste (barTensor.isBaseChange_inLeft
      (barTensor.map m r).swap l wa wl)

lemma isBaseChange
    {L' : Bimodule A.rev C'} {R' : Bimodule B.rev D'}
    (l : L.HomOver L' (𝟙 _) c) (r : R.HomOver R' (𝟙 _) d) :
    IsBaseChange (l.app 0 0 ⊗ₘ r.app 0 0) (boundaryMap M L R) (boundaryMap M L' R')
      (vertexMap (𝟙 M) l r) := by
  have p := isBaseChange_left (𝟙 M) l (𝟙 R) (.id _) (.id _) (.id M.vertex) (.id R.vertex)
  have q := isBaseChange_right (𝟙 M) (𝟙 L') r (.id _) (.id _) (.id M.vertex) (.id L'.vertex)
  have h := (p.flip.paste q.flip).flip
  have e := map_comp (𝟙 M) l (𝟙 R) (𝟙 M) (𝟙 L') r (𝟙 M) l r
    (fun _ _ => id_comp _) (fun _ _ => comp_id _) (fun _ _ => id_comp _)
  rwa [e, tensorHom_comp_tensorHom, Bimodule.id_app, Bimodule.id_app, id_comp, comp_id] at h

end twoSidedTensor

end

end OAI.CategoryTheory.HorizontalBar

/-! ## Joint placement via regular sewing -/

namespace OAI.CategoryTheory.HorizontalBar

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
open scoped Whiskering DG.Ho

variable {A B C D A' B' C' D' : BarAlgebra}
variable {X Y Z W X' Y' Z' W' : BigradedDG.Morita.DGAlgebra}
open DG.DerivedBimodule

lemma two_markedRestoration {s t : ArrowDiagram BigradedDG.Morita.DGAlgebra} {p q : s ⟶ t}
    (h : p.app 0 = q.app 0) (k : p.app 1 = q.app 1) :
    p = q := by
  apply NatTrans.ext
  funext i
  fin_cases i
  exact h
  exact k

/-- Two squares with specified sides, equivalent in derived arrows between arrows. -/
def EqualSquares (f : X ⟶ X') (g : Y ⟶ Y')
    (a : X ⟶ Y) (a' : X' ⟶ Y') (b : X ⟶ Y) (b' : X' ⟶ Y') :=
  ∃ p q : arrowDiagram f ⟶ arrowDiagram g,
    p.app 0 = a ∧ p.app 1 = a' ∧ q.app 0 = b ∧ q.app 1 = b' ∧ ho p = ho q

namespace EqualSquares

variable {f : X ⟶ X'} {g : Y ⟶ Y'} {h : Z ⟶ Z'}
    {a b : X ⟶ Y} {a' b' : X' ⟶ Y'}

lemma eq_in_homotopy (p q : arrowDiagram f ⟶ arrowDiagram g)
    (w : EqualSquares f g (p.app 0) (p.app 1) (q.app 0) (q.app 1)) :
    ho p = ho q := by
  obtain ⟨v, r, i, j, k, l, e⟩ := w
  rw [←two_markedRestoration i j, ←two_markedRestoration k l, e]

lemma same (k : a ≫ g = f ≫ a') : EqualSquares f g a a' a a' :=
  ⟨ArrowDiagram.homMk _ _ k.symm, ArrowDiagram.homMk _ _ k.symm, rfl, rfl, rfl, rfl, rfl⟩

lemma seq (e : EqualSquares f g a a' b b')
    {c d : Y ⟶ Z} {c' d' : Y' ⟶ Z'}
    (k : EqualSquares g h c c' d d') :
    EqualSquares f h (a ≫ c) (a' ≫ c') (b ≫ d) (b' ≫ d') := by
  obtain ⟨p, q, rfl, rfl, rfl, rfl, e⟩ := e
  obtain ⟨v, w, rfl, rfl, rfl, rfl, k⟩ := k
  exact ⟨p ≫ v, q ≫ w, rfl, rfl, rfl, rfl, by rw [ho_comp, e, k, ho_comp]⟩

lemma via (i : a ≫ g = f ≫ a') (j : b ≫ g = f ≫ b')
    {c : Y ⟶ Z} {c' : Y' ⟶ Z'}
    (k : c ≫ h = g ≫ c') (w : WeakEq c) (w' : WeakEq c')
    (e : a ≫ c = b ≫ c) (e' : a' ≫ c' = b' ≫ c') :
    EqualSquares f g a a' b b' := by
  refine ⟨ArrowDiagram.homMk _ _ i.symm, ArrowDiagram.homMk _ _ j.symm, rfl, rfl, rfl, rfl, ?_⟩
  let q : arrowDiagram g ⟶ arrowDiagram h := ArrowDiagram.homMk _ _ k.symm
  have := (show WeakEq q from weakEq_arrowDiagram w w').isIso
  rw [←cancel_mono (ho q), ←ho_comp, ←ho_comp]

  exact congrArg ho (two_markedRestoration e e')

end EqualSquares

lemma paste_comm
    {f : X ⟶ X'} {g : Y ⟶ Y'} {h : Z ⟶ Z'}
    {a : X ⟶ Y} {a' : X' ⟶ Y'} {b : Y ⟶ Z} {b' : Y' ⟶ Z'}
    (p : a ≫ g = f ≫ a') (q : b ≫ h = g ≫ b') :
    (a ≫ b) ≫ h = f ≫ a' ≫ b' := by
  rw [assoc, q, ←assoc, p, assoc]

attribute [local irreducible] Realization.functor
variable [HasUniversalBars]

namespace RegularComparison
open RegularResolution

variable (M : Bimodule A B) (l : ℕ)

def contractInsert :=
  (M.rightAction l).act (.contract 1) ≫ barTensor.insertLeft M (regular B) l

def splitInsert :=
  (M.rightAction l).split 0 1 rfl ≫ barTensor.jointMap M (regular B) l 0

omit [HasUniversalBars] in
private lemma viaContraction :
    ((M.rightAction l).act (.contract 1) ≫ sectionZero M l) ≫
      (RegularResolution.collapse M).app l 0 =
      inject M l ≫ (RegularResolution.collapse M).app l 0 := by
  rw [assoc, section_collapse, comp_id, inject_collapse]

lemma replace {M : Bimodule A B} {M' : Bimodule A' B'}
    {a : A ⟶ A'} {b : B ⟶ B'} (u : M.HomOver M' a b) (l : ℕ) :
    EqualSquares (u.app l 1) ((barTensor.map u (regular.along b)).app l 0)
      (contractInsert M l) (contractInsert M' l) (splitInsert M l) (splitInsert M' l) := by
  have p := EqualSquares.via (paste_comm ((u.right l).act (.contract 1)) (section_natural u l))
    (inject_natural u l) (collapse_natural u l)
    (weakEq_collapse_app _ _) (weakEq_collapse_app _ _) (viaContraction ..) (viaContraction ..)
  have k := p.seq (EqualSquares.same (comparison_natural u l))
  rw [assoc, section_comparison, assoc, section_comparison, inject_comparison,
      inject_comparison] at k
  exact k

end RegularComparison

abbrev regularExtension (M : Bimodule A B) := twoSidedTensor M (regular A) (regular B)

namespace regularExtension
open RegularComparison

variable (M : Bimodule A B)

abbrev middleMap : M.vertex ⟶ (regularExtension M).vertex :=
  twoSidedTensor.center M (regular A) (regular B)

abbrev boundaryMap : A.obj 1 ⊗ B.obj 1 ⟶ (regularExtension M).vertex :=
  twoSidedTensor.boundaryMap M (regular A) (regular B)

lemma weakEq_middleMap : WeakEq (middleMap M) :=
  (RegularResolution.weakEq_one M).comp (RegularResolution.weakEq_one
      (barTensor M (regular B)).swap)

def contract : M.obj 1 1 ⟶ M.vertex :=
  (M.rightAction 1).act (.contract 1) ≫ (M.leftAction 0).act (.contract 1)

def split : M.obj 1 1 ⟶ M.vertex ⊗ (A.obj 1 ⊗ B.obj 1) :=
  (M.rightAction 1).split 0 1 rfl ≫ (M.leftAction 0).split 0 1 rfl ▷ₘ _ ≫ (α_ _ _ _).hom

omit [HasUniversalBars] in
private lemma viaContraction
    {i : X ⟶ Y} {j : Y ⟶ Z} {f : Y ⟶ Y'} {g : Y' ⟶ Z'}
    {k : Z ⟶ Z'} (h : j ≫ k = f ≫ g)
    (p : W ⟶ X) (v : Z' ⟶ W') :
    p ≫ (i ≫ f) ≫ g ≫ v = (p ≫ i ≫ j) ≫ k ≫ v := by
  rw [assoc, ←assoc f, ←h, assoc, assoc, assoc]

lemma contractBoth (p : X ⟶ M.obj 1 1) :
    p ≫ contractInsert M 1 ≫ contractInsert (barTensor M (regular B)).swap 0 =
      (p ≫ contract M) ≫ middleMap M :=
  regularExtension.viaContraction (i := (M.rightAction 1).act (.contract 1))
    ((barTensor.leftRespectsAction M (regular B)).act (.contract 1)) p
    (barTensor.inLeft (barTensor M (regular B)).swap (regular A))

omit [HasUniversalBars] in
private lemma viaSplitting
    {i : X ⟶ Y ⊗ Z'} {j : Y ⟶ Z ⊗ Y'} {f : Y ⊗ Z' ⟶ X'}
    {U : BigradedDG.Morita.DGAlgebra} {g : X' ⟶ U ⊗ Y'} {k : Z ⊗ Z' ⟶ U}
    (h : f ≫ g = j ▷ₘ _ ≫ (α_ _ _ _).hom ≫
      _ ◁ₘ (β_ _ _).hom ≫ (α_ _ _ _).inv ≫ k ▷ₘ _)
    {p : W ⟶ X} {d : W ⟶ Y' ⊗ Z'}
    (e : p ≫ i ≫ j ▷ₘ _ ≫ (α_ _ _ _).hom = d ≫ inRight _ _)
    (v : U ⊗ Y' ⟶ W') :
    p ≫ (i ≫ f) ≫ g ≫ v =
      d ≫ (β_ _ _).hom ≫ (inRight _ _ ≫ k) ▷ₘ _ ≫ v := by
  unfold inRight at *
  monoidal_diagram_light [h, e]

lemma splitBoth {p : X ⟶ M.obj 1 1} {d : X ⟶ A.obj 1 ⊗ B.obj 1}
    (e : p ≫ split M = d ≫ inRight _ _) :
    p ≫ splitInsert M 1 ≫ splitInsert (barTensor M (regular B)).swap 0 = d ≫ boundaryMap M :=
  viaSplitting (i := (M.rightAction 1).split 0 1 rfl)
    (barTensor.split_first M (regular B) 0 1 0 rfl)
    e (barTensor.jointMap (barTensor M (regular B)).swap (regular A) 0 0)

variable {M} {M' : Bimodule A' B'} {a : A ⟶ A'} {b : B ⟶ B'}
    (u : M.HomOver M' a b)

abbrev vertexMap : (regularExtension M).vertex ⟶ (regularExtension M').vertex :=
  twoSidedTensor.vertexMap u (regular.along a) (regular.along b)

lemma middleMap_vertexMap :
    middleMap M ≫ vertexMap u = u.app 0 0 ≫ middleMap M' :=
  twoSidedTensor.center_map ..

lemma boundaryMap_vertexMap :
    boundaryMap M ≫ vertexMap u = (a.app 1 ⊗ₘ b.app 1) ≫ boundaryMap M' :=
  twoSidedTensor.boundaryMap_map ..

lemma equalSquares
    {f : X ⟶ X'} {p : X ⟶ M.obj 1 1} {p' : X' ⟶ M'.obj 1 1}
    (h : p ≫ u.app 1 1 = f ≫ p')
    {d : X ⟶ A.obj 1 ⊗ B.obj 1} {d' : X' ⟶ A'.obj 1 ⊗ B'.obj 1}
    (e : p ≫ split M = d ≫ inRight _ _)
    (e' : p' ≫ split M' = d' ≫ inRight _ _) :
    EqualSquares f (vertexMap u)
      ((p ≫ contract M) ≫ middleMap M) ((p' ≫ contract M') ≫ middleMap M')
      (d ≫ boundaryMap M) (d' ≫ boundaryMap M') := by
  rw [←contractBoth, ←contractBoth, ←splitBoth M e, ←splitBoth M' e']
  exact (EqualSquares.same h).seq ((RegularComparison.replace u 1).seq
    (RegularComparison.replace (barTensor.map u (regular.along b)).swap 0))

end regularExtension

end

end OAI.CategoryTheory.HorizontalBar
