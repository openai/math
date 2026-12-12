import OAI.CategoryTheory.FilteredDG.IndexedFiltered

/-!
If the intermediate gradings agree and the weights $(0,q)$ for $q>0$ are acyclic, the final
weight-zero category maps to the initial total category in the homotopy category.
-/

/-! ## Comparison of ground with grade zero -/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG DG

open DG.DGCat.Subcomplexes

namespace WeightFiltration

variable {V : Cochain} (P : WeightFiltration V) {c : GradingBounds}

abbrev leadPiece (u : Weight) (n : ℕ) (w : Weight) {v : Weight} (h : w + n • u = v) :
    (P.piece n w).S ⟶ ((P.grading u).weight v).S :=
  into _ (P.pieceIncl n w ≫ P.lead n)
    fun x => by cases h; exact P.leadingTerm_weight u n x.val x.property.1 w x.property.2

lemma leadPiece_ker {u : Weight} {n : ℕ} {w v : Weight} (h : w + n • u = v)
    (x : (P.piece n w).S) :
    P.leadPiece u n w h x = 0 ↔ x.val ∈ (P.below n).σ :=
  (Subtype.ext_iff.trans (P.leadingTerm_zero x.property.1))

lemma leadPiece_surjective {u : Weight} {n : ℕ} {w v : Weight} (h : w + n • u = v)
    (uniq : ∀ i : ℕ, ∀ z : Weight, z + i • u = v → z = w ∧ i = n ∨ P.weightSpace z = ⊥) :
    Function.Surjective (P.leadPiece u n w h) := by
  let Q := P.grading u
  suffices H : ∀ y, ∃ x, P.leadPiece u n w h x = Q.weightProj v y by
    intro a
    obtain ⟨x, hx⟩ := H a.val
    exact ⟨x, hx.trans (Subtype.ext (Q.component_of (w := v) a.property))⟩
  intro y
  induction y using P.gr_weight_induction with
  | zero => exact ⟨0, (map_zero _).trans (map_zero _).symm⟩
  | add y z ih jh =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := jh
    exact ⟨a+b, by rw [map_add, map_add, ha, hb]⟩
  | lc i z x hx hw =>
    have hmem := P.leadingTerm_weight u i x hx z hw
    by_cases e : z + i • u = v
    · rcases uniq i z e with (⟨rfl,rfl⟩ | hbot)
      · rw [e] at hmem
        exact ⟨⟨x, hx, hw⟩, Subtype.ext (Q.component_of hmem).symm⟩
      · rw [hbot] at hw
        rw [(P.leadingTerm_zero hx).mpr (by rw [show x = 0 from hw]; exact zero_mem _)]
        exact ⟨0, (map_zero _).trans (map_zero _).symm⟩
    · exact ⟨0, (map_zero _).trans
        (Subtype.ext (Q.component_complementWeight hmem e)).symm⟩

lemma surjective_firstLeadPiece (mask : P.Fits .filtered) {n : ℕ} {v : Weight}
    (h : (0 : Weight) + n • (1, 0) = v) :
    Function.Surjective (P.leadPiece (1, 0) n 0 h) := by
  apply leadPiece_surjective
  intro i z e
  by_cases hz : z = 0
  · subst z
    exact .inl ⟨rfl, by simpa using congrArg Prod.fst (e.trans h.symm)⟩
  · exact .inr (mask.mask z hz)

lemma surjective_secondLeadPiece (mask : P.Fits .gradedFiltered) {n p : ℕ} {v : Weight}
    (h : ((p, 0) : Weight) + n • (0, 1) = v) :
    Function.Surjective (P.leadPiece (0, 1) n (p, 0) h) := by
  apply leadPiece_surjective
  intro i z e
  by_cases hz : z.2 = 0
  · have e1 : z.1 = p := by simpa using congrArg Prod.fst (e.trans h.symm)
    exact .inl ⟨Prod.ext e1 hz, by simpa [hz] using congrArg Prod.snd (e.trans h.symm)⟩
  · exact .inr (mask.mask z hz)

lemma isIso_leadPiece_zero {u : Weight} (hu : u ≠ 0) :
    IsIso (P.leadPiece u 0 0 (show 0 + 0 • u = 0 from by simp)) := by
  rw [Chains.iso_iff]
  constructor
  · exact (injective_iff_map_eq_zero _).mpr
      fun x e => Subtype.ext ((P.leadPiece_ker _ _).mp e)
  apply leadPiece_surjective
  intro i z e
  left
  have h1 := congrArg Prod.fst e
  have h2 := congrArg Prod.snd e
  simp at h1 h2
  refine ⟨Prod.ext h1.1 h2.1, ?_⟩
  by_contra hne
  exact hu (Prod.ext (h1.2.resolve_left hne) (h2.2.resolve_left hne))

end WeightFiltration

namespace WeightFiltration

lemma zero_weight_filtered {V : Cochain} (P : WeightFiltration V) (mask : P.Fits .filtered)
    (x : V) : x ∈ P.weightSpace 0 := by
  induction x using P.induction with
  | zero => exact zero_mem _
  | add _ _ a b => exact add_mem a b
  | weight w x h =>
    by_cases hw : w = 0
    · cases hw; exact h
    rw [mask.mask w hw] at h
    rw [show x = 0 from h]; exact zero_mem _

lemma iso_pieceIncl1 {V : Cochain} (P : WeightFiltration V) (mask : P.Fits .filtered) (n : ℕ) :
    IsIso (P.pieceIncl n 0) := by
  rw [Chains.iso_iff]
  refine ⟨fun x y h => Subtype.ext (congrArg (fun z : (P.stage n).S => z.val) h), ?_⟩
  exact fun x => ⟨⟨x.val, x.property, P.zero_weight_filtered mask x.val⟩, rfl⟩

abbrev inclStageZero {V : Cochain} (P : WeightFiltration V) (n : ℕ) (w : Weight) :
    (P.piece n w).S ⟶ (P.weight w).S :=
  submap _ _ (𝟙 V) fun _ h => h.2

end WeightFiltration

namespace FilteredCat

variable {c d : GradingBounds} {u : Weight}

def inclStageZero (c : GradingBounds) : zeroPiece c ⟶ weightZero c where
  app A :=
    { obj := id
      map := fun a b => (A.filtration a b).inclStageZero 0 0
      map_comp := fun _ _ => rfl
      map_unit := fun _ => rfl }
  naturality _ _ _ := rfl

def zeroPieceToStageZero (c : GradingBounds) : zeroPiece c ⟶ stageZero c where
  app A :=
    { obj := id
      map := fun a b => (A.filtration a b).pieceIncl 0 0
      map_comp := fun _ _ => rfl
      map_unit := fun _ => rfl }
  naturality _ _ _ := rfl

instance (A : FilteredCat .filtered) : IsIso ((zeroPieceToStageZero _).app A) := by
  refine DGCat.iso_of _ Function.bijective_id ?_
  intro a b _ _ ha hb
  cases ha; cases hb
  exact (A.filtration a b).iso_pieceIncl1 (A.fits a b) 0

/-- `Weight`-zero leading term. -/
def leadZero (h : ShiftAllowed c d u) :
    zeroPiece c ⟶ grading c d u h ⋙ weightZero d where
  app A :=
    { obj := id
      map := fun a b => (A.filtration a b).leadPiece u 0 0 (by simp)
      map_comp := fun {a b e} x y =>
        Subtype.ext (Grade.comp_leadingTerm A a b e 0 0 x.val y.val x.property.1 y.property.1).symm
      map_unit := fun _ => rfl }
  naturality A B f := by
    refine DGCat.hom_ext (fun _ => rfl) ?_
    intro a b
    refine DFunLike.ext _ _ fun x => ?_
    exact Subtype.ext ((f.filteredMap a b).gr_leadingTerm 0 x.val x.property.1).symm

lemma iso_leadZero (h : ShiftAllowed c d u) (hu : u ≠ 0) (A : FilteredCat c) :
    IsIso ((leadZero h).app A) := by
  refine DGCat.iso_of _ Function.bijective_id ?_
  intro a b _ _ ha hb
  cases ha; cases hb
  exact (A.filtration a b).isIso_leadPiece_zero hu

end FilteredCat

end

end OAI.CategoryTheory.FilteredDG

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG DG

open _root_.CategoryTheory.Limits

namespace WeightFiltration

open DG.DGCat.Subcomplexes
variable {V : Cochain} (P : WeightFiltration V)

abbrev weightStages (w : Weight) : ℕ ⥤ Cochain where
  obj n := (P.piece n w).S
  map {_ _} f := submap _ _ (𝟙 V) (fun _ h => ⟨P.F_mono f.le h.1, h.2⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev weightStagesTower (w : Weight) : Cocone (P.weightStages w) where
  pt := (P.weight w).S
  ι := {
    app := fun n => P.inclStageZero n w
    naturality := fun _ _ _ => rfl }

def weightStagesColimit (w : Weight) : IsColimit (P.weightStagesTower w) :=
  colimitUnion _ (fun _ _ _ e => Subtype.ext
    (congrArg (fun z : (P.weight w).S => z.val) e)) (fun x => by
    obtain ⟨n, h⟩ := P.exhaustive x.val
    exact ⟨n, ⟨x.val, h, x.property⟩, rfl⟩)

lemma leadPiece_zero (u : Weight) (n : ℕ) (w v : Weight)
    (h : w + (n+1) • u = v) :
    (P.weightStages w).map (homOfLE (Nat.le_succ n)) ≫ P.leadPiece u (n+1) w h = 0 :=
  DFunLike.ext _ _ fun x => (P.leadPiece_ker h _).mpr x.property.1

lemma weightStages_weakEq_step {u : Weight} {n : ℕ} {w v : Weight} (h : w + (n+1) • u = v)
    (hs : Function.Surjective (P.leadPiece u (n+1) w h)) :
    WeakEq ((P.weightStages w).map (homOfLE (Nat.le_succ n))) ↔
      Chains.Acyclic ((P.grading u).weight v).S := by
  let S := ShortComplex.mk _ _ (P.leadPiece_zero _ _ _ _ h)
  apply Chains.weakEq_f_iff (S := S)
  exact shortExact S
    (fun _ _ e => Subtype.ext (congrArg (fun z : (P.piece (n+1) w).S => z.val) e))
    hs (fun x hx => ⟨⟨x.val, (P.leadPiece_ker h _).mp hx, x.property.2⟩, rfl⟩)

private lemma weakEq_initial_inclusion (F : ℕ ⥤ Cochain) (c : Cocone F) (hc : IsColimit c)
    (h : ∀ n, WeakEq (F.map (homOfLE (Nat.le_succ n)))) : WeakEq (c.ι.app 0) := by
  let s : Cocone ((Functor.const ℕ).obj (F.obj 0)) :=
    ⟨_, 𝟙 _⟩
  have hs : IsColimit s :=
    colimitUnion s (fun _ => Function.injective_id) (fun x => ⟨0, x, rfl⟩)
  let d : (Functor.const ℕ).obj (F.obj 0) ⟶ F := {
    app := fun n => F.map (homOfLE (Nat.zero_le n))
    naturality := fun _ _ _ => (Category.id_comp _).trans (F.map_comp _ _)}
  refine MorphismProperty.IsStableUnderColimitsOfShape.condition (W := equivs Cochain)
    _ _ _ _ hs hc d ?_ _ ?_
  · intro n
    change WeakEq (F.map (homOfLE (Nat.zero_le n)))
    induction n with
    | zero => change WeakEq (F.map (𝟙 0)); rw [F.map_id]; exact WeakEq.id _
    | succ n ih =>
      rw [show homOfLE (Nat.zero_le (n+1)) =
            homOfLE (Nat.zero_le n) ≫ homOfLE (Nat.le_succ n) from rfl, F.map_comp]
      exact ih.comp (h n)
  · intro n
    exact (Category.id_comp _).trans (c.w _).symm

lemma weakEq_inclStageZero_of_verticallyAcyclic (mask : P.Fits .gradedFiltered)
    (h : ∀ n, Chains.Acyclic (((P.grading (0, 1)).weight (0, n+1)).S)) :
    WeakEq (P.inclStageZero 0 0) := by
  refine weakEq_initial_inclusion (P.weightStages 0) (P.weightStagesTower 0)
    (P.weightStagesColimit 0) ?_
  intro n
  have e : (0 : Weight) + (n+1) • (0, 1) = (0, n+1) := Prod.ext (by simp) (by simp)
  exact (P.weightStages_weakEq_step e (P.surjective_secondLeadPiece mask (p := 0) e)).mpr (h n)

end WeightFiltration

namespace IndexedDG

instance {I : Type} : (forget (I := I)).ReflectsIsomorphisms where
  reflects f h := by
    have : IsIso f.underlying := h
    exact ⟨⟨inv f.underlying, fun i => DGCat.inv_obj (f.preservesMarks i)⟩,
      ext (IsIso.hom_inv_id _), ext (IsIso.inv_hom_id _)⟩

end IndexedDG

namespace IndexedFiltered

variable {c d : GradingBounds} {I : Type} {u : Weight}

abbrev leadZero (h : FilteredCat.ShiftAllowed c d u) :
    zeroPiece (I := I) ⟶ grading c d u h ⋙ weightZero where
  app X := ⟨(FilteredCat.leadZero h).app X.filteredCat, fun _ => rfl⟩
  naturality _ _ f := IndexedDG.ext ((FilteredCat.leadZero h).naturality f.underlying)

abbrev inclStageZero : zeroPiece (I := I) (c := c) ⟶ weightZero where
  app X := ⟨(FilteredCat.inclStageZero c).app X.filteredCat, fun _ => rfl⟩
  naturality _ _ _ := rfl

abbrev zeroPieceToStageZero : zeroPiece (I := I) (c := c) ⟶ stageZero where
  app X := ⟨(FilteredCat.zeroPieceToStageZero c).app X.filteredCat, fun _ => rfl⟩
  naturality _ _ _ := rfl

instance (X : IndexedFiltered .filtered I) : IsIso (zeroPieceToStageZero.app X) :=
  (isIso_iff_of_reflects_iso _ IndexedDG.forget).mp
    (inferInstanceAs (IsIso ((FilteredCat.zeroPieceToStageZero _).app X.filteredCat)))

lemma iso_leadZero (h : FilteredCat.ShiftAllowed c d u) (hu : u ≠ 0) (X : IndexedFiltered c I) :
    IsIso ((leadZero h).app X) :=
  (isIso_iff_of_reflects_iso _ IndexedDG.forget).mp (FilteredCat.iso_leadZero h hu X.filteredCat)

def VerticallyAcyclic (X : IndexedFiltered .bigraded I) : Prop :=
  ∀ i j n, Chains.Acyclic ((weight i j (0, n+1)).obj X)

def GrVerticallyAcyclic (X : IndexedFiltered .gradedFiltered I) : Prop :=
  VerticallyAcyclic (secondGr.obj X)

lemma verticallyAcyclic_iff {X Y : IndexedFiltered .bigraded I} (e : Ho.of X ≅ Ho.of Y) :
    VerticallyAcyclic X ↔ VerticallyAcyclic Y :=
  forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => acyclic_weight_iso e _ _ _

lemma GrVerticallyAcyclic.weakEq_inclStageZero {X : IndexedFiltered .gradedFiltered I}
    (h : GrVerticallyAcyclic X) :
    WeakEq (inclStageZero.app X) :=
  IndexedDG.weakEq_markedSubcat.mpr
    (fun i j => (X.filtration i j).weakEq_inclStageZero_of_verticallyAcyclic
      (X.filteredCat.fits _ _) (h i j))

end IndexedFiltered

end

end OAI.CategoryTheory.FilteredDG

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG DG

structure ComparisonData (I : Type) where
  first : IndexedFiltered .filtered I
  second : IndexedFiltered .gradedFiltered I
  firstComparison : Ho.of (IndexedFiltered.firstGr.obj first) ≅ Ho.of (IndexedFiltered.collapse.obj second)
  grVerticallyAcyclic : IndexedFiltered.GrVerticallyAcyclic second

namespace ComparisonData

open IndexedFiltered

variable {I : Type}
variable (R S : ComparisonData I)

abbrev secondGraded := secondGr.obj R.second

theorem verticallyAcyclic : VerticallyAcyclic R.secondGraded := R.grVerticallyAcyclic

def firstLead (R : ComparisonData I) :
    Ho.of (zeroPiece.obj R.first) ≅ Ho.of (weightZero.obj (firstGr.obj R.first)) :=
  (show WeakEq _ from @WeakEq.iso _ _ _ _ _ _ (iso_leadZero firstShift (by decide) R.first)).isoHo

def secondLead (R : ComparisonData I) :
    Ho.of (zeroPiece.obj R.second) ≅ Ho.of (weightZero.obj R.secondGraded) :=
  (@WeakEq.iso _ _ _ _ _ _ (iso_leadZero secondShift (by decide) R.second)).isoHo

def zeroPieceIso :
    Ho.of (weightZero.obj R.secondGraded) ≅ Ho.of (zeroPiece.obj R.first) :=
  R.secondLead.symm ≪≫ R.grVerticallyAcyclic.weakEq_inclStageZero.isoHo ≪≫
    (homotopical_weightZero.lift.mapIso R.firstComparison).symm ≪≫ R.firstLead.symm

abbrev zeroIncl : zeroPiece.obj R.first ⟶ total.obj R.first :=
  (subcategoryIncl (HomSubcategory.zeroPiece _)).app R.first

def compare : DerivedHom (weightZero.obj R.secondGraded) (total.obj R.first) :=
  R.zeroPieceIso.hom ≫ ho R.zeroIncl

abbrev totalAlgebra (R : ComparisonData Unit) : BigradedDG.Morita.DGAlgebra := PointedCat.total.obj R.first

abbrev gradedAlgebra (R : ComparisonData Unit) : BigradedDG.Morita.DGAlgebra :=
  PointedCat.weightZero.obj R.secondGraded

def algebraIso (R : ComparisonData Unit) :
    Ho.of R.gradedAlgebra ≅ Ho.of (PointedCat.zeroPiece.obj R.first) :=
  IndexedDG.homotopical_endAlgebra.lift.mapIso R.zeroPieceIso

def algebraComparison (R : ComparisonData Unit) : DerivedHom R.gradedAlgebra R.totalAlgebra :=
  IndexedDG.homotopical_endAlgebra.map R.compare

lemma algebraComparison_eq (R : ComparisonData Unit) :
    R.algebraComparison = R.algebraIso.hom ≫ ho (IndexedDG.endAlgebra.map R.zeroIncl) := by
  rw [algebraComparison, compare, Homotopical.map_comp, Homotopical.map_ho]
  rfl

def Compatible (f : DerivedHom R.first S.first) (g : DerivedHom R.second S.second) : Prop :=
  homotopical_firstGr.map f ≫ S.firstComparison.hom = R.firstComparison.hom ≫
    homotopical_collapse.map g

variable {R S}

private lemma leadZero_square {c d : GradingBounds} {u : Weight}
    (h : FilteredCat.ShiftAllowed c d u)
    {X Y : IndexedFiltered c I} (f : DerivedHom X Y) :
    CommSq (homotopical_zeroPiece.map f) (ho ((leadZero h).app X)) (ho ((leadZero h).app Y))
      (homotopical_weightZero.map ((homotopical_grading h).map f)) := by
  constructor
  refine homotopical_zeroPiece.hoAction.natural
    ((homotopical_grading h).hoAction.trans homotopical_weightZero.hoAction)
    (fun X => ho ((leadZero h).app X)) ?_ f
  intro X Y f
  rw [HoAction.trans_apply, Homotopical.hoAction_apply, Homotopical.hoAction_apply,
      Homotopical.hoAction_apply,
    Homotopical.map_ho, Homotopical.map_ho, Homotopical.map_ho, ← ho_comp, ← ho_comp]
  exact congrArg ho ((leadZero h).naturality f)

private lemma inclStageZero_square (g : DerivedHom R.second S.second) :
    CommSq (homotopical_zeroPiece.map g) R.grVerticallyAcyclic.weakEq_inclStageZero.isoHo.hom
      S.grVerticallyAcyclic.weakEq_inclStageZero.isoHo.hom
      (homotopical_weightZero.map (x := collapse.obj R.second) (y := collapse.obj S.second)
          (homotopical_collapse.map g)) := by
  constructor
  refine homotopical_zeroPiece.hoAction.natural
    (homotopical_collapse.hoAction.trans homotopical_weightZero.hoAction)
    (fun X => ho (inclStageZero.app X)) ?_ g
  intro X Y f
  rw [HoAction.trans_apply, Homotopical.hoAction_apply, Homotopical.hoAction_apply,
      Homotopical.hoAction_apply,
    Homotopical.map_ho, Homotopical.map_ho, Homotopical.map_ho, ← ho_comp, ← ho_comp]
  rfl

variable {f : DerivedHom R.first S.first} {g : DerivedHom R.second S.second}

lemma Compatible.zeroPieceIso (h : Compatible R S f g) :
    homotopical_weightZero.map (homotopical_secondGr.map g) ≫ S.zeroPieceIso.hom =
      R.zeroPieceIso.hom ≫ homotopical_zeroPiece.map f := by
  have a : CommSq _ R.firstLead.hom S.firstLead.hom _ := leadZero_square firstShift f
  have b : CommSq _ R.secondLead.hom S.secondLead.hom _ := leadZero_square secondShift g
  have c : CommSq (homotopical_weightZero.map (homotopical_firstGr.map f))
      (homotopical_weightZero.lift.mapIso R.firstComparison).hom (homotopical_weightZero.lift.mapIso S.firstComparison).hom
      (homotopical_weightZero.map (homotopical_collapse.map g)) :=
    CommSq.map homotopical_weightZero.lift (show CommSq _ _ _ _ from ⟨h⟩)
  exact (b.vert_inv.vert_comp ((inclStageZero_square g).vert_comp
    (c.vert_inv.vert_comp a.vert_inv))).w

end ComparisonData

namespace PointedCat

private lemma comp_endAlgebra {c : GradingBounds} {F : PointedCat c ⥤ IndexedDG Unit}
    (h : Homotopical F) (k : Homotopical (F ⋙ IndexedDG.endAlgebra))
    {X Y : PointedCat c} (f : DerivedHom X Y) :
    IndexedDG.homotopical_endAlgebra.map (h.map f) = k.map f := by
  refine (h.hoAction.trans IndexedDG.homotopical_endAlgebra.hoAction).same k.hoAction ?_ f
  intro X Y f
  rw [HoAction.trans_apply, Homotopical.hoAction_apply, Homotopical.hoAction_apply,
      Homotopical.hoAction_apply,
    Homotopical.map_ho, Homotopical.map_ho, Homotopical.map_ho]
  rfl

variable {c : GradingBounds} {X Y : PointedCat c}

lemma endAlgebra_zeroPiece (f : DerivedHom X Y) :
    IndexedDG.homotopical_endAlgebra.map (IndexedFiltered.homotopical_zeroPiece.map f) =
      homotopical_zeroPiece.map f :=
  comp_endAlgebra _ _ f

lemma endAlgebra_weightZero (f : DerivedHom X Y) :
    IndexedDG.homotopical_endAlgebra.map (IndexedFiltered.homotopical_weightZero.map f) =
      homotopical_weightZero.map f :=
  comp_endAlgebra _ _ f

end PointedCat

namespace ComparisonData

variable {R S : ComparisonData Unit} {f : DerivedHom R.first S.first} {g : DerivedHom R.second S.second}

lemma Compatible.algebraIso (h : Compatible R S f g) :
    PointedCat.homotopical_weightZero.map (IndexedFiltered.homotopical_secondGr.map g) ≫
      S.algebraIso.hom =
      R.algebraIso.hom ≫ PointedCat.homotopical_zeroPiece.map f := by
  rw [← PointedCat.endAlgebra_weightZero, ← PointedCat.endAlgebra_zeroPiece]
  exact (CommSq.map IndexedDG.homotopical_endAlgebra.lift
      (show CommSq _ _ _ _ from ⟨h.zeroPieceIso⟩)).w

end ComparisonData

end

end OAI.CategoryTheory.FilteredDG
