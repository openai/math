module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Map
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Basic

/-!
# Slicing saturated maps at fixed leg vectors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open P4 P2 CategoryTheory SharedCat

variable {I P S L : Type*}
  [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [SeamFlip S] [IsOrderedAddMonoid S]
  [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L]

variable {C : Type*} [Category* C]
variable {X Y Z : LegTwist I P S L ⥤ C}
variable {d e : LegTwist I P S L}
variable {l m n r : I → L}

namespace P4.LegTwist

/-- Slice (`onLeg` for `Sh`). -/
abbrev sheet (X : LegTwist I P S L ⥤ C) (l : I → L) : Twist I P S ⥤ C :=
  (slice l).functor ⋙ X

variable (X)

/-- Promotion in the leg variables. -/
def promote (h : l ≤ m) : sheet X l ⟶ sheet X m where
  app x := X.map (homOfLE ⟨le_rfl,h⟩)
  naturality _ _ _ := by
    dsimp only [sheet, CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.comp_map]
    erw [← X.map_comp, ← X.map_comp]
    rfl

theorem promote_app (h : l ≤ m) (x) :
    (promote X h).app x = X.map (homOfLE (show slice l x ≤ slice m x from ⟨le_rfl,h⟩)) := rfl

@[simp] theorem promote_id : promote X (le_refl l) = 𝟙 _ :=
  NatTrans.ext (funext fun _ => X.map_id _)

@[reassoc] theorem promote_comp (h : l ≤ m) (k : m ≤ n) :
    promote X h ≫ promote X k = promote X (h.trans k) :=
  NatTrans.ext (funext fun _ => (X.map_comp _ _).symm)

@[reassoc] theorem sheet_map_promote {x y} (f : x ⟶ y) (h : l ≤ m) :
    (sheet X l).map f ≫ (promote X h).app y =
      X.map (homOfLE (show slice l x ≤ slice m y from ⟨f.le,h⟩)) :=
  (X.map_comp _ _).symm

@[reassoc] theorem promote_sheet_map {x y} (h : l ≤ m) (f : x ⟶ y) :
    (promote X h).app x ≫ (sheet X m).map f =
      X.map (homOfLE (show slice l x ≤ slice m y from ⟨f.le,h⟩)) :=
  (X.map_comp _ _).symm

end P4.LegTwist

namespace SharedCat.Sat

open LegTwist

/-- Slice of a Sat for any pair of legs paying its leg fee. -/
def slice (f : Sat X Y d) (h : l + d.leg ≤ m) :
    Sat (sheet X l) (sheet Y m) d.twist :=
  f.reindex₂ _ _ (fun _ => ⟨le_rfl,h⟩)

theorem slice_app (f : Sat X Y d) (h : l + d.leg ≤ m) (x y) (p) :
    (f.slice h).app x y p = f.app (LegTwist.slice l x) (LegTwist.slice m y) ⟨p,h⟩ := rfl

theorem slice_ext {f g : Sat X Y d} (he : ∀ l m h, f.slice (l := l) (m := m) h = g.slice h) :
    f = g :=
  Sat.ext fun x y h => congrArg (fun a => a.app x.twist y.twist h.1) (he x.leg y.leg h.2)

theorem slice_pre (f : Sat X Y d) (h : m + d.leg ≤ n) (p : l ≤ m) :
    (f.slice h).prepend (promote X p) = f.slice ((add_le_add_left p _).trans h) :=
  Sat.ext fun x y q => f.pre (x := ⟨x,l⟩) (y := ⟨x,m⟩) (z := ⟨y,n⟩)
     (homOfLE ⟨le_rfl,p⟩) ⟨q,h⟩

theorem slice_post (f : Sat X Y d) (h : l + d.leg ≤ m) (p : m ≤ n) :
    (f.slice h).append (promote Y p) = f.slice (h.trans p) :=
  Sat.ext fun x y q => f.post (x := ⟨x,l⟩) (y := ⟨y,m⟩) (z := ⟨y,n⟩)
     ⟨q,h⟩ (homOfLE ⟨le_rfl,p⟩)

theorem slice_comp (f : Sat X Y d) (g : Sat Y Z e) (h : l + d.leg ≤ m) (k : m + e.leg ≤ n) :
    (f.comp g).slice (l := l) (m := n) (by
      rw [leg_add, ← add_assoc]
      exact (add_le_add_left h _).trans k) =
      (f.slice h).comp (g.slice k) := by
  apply Sat.ext
  intro x y hxy
  have p : (x+d.twist) + e.twist ≤ y := by rwa [add_assoc]
  rw [slice_app]
  exact f.comp_app g (x := ⟨x,l⟩) (z := ⟨y,n⟩)
    (y := LegTwist.slice m (x+d.twist)) ⟨le_rfl,h⟩ ⟨p,k⟩

theorem slice_id (h : l ≤ m) :
    ((Sat.id X).slice (l := l) (m := m) (by simpa)).nat = promote X h := rfl

theorem slice_relax (f : Sat X Y d) (h : d ≤ e) (k : l + e.leg ≤ m) :
    (f.relax h).slice k = (f.slice ((add_le_add_right h.2 _).trans k)).relax h.1 := rfl

section

variable (d) (f : ∀ (l m : I → L), l + d.leg ≤ m → Sat (sheet X l) (sheet Y m) d.twist)
variable (pre : ∀ {l m n} (p : l ≤ m) h,
  (f m n h).prepend (promote X p) = f l n ((add_le_add_left p _).trans h))
variable (post : ∀ {l m n} h (p : m ≤ n),
  (f l m h).append (promote Y p) = f l n (h.trans p))

/-- Assemble from all compatible slices. -/
def ofSlice : Sat X Y d where
  app x y h := (f _ _ h.2).app _ _ h.1
  pre {x y z} a h := by
    change X.map a ≫ (f _ _ h.2).app y.twist z.twist h.1 = _
    erw [← promote_sheet_map X a.le.2 (homOfLE a.le.1), Category.assoc, Sat.pre]
    exact congrArg (fun g => g.app x.twist z.twist ((add_le_add_left a.le.1 _).trans h.1)) (pre a.le.2 h.2)
  post {x y z} h a := by
    change (f _ _ h.2).app x.twist y.twist h.1 ≫ Y.map a = _
    erw [← sheet_map_promote Y (homOfLE a.le.1) a.le.2, Sat.post_assoc]
    exact congrArg (fun g => g.app x.twist z.twist (h.1.trans a.le.1)) (post h.2 a.le.2)

@[simp] theorem slice_ofSlice (h) :
    (ofSlice d f pre post).slice (l := l) (m := m) h = f l m h := rfl

end

section

variable (d) (m : (I → L) → (I → L)) (hm : ∀ l, l + d.leg = m l)
variable (f : ∀ l, Sat (sheet X l) (sheet Y (m l)) d.twist)

include hm in
omit [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] in
theorem sheets_mono : Monotone m := fun _ _ p => by simp [← hm, p]

variable (hf : ∀ {l n} (p : l ≤ n),
  (f n).prepend (promote X p) = (f l).append (promote Y
    (sheets_mono d m hm p)))

/-- Assemble, specifying the values on a tight slice for each source leg. -/
def ofSheets : Sat X Y d :=
  ofSlice d (fun l _ h => (f l).append (promote Y ((hm l).ge.trans h)))
    (fun {l n _} p h => Sat.ext fun x y q => by
      have e := congrArg (fun g => g.app x y q) (hf p)
      simp only [prepend_app, append_app] at e ⊢
      rw [← Category.assoc, e, Category.assoc,
        ← NatTrans.comp_app, promote_comp])
    (fun h p => Sat.ext fun _ _ _ => by
      simp only [append_app]
      rw [Category.assoc, ← NatTrans.comp_app, promote_comp])

@[simp] theorem slice_ofSheets (h : l + d.leg ≤ m l) :
    (ofSheets d m hm f hf).slice h = f l := by
  change (f l).append (promote Y le_rfl) = f l
  ext
  simp

variable {d}

include hm in
theorem sheets_ext {f g : Sat X Y d}
    (he : ∀ l, f.slice ((hm l).le) = g.slice ((hm l).le)) : f = g := by
  refine slice_ext (fun l _ h => ?_)
  rw [← f.slice_post (hm l).le ((hm l).ge.trans h), he, slice_post]

end

theorem slice_natural (f : Sat X Y d)
    (p : l ≤ m) (h : l + d.leg ≤ n) (k : m + d.leg ≤ r) (q : n ≤ r) :
    (f.slice k).prepend (promote X p) = (f.slice h).append (promote Y q) := by
  rw [slice_pre, slice_post]

section

variable [Preadditive C]

theorem slice_add (f g : Sat X Y d) (h : l + d.leg ≤ m) :
    (f+g).slice h = f.slice h + g.slice h := rfl

theorem slice_zero (h : l + d.leg ≤ m) :
    (0 : Sat X Y d).slice h = 0 := rfl

theorem slice_nsmul (f : Sat X Y d) (h : l + d.leg ≤ m) (k : ℕ) :
    (k • f).slice h = k • f.slice h := rfl

theorem slice_zsmul (f : Sat X Y d) (h : l + d.leg ≤ m) (k : ℤ) :
    (k • f).slice h = k • f.slice h := rfl

theorem slice_sum {α : Type*} (s : Finset α) (f : α → Sat X Y d) (h : l + d.leg ≤ m) :
    (∑ i ∈ s, f i).slice h = ∑ i ∈ s, (f i).slice h := by
  classical
  induction s using Finset.induction_on <;> simp_all [slice_add, slice_zero]

end

end SharedCat.Sat

namespace P4.LegTwist

/-- Slice of a natural transformation. -/
def sheetMap (l : I → L) (f : X ⟶ Y) : sheet X l ⟶ sheet Y l :=
  CategoryTheory.Functor.whiskerLeft _ f

theorem sheetMap_app (f : X ⟶ Y) (l : I → L) (x) :
    (sheetMap l f).app x = f.app (slice l x) := rfl

@[simp] theorem sheetMap_id (l : I → L) : sheetMap l (𝟙 X) = 𝟙 _ := rfl

@[simp] theorem sheetMap_comp (l : I → L) (f : X ⟶ Y) (g : Y ⟶ Z) :
    sheetMap l (f ≫ g) = sheetMap l f ≫ sheetMap l g := rfl

theorem sheetMap_ext {f g : X ⟶ Y} (h : ∀ l, sheetMap l f = sheetMap l g) : f = g :=
  NatTrans.ext (funext fun x => congrArg (fun a => a.app x.twist) (h x.leg))

@[reassoc] theorem promote_sheetMap (f : X ⟶ Y) (h : l ≤ m) :
    promote X h ≫ sheetMap m f = sheetMap l f ≫ promote Y h :=
  NatTrans.ext (funext fun _ => f.naturality _)

section

variable (f : ∀ l, sheet X l ⟶ sheet Y l)
variable (hf : ∀ {l m} (p : l ≤ m), promote X p ≫ f m = f l ≫ promote Y p)

def ofSheetMap : X ⟶ Y where
  app x := (f x.leg).app x.twist
  naturality x y a := by
    have e := NatTrans.congr_app (hf a.le.2) y.twist
    simp only [NatTrans.comp_app] at e
    erw [← sheet_map_promote X (homOfLE a.le.1) a.le.2, Category.assoc,
      e, NatTrans.naturality_assoc, sheet_map_promote]
    rfl

@[simp] theorem sheetMap_of (l) : sheetMap l (ofSheetMap f hf) = f l := rfl

theorem ofSheetMap_app (x) : (ofSheetMap f hf).app x = (f x.leg).app x.twist := rfl

end

theorem isIso_iff_sheetMap (f : X ⟶ Y) : IsIso f ↔ ∀ l, IsIso (sheetMap l f) := by
  constructor
  · intro hf l
    have h (x) : IsIso ((sheetMap l f).app x) :=
      inferInstanceAs (IsIso (f.app (slice l x)))
    exact NatIso.isIso_of_isIso_app _
  · intro hf
    have h (x) : IsIso (f.app x) :=
      inferInstanceAs (IsIso ((sheetMap x.leg f).app x.twist))
    exact NatIso.isIso_of_isIso_app _

end P4.LegTwist
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
