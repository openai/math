import OAI.CategoryTheory.DG.LabelReflection
import OAI.CategoryTheory.WeightedDiagram.SlotWeights

/-!
A diagram filtered by slot weights has projections to its weight layers and a section at weight
zero. These maps respect tensors and reflection.
-/

namespace OAI.CategoryTheory.WeightedDiagram

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open DG _root_.CategoryTheory MonoidalCategory Category
open OAI.Algebra.BigradedComplex BigradedDG

variable {X Y : Cochain} {A B C D : DG.DGCat}

def IsZero (X : Cochain) : Prop := ∀ x : X, x = 0

namespace IsZero

lemma iso (h : IsZero X) (f : X ⟶ Y) (k : IsZero Y) : IsIso f :=
  ⟨0, DFunLike.ext _ _ (fun _ => (h _).trans (h _).symm),
    DFunLike.ext _ _ (fun _ => (k _).trans (k _).symm)⟩

lemma mono (h : IsZero X) (f : X ⟶ Y) : Mono f :=
  ⟨fun _ _ _ => DFunLike.ext _ _ fun _ => (h _).trans (h _).symm⟩

lemma tensorL (h : IsZero X) : IsZero (X ⊗ Y) := by
  refine Tensor.induction X Y _ rfl ?_ ?_
  · intro x y; rw [h x]; simp
  · intro _ _ hx hy; rw [hx, hy, add_zero]

lemma tensorR (h : IsZero Y) : IsZero (X ⊗ Y) := by
  refine Tensor.induction X Y _ rfl ?_ ?_
  · intro x y; rw [h y]; simp
  · intro _ _ hx hy; rw [hx, hy, add_zero]

end IsZero

structure FilteredCover (I : Type) [Preorder I] (A B : DG.DGCat) where
  forget : A ⟶ B
  index : A.Obj → I
  unique {a b} (he : forget.obj a = forget.obj b) (ht : index a = index b) : a = b
  iso {a b} (h : index b ≤ index a) : IsIso (DGCat.on forget (a := a) (b := b) rfl rfl)
  isZero {a b} (h : ¬ index b ≤ index a) : IsZero (A.homComplex a b)

variable {I K : Type} [Preorder I] [Preorder K]

namespace FilteredCover

variable (p : FilteredCover I A B)

lemma inj (a b : A.Obj) :
    Function.Injective (p.forget.map a b).map := by
  by_cases h : p.index b ≤ p.index a
  · have := p.iso h
    exact (DGCat.chain_iso_bijective (DGCat.on p.forget rfl rfl)).1
  · exact fun _ _ _ => (p.isZero h _).trans (p.isZero h _).symm

lemma mono (a b : A.Obj) :
    Mono (DGCat.on p.forget (a := a) (b := b) rfl rfl) := by
  by_cases h : p.index b ≤ p.index a
  · have := p.iso h; infer_instance
  · exact (p.isZero h).mono _

lemma ext {f g : C ⟶ A} (d : f ≫ p.forget = g ≫ p.forget)
    (t : ∀ c, p.index (f.obj c) = p.index (g.obj c)) : f = g := by
  refine DGCat.hom_ext (fun c => p.unique (DGCat.obj_congr d c) (t c)) fun a b => ?_
  have := p.mono (g.obj a) (g.obj b)
  apply (cancel_mono (DGCat.on p.forget rfl rfl)).mp
  rw [DGCat.on_comp, DGCat.on_comp]
  exact DGCat.on_congr d ..

section lift

variable (x : C.Obj → A.Obj) (f : C ⟶ B)
    (e : ∀ c, f.obj c = p.forget.obj (x c))
    (w : ∀ a b, ¬ p.index (x b) ≤ p.index (x a) → IsZero (C.homComplex a b))

include w in
private lemma pre (a b : C.Obj) :
    ∃ u : C.homComplex a b ⟶ A.homComplex (x a) (x b),
      ∀ t, (p.forget.map _ _).map (u t) = (DGCat.on f (e a) (e b)) t := by
  by_cases h : p.index (x b) ≤ p.index (x a)
  · have := p.iso h
    let g := DGCat.on p.forget (a := x a) (b := x b) rfl rfl
    exact ⟨DGCat.on f (e a) (e b) ≫ inv g,
      fun t => Chains.app_eq _ (IsIso.inv_hom_id g)⟩
  · exact ⟨0, fun t => by rw [w a b h t, map_zero, map_zero, map_zero]⟩

/-- Lift an arrow into the untagged category if the specified weights respect nonzero chains. -/
def lift : C ⟶ A where
  obj := x
  map a b := (pre p x f e w a b).choose
  map_unit a := p.inj _ _ (((pre p x f e w a a).choose_spec _).trans
    ((DGCat.on_unit f (e a)).trans (p.forget.map_unit _).symm))
  map_comp {a b c} u v := by
    apply p.inj
    refine Eq.trans ?_ (p.forget.map_comp _ _).symm
    exact ((pre p x f e w a c).choose_spec _).trans
      ((DGCat.on_mul f (e a) (e b) (e c) u v).trans
        (congrArg₂ (fun u' v' => (B.comp _ _ _).e u' v')
          ((pre p x f e w b c).choose_spec _).symm
          ((pre p x f e w a b).choose_spec _).symm))

lemma lift_forget : p.lift x f e w ≫ p.forget = f := by
  symm; refine DGCat.hom_ext e (fun a b => DFunLike.ext _ _ ?_)
  exact fun t => ((pre p x f e w a b).choose_spec t).symm

end lift

def tensor (q : FilteredCover K C D) : FilteredCover (I × K) (A ⊗ C) (B ⊗ D) where
  forget := p.forget ⊗ₘ q.forget
  index x := (p.index x.1, q.index x.2)
  unique he ht := Prod.ext
    (p.unique (congrArg Prod.fst he) (congrArg Prod.fst ht))
    (q.unique (congrArg Prod.snd he) (congrArg Prod.snd ht))
  iso {a b} h := by
    have := p.iso h.1; have := q.iso h.2
    change IsIso (DGCat.on p.forget rfl rfl ⊗ₘ DGCat.on q.forget rfl rfl)
    infer_instance
  isZero h := (not_and_or.mp h).elim (fun hn => (p.isZero hn).tensorL)
      (fun hn => (q.isZero hn).tensorR)

end FilteredCover

namespace OrderFiltration

open BigradedDG.Subquotient

def conditionalSubcomplex (X : Cochain) (P : Prop) : Subcomplex X where
  σ := {
    carrier := {x | ¬ P → x = 0}
    add_mem' := fun a b h => by rw [a h, b h, add_zero]
    zero_mem' := fun _ => rfl
    smul_mem' := fun _ _ a h => by rw [a h, smul_zero]
  }
  graded := fun _ _ a h => by rw [a h,map_zero]
  d_mem := fun a h => by rw [a h,map_zero]

lemma conditionalSubcomplex_iso {P : Prop} (h : P) :
    IsIso (show (conditionalSubcomplex X P).S ⟶ X from (conditionalSubcomplex X P).inclusion) :=
  ⟨DGCat.Subcomplexes.into _ (𝟙 X) (fun _ n => (n h).elim),
    DFunLike.ext _ _ (fun _ => Subtype.ext rfl),
    DFunLike.ext _ _ (fun _ => rfl)⟩

lemma conditionalSubcomplex_isZero {P : Prop} (h : ¬ P) :
    IsZero (conditionalSubcomplex X P).S := fun x => Subtype.ext (x.property h)

variable (I A)

def layer : DGCat.Slice A (A.Obj × I) where
  obj a := a.1
  part a b := conditionalSubcomplex _ (b.2 ≤ a.2)
  mul a b c x y hx hy h := by
    by_cases h₁ : c.2 ≤ b.2
    · rw [hy (fun e => h (h₁.trans e)), map_zero]
    · rw [hx h₁, map_zero]; rfl
  unit _ h := (h le_rfl).elim

end OrderFiltration

def OrderExtension (A : DG.DGCat) (I : Type) [Preorder I] : DGCat := (OrderFiltration.layer A I).cat

def orderCover (A : DG.DGCat) (I : Type) [Preorder I] :
    FilteredCover I (OrderExtension A I) A where
  forget := (OrderFiltration.layer A I).inclusion
  index a := a.2
  unique := Prod.ext
  iso := OrderFiltration.conditionalSubcomplex_iso
  isZero := OrderFiltration.conditionalSubcomplex_isZero

lemma iso_weighted (h : Subsingleton I) (i : I) :
    IsIso (orderCover A I).forget := by
  apply DGCat.iso_of
  · exact ⟨fun _ _ e => Prod.ext e (h.elim _ _), fun a => ⟨(a, i), rfl⟩⟩
  · rintro _ _ _ _ rfl rfl
    exact (orderCover A I).iso (h.elim _ _).le

/-- An integer-valued function with non-increase on nonzero Hom-complexes. -/
structure WeightFiltration (A : DG.DGCat) where
  wt : A.Obj → ℤ
  isZero {a b} (h : wt a < wt b) : IsZero (A.homComplex a b)

namespace WeightFiltration
variable (s : WeightFiltration A) (t : WeightFiltration B)

def projectHom (a b : A.Obj) : A.homComplex a b ⟶ A.homComplex a b :=
  if s.wt a = s.wt b then 𝟙 _ else 0

lemma projectHom_comp (a b c : A.Obj) (x y) :
    s.projectHom a c ((A.comp a b c).e x y) =
      (A.comp a b c).e (s.projectHom b c x) (s.projectHom a b y) := by
  by_cases h : s.wt b < s.wt c
  · rw [s.isZero h x, map_zero, map_zero, map_zero,
      LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  by_cases g : s.wt a < s.wt b
  · rw [s.isZero g y, map_zero, map_zero, map_zero, map_zero]
  by_cases u : s.wt b = s.wt c
  · by_cases v : s.wt a = s.wt b
    · unfold projectHom; rw [ite_eq_left (v.trans u), ite_eq_left v, ite_eq_left u]; rfl
    · have n : s.wt a ≠ s.wt c := by omega
      unfold projectHom
      rw [ite_eq_right n, ite_eq_right v, Chains.zero_apply, Chains.zero_apply, map_zero]
  · have n : s.wt a ≠ s.wt c := by omega
    unfold projectHom
    rw [ite_eq_right n, ite_eq_right u, Chains.zero_apply, Chains.zero_apply, map_zero]
    rfl

def projectWeight : A ⟶ A where
  obj := id
  map := s.projectHom
  map_comp := s.projectHom_comp _ _ _
  map_unit a := by rw [projectHom, ite_eq_left rfl]; rfl

lemma square : s.projectWeight ≫ s.projectWeight = s.projectWeight := by
  refine DGCat.hom_ext (fun _ => rfl) fun a b => ?_
  change s.projectHom a b ≫ s.projectHom a b = s.projectHom a b
  unfold projectHom; split <;> simp

lemma natural (f : A ⟶ B) (w : ∀ a, s.wt a = t.wt (f.obj a)) :
    s.projectWeight ≫ f = f ≫ t.projectWeight := by
  refine DGCat.hom_ext (fun _ => rfl) fun a b => ?_
  change s.projectHom a b ≫ DGCat.on f rfl rfl = DGCat.on f rfl rfl ≫ t.projectHom (f.obj a)
    (f.obj b)
  unfold projectHom
  rw [w, w]
  split <;> simp

lemma const_projectWeight (f : B ⟶ A) (w : ∀ b c, s.wt (f.obj b) = s.wt (f.obj c)) :
    f ≫ s.projectWeight = f := by
  refine DGCat.hom_ext (fun _ => rfl) fun b c => ?_
  change DGCat.on f rfl rfl ≫ s.projectHom (f.obj b) (f.obj c) = _
  rw [projectHom, ite_eq_left (w b c), comp_id]

def tensor : WeightFiltration (A ⊗ B) where
  wt a := s.wt a.1 + t.wt a.2
  isZero {a b} h := by
    by_cases h' : s.wt a.1 < s.wt b.1
    · exact (s.isZero h').tensorL
    · exact (t.isZero (by omega)).tensorR

lemma projectHom_pair (a b : (A ⊗ B).Obj) (x y) :
    (s.tensor t).projectHom a b ((product _ _).e x y) =
      (product _ _).e (s.projectHom a.1 b.1 x) (t.projectHom a.2 b.2 y) := by
  by_cases h : s.wt a.1 < s.wt b.1
  · rw [s.isZero h x, map_zero, map_zero, map_zero,
      LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  by_cases g : t.wt a.2 < t.wt b.2
  · rw [t.isZero g y, map_zero, map_zero, map_zero, map_zero]
  unfold projectHom
  split
  · rename_i w
    change s.wt a.1 + t.wt a.2 = s.wt b.1 + t.wt b.2 at w
    rw [ite_eq_left (show s.wt a.1 = s.wt b.1 by omega),
      ite_eq_left (show t.wt a.2 = t.wt b.2 by omega)]
    rfl
  · rename_i w; rw [Chains.zero_apply]
    by_cases e : s.wt a.1 = s.wt b.1
    · rw [ite_eq_right (show ¬ t.wt a.2 = t.wt b.2 from fun e' => w (congrArg₂ (· + ·) e e')),
        Chains.zero_apply, map_zero]
    · rw [ite_eq_right e, Chains.zero_apply, map_zero]; rfl

lemma projectWeight_tensor : (s.tensor t).projectWeight = s.projectWeight ⊗ₘ t.projectWeight := by
  have ext {X Y Z : Cochain} (f g : BigradedDG.tensor X Y ⟶ Z)
      (h : ∀ x y, f ((product _ _).e x y) = g ((product _ _).e x y)) : f = g := by
    refine DFunLike.ext _ _ (Tensor.induction _ _ _ ?_ h ?_)
    · rw [map_zero, map_zero]
    · intro x y hx hy; rw [map_add, map_add, hx, hy]
  exact DGCat.hom_ext (fun _ => rfl) fun a b => ext _ _ (s.projectHom_pair t a b)

end WeightFiltration

end

end OAI.CategoryTheory.WeightedDiagram

namespace OAI.CategoryTheory.WeightedDiagram

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open DG _root_.CategoryTheory MonoidalCategory Category
open OAI.Algebra.BigradedComplex BigradedDG

universe v u
variable {J : Type u} [Category.{v} J] [HasProjections J]

namespace Weighted
variable (F : SplitDiagram J DG.DGCat)
variable {x y z : J} {p : x ⟶ y} {q : x ⟶ z}

abbrev atWt (x : J) := OrderExtension (F.obj x) (Weight x)

def filteredCover (x : J) : FilteredCover (Weight x) (atWt F x) (F.obj x) :=
  orderCover _ _

abbrev forgetWeight (x : J) : atWt F x ⟶ F.obj x := (filteredCover F x).forget

def slotMap {f : x ⟶ y} (hf : Active f) :
    atWt F x ⟶ atWt F y :=
  (filteredCover F y).lift (fun a => ((F.map hf).obj a.1, Weight.send f a.2))
    (forgetWeight F x ≫ F.map hf) (fun _ => rfl)
    (fun _ _ h => (filteredCover F x).isZero (fun e => h (Weight.send_mono f e)))

@[reassoc] lemma slotMap_forgetWeight {f : x ⟶ y} (hf : Active f) :
    slotMap F hf ≫ forgetWeight F y = forgetWeight F x ≫ F.map hf := by
  unfold slotMap forgetWeight
  rw [FilteredCover.lift_forget]

def slotSplit (c : Cuts p q) :
    atWt F x ⟶ atWt F y ⊗ atWt F z :=
  ((filteredCover F y).tensor (filteredCover F z)).lift
    (fun a => ((((F.split c).obj a.1).1, Weight.send p a.2),
               (((F.split c).obj a.1).2, Weight.send q a.2)))
    (forgetWeight F x ≫ F.split c) (fun _ => rfl)
    (fun _ _ h => (filteredCover F x).isZero (fun e => h ((Weight.le_split c _ _).mpr e)))

@[reassoc] lemma slotSplit_forgetWeight (c : Cuts p q) :
    slotSplit F c ≫ (forgetWeight F y ⊗ₘ forgetWeight F z) = forgetWeight F x ≫ F.split c := by
  change slotSplit F c ≫ ((filteredCover F y).tensor (filteredCover F z)).forget = _
  unfold slotSplit
  rw [FilteredCover.lift_forget]

def slotUnit (he : IsEmpty (Slot x)) :
    atWt F x ≅ 𝟙_ DGCat :=
  have : IsIso (forgetWeight F x) := iso_weighted (inferInstanceAs (Subsingleton (Weight x))) 0
  asIso (forgetWeight F x) ≪≫ F.unit he

lemma slotUnit_hom (he : IsEmpty (Slot x)) :
    (slotUnit F he).hom = forgetWeight F x ≫ (F.unit he).hom := rfl

lemma slot_ext {A : DG.DGCat} {f g : A ⟶ atWt F x}
    (tag : ∀ n, (f.obj n).2 = (g.obj n).2)
    (sq : f ≫ forgetWeight F x = g ≫ forgetWeight F x) : f = g :=
  (filteredCover F x).ext sq tag

lemma slot_ext₂ {A : DG.DGCat} {f g : A ⟶ atWt F x ⊗ atWt F y}
    (tag : ∀ n, ((filteredCover F x).tensor (filteredCover F y)).index (f.obj n)
                   = ((filteredCover F x).tensor (filteredCover F y)).index (g.obj n))
    (sq : f ≫ (forgetWeight F x ⊗ₘ forgetWeight F y) = g ≫ (forgetWeight F x ⊗ₘ forgetWeight F y)) :
    f = g := ((filteredCover F x).tensor (filteredCover F y)).ext sq tag

lemma slot_ext₃ {A : DG.DGCat} {f g : A ⟶ atWt F x ⊗ atWt F y ⊗ atWt F z}
    (tag : ∀ n, ((filteredCover F x).tensor ((filteredCover F y).tensor (filteredCover F z))).index
        (f.obj n)
                   = ((filteredCover F x).tensor ((filteredCover F y).tensor (filteredCover F z))).index (g.obj n))
    (sq : f ≫ (forgetWeight F x ⊗ₘ forgetWeight F y ⊗ₘ forgetWeight F z) = g ≫
        (forgetWeight F x ⊗ₘ forgetWeight F y ⊗ₘ forgetWeight F z)) :
    f = g := ((filteredCover F x).tensor ((filteredCover F y).tensor (filteredCover F z))).ext sq
      tag

lemma slot_coassoc {a b c ab bc : J} {i : x ⟶ ab} {j : x ⟶ bc}
      {p : ab ⟶ a} {q : ab ⟶ b} {r : bc ⟶ b} {s : bc ⟶ c}
      {l : x ⟶ a} {h0 : x ⟶ c} (d : Cuts p q) (e : Cuts r s)
      (f : Cuts i h0) (g : Cuts l j) (e₁ : i ≫ p = l)
      (e₂ : i ≫ q = j ≫ r) (e₃ : j ≫ s = h0) :
    slotSplit F f ≫ slotSplit F d ▷ _ ≫ (α_ _ _ _).hom =
      slotSplit F g ≫ _ ◁ slotSplit F e := by
  apply slot_ext₃
  · intro n
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact (Weight.send_comp _ _ n.2).symm.trans (congrArg (Weight.send · n.2) e₁)
    · exact ((Weight.send_comp _ _ n.2).symm.trans (congrArg (Weight.send · n.2) e₂)).trans
        (Weight.send_comp ..)
    · exact (congrArg (Weight.send · n.2) e₃.symm).trans (Weight.send_comp ..)
  · rw [assoc, assoc, assoc, ← associator_naturality,
      whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom,
      slotSplit_forgetWeight, slotSplit_forgetWeight,
      ← tensorHom_comp_whiskerRight_assoc, ← tensorHom_comp_whiskerLeft,
      slotSplit_forgetWeight_assoc, slotSplit_forgetWeight_assoc, F.coassoc d e f g e₁ e₂ e₃]

def diagram : SplitDiagram J DG.DGCat where
  obj := atWt F
  map := slotMap F
  map_id x := slot_ext F (fun n => Weight.send_id n.2) (by rw [slotMap_forgetWeight, F.map_id, comp_id, id_comp])
  map_comp hf hg := slot_ext F (fun n => Weight.send_comp _ _ n.2) (by
    rw [assoc, slotMap_forgetWeight, slotMap_forgetWeight, slotMap_forgetWeight_assoc, F.map_comp])
  unit := slotUnit F
  unit_natural hf hx hy := by
    rw [slotUnit_hom, slotUnit_hom, slotMap_forgetWeight_assoc, F.unit_natural hf hx hy]
  split := slotSplit F
  natural cx cy hf hl hr el er := by
    apply slot_ext₂
    · intro n
      refine Prod.ext ?_ ?_
      · exact ((Weight.send_comp _ _ n.2).symm.trans (congrArg (Weight.send · n.2) el)).trans
          (Weight.send_comp ..)
      · exact ((Weight.send_comp _ _ n.2).symm.trans (congrArg (Weight.send · n.2) er)).trans
          (Weight.send_comp ..)
    · rw [assoc, assoc, tensorHom_comp_tensorHom, slotMap_forgetWeight, slotMap_forgetWeight,
        ← tensorHom_comp_tensorHom, slotSplit_forgetWeight, slotSplit_forgetWeight_assoc, slotMap_forgetWeight_assoc,
        F.natural cx cy hf hl hr el er]
  flip c := slot_ext₂ F (fun _ => rfl) (by
    rw [assoc, ← BraidedCategory.braiding_naturality, slotSplit_forgetWeight, slotSplit_forgetWeight_assoc, F.flip])
  cons c eq he := by
    rw [← cancel_mono (λ_ _).hom, Iso.inv_hom_id]
    apply slot_ext
    · cases eq; intro n; exact Weight.send_id n.2
    · rw [assoc, assoc, ← leftUnitor_naturality,
        ← id_tensorHom, whiskerRight_comp_tensorHom_assoc,
        comp_id, slotUnit_hom,
        ← tensorHom_comp_whiskerRight_assoc, slotSplit_forgetWeight_assoc,
        F.cons_assoc c eq he, Iso.inv_hom_id, comp_id, id_comp]
  coassoc := slot_coassoc F

def project : diagram F ⟶ F where
  app := forgetWeight F
  natural hf := slotMap_forgetWeight F hf
  split c := (slotSplit_forgetWeight F c).symm
  unit _ := rfl

def atZero (x : J) : F.obj x ⟶ atWt F x :=
  (filteredCover F x).lift (fun a => (a, 0)) (𝟙 _) (fun _ => rfl)
    (fun _ _ h => (h le_rfl).elim)

@[reassoc] lemma atZero_forgetWeight (x : J) : atZero F x ≫ forgetWeight F x = 𝟙 _ := by
  unfold atZero forgetWeight
  rw [FilteredCover.lift_forget]

def zeroSection : F ⟶ diagram F where
  app := atZero F
  natural {x y f} hf := by
    change _ = _ ≫ slotMap F hf
    refine slot_ext F (fun _ => (Weight.send_zero f).symm) ?_
    rw [assoc, assoc, atZero_forgetWeight, slotMap_forgetWeight, atZero_forgetWeight_assoc, comp_id]
  split {x y z p q} c := by
    change _ ≫ slotSplit F c = _
    refine slot_ext₂ F (fun _ => Prod.ext (Weight.send_zero p) (Weight.send_zero q)) ?_
    rw [assoc, slotSplit_forgetWeight, atZero_forgetWeight_assoc, assoc, tensorHom_comp_tensorHom,
      atZero_forgetWeight, atZero_forgetWeight, id_tensorHom_id, comp_id]
  unit he := by
    change _ ≫ (slotUnit F he).hom = _
    rw [slotUnit_hom, atZero_forgetWeight_assoc]

lemma zeroSection_project : zeroSection F ≫ project F = 𝟙 _ :=
  SplitDiagram.Hom.ext (funext (atZero_forgetWeight F))

/-- Total weight. -/
def weightFiltration (x : J) : WeightFiltration (atWt F x) where
  wt a := Weight.total a.2
  isZero h := (filteredCover F x).isZero (fun e => h.not_ge (Weight.total_mono e))

def projectWeight : diagram F ⟶ diagram F where
  app x := (weightFiltration F x).projectWeight
  natural {x y f} hf :=
    ((weightFiltration F x).natural (weightFiltration F y) (slotMap F hf) (fun a => (Weight.total_active hf a.2).symm)).symm
  unit {x} he := by
    have h : (weightFiltration F x).projectWeight = 𝟙 _ := by
      rw [← id_comp (weightFiltration F x).projectWeight]
      exact (weightFiltration F x).const_projectWeight _ (fun _ _ => congrArg Weight.total
          (Subsingleton.elim _ _))
    rw [h]
    exact id_comp ((diagram F).unit he).hom
  split {x y z p q} c := by
    rw [← WeightFiltration.projectWeight_tensor]
    exact WeightFiltration.natural _ _ _ (fun a => (Weight.total_split c a.2).symm)

lemma projectWeight_projectWeight : projectWeight F ≫ projectWeight F = projectWeight F :=
  SplitDiagram.Hom.ext (funext (fun x => (weightFiltration F x).square))

lemma zeroSection_projectWeight : zeroSection F ≫ projectWeight F = zeroSection F :=
  SplitDiagram.Hom.ext (funext (fun x => (weightFiltration F x).const_projectWeight _
        (fun _ _ => rfl)))

end Weighted

open DG.DGCat

def FilteredCover.reverse {A B : DG.DGCat} {I : Type} [Preorder I] (p : FilteredCover I A B) :
    FilteredCover (OrderDual I) (opp.obj A) (opp.obj B) where
  forget := opp.map p.forget
  index := p.index
  unique := p.unique
  iso := p.iso
  isZero := p.isZero

def WeightFiltration.reverse {A : DG.DGCat} (s : WeightFiltration A) :
    WeightFiltration (opp.obj A) where
  wt a := -s.wt a
  isZero h := s.isZero (neg_lt_neg_iff.mp h)

lemma WeightFiltration.projectWeight_reverse {A : DG.DGCat} (s : WeightFiltration A) :
    s.reverse.projectWeight = opp.map s.projectWeight := by
  refine DGCat.hom_ext (fun _ => rfl) fun a b => ?_
  change s.reverse.projectHom a b = s.projectHom b a
  unfold projectHom
  change (if -s.wt a = -s.wt b then _ else _) = _
  split <;> split <;> first | rfl | omega

namespace Weighted
variable {F : SplitDiagram J DG.DGCat} {i : CutInvolution J}

lemma ext_against {x : J} {A : DG.DGCat}
    {f g : A ⟶ ((opInvolution.diagramInvolution i).R.obj (diagram F)).obj x}
    (tag : ∀ a, (f.obj a).2 = (g.obj a).2)
    (p : f ≫ ((opInvolution.diagramInvolution i).R.map (project F)).app x =
      g ≫ ((opInvolution.diagramInvolution i).R.map (project F)).app x) : f = g :=
  (filteredCover F (i.swap.obj x)).reverse.ext p tag

lemma ext_against₂ {x y : J} {A : DG.DGCat}
    {f g : A ⟶ ((opInvolution.diagramInvolution i).R.obj (diagram F)).obj x ⊗
        ((opInvolution.diagramInvolution i).R.obj (diagram F)).obj y}
    (tag₁ : ∀ a, (f.obj a).1.2 = (g.obj a).1.2)
    (tag₂ : ∀ a, (f.obj a).2.2 = (g.obj a).2.2)
    (p : f ≫ (((opInvolution.diagramInvolution i).R.map (project F)).app x ⊗ₘ
        ((opInvolution.diagramInvolution i).R.map (project F)).app y) =
      g ≫ (((opInvolution.diagramInvolution i).R.map (project F)).app x ⊗ₘ
        ((opInvolution.diagramInvolution i).R.map (project F)).app y)) : f = g :=
  ((filteredCover F (i.swap.obj x)).reverse.tensor (filteredCover F (i.swap.obj y)).reverse).ext p
    (fun a => Prod.ext (tag₁ a) (tag₂ a))

variable (k : PreservesSlots i.swap) (u : (opInvolution.diagramInvolution i).Equivariant F)

def reverseSlot (x : J) :
    (diagram F).obj x ⟶ ((opInvolution.diagramInvolution i).R.obj (diagram F)).obj x :=
  (filteredCover F (i.swap.obj x)).reverse.lift
    (fun a => ((u.hom.app x).obj a.1, Weight.reflect k a.2))
    ((project F).app x ≫ u.hom.app x) (fun _ => rfl)
    (fun _ _ h => (filteredCover F x).isZero (fun e => h (Weight.reflect_anti k e)))

@[reassoc] lemma reverseSlot_forgetWeight (x : J) :
    reverseSlot k u x ≫ ((opInvolution.diagramInvolution i).R.map (project F)).app x =
      (project F).app x ≫ u.hom.app x := by
  change _ ≫ (filteredCover F (i.swap.obj x)).reverse.forget = _
  unfold reverseSlot
  rw [FilteredCover.lift_forget]

def reverse : diagram F ⟶ (opInvolution.diagramInvolution i).R.obj (diagram F) where
  app := reverseSlot k u
  natural {x y f} hf := by
    refine ext_against (fun a => (Weight.send_reflect k a.2 f).symm) ?_
    rw [assoc, assoc, reverseSlot_forgetWeight, SplitDiagram.Hom.natural,
      (project F).natural_assoc, reverseSlot_forgetWeight_assoc, u.hom.natural]
  unit h := by
    rw [← ((opInvolution.diagramInvolution i).R.map (project F)).unit, reverseSlot_forgetWeight_assoc,
      u.hom.unit, (project F).unit]
  split {x y z p q} c := by
    refine ext_against₂ (fun a => Weight.send_reflect k a.2 p)
      (fun a => Weight.send_reflect k a.2 q) ?_
    rw [assoc, assoc, tensorHom_comp_tensorHom, reverseSlot_forgetWeight, reverseSlot_forgetWeight,
      ← tensorHom_comp_tensorHom, ← (project F).split_assoc,
      ← ((opInvolution.diagramInvolution i).R.map (project F)).split,
      reverseSlot_forgetWeight_assoc, u.hom.split]

@[reassoc] lemma reverse_forgetWeight :
    Weighted.reverse k u ≫ (opInvolution.diagramInvolution i).R.map (project F) = project F ≫
      u.hom :=
  SplitDiagram.Hom.ext (funext (reverseSlot_forgetWeight k u))

lemma ext_against_twice
    {f g : diagram F ⟶ (opInvolution.diagramInvolution i).R.obj
        ((opInvolution.diagramInvolution i).R.obj (diagram F))}
    (tag : ∀ x a, ((f.app x).obj a).2 = ((g.app x).obj a).2)
    (p : f ≫ (opInvolution.diagramInvolution i).R.map ((opInvolution.diagramInvolution i).R.map
          (project F)) =
      g ≫ (opInvolution.diagramInvolution i).R.map ((opInvolution.diagramInvolution i).R.map (project F))) : f = g := by
  refine SplitDiagram.Hom.ext (funext fun x =>
    (filteredCover F (i.swap.obj (i.swap.obj x))).reverse.reverse.ext ?_ (tag x))
  exact congrArg (fun t => SplitDiagram.Hom.app t x) p

lemma turn_tag (x : J) (a : ((diagram F).obj x).Obj) :
    (((opInvolution.diagramStep i (diagram F)).app x).obj a).2 =
      Weight.send (eqToHom (i.sq_obj x).symm) a.2 := by
  have aux {y : J} (e : x = y) :
      ((opInvolution.step ((diagram F).obj x) ≫
        eqToHom (congrArg (fun z => opInvolution.R.obj (opInvolution.R.obj ((diagram F).obj z))) e)).obj a).2
        = Weight.send (eqToHom e) a.2 := by
    cases e
    exact (Weight.send_id a.2).symm
  refine Eq.trans ?_ (aux (i.sq_obj x).symm)
  exact congrArg Prod.snd (DGCat.obj_congr (opInvolution.diagramStep_app ..) a)

def mirror : (opInvolution.diagramInvolution i).Equivariant (diagram F) where
  hom := Weighted.reverse k u
  law := by
    refine ext_against_twice
      (fun x a => (Weight.reflect_twice k i.sq (i.sq_obj x).symm a.2).trans
        (turn_tag (i := i) x a).symm) ?_
    rw [assoc, ← (opInvolution.diagramInvolution i).R.map_comp, reverse_forgetWeight,
      (opInvolution.diagramInvolution i).R.map_comp, reverse_forgetWeight_assoc, u.law,
      (opInvolution.diagramInvolution i).natural]

lemma mirror_project : (mirror k u).Intertwines u (project F) :=
  (reverse_forgetWeight k u).symm

lemma mirror_zeroSection : u.Intertwines (mirror k u) (zeroSection F) := by
  have h :
      zeroSection F ≫ Weighted.reverse k u ≫ (opInvolution.diagramInvolution i).R.map (project F) =
      u.hom ≫ (opInvolution.diagramInvolution i).R.map (zeroSection F) ≫
        (opInvolution.diagramInvolution i).R.map (project F) := by
    rw [reverse_forgetWeight, ← assoc, zeroSection_project,
        ← (opInvolution.diagramInvolution i).R.map_comp,
      zeroSection_project, id_comp, (opInvolution.diagramInvolution i).R.map_id, comp_id]
  rw [← assoc, ← assoc] at h
  show zeroSection F ≫ Weighted.reverse k u = _
  exact SplitDiagram.Hom.ext (funext fun x =>
    ext_against (fun _ => Weight.reflect_zero k)
      (congrArg (fun t => SplitDiagram.Hom.app t x) h))

lemma mirror_projectWeight : (mirror k u).Intertwines (mirror k u) (projectWeight F) := by
  refine SplitDiagram.Hom.ext (funext fun x => ?_)
  change (weightFiltration F x).projectWeight ≫ reverseSlot k u x =
    reverseSlot k u x ≫ opp.map (weightFiltration F (i.swap.obj x)).projectWeight
  rw [← WeightFiltration.projectWeight_reverse]
  exact WeightFiltration.natural _ _ _ (fun a => (neg_neg _).symm.trans
    (congrArg Neg.neg (Weight.total_reflect k a.2).symm))

end Weighted

end

end OAI.CategoryTheory.WeightedDiagram
