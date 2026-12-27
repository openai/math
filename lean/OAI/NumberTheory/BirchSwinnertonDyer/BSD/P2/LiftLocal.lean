module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Lift.Kernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Array
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.RoofEquiv
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor

/-!
# Spectator independence

A family of labels just has to obey the criterion `Good` of `Kernel`. We
then derive spectator independence as required for purification: any such
label is independent of arbitrary positive primitive cuts formed from the
labels on disjoint axes. See `Atlas.spectator`.

First:
transporting positive primitive tests along exact functors.
Evaluating such tests locally at a cut (box); naturality and splitting.

For the independence lemma, set the active coordinates to be those of the
label. Freeze the rest. Now evaluate the PP test on disjoint labels at
each box of this partial grid. This gives a slice in the repeated grid. It
remains to apply `Good.slice` to this label.

To check it's a slice, the key facts are:
* the box inclusions and grid letters act naturally on every disjoint
  label, hence so too for the test;
* on splitting the box, these labels split, by naturality and length,
  so the test splits as well.

The conclusion is stated in the finite-length subcategory; we transport
its PP evaluation to the ambient category for the argument above.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Purify

open _root_.CategoryTheory CategoryTheory Limits SharedCat
open BirchSwinnertonDyer.CategoryTheory.Subobject (push pull fmap)

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {X Y : C} {I J : Type} [Finite I] [Finite J] {L : Type*}

/-! ## Exact transport -/

section

variable (F : C ⥤ D)

namespace Power


variable [F.Additive]

def compare (X : C) (I : Type) [Finite I] :
    F.obj (Power X I) ≅ Power (F.obj X) I :=
  F.mapBiproduct (fun _ => X)

@[reassoc (attr := simp)]
lemma compare_π (i : I) :
    (compare F X I).hom ≫ π _ i = F.map (π X i) :=
  lift_π (fun i => F.map (π X i)) i

@[simp]
lemma inv_π (i : I) :
    (compare F X I).inv ≫ F.map (π X i) = π _ i := by
  rw [← compare_π, Iso.inv_hom_id_assoc]

lemma compare_select (f : I → J) :
    (compare F X J).hom ≫ select _ f =
      F.map (select _ f) ≫ (compare F X I).hom :=
  hom_ext (by simp [← Functor.map_comp])

lemma inv_select (f : I → J) :
    (compare F X J).inv ≫ F.map (select X f) =
      select _ f ≫ (compare F X I).inv := by
  rw [← cancel_mono (compare F X I).hom, Category.assoc, ← compare_select,
    Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Power

namespace PCut

variable [F.Additive]

def image (A : PCut X I) : PCut (F.obj X) I :=
  push (Power.compare F X I).hom (A.fmap F)


lemma image_pull (A : PCut X I) :
    image F A = pull (Power.compare F X I).inv (A.fmap F) :=
  Subobject.push_iso ..

lemma image_top : image F (⊤ : PCut X I) = ⊤ := by
  rw [image_pull, Subobject.fmap_top, Subobject.pull_top]

lemma image_sup [F.PreservesEpimorphisms] (A B : PCut X I) :
    image F (A ⊔ B) = image F A ⊔ image F B := by
  rw [image, Subobject.fmap_sup, Subobject.push_sup]; rfl

lemma image_pushVar [F.PreservesEpimorphisms] (f : I → J) (A : PCut X J) :
    image F (pushVar f A) = pushVar f (image F A) := by
  rw [image, pushVar, Subobject.fmap_push, ← Subobject.push_comp,
    ← Power.compare_select, Subobject.push_comp]; rfl

variable [PreservesFiniteLimits F]

lemma image_inf (A B : PCut X I) :
    image F (A ⊓ B) = image F A ⊓ image F B := by
  rw [image, Subobject.fmap_inf, Subobject.push_inf]; rfl

lemma image_label (i : I) (S : Subobject X) :
    image F (label i S) = label i (S.fmap F) := by
  rw [image_pull, label, Subobject.fmap_pull, ← Subobject.pull_comp, Power.inv_π]; rfl

lemma image_add (i j k : I) :
    image F (add X i j k) = add (F.obj X) i j k := by
  rw [image_pull, add, Subobject.fmap_kernel, ← Subobject.kernel_comp]
  simp only [Functor.map_sub, Functor.map_add, Preadditive.comp_sub, Preadditive.comp_add,
    Power.inv_π, add]


lemma image_pullVar (f : I → J) (A : PCut X I) :
    image F (pullVar f A) = pullVar f (image F A) := by
  rw [image_pull, pullVar, Subobject.fmap_pull, ← Subobject.pull_comp,
    Power.inv_select, Subobject.pull_comp, ← image_pull]; rfl

lemma image_copies (S : Subobject X) :
    image F (copies I S) = copies I (S.fmap F) := by
  let := Fintype.ofFinite I
  rw [copies_eq_inf_label, copies_eq_inf_label, image_pull, Subobject.fmap_finset_inf,
    Subobject.pull_finset_inf]
  simp_rw [← image_pull, image_label]

lemma image_eval [F.PreservesEpimorphisms] (s : L → Subobject X) (a : Fml L I) :
    image F (a.eval s) = a.eval (fmap F ∘ s) := by
  induction a <;> simp only [Fml.eval, image_top, image_label, image_add, image_inf, image_sup,
    image_pushVar, image_pullVar, Function.comp_apply, *]

end PCut
end

/-! ## Local evaluation -/

open FM

namespace Fml

/-- Local PP evaluation, output as a cut of the ambient power. -/
def inside (a : Fml L I) (A : Subobject X) (s : L → Subobject X) : PCut X I :=
  Subobject.push (Power.map I A.arrow) (a.eval (Subobject.pull A.arrow ∘ s))

lemma inside_le (a : Fml L I) (A : Subobject X) (s : L → Subobject X) :
    a.inside A s ≤ PCut.copies I A := by
  refine (Subobject.push_mono _ le_top).trans ?_
  rw [← PCut.copies_top, PCut.push_map_copies, Subobject.push_arrow_top]


end Fml

variable {A B : Subobject X} {A' : Subobject Y}
  {s t : L → Subobject X} {u : L → Subobject Y}
  {a : Fml L I} {p : L → Prop}

lemma Fml.Uses.inside_push (h : a.Uses p)
    {f : X ⟶ Y} (hA : Subobject.push f A ≤ A') (hs : ∀ l, p l → Subobject.push f (s l) ≤ u l) :
    Subobject.push (Power.map I f) (a.inside A s) ≤ a.inside A' u := by
  have e : Subobject.MapsTo f A A' := hA
  rw [Fml.inside, ← Subobject.push_comp, ← Power.map_comp, ← e.restrict_arrow,
    Power.map_comp, Subobject.push_comp, Fml.inside]
  refine Subobject.push_mono _ (Subobject.push_le_iff_le_pull.mpr (h.eval_le_pull _ ?_))
  intro l hl
  rw [Function.comp_apply, Function.comp_apply, ← Subobject.pull_comp, e.restrict_arrow,
    Subobject.pull_comp]
  exact Subobject.pull_mono _ (Subobject.push_le_iff_le_pull.mp (hs l hl))

lemma Fml.Uses.inside_mono (h : a.Uses p)
    (hA : A ≤ B) (hs : ∀ l, p l → s l ≤ t l) :
    a.inside A s ≤ a.inside B t := by
  simpa using h.inside_push (u := t) (s := s) ((Subobject.push_id A).trans_le hA)
    (fun l hl => (Subobject.push_id _).trans_le (hs l hl))


private lemma decomp (h : A ⊓ B = ⊥) (T : Subobject X) (e : T = A ⊔ B) :
    ∃ f : El (T : C) →+ El (A : C) × El (B : C),
      ∀ x y z, f x = (y,z) ↔ ap A.arrow y + ap B.arrow z = ap T.arrow x := by
  let g : El (A : C) × El (B : C) →+ El X := {
    toFun p := ap A.arrow p.1 + ap B.arrow p.2
    map_zero' := by simp
    map_add' _ _ := by simp [add_add_add_comm] }
  have hg : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    rintro ⟨y,z⟩ (he : ap A.arrow y + ap B.arrow z = 0)
    have hm : ap A.arrow y ∈ A ⊓ B := by
      rw [mem_inf]
      refine ⟨arrow_mem _ _, ?_⟩
      rw [eq_neg_of_add_eq_zero_left he, ← map_neg]
      exact arrow_mem ..
    rw [h, mem_bot] at hm
    rw [hm, zero_add] at he
    exact Prod.ext (injective_ap A.arrow (hm.trans (map_zero _).symm))
      (injective_ap B.arrow (he.trans (map_zero _).symm))
  have hex (x) : ∃ p, g p = ap T.arrow x := by
    obtain ⟨y, hy, z, hz, he⟩ := mem_sup.mp (mem_of_le e.le (arrow_mem T x))
    obtain ⟨y,rfl⟩ := mem_iff.mp hy
    obtain ⟨z,rfl⟩ := mem_iff.mp hz
    exact ⟨(y,z),he⟩
  choose f hf using hex
  exact ⟨⟨⟨f,hg (by simp [hf])⟩, fun _ _ => hg (by simp [hf])⟩,
    fun x y z => (hg.eq_iff (a := f x)).symm.trans (by rw [hf]; exact eq_comm)⟩


lemma Fml.Uses.inside_split (h : a.Uses p) (hd : A ⊓ B = ⊥)
    {T : Subobject X} (e : T = A ⊔ B) {v : L → Subobject X}
    (hs : ∀ l, p l → s l ≤ A ∧ t l ≤ B ∧ v l = s l ⊔ t l) :
    a.inside T v = a.inside A s ⊔ a.inside B t := by
  refine le_antisymm ?_ (sup_le
    (h.inside_mono (le_sup_left.trans e.ge)
      (fun l hl => le_sup_left.trans (hs l hl).2.2.ge))
    (h.inside_mono (le_sup_right.trans e.ge)
      (fun l hl => le_sup_right.trans (hs l hl).2.2.ge)))
  obtain ⟨f,hf⟩ := decomp hd T e
  have lab (l) (hl : p l) (x) (hx : x ∈ group ((v l).pull T.arrow)) :
      (f x).1 ∈ group ((s l).pull A.arrow) ∧
        (f x).2 ∈ group ((t l).pull B.arrow) := by
    obtain ⟨hs, ht, hv⟩ := hs l hl
    rw [mem_group, mem_pull, hv, mem_sup] at hx
    obtain ⟨y, hy, z, hz, he⟩ := hx
    obtain ⟨y,rfl⟩ := mem_iff.mp (mem_of_le hs hy)
    obtain ⟨z,rfl⟩ := mem_iff.mp (mem_of_le ht hz)
    rw [(hf x y z).mpr he]
    simpa using And.intro hy hz

  apply PCut.le_rows
  simp only [PCut.rows_sup, AddSubgroup.mem_sup, Fml.inside, PCut.mem_rows_push_map, rows_eval]
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, ⟨_, h.map_mem ((AddMonoidHom.fst _ _).comp f)
      (fun l hl x hx => (lab l hl x hx).1) hx, rfl⟩,
    _, ⟨_, h.map_mem ((AddMonoidHom.snd _ _).comp f)
      (fun l hl x hx => (lab l hl x hx).2) hx, rfl⟩,
    funext fun i => (hf (x i) _ _).mp rfl⟩


/-! ## Moving a PP test out of the finite-length category -/

namespace Out

variable [LengthInf C] (R : Roof X)

def cut (A : PCut R.obj I) : PCut X I :=
  push (Power.map I R.arrow) (PCut.image (LengthInf.finite C).ι A)

lemma size_cut (A : PCut R.obj I) : rsize (cut R A) = size A := by
  erw [cut, rsize_push_of_mono, PCut.image, rsize_push_of_mono, LengthInf.size_fin]; rfl

lemma cut_inf (A B : PCut R.obj I) :
    cut R (A ⊓ B) = cut R A ⊓ cut R B := by
  erw [cut, PCut.image_inf, Subobject.push_inf]; rfl

variable [SubobjectComplete C]

lemma copies (A : UnderRoof R) :
    cut R (PCut.copies I (R.equiv A)) = PCut.copies I A.cut := by
  erw [cut, PCut.image_copies, PCut.push_map_copies]
  congr 1
  exact congrArg UnderRoof.cut (R.equiv.symm_apply_apply A)

lemma eval (v : L → UnderRoof R) (a : Fml L I) :
    cut R (a.eval (R.equiv ∘ v)) = a.inside R.cut (UnderRoof.cut ∘ v) := by
  erw [cut, PCut.image_eval, Fml.inside]
  exact congrArg _ (congrArg (a.eval) (funext fun l => R.ambient_equiv (v l)))

end Out


namespace Power

lemma map_zero_hom (X Y : C) (I : Type) [Finite I] :
    map I (0 : X ⟶ Y) = 0 :=
  hom_ext (by simp)

lemma map_add_hom (I : Type) [Finite I] (f g : X ⟶ Y) :
    map I (f+g) = map I f + map I g :=
  hom_ext (by simp)

def carry (I : Type) [Finite I] (X : C) : End X →+* End (Power X I) where
  toFun := map I
  map_one' := map_id ..
  map_zero' := map_zero_hom ..
  map_mul' _ _ := map_comp ..
  map_add' := map_add_hom _

end Power

namespace PCut

variable (I)

lemma le_copies_iff {T : PCut X I} {S : Subobject X} :
    T ≤ copies I S ↔ ∀ i : I, push (Power.π X i) T ≤ S := by
  let := Fintype.ofFinite I
  rw [copies_eq_inf_label]
  simp [Subobject.push_le_iff_le_pull, label]

variable [LengthInf C]

open scoped ENNReal

lemma esize_copies (S : Subobject X) :
    esize (copies I S) = Nat.card I * esize S := by
  let := Fintype.ofFinite I
  exact (esize_directSum (fun _ : I => S)).trans (by simp [Nat.card_eq_fintype_card])

lemma roof_copies {S : Subobject X} (h : esize S ≠ ∞) :
    esize (copies I S) ≠ ∞ := by
  rw [esize_copies]
  exact ENNReal.mul_ne_top (by simp) h

lemma rsize_copies (S : Subobject X) :
    rsize (copies I S) = Nat.card I * rsize S := by
  rw [rsize, esize_copies, ENNReal.toReal_mul, ENNReal.toReal_natCast, rsize]

end PCut

end BSD.P2.Purify


namespace BSD.P2.Lift

open _root_.CategoryTheory CategoryTheory Limits SharedCat
open scoped ENNReal
open Grid Ops
open BirchSwinnertonDyer.CategoryTheory.Subobject (push pull push_mono push_comp push_sup push_le_iff_le_pull)

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [LengthInf C]
  {X Y : C}
  {d : Type} {P : Presentation d} {D : Finset d}
  {K M : Realization P D X} {N : Realization P D Y}

open Purify

/-! ## Repeated realizations -/

variable (I : Type) [Finite I]

def repeated (M : Realization P D X) : Realization P D (Power X I) where
  density := Nat.card I * M.density
  W B := PCut.copies I (M.W B)
  eval := (Power.carry I X).comp M.eval
  density_nonneg := mul_nonneg (Nat.cast_nonneg _) M.density_nonneg
  W_compare h := PCut.copies_mono _ (M.W_compare h)
  fin_W B := PCut.roof_copies _ (M.fin_W B)
  size_W B := by rw [PCut.rsize_copies, M.size_W, mul_assoc]
  W_separate hi h := by rw [← PCut.copies_inf, M.W_separate hi h, PCut.copies_bot]
  eval_rel h := by rw [RingHom.comp_apply, M.eval_rel h, map_zero]
  bounds_X h B := by
    change push (Power.map I _) _ ≤ _
    rw [PCut.push_map_copies]
    exact PCut.copies_mono _ (M.bounds_X h B)

lemma repeated_π (M : Realization P D X) (i : I) :
    Intertwines (repeated I M) M (Power.π X i) where
  push_W _ := (PCut.le_copies_iff I).mp le_rfl _
  comm_X _ := Power.map_π ..

variable {top : Box d}

lemma Profile.on_repeated {F : Rule C P D} {x} (f : Profile top x F)
    (M : Realization P D X) :
    F (repeated I M) = PCut.copies I (F M) := by
  refine eq_of_rsize ((PCut.le_copies_iff I).mpr (fun i => f.push_le (repeated_π _ _ _)))
    (PCut.roof_copies _ (f.fin _)) ?_
  rw [PCut.rsize_copies, f.mass, f.mass, repeated, PCut.rsize_copies, mul_assoc]


/-! ## Spectator argument -/

variable [Fintype d] [DecidableEq d] {L : Type*}

variable (C P L) in
structure Atlas (top : Box d) where
  support : L → Finset d
  fraction : L → ℝ
  raw (l : L) : Rule C P (support l)
  good (l) : Good top (fraction l) (raw l)

namespace Atlas

variable {I} (A : Atlas C P L top)

/-- Label on the full grid. -/
def full (M : Realization P Finset.univ X) (l : L) :=
  A.raw l (M.freeze (Finset.subset_univ _) top)

lemma full_good (l) :
    Good top (A.fraction l) (fun ⦃_⦄ M => A.full M l) :=
  (A.good _).extend _

/-- Label for the PP test when coordinates E are reserved. With E disjoint
from the labels of the test, we vary the box on E. -/
def aside (M : Realization P Finset.univ X) (E : Finset d) (B : Box d) (l : L) :=
  A.raw l (M.freeze (Finset.subset_univ _) (Box.mix E B top))

lemma aside_top (M : Realization P Finset.univ X) (E) :
    A.aside M E top = A.full M := by
  funext l
  rw [aside, Box.mix_self]; rfl


abbrev atGrid (M : Realization P Finset.univ X) (E : Finset d) (top : Box d) :=
  M.freeze (Finset.subset_univ E) top

variable (M : Realization P Finset.univ X) {E : Finset d} {B B' : Box d} {l : L}

lemma aside_info (h : Disjoint E (A.support l)) (B) :
    A.aside M E B l ≤ (atGrid M E top).W B ∧
    rsize (A.aside M E B l) = rsize ((atGrid M E top).W B) * A.fraction l := by
  have mix : Box.mix (A.support l) top (Box.mix E B top) = Box.mix E B top := by
    funext i
    by_cases hi : i ∈ A.support l
    · rw [Box.mix_mem hi, Box.mix_notMem (Finset.disjoint_right.mp h hi)]
    · rw [Box.mix_notMem hi]
  let T := atGrid M (A.support l) (Box.mix E B top)
  have : T.W top = (atGrid M E top).W B := congrArg M.W mix
  rw [← this]
  exact ⟨(A.good l).le _, (A.good l).mass _⟩

lemma aside_compare (hle : ∀ i ∈ E, B i ≤ B' i) (l) :
    A.aside M E B l ≤ A.aside M E B' l := by
  rw [← Subobject.push_id (A.aside M E B l)]
  apply (A.good l).push_le
  constructor
  · intro F
    rw [Subobject.push_id, Realization.freeze_W, Realization.freeze_W]
    refine M.W_mono (Box.mix_mono le_rfl fun i => ?_)
    by_cases h : i ∈ E
    · rw [Box.mix_mem h, Box.mix_mem h]; exact hle _ h
    · rw [Box.mix_notMem h, Box.mix_notMem h]
  · simp


lemma aside_shift (dlt : Disjoint E (A.support l)) {j} (h : P.Live E j) :
    push ((atGrid M E top).eval (MvPolynomial.X j)) (A.aside M E B l) ≤
      A.aside M E (B + P.shift j) l := by
  apply (A.good l).push_le
  constructor
  · intro F
    rw [Realization.freeze_W, Realization.freeze_W]
    refine (M.bounds_X (P.live_univ j) _).trans (M.W_mono ?_)
    intro i
    rw [Pi.add_apply]
    by_cases hi : i ∈ A.support l
    · rw [Box.mix_mem hi, Box.mix_mem hi, h i (Finset.disjoint_right.mp dlt hi), add_zero]
    rw [Box.mix_notMem hi, Box.mix_notMem hi]
    by_cases hi : i ∈ E
    · rw [Box.mix_mem hi, Box.mix_mem hi, Pi.add_apply]
    · rw [Box.mix_notMem hi, Box.mix_notMem hi, h i hi, add_zero]
  · intro j' _
    exact (M.model.commute _ _).eq


lemma aside_split (dlt : Disjoint E (A.support l)) {i} (hi : i ∈ E)
    (B : Box d) {s t : NonemptyInterval ℝ} (h : s.snd = t.fst) :
    A.aside M E (B.put i (s ⊔ t)) l =
      A.aside M E (B.put i s) l ⊔ A.aside M E (B.put i t) l := by
  have le (B) := (A.aside_info M dlt B).1
  have fin (B) := roof_down (le B) ((atGrid ..).fin_W B)
  have mass (B) := (A.aside_info M dlt B).2
  refine (eq_of_rsize (sup_le
    (A.aside_compare M (fun j _ => Box.put_mono le_rfl le_sup_left j) l)
    (A.aside_compare M (fun j _ => Box.put_mono le_rfl le_sup_right j) l))
    (fin _) ?_).symm
  have dis : A.aside M E (B.put i s) l ⊓ A.aside M E (B.put i t) l = ⊥ :=
    bot_unique ((inf_le_inf (le _) (le _)).trans
      ((atGrid ..).W_separate hi (by simpa using h.le)).le)
  have eq := rsize_modular (fin (B.put i s)) (fin (B.put i t))
  rw [dis, rsize_bot, zero_add] at eq
  rw [eq, mass, mass, mass, Realization.size_W, Realization.size_W, Realization.size_W,
    Box.volOn_split_put hi h, mul_add, add_mul]


variable {a : Fml L I}

def test (h : a.Uses (fun l => Disjoint E (A.support l))) :
    Slice (repeated I (atGrid M E top)) where
  S B := a.inside ((atGrid M E top).W B) (A.aside M E B)
  le B := a.inside_le ..
  compare e := h.inside_mono ((atGrid ..).W_compare e) (fun l _ => A.aside_compare M e l)
  shift hl B := h.inside_push ((atGrid ..).bounds_X hl _) (fun _ dlt => A.aside_shift M dlt hl)
  split B {_} hi {_ _} hs := h.inside_split
    ((atGrid ..).W_separate hi (by simpa using hs.le))
    ((atGrid ..).model.W_split _ hi hs)
    (fun _ dlt => ⟨(A.aside_info M dlt _).1, (A.aside_info M dlt _).1,
      A.aside_split M dlt hi B hs⟩)

variable [SubobjectComplete C]

def under (l : L) : UnderRoof (M.roof top) :=
  ⟨A.full M l, (A.full_good l).le _⟩

def label := (M.roof top).equiv ∘ A.under M

lemma size_label (l) :
    size (A.label M l) = len (M.roof top).obj * A.fraction l := by
  rw [label, Function.comp_apply, Roof.size_equiv]
  exact (A.full_good l).mass M


theorem spectator [SubobjectUpper C] (p : Points P) (l)
    (h : a.Uses (fun t => Disjoint (A.support l) (A.support t))) :
    size (PCut.copies I (A.label M l) ⊓ a.eval (A.label M)) =
      size (a.eval (A.label M)) * A.fraction l := by
  let Z := A.test M h
  have t : Out.cut (M.roof top) (a.eval (A.label M)) = Z.S top := by
    rw [label, Out.eval]
    dsimp only [Z, test]
    rw [aside_top, atGrid, Realization.freeze_W, Box.mix_self]
    rfl
  rw [← Out.size_cut, ← Out.size_cut, Out.cut_inf, t, label, Function.comp_apply, Out.copies]
  have eq := (A.good l).slice p Z
  rw [(A.good l).on_repeated I] at eq
  exact eq

end Atlas
end BSD.P2.Lift

end OAI.NumberTheory.BirchSwinnertonDyer
