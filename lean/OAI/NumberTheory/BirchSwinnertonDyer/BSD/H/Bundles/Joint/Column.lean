module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Joint.Slot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.AdditiveClosure.Tensor

/-!
# Adding heterogeneous arrays

Start with a small preadditive category with a grading (`Hue`).
All objects are nonzero; morphisms only within grades, and binary
biproducts allowed within each grade.

`Column` extends it by nonempty mixtures. If there is a symmetric
additive tensor, we extend this to `Column` too.

Then we extend `Pred` (predicate families) to `Column`, using
the single-grade case (`Slot`). This preserves flexibility and
ranking, and we can also extend a weight on a pair of families,
invariant under transport and additive in direct sums. Crucially,
whenever two columns having disjoint supports are summed,
*all* predicates split.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory

namespace BSD.H.Bundles.Joint

open H2 Classical

variable {C I : Type} [SmallCategory C] [Preadditive C]

/-- A grading on a preadditive category with sums inside each grade. -/
structure Hue (C I : Type) [SmallCategory C] [Preadditive C] where
  atObj : C → I
  nz (A : C) : 𝟙 A ≠ 0
  same {A B : C} {f : A ⟶ B} : f ≠ 0 → atObj A = atObj B
  frame {A B : C} : atObj A = atObj B → ∃ T, Nonempty (SumFrame A B T)

variable (d : Hue C I)

/-- Nonempty finite column, one entry per active grade. -/
@[ext]
structure Column where
  row : I → Slot C
  grade (i) (a) : d.atObj ((row i).obj a) = i
  finite : Set.Finite {i | (row i).has}
  touched : ∃ i, (row i).has

namespace Column

variable {d} {X Y Z : Column d} {A B : C}

instance : SmallCategory (Column d) where
  Hom X Y := ∀ i, X.row i ⟶ Y.row i
  id _ _ := 𝟙 _
  comp f g i := f i ≫ g i
  id_comp _ := funext fun _ => Category.id_comp _
  comp_id _ := funext fun _ => Category.comp_id _
  assoc _ _ _ := funext fun _ => Category.assoc ..

instance : Preadditive (Column d) where
  homGroup _ _ := Pi.addCommGroup
  add_comp _ _ _ f g h := funext fun i => Preadditive.add_comp _ _ _ (f i) (g i) (h i)
  comp_add _ _ _ f g h := funext fun i => Preadditive.comp_add _ _ _ (f i) (g i) (h i)

@[ext] lemma hom_ext {f g : X ⟶ Y} (h : ∀ i, f i = g i) : f = g := funext h

lemma comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (i) : (f ≫ g) i = f i ≫ g i := rfl

def eval (d : Hue C I) (i : I) : Column d ⥤ Slot C where
  obj X := X.row i
  map f := f i

instance (i) : (eval d i).Additive where map_add := by intros; rfl

def frame (s : ∀ i, SumFrame (X.row i) (Y.row i) (Z.row i)) :
    SumFrame X Y Z where
  fst i := (s i).fst
  snd i := (s i).snd
  inl i := (s i).inl
  inr i := (s i).inr
  inl_fst := hom_ext fun i => (s i).inl_fst
  inl_snd := hom_ext fun i => (s i).inl_snd
  inr_fst := hom_ext fun i => (s i).inr_fst
  inr_snd := hom_ext fun i => (s i).inr_snd
  total := hom_ext fun i => (s i).total

variable (d)

def single (A : C) : Column d where
  row i := ⟨d.atObj A = i, fun _ => A⟩
  grade _ a := a.down
  finite := (Set.finite_singleton _).subset fun _ h => Set.mem_singleton_iff.mpr (Eq.symm h)
  touched := ⟨_, rfl⟩

lemma has_s (i) : ((single d A).row i).has ↔ d.atObj A = i := Iff.rfl

def j : C ⥤ Column d where
  obj := single d
  map f _ _ _ := f
  map_id _ := rfl
  map_comp {A B T} f g := by
    ext i a c
    rw [comp_apply, Slot.comp_def]
    split
    · rfl
    · next h =>
        have hz : f = 0 := not_not.mp fun hn => h ((d.same hn).symm.trans a.down)
        rw [hz, zero_comp]

instance : (j d).Additive where map_add := by intros; rfl

instance : (j d).Faithful where
  map_injective {A B} f g h := by
    by_cases e : d.atObj A = d.atObj B
    · exact congrArg (fun k : (j d).obj A ⟶ (j d).obj B => k _ ⟨rfl⟩ ⟨e.symm⟩) h
    · have u (k : A ⟶ B) : k = 0 := not_not.mp (mt d.same e)
      rw [u f, u g]

instance : (j d).Full where
  map_surjective {A B} f := by
    by_cases e : d.atObj B = d.atObj A
    · refine ⟨f _ ⟨rfl⟩ ⟨e⟩, ?_⟩
      ext i a b
      cases (show d.atObj A = i from a.down)
      cases a; cases b
      rfl
    · exact ⟨0, hom_ext fun i => Slot.hom_ext fun a b =>
        (e (Eq.trans b.down (Eq.symm a.down))).elim⟩

private lemma piece (i : I) (x y : Slot C)
    (hx : ∀ a, d.atObj (x.obj a) = i)
    (hy : ∀ a, d.atObj (y.obj a) = i) :
    ∃ z : Slot C, (∀ a, d.atObj (z.obj a) = i) ∧
      (z.has ↔ x.has ∨ y.has) ∧ Nonempty (SumFrame x y z) := by
  cases x with
  | zero => exact ⟨y,hy,by simp, ⟨(SumFrame.zeroRight y (Slot.empty Slot.not_zero)).swap⟩⟩
  | put A =>
    cases y with
    | zero => exact ⟨_,hx,by simp,⟨SumFrame.zeroRight _ (Slot.empty Slot.not_zero)⟩⟩
    | put B =>
      specialize hx ⟨trivial⟩
      obtain ⟨T,⟨s⟩⟩ := d.frame (hx.trans (hy ⟨trivial⟩).symm)
      have nz : s.fst ≠ 0 := fun e => d.nz _ (by rw [← s.inl_fst, e, comp_zero])
      exact ⟨.put T, fun _ => (d.same nz).trans hx, by simp, ⟨s.image (Slot.incl C)⟩⟩

instance : HasBinaryBiproducts (Column d) := by
  constructor
  intro X Y
  choose z g h s using fun i => piece d i _ _ (X.grade i) (Y.grade i)
  obtain ⟨i,a⟩ := X.touched
  let Z : Column d := ⟨z,g,(X.finite.union Y.finite).subset (fun k => (h k).mp),
    i,(h i).mpr (.inl a)⟩
  exact (frame (Z := Z) (fun k => (s k).some)).bin.hasBinaryBiproduct

variable {d}

def support (X : Column d) : Finset I := X.finite.toFinset

@[simp] lemma mem_supp (i) : i ∈ X.support ↔ (X.row i).has :=
  X.finite.mem_toFinset

def Apart (X Y : Column d) : Prop :=
  ∀ i, ¬ (X.row i).has ∨ ¬ (Y.row i).has

lemma induction (p : Column d → Prop)
    (start : ∀ A, p ((j d).obj A))
    (split : ∀ {X Y Z} (_s : SumFrame X Y Z), Apart X Y → p X → p Y → p Z)
    (X : Column d) : p X := by
  induction X using (measure (fun X : Column d => X.support.card)).wf.induction with
  | h X ih =>
    obtain ⟨i,a⟩ := X.touched
    let A := (X.row i).obj ⟨a⟩
    have dA : d.atObj A = i := X.grade ..
    let Y := (j d).obj A
    have yi : (Y.row i) = X.row i :=
      Slot.ext (iff_of_true dA a) (by rintro ⟨_⟩ ⟨_⟩; rfl)
    have yk {k} (e : k ≠ i) : ¬ (Y.row k).has :=
      fun t => e ((Eq.symm t).trans dA)
    by_cases h : ∃ k, k ≠ i ∧ (X.row k).has
    swap
    · have E : Y = X := by
        apply Column.ext; funext k
        by_cases e : k = i
        · rw [e,yi]
        · exact Slot.ext (iff_of_false (yk e) (fun u => h ⟨_,e,u⟩))
            (fun b => (yk e b.down).elim)
      rw [← E]; exact start A
    obtain ⟨k,e,u⟩ := h
    let z (j : I) := if j = i then 0 else X.row j
    have sub {j} : (z j).has → (X.row j).has := by unfold z; split; simp; exact id
    let Z : Column d :=
      ⟨z,by
        intro j; unfold z; by_cases h : j = i
        · rw [_root_.ite_eq_left h]; exact fun b => (Slot.not_zero b.down).elim
        · rw [_root_.ite_eq_right h]; exact X.grade j,
        X.finite.subset (fun _ => sub), k, by simpa [z,e]⟩
    have zi : Z.row i = 0 := _root_.ite_eq_left rfl
    have ni : ¬ (Z.row i).has := by rw [zi]; simp
    have ss : Z.support ⊂ X.support :=
      ⟨fun j v => (mem_supp _).mpr (sub ((mem_supp _).mp v)),
        fun h => ni ((mem_supp _).mp (h ((mem_supp _).mpr a)))⟩
    refine split (X := Y) (Y := Z) (frame ?_) ?_ (start _) (ih Z (Finset.card_lt_card ss))
    · intro j
      by_cases ji : j = i
      · rw [ji, yi]; exact .zeroRight _ (Slot.empty ni)
      · have : Z.row j = X.row j := _root_.ite_eq_right ji
        rw [this]
        exact (SumFrame.zeroRight _ (Slot.empty (yk ji))).swap
    · intro j; by_cases ji : j = i
      · rw [ji]; exact .inr ni
      · exact .inl (yk ji)

variable (d)

lemma generates : SharedCat.AdditiveClosure.Generates (j d) :=
  fun p start step => induction p (fun _ => start (.refl _)) (fun s _ => step s)

section
variable [MonoidalCategory C] [SymmetricCategory C] [MonoidalPreadditive C]
open SharedCat.AdditiveClosure SymmetricCategory

opaque tensorExtension : Extension (j d) := (generates d).extend.some

instance : MonoidalCategory (Column d) := (tensorExtension d).mon

instance : MonoidalPreadditive (Column d) := (tensorExtension d).preadd

instance : SymmetricCategory (Column d) where
  toBraidedCategory := (tensorExtension d).braid
  symmetry := (tensorExtension d).symmetry symmetry

instance : (j d).Braided := (tensorExtension d).braided

end

/-! ## Predicates -/

abbrev points (V : C → Type) (X : Column d) := ∀ i, Slot.data V (X.row i)

variable {V W : C → Type} [∀ A, PartialOrder (V A)] [∀ A, PartialOrder (W A)]
  (P : Pred V)

def pred : Pred (points d V) where
  carry x f y := ∀ i, (Slot.pred P).carry (x i) (f i) (y i)
  carry_id := forall_congr' fun _ => (Slot.pred P).carry_id
  comp h k i := (Slot.pred P).comp (h i) (k i)
  zero _ _ _ := (Slot.pred P).zero _ _
  add h k i := (Slot.pred P).add (h i) (k i)
  neg h i := (Slot.pred P).neg (h i)

def promotion : Pred.Extends P (pred d P) (j d) where
  app {A} :=
    { toFun x _ _ := x
      invFun y := y _ ⟨rfl⟩
      left_inv _ := rfl
      right_inv y := funext (fun i => funext (by
        rintro ⟨(a : d.atObj A = i)⟩; subst i; rfl))
      map_rel_iff' := ⟨fun h => h _ ⟨rfl⟩, fun h _ _ => h⟩ }
  carry {A B} x f y := by
    refine ⟨fun h => ?_, fun h _ _ _ => h⟩
    by_cases e : f = 0
    · rw [e]; exact P.zero ..
    · exact h _ ⟨d.same e⟩ ⟨rfl⟩

variable {d}

lemma trans_iff {x y} {e : X ≅ Y} :
    (pred d P).Trans x e y ↔ ∀ i,
      (Slot.pred P).Trans (x i) ((eval d i).mapIso e) (y i) :=
  ⟨fun h i => ⟨h.hom i,h.inv i⟩, fun h => ⟨fun i => (h i).hom,fun i => (h i).inv⟩⟩

lemma split_iff {x y z} {s : SumFrame X Y Z} :
    (pred d P).Split s x y z ↔ ∀ i,
      (Slot.pred P).Split (s.image (eval d i)) (x i) (y i) (z i) :=
  ⟨fun h i => ⟨h.fst i,h.snd i,h.inl i,h.inr i⟩,
    fun h => ⟨fun i => (h i).fst,fun i => (h i).snd,fun i => (h i).inl,fun i => (h i).inr⟩⟩

lemma Apart.clear (h : Apart X Y) (p : P.Flexible) (s : SumFrame X Y Z) :
    (pred d P).Clear s := by
  intro z
  choose x y k using fun i => Slot.clear P d.nz p (s.image (eval d i)) (h i) (z i)
  exact ⟨x,y,(split_iff P).mpr k⟩

variable (d)

lemma flexible (p : P.Flexible) : (pred d P).Flexible where
  trans e x := by
    choose y h using fun i => (Slot.flexible P d.nz p).trans ((eval d i).mapIso e) (x i)
    exact ⟨y,(trans_iff P).mpr h⟩
  split s x y := by
    choose z h using fun i => (Slot.flexible P d.nz p).split (s.image (eval d i)) (x i) (y i)
    exact ⟨z,(split_iff P).mpr h⟩

lemma promotion_generates (p : P.Flexible) : (promotion d P).Generates := by
  intro r start step
  refine induction _ ?_ ?_
  · intro A y
    obtain ⟨x,rfl⟩ := (promotion d P).app.surjective y
    exact start x
  · intro X Y Z s h a b z
    obtain ⟨x,y,hz⟩ := h.clear P p s z
    exact step s hz (a x) (b y)

variable {d P} {Q : Pred W} {R : Type} [AddCommMonoid R]

lemma support_single (d : Hue C I) (A : C) :
    ((j d).obj A).support = {d.atObj A} :=
  Finset.ext fun i => (mem_supp i).trans ((has_s ..).trans (eq_comm.trans Finset.mem_singleton.symm))

def pay (w : Weight P Q R) (x : points d V X) (y : points d W X) : R :=
  ∑ i ∈ X.support, Slot.pay w (x i) (y i)

lemma pay_eq (w : Weight P Q R) (x : points d V X) (y : points d W X) {s : Finset I}
    (h : X.support ⊆ s) :
    pay w x y = ∑ i ∈ s, Slot.pay w (x i) (y i) :=
  Finset.sum_subset h fun i _ e => _root_.dite_eq_right (mt (mem_supp i).mpr e)

variable (d)

def weight (w : Weight P Q R) : Weight (pred d P) (pred d Q) R where
  w := pay w
  trans h k := by
    rw [pay_eq _ _ _ Finset.subset_union_left,
      pay_eq _ _ _ Finset.subset_union_right]
    exact Finset.sum_congr rfl (fun i _ =>
      (Slot.weight d.nz w).trans ((trans_iff P).mp h i) ((trans_iff Q).mp k i))
  split h k := by
    rw [pay_eq _ _ _ Finset.subset_union_left,
      pay_eq _ _ _ (Finset.subset_union_left.trans Finset.subset_union_right),
      pay_eq _ _ _ (Finset.subset_union_right.trans Finset.subset_union_right)]
    exact (Finset.sum_congr rfl (fun i _ =>
      (Slot.weight d.nz w).split ((split_iff P).mp h i) ((split_iff Q).mp k i))).trans
        Finset.sum_add_distrib

lemma pay_single (w : Weight P Q R) (x : V A) (y : W A) :
    (weight d w).w ((promotion d P).app x) ((promotion d Q).app y) = w.w x y := by
  change pay .. = _
  rw [pay, support_single, Finset.sum_singleton, Slot.pay, _root_.dite_eq_left]
  · rfl
  · rfl

omit [∀ A, PartialOrder (V A)] in
def mass (l : ∀ {A}, V A → ℝ) {X : Column d} (x : points d V X) : ℝ :=
  ∑ i ∈ X.support, Slot.mass l (x i)

variable {l : ∀ {A}, V A → ℝ} (P)

lemma mass_single (x : V A) :
    mass d l ((promotion d P).app x) = l x := by
  rw [mass, support_single, Finset.sum_singleton, Slot.mass, _root_.dite_eq_left]
  · rfl
  · rfl

variable {d P}

omit [∀ A, PartialOrder (V A)] in
lemma mass_eq (x : points d V X) {s : Finset I} (h : X.support ⊆ s) :
    mass d l x = ∑ i ∈ s, Slot.mass l (x i) :=
  Finset.sum_subset h fun i _ e => _root_.dite_eq_right (mt (mem_supp i).mpr e)

variable (d)

lemma ranked [∀ A, BoundedOrder (V A)] (p : P.Ranked l) :
    (pred d P).Ranked (mass d l) := by
  let r := Slot.ranked P p
  exact
    { bot := fun _ _ _ => r.bot _ _
      top := fun _ _ _ => r.top _ _
      strictMono := by
        intro X x y h
        obtain ⟨h,i,e⟩ := Pi.lt_def.mp h
        obtain ⟨_,a,_⟩ := Pi.lt_def.mp e
        exact Finset.sum_lt_sum (fun j _ => r.strictMono.monotone (h j))
          ⟨i,(mem_supp i).mpr a.down,r.strictMono e⟩
      len_bot := fun _ => Finset.sum_eq_zero (fun _ _ => r.len_bot _)
      sorts := by
        intro X Y x f y
        choose k j h e using fun i => r.sorts (x i) (f i) (y i)
        refine ⟨k,j,⟨?_,?_⟩,?_⟩
        · intros
          exact (forall_congr' (fun i => (h i).ker)).trans forall_and
        · intros
          exact (forall_congr' (fun i => (h i).im)).trans forall_and
        · let s := X.support ∪ Y.support
          have a : X.support ⊆ s := Finset.subset_union_left
          have b : Y.support ⊆ s := Finset.subset_union_right
          rw [mass_eq _ a,mass_eq _ b,mass_eq _ a,mass_eq _ b,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun i _ => e i) }

omit [∀ A, PartialOrder (V A)] in
def sectionOf (z : ∀ A, V A) (X : Column d) : points d V X :=
  fun _ _ => z _

lemma section_carry {z : ∀ A, V A}
    (h : ∀ {A B} (f : A ⟶ B), P.carry (z A) f (z B))
    {X Y : Column d} (f : X ⟶ Y) :
    (pred d P).carry (sectionOf d z X) f (sectionOf d z Y) :=
  fun _ _ _ => h _

lemma section_single (P : Pred V) (z : ∀ A, V A) (A : C) :
    (promotion d P).app (z A) = sectionOf d z ((j d).obj A) := rfl

end Column
end BSD.H.Bundles.Joint

end OAI.NumberTheory.BirchSwinnertonDyer
