module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Pred.Predicate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Pred.Defs

/-!
# Adding formal zeros to a predicate system
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory

namespace BSD.H.Bundles.Joint

open H2 Classical

/-- A slot may contain an object, or be empty (formal zero).
We use a domain of definition so as to minimize transport. -/
structure Slot (C : Type) where
  has : Prop
  obj : PLift has → C

namespace Slot

variable {C : Type}

@[ext (iff := false)] lemma ext {X Y : Slot C} (h : X.has ↔ Y.has)
    (k : ∀ a b, X.obj a = Y.obj b) : X = Y := by
  cases X
  cases Y
  cases propext h
  exact congrArg _ (funext fun _ => k ..)

instance : Zero (Slot C) := ⟨⟨False,fun a => False.elim a.down⟩⟩

def put (A : C) : Slot C := ⟨True,fun _ => A⟩

@[simp] lemma not_zero : ¬ (0 : Slot C).has := id
@[simp] lemma has_put (A : C) : (put A).has := trivial

@[elab_as_elim, cases_eliminator]
def cases {motive : Slot C → Sort*} (X : Slot C) (zero : motive 0)
    (put : ∀ A, motive (put A)) : motive X := by
  by_cases h : X.has
  · have : X = Slot.put (X.obj ⟨h⟩) := ext (by simp [h]) (by intros; rfl)
    rw [this]; exact put _
  · have : X = 0 := ext (by simp [h]) (fun a => (h a.down).elim)
    rw [this]; exact zero

variable [SmallCategory C] [Preadditive C] {X Y Z : Slot C}

instance : SmallCategory (Slot C) where
  Hom X Y := ∀ a b, X.obj a ⟶ Y.obj b
  id X a b := 𝟙 (X.obj ⟨a.down⟩)
  comp {X Y Z} f g a c := if b : Y.has then f a ⟨b⟩ ≫ g ⟨b⟩ c else 0
  id_comp f := by funext a b; simp [a.down]
  comp_id f := by funext a b; simp [b.down]
  assoc {W X Y Z} f g h := by
    funext a b; by_cases x : X.has <;> by_cases y : Y.has <;> simp [x,y]

lemma comp_def (f : X ⟶ Y) (g : Y ⟶ Z) (a c) :
    (f ≫ g) a c = if b : Y.has then f a ⟨b⟩ ≫ g ⟨b⟩ c else 0 := rfl

instance : Preadditive (Slot C) where
  homGroup X Y := Pi.addCommGroup
  add_comp X Y Z f g h := by
    funext a b
    change _ = (f ≫ h) a b + (g ≫ h) a b
    rw [comp_def, comp_def, comp_def]
    split
    · exact Preadditive.add_comp ..
    · exact (zero_add _).symm
  comp_add X Y Z f g h := by
    funext a b
    change _ = (f ≫ g) a b + (f ≫ h) a b
    rw [comp_def, comp_def, comp_def]
    split
    · exact Preadditive.comp_add ..
    · exact (zero_add _).symm

lemma comp_has (f : X ⟶ Y) (g : Y ⟶ Z) (a b c) :
    (f ≫ g) a c = f a b ≫ g b c := _root_.dite_eq_left b.down

@[ext] lemma hom_ext {f g : X ⟶ Y} (h : ∀ a b, f a b = g a b) : f = g :=
  funext fun a => funext (h a)

variable {A B T : C}

def incl (C : Type) [SmallCategory C] [Preadditive C] : C ⥤ Slot C where
  obj := put
  map f _ _ := f
  map_comp _ _ := hom_ext (by intros; symm; exact comp_has _ _ _ ⟨trivial⟩ _)

instance : (incl C).Additive where map_add := by intros; rfl

lemma empty (h : ¬ X.has) : IsZero X :=
  (IsZero.iff_id_eq_zero _).mpr (hom_ext fun a => (h a.down).elim)

variable (n : ∀ A : C, 𝟙 A ≠ 0) in
include n in
lemma has_mono (f : X ⟶ Y) [Mono f] (x : X.has) : Y.has := by
  by_contra y
  exact n _ (congrArg (fun g : X ⟶ X => g ⟨x⟩ ⟨x⟩)
    ((IsZero.iff_id_eq_zero _).mp (IsZero.of_mono f (empty y))))

def collapse (s : SumFrame X Y Z) (h : ¬ Y.has) : X ≅ Z :=
  ⟨s.inl, s.fst, s.inl_fst, s.fst_inl (empty h)⟩

def iso (e : X ≅ Y) (a b) : X.obj a ≅ Y.obj b where
  hom := e.hom a b
  inv := e.inv b a
  hom_inv_id := by rw [← comp_has, Iso.hom_inv_id]; rfl
  inv_hom_id := by rw [← comp_has, Iso.inv_hom_id]; rfl

def frame (s : SumFrame X Y Z) (a b c) :
    SumFrame (X.obj a) (Y.obj b) (Z.obj c) where
  fst := s.fst c a
  snd := s.snd c b
  inl := s.inl a c
  inr := s.inr b c
  inl_fst := by rw [← comp_has, s.inl_fst]; rfl
  inl_snd := by rw [← comp_has, s.inl_snd]; rfl
  inr_fst := by rw [← comp_has, s.inr_fst]; rfl
  inr_snd := by rw [← comp_has, s.inr_snd]; rfl
  total := by
    rw [← comp_has, ← comp_has]
    exact congrArg (fun f : Z ⟶ Z => f c c) s.total

/-! ## Predicates -/

omit [SmallCategory C] [Preadditive C] in
abbrev data (V : C → Type) (X : Slot C) := ∀ a, V (X.obj a)

variable {V : C → Type} [∀ A, PartialOrder (V A)] (P : Pred V)

def pred : Pred (data V) where
  carry x f y := ∀ a b, P.carry (x a) (f a b) (y b)
  carry_id {X x y} :=
    ⟨fun h a => P.carry_id.mp (h a a), fun h => by
      rintro ⟨a⟩ ⟨_⟩
      exact P.carry_id.mpr (h ⟨a⟩)⟩
  comp h k a b := by
    rw [comp_def]; split
    · exact P.comp (h ..) (k ..)
    · exact P.zero ..
  zero _ _ _ _ := P.zero ..
  add h k _ _ := P.add (h ..) (k ..)
  neg h _ _ := P.neg (h ..)

lemma trans_iff {e : X ≅ Y} {x : data V X} {y} (a b) :
    (pred P).Trans x e y ↔ P.Trans (x a) (iso e a b) (y b) := by
  cases a; cases b
  exact ⟨fun h => ⟨h.hom _ _, h.inv _ _⟩, fun h =>
    ⟨fun ⟨_⟩ ⟨_⟩ => h.hom, fun ⟨_⟩ ⟨_⟩ => h.inv⟩⟩

lemma split_iff {s : SumFrame X Y Z} {x : data V X} {y z} (a b c) :
    (pred P).Split s x y z ↔ P.Split (frame s a b c) (x a) (y b) (z c) := by
  cases a; cases b; cases c
  exact ⟨fun h => ⟨h.fst _ _, h.snd _ _, h.inl _ _, h.inr _ _⟩,
    fun h => ⟨fun ⟨_⟩ ⟨_⟩ => h.fst, fun ⟨_⟩ ⟨_⟩ => h.snd,
      fun ⟨_⟩ ⟨_⟩ => h.inl, fun ⟨_⟩ ⟨_⟩ => h.inr⟩⟩

lemma split_collapsed {s : SumFrame X Y Z} {x : data V X} {y z} (h : ¬ Y.has) :
    (pred P).Split s x y z ↔ (pred P).Trans x (collapse s h) z :=
  ⟨fun k => ⟨k.inl, k.fst⟩, fun k =>
    ⟨k.inv, fun _ b => (h b.down).elim, k.hom, fun b => (h b.down).elim⟩⟩

variable (n : ∀ A : C, 𝟙 A ≠ 0)

include n in
lemma flexible (p : P.Flexible) : (pred P).Flexible := by
  have tr {X Y} (e : X ≅ Y) (x : data V X) : ∃ y, (pred P).Trans x e y := by
    by_cases b : Y.has
    · have a := has_mono n e.inv b
      obtain ⟨y,h⟩ := p.trans (iso e ⟨a⟩ ⟨b⟩) (x ⟨a⟩)
      exact ⟨fun ⟨_⟩ => y, (trans_iff P ⟨a⟩ ⟨b⟩).mpr h⟩
    · exact ⟨fun d => (b d.down).elim,
        fun _ d => (b d.down).elim, fun d => (b d.down).elim⟩
  refine ⟨tr, ?_⟩
  intro X Y Z s x y
  by_cases a : X.has
  · by_cases b : Y.has
    · have c := has_mono n s.inl a
      obtain ⟨z,h⟩ := p.split (frame s ⟨a⟩ ⟨b⟩ ⟨c⟩) (x _) (y _)
      exact ⟨fun ⟨_⟩ => z, (split_iff P ⟨a⟩ ⟨b⟩ ⟨c⟩).mpr h⟩
    · obtain ⟨_,h⟩ := tr (collapse s b) x
      exact ⟨_, (split_collapsed P b).mpr h⟩
  · obtain ⟨_,h⟩ := tr (collapse s.swap a) y
    exact ⟨_, ((split_collapsed P a).mpr h).swap⟩

include n in
lemma clear (p : P.Flexible) (s : SumFrame X Y Z) (h : ¬ X.has ∨ ¬ Y.has) :
    (pred P).Clear s := by
  intro z
  rcases h with h|h
  · obtain ⟨_,k⟩ := (flexible P n p).trans (collapse s.swap h).symm z
    exact ⟨fun d => (h d.down).elim, _, ((split_collapsed P h).mpr k.symm).swap⟩
  · obtain ⟨_,k⟩ := (flexible P n p).trans (collapse s h).symm z
    exact ⟨_, fun d => (h d.down).elim, (split_collapsed P h).mpr k.symm⟩

lemma sorts_of_has {x : data V X} {y : data V Y} {f : X ⟶ Y} {k i} (a b)
    (h : P.Sorts (x a) (f a b) (y b) (k a) (i b)) :
    (pred P).Sorts x f y k i := by
  cases a; cases b
  rename_i a b
  constructor
  · intro _ _ _
    constructor
    · intro hc
      constructor
      · rintro c ⟨_⟩
        exact (h.ker.mp (hc c _)).1
      · rintro c ⟨_⟩
        rw [comp_has _ _ _ ⟨a⟩]
        exact (h.ker.mp (hc c _)).2
    · rintro ⟨u,v⟩ c ⟨_⟩
      exact h.ker.mpr ⟨u c _, by rw [← comp_has]; exact v c _⟩
  · intro _ _ _
    constructor
    · intro hc
      constructor
      · rintro ⟨_⟩ c
        exact (h.im.mp (hc _ c)).1
      · rintro ⟨_⟩ c
        rw [comp_has _ _ _ ⟨b⟩]
        exact (h.im.mp (hc _ c)).2
    · rintro ⟨u,v⟩ ⟨_⟩ c
      exact h.im.mpr ⟨u _ c, by rw [← comp_has]; exact v _ c⟩

omit [SmallCategory C] [Preadditive C] [∀ A, PartialOrder (V A)] in
def mass (l : ∀ {A}, V A → ℝ) {X} (x : data V X) : ℝ :=
  if a : X.has then l (x ⟨a⟩) else 0

lemma ranked [∀ A, BoundedOrder (V A)] {l : ∀ {A}, V A → ℝ} (h : P.Ranked l) :
    (pred P).Ranked (mass l) where
  bot _ _ _ _ := h.bot ..
  top _ _ _ _ := h.top ..
  strictMono {X} x y lt := by
    rw [Pi.lt_def] at lt
    obtain ⟨_, ⟨a⟩, k⟩ := lt
    simpa [mass,a] using h.strictMono k
  len_bot X := by unfold mass; split; exact h.len_bot _; rfl
  sorts {X Y} x f y := by
    by_cases hf : f = 0
    · subst f; exact ⟨x,y, ⟨by simp, by simp⟩, rfl⟩
    have a : X.has := not_not.mp fun h => hf ((empty h).eq_of_src ..)
    have b : Y.has := not_not.mp fun h => hf ((empty h).eq_of_tgt ..)
    obtain ⟨k,i,hk,e⟩ := h.sorts (x _) (f ⟨a⟩ ⟨b⟩) (y _)
    exact ⟨fun ⟨_⟩ => k, fun ⟨_⟩ => i,
      sorts_of_has P ⟨a⟩ ⟨b⟩ hk, by simpa [mass,a,b]⟩

end Slot

/-! ## Weights -/

variable {C : Type} [SmallCategory C] [Preadditive C]
  {V W : C → Type} [∀ A, PartialOrder (V A)] [∀ A, PartialOrder (W A)]
  (P : Pred V) (Q : Pred W)

structure Weight (R : Type) [AddCommMonoid R] where
  w {A} : V A → W A → R
  trans {A B : C} {x x' y y'} {e : A ≅ B} :
    P.Trans x e x' → Q.Trans y e y' → w x' y' = w x y
  split {A B T : C} {x x' x'' y y' y''} {s : SumFrame A B T} :
    P.Split s x x' x'' → Q.Split s y y' y'' → w x'' y'' = w x y + w x' y'

variable {P Q} {R : Type} [AddCommMonoid R]

namespace Slot

def pay (d : Weight P Q R) {X} (x : data V X) (y : data W X) : R :=
  if a : X.has then d.w (x ⟨a⟩) (y ⟨a⟩) else 0

variable (n : ∀ A : C, 𝟙 A ≠ 0)
include n

lemma pay_trans (d : Weight P Q R) {X Y} {x x' y y'} {e : X ≅ Y}
    (h : (pred P).Trans x e x') (k : (pred Q).Trans y e y') :
    pay d x' y' = pay d x y := by
  by_cases a : X.has
  · have b := has_mono n e.hom a
    simpa only [pay,_root_.dite_eq_left a,_root_.dite_eq_left b] using
      d.trans ((trans_iff P ⟨a⟩ ⟨b⟩).mp h) ((trans_iff ..).mp k)
  · have b : ¬ Y.has := mt (has_mono n e.inv) a
    simp [pay,a,b]

def weight (d : Weight P Q R) : Weight (pred P) (pred Q) R where
  w := pay d
  trans := pay_trans n d
  split {X Y Z} _ _ _ _ _ _ {s} h k := by
    by_cases a : X.has
    · by_cases b : Y.has
      · have c := has_mono n s.inl a
        simpa only [pay,_root_.dite_eq_left a,_root_.dite_eq_left b,_root_.dite_eq_left c] using
          d.split ((split_iff P ⟨a⟩ ⟨b⟩ ⟨c⟩).mp h) ((split_iff ..).mp k)
      · rw [pay_trans n d ((split_collapsed P b).mp h) ((split_collapsed Q b).mp k)]
        simp [pay,b]
    · rw [pay_trans n d ((split_collapsed P a).mp h.swap) ((split_collapsed Q a).mp k.swap)]
      simp [pay,a]

end Slot
end BSD.H.Bundles.Joint

end OAI.NumberTheory.BirchSwinnertonDyer
