module
public import OAI.NumberTheory.BSD.Cat.SMC.Preadd
import OAI.NumberTheory.BSD.Cat.SMC.Coherence
import Mathlib.Data.DFinsupp.BigOperators

/-!
# The probe of generic points

Build a probe for a preadditive SMC, using an infinite supply of "generic
points" of every type. Points of X form a polynomial module, graded by
squarefree monomials in the generics. The coefficients in a given degree
are generalized elements with domain a tensor product (the "context" or
"frame"). Tensoring points uses the coherence theorem to combine frames;
if generics collide we set the term to zero. No exactness needed.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.Cat.SMC
open Obj

namespace Generics
open scoped Classical

abbrev Deg (C : SMC) := Finset (C.Obj × ℕ)
variable {C : SMC} {s t u : Deg C}

def Frame (s : Deg C) : Form (C.Obj × ℕ) :=
  s.val.toList.foldr (fun i => (Form.var i).tens) .unit

theorem frame_bag (s : Deg C) : (Frame s).bag = s.val := by
  suffices ∀ l : List (C.Obj × ℕ),
      (l.foldr (fun i => (Form.var i).tens) .unit).bag = (l : Multiset _) from
    (this _).trans (Multiset.coe_toList _)
  intro l; induction l <;> simp [*]

/-- Join relation. -/
def J (s t u : Deg C) : Prop := u.val = s.val + t.val

theorem J.symm (h : J s t u) : J t s u := h.trans (add_comm ..)

theorem J.union_eq (h : J s t u) : s ∪ t = u := by
  ext
  rw [Finset.mem_union, ← Finset.mem_val, ← Finset.mem_val, ← Finset.mem_val, h, Multiset.mem_add]

theorem J.disjoint (h : J s t u) : Disjoint s t := by
  have n := u.nodup
  rw [h, Multiset.nodup_add] at n
  exact Finset.disjoint_val.mp n.2.2

theorem join_union (h : Disjoint s t) : J s t (s ∪ t) := by
  rw [← Finset.disjUnion_eq_union s t h]
  rfl

theorem join_empty (s : Deg C) : J ∅ s s := (zero_add _).symm

def J.path (h : J s t u) : Form.Path (Frame u) ((Frame s).tens (Frame t)) :=
  Form.path _ _ (by rw [frame_bag, Form.bag_tens, frame_bag, frame_bag]; exact h)

def emptyPath (C : SMC) : Form.Path (Frame (C := C) ∅) .unit :=
  Form.path _ _ (by rw [frame_bag]; rfl)

variable [C.Tensor]

def ctx (s : Deg C) : C.Obj := (Frame s).eval Prod.fst

theorem fresh (X : C.Obj) (s : Deg C) :
    ∃ t, Disjoint s t ∧ Nonempty (ctx t ≅ˢ X) := by
  obtain ⟨n,hn⟩ := Infinite.exists_notMem_finset (s.image Prod.snd)
  refine ⟨{(X,n)}, Finset.disjoint_singleton_right.mpr (fun h =>
    hn (Finset.mem_image_of_mem Prod.snd h)), ⟨?_⟩⟩
  exact Form.rewire Prod.fst (Frame {(X,n)}) (.var (X,n)) (by rw [frame_bag]; rfl)

def J.split (h : J s t u) : ctx u ≅ˢ ctx s ⊗ˢ ctx t :=
  h.path.eval Prod.fst

def emptyIso (C : SMC) [C.Tensor] : ctx ∅ ≅ˢ C.unit :=
  (emptyPath C).eval Prod.fst

theorem coh {t} (p q : Form.Path (Frame s) t) :
    (p.eval Prod.fst).hom = (q.eval Prod.fst).hom :=
  congrArg Iso.hom (p.eval_unique q Prod.fst (by rw [frame_bag]; exact s.nodup))

theorem J.braid (h : J s t u) :
    (braid (ctx s) (ctx t)).hom ∘ˢ h.split.hom = h.symm.split.hom :=
  coh (h.path.trans (.braid ..)) h.symm.path

theorem empty_left (s : Deg C) :
    (ctx s).unitLeft.hom ∘ˢ (emptyIso C).hom ⊗ʰ (ctx s).id ∘ˢ
      (join_empty s).split.hom = (ctx s).id :=
  coh (((join_empty s).path.trans (.tens (emptyPath C) (.refl _))).trans (.unitLeft _)) (.refl _)

theorem empty_right (s : Deg C) :
    (ctx s).unitRight.hom ∘ˢ (ctx s).id ⊗ʰ (emptyIso C).hom ∘ˢ
      (join_empty s).symm.split.hom = (ctx s).id :=
  coh (((join_empty s).symm.path.trans (.tens (.refl _) (emptyPath C))).trans (.unitRight _)) (.refl _)

theorem split_assoc {r a b : Deg C}
    (h : J r s a) (i : J a t u) (j : J s t b) (k : J r b u) :
    ((ctx r).assoc (ctx s) (ctx t)).hom ∘ˢ h.split.hom ⊗ʰ (ctx t).id ∘ˢ i.split.hom =
      (ctx r).id ⊗ʰ j.split.hom ∘ˢ k.split.hom :=
  coh ((i.path.trans (.tens h.path (.refl _))).trans (.assoc ..))
    (k.path.trans (.tens (.refl _) j.path))

variable [C.Preadd]
variable {X X' Y Y' Z : C.Obj}

abbrev Pt (X : C.Obj) := Π₀ s, ctx s ⟶ˢ X

def act (f : X ⟶ˢ Y) (x : Pt X) : Pt Y :=
  DFinsupp.mapRange (fun _ a => f ∘ˢ a) (by simp) x

@[simp] theorem act_apply (f : X ⟶ˢ Y) (x : Pt X) (s : Deg C) :
    act f x s = f ∘ˢ x s := rfl

@[simp] theorem act_add (f : X ⟶ˢ Y) (x x' : Pt X) :
    act f (x + x') = act f x + act f x' := by ext; simp

@[simp] theorem act_zero (f : X ⟶ˢ Y) : act f 0 = 0 := by ext; simp

@[simp] theorem act_single (f : X ⟶ˢ Y) (x : ctx s ⟶ˢ X) :
    act f (DFinsupp.single s x) = DFinsupp.single s (f ∘ˢ x) := by
  simp [act]

def times (x : ctx s ⟶ˢ X) (y : ctx t ⟶ˢ Y) : Pt (X ⊗ˢ Y) :=
  if d : Disjoint s t then
    DFinsupp.single (s ∪ t) (x ⊗ʰ y ∘ˢ (join_union d).split.hom)
  else 0

def timesRight (t : Deg C) (x : ctx s ⟶ˢ X) : (ctx t ⟶ˢ Y) →+ Pt (X ⊗ˢ Y) :=
  AddMonoidHom.mk' (times x) (by
    intro y y'
    unfold times
    split <;> simp)

def timesLeft (s : Deg C) : (ctx s ⟶ˢ X) →+ Pt Y →+ Pt (X ⊗ˢ Y) :=
  AddMonoidHom.mk' (fun x => DFinsupp.sumAddHom (fun t => timesRight t x)) (by
    intro x x'
    rw [← DFinsupp.sumAddHom_add]
    congr 1
    funext t
    ext y : 1
    change times (x+x') y = times x y + times x' y
    unfold times
    split <;> simp)

def timesBoth : Pt X →+ Pt Y →+ Pt (X ⊗ˢ Y) :=
  DFinsupp.sumAddHom timesLeft

def tens (x : Pt X) (y : Pt Y) : Pt (X ⊗ˢ Y) :=
  timesBoth x y

@[simp] theorem add_tens (x x' : Pt X) (y : Pt Y) :
    tens (x + x') y = tens x y + tens x' y := by simp [tens]

@[simp] theorem tens_add (x : Pt X) (y y' : Pt Y) :
    tens x (y + y') = tens x y + tens x y' := by simp [tens]

@[simp] theorem zero_tens (y : Pt Y) : tens (0 : Pt X) y = 0 := by simp [tens]
@[simp] theorem tens_zero (x : Pt X) : tens x (0 : Pt Y) = 0 := by simp [tens]

theorem tens_single (x : ctx s ⟶ˢ X) (y : ctx t ⟶ˢ Y) :
    tens (DFinsupp.single s x) (DFinsupp.single t y) = times x y := by
  rw [tens, timesBoth, DFinsupp.sumAddHom_single]
  change DFinsupp.sumAddHom (fun a => timesRight a x) _ = _
  rw [DFinsupp.sumAddHom_single]
  rfl

theorem J.tens (h : J s t u) (x : ctx s ⟶ˢ X) (y : ctx t ⟶ˢ Y) :
    tens (DFinsupp.single s x) (DFinsupp.single t y) =
      DFinsupp.single u (x ⊗ʰ y ∘ˢ h.split.hom) := by
  obtain rfl := h.union_eq
  rw [tens_single, times, dite_eq_left h.disjoint]

theorem tens_nondisjoint (d : ¬Disjoint s t) (x : ctx s ⟶ˢ X) (y : ctx t ⟶ˢ Y) :
    tens (DFinsupp.single s x) (DFinsupp.single t y) = 0 := by
  rw [tens_single, times, dite_eq_right d]

@[elab_as_elim] theorem pt_ind {p : Pt X → Prop} (x : Pt X)
    (zero : p 0) (add : ∀ x y, p x → p y → p (x+y))
    (single : ∀ (s : Deg C) (f : ctx s ⟶ˢ X), p (DFinsupp.single s f)) : p x :=
  DFinsupp.induction x zero (fun s f _ _ _ ih => add _ _ (single s f) ih)

theorem naturality (f : X ⟶ˢ X') (g : Y ⟶ˢ Y') (x : Pt X) (y : Pt Y) :
    act (f ⊗ʰ g) (tens x y) = tens (act f x) (act g y) := by
  induction x using pt_ind with
  | zero => simp
  | add _ _ i j => simp [i,j]
  | single s a =>
    induction y using pt_ind with
    | zero => simp
    | add _ _ i j => simp only [tens_add, act_add, i, j]
    | single t b =>
      by_cases d : Disjoint s t
      · simp [(join_union d).tens]
      · simp [tens_nondisjoint d]

theorem braid_act (x : Pt X) (y : Pt Y) :
    act (X.braid Y).hom (tens x y) = tens y x := by
  induction x using pt_ind with
  | zero => simp
  | add _ _ i j => simp [i,j]
  | single s a =>
    induction y using pt_ind with
    | zero => simp
    | add _ _ i j => simp only [add_tens, tens_add, act_add, i, j]
    | single t b =>
      by_cases d : Disjoint s t
      · have h := join_union d
        rw [h.tens, act_single, h.symm.tens,
          ← Hom.assoc, braid_nat, Hom.assoc, h.braid]
      · rw [tens_nondisjoint d, act_zero, tens_nondisjoint (show ¬Disjoint t s from fun h => d h.symm)]

def one (C : SMC) [C.Tensor] [C.Preadd] : Pt C.unit :=
  DFinsupp.single ∅ (emptyIso C).hom

theorem unitLeft_act (x : Pt X) : act X.unitLeft.hom (tens (one C) x) = x := by
  induction x using pt_ind with
  | zero => simp
  | add _ _ i j => simp [i,j]
  | single s a =>
    rw [one, (join_empty s).tens, act_single]
    have k : (emptyIso C).hom ⊗ʰ a =
        C.unit.id ⊗ʰ a ∘ˢ (emptyIso C).hom ⊗ʰ (ctx s).id := by simp
    rw [k, Hom.assoc, ← Hom.assoc, unitLeft_nat, Hom.assoc, empty_left, Hom.comp_id]

theorem unitRight_act (x : Pt X) : act X.unitRight.hom (tens x (one C)) = x := by
  induction x using pt_ind with
  | zero => simp
  | add _ _ i j => simp [i,j]
  | single s a =>
    rw [one, (join_empty s).symm.tens, act_single]
    have k : a ⊗ʰ (emptyIso C).hom =
        a ⊗ʰ C.unit.id ∘ˢ (ctx s).id ⊗ʰ (emptyIso C).hom := by simp
    rw [k, Hom.assoc, ← Hom.assoc, unitRight_nat, Hom.assoc, empty_right, Hom.comp_id]

variable {r : Deg C}

theorem assoc_join {a b : Deg C}
    (h : J r s a) (i : J a t u) (j : J s t b) (k : J r b u)
    (x : ctx r ⟶ˢ X) (y : ctx s ⟶ˢ Y) (z : ctx t ⟶ˢ Z) :
    act (X.assoc Y Z).hom
      (tens (tens (DFinsupp.single r x) (DFinsupp.single s y)) (DFinsupp.single t z)) =
    tens (DFinsupp.single r x) (tens (DFinsupp.single s y) (DFinsupp.single t z)) := by
  rw [h.tens, i.tens, j.tens, k.tens, act_single]
  apply congrArg
  have lh : ((x ⊗ʰ y) ∘ˢ h.split.hom) ⊗ʰ z =
      (x ⊗ʰ y) ⊗ʰ z ∘ˢ h.split.hom ⊗ʰ (ctx t).id := by simp
  rw [lh, Hom.assoc, ← Hom.assoc, assoc_nat, Hom.assoc, split_assoc h i j k]
  simp

theorem assoc_single (x : ctx r ⟶ˢ X) (y : ctx s ⟶ˢ Y) (z : ctx t ⟶ˢ Z) :
    act (X.assoc Y Z).hom
      (tens (tens (DFinsupp.single r x) (DFinsupp.single s y)) (DFinsupp.single t z)) =
    tens (DFinsupp.single r x) (tens (DFinsupp.single s y) (DFinsupp.single t z)) := by
  have iff : Disjoint r s ∧ Disjoint (r ∪ s) t ↔ Disjoint s t ∧ Disjoint r (s ∪ t) := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right]
    exact ⟨fun ⟨a,b,c⟩ => ⟨c,a,b⟩, fun ⟨c,a,b⟩ => ⟨a,b,c⟩⟩
  by_cases d : Disjoint r s ∧ Disjoint (r ∪ s) t
  · have d' := iff.mp d
    exact assoc_join (join_union d.1) (join_union d.2) (join_union d'.1)
      (by rw [Finset.union_assoc]; exact join_union d'.2) x y z
  trans 0
  · by_cases e : Disjoint r s
    · rw [(join_union e).tens]
      rw [tens_nondisjoint (fun e' => d ⟨e,e'⟩), act_zero]
    · rw [tens_nondisjoint e, zero_tens, act_zero]
  · by_cases e : Disjoint s t
    · rw [(join_union e).tens]
      rw [tens_nondisjoint (fun e' => d (iff.mpr ⟨e,e'⟩))]
    · rw [tens_nondisjoint e, tens_zero]

theorem assoc_act (x : Pt X) (y : Pt Y) (z : Pt Z) :
    act (X.assoc Y Z).hom (tens (tens x y) z) = tens x (tens y z) := by
  induction x using pt_ind with
  | zero => simp
  | add _ _ i j => simp [i,j]
  | single =>
    induction y using pt_ind with
    | zero => simp
    | add _ _ i j => simp [i,j]
    | single =>
      induction z using pt_ind with
      | zero => simp
      | add _ _ i j => simp [i,j]
      | single => exact assoc_single ..

@[implicit_reducible] def model (C : SMC) [C.Tensor] [C.Preadd] : Probe C where
  Pt := Pt
  act := act
  tens := tens
  unit := one C
  act_id _ := by ext; simp
  act_comp _ _ _ := by ext; simp
  act_add := act_add
  add_tens := add_tens
  tens_add := tens_add
  act_tens := naturality
  act_assoc := assoc_act
  act_braid := braid_act
  act_unitLeft := unitLeft_act
  act_unitRight := unitRight_act

/-! ## Coefficients of linear functions

A linear function points → points is graded of nonnegative degree.
Its degree-s component is a morphism with extra input `ctx s`.
We can detect it on a fresh generic point, even a tensor of generics.
-/

theorem coeff_join (h : J s t u) (z : Pt Z) (x : ctx t ⟶ˢ X) :
    tens z (DFinsupp.single t x) u =
      z s ⊗ʰ x ∘ˢ h.split.hom := by
  induction z using pt_ind with
  | zero => simp
  | add _ _ i j => simp [i,j]
  | single r w =>
    by_cases e : r = s
    · subst r; simp [h.tens]
    rw [DFinsupp.single_eq_of_ne (Ne.symm e), Preadd.zero_tens, Preadd.zero_comp]
    by_cases d : Disjoint r t
    · have i := join_union d
      have ne : u ≠ r ∪ t := by
        rintro rfl
        exact e (Finset.val_injective (add_right_cancel ((Eq.symm i).trans h)))
      rw [i.tens, DFinsupp.single_eq_of_ne ne]
    · rw [tens_nondisjoint d]
      rfl

theorem coeff_miss (h : ¬∃ s, J s t u) (z : Pt Z) (x : ctx t ⟶ˢ X) :
    tens z (DFinsupp.single t x) u = 0 := by
  induction z using pt_ind with
  | zero => simp
  | add _ _ i j => simp [i,j]
  | single r w =>
    by_cases d : Disjoint r t
    · have ne : u ≠ r ∪ t := by rintro rfl; exact h ⟨_,join_union d⟩
      rw [(join_union d).tens, DFinsupp.single_eq_of_ne ne]
    · rw [tens_nondisjoint d]; rfl

theorem linear_coeff {f : Pt X → Pt Y} (hf : (model C).Linear f) (s : Deg C) :
    ∃ g : ctx s ⊗ˢ X ⟶ˢ Y,
      ∀ ⦃t u : Deg C⦄ (h : J s t u) (x : ctx t ⟶ˢ X),
      f (DFinsupp.single t x) u = g ∘ˢ (ctx s).id ⊗ʰ x ∘ˢ h.split.hom := by
  change ((model C).Pt X → (model C).Pt Y) at f
  induction hf with
  | raw q z =>
    change Pt _ at z
    refine ⟨q ∘ˢ z s ⊗ʰ X.id, ?_⟩
    intro t u h x
    change q ∘ˢ tens z _ u = _
    rw [coeff_join h]
    simp
  | zero =>
    refine ⟨0, ?_⟩
    intros; rw [Preadd.zero_comp]; rfl
  | @add f f' _ _ i j =>
    change (Pt X → Pt Y) at f f'
    obtain ⟨g,i⟩ := i
    obtain ⟨g',j⟩ := j
    refine ⟨g + g', ?_⟩
    intro t u h x
    change f _ u + f' _ u = _
    rw [i h, j h, Preadd.add_comp]
  | @neg f _ i =>
    change (Pt X → Pt Y) at f
    obtain ⟨g,i⟩ := i
    refine ⟨-g, ?_⟩
    intro t u h x
    change -f _ u = _
    rw [i h, Preadd.neg_comp]

theorem linear_miss {f : Pt X → Pt Y} (hf : (model C).Linear f)
    (h : ¬∃ s, J s t u) (x : ctx t ⟶ˢ X) :
    f (DFinsupp.single t x) u = 0 := by
  change ((model C).Pt X → (model C).Pt Y) at f
  induction hf with
  | raw q z =>
    change q ∘ˢ tens z _ u = _
    rw [coeff_miss h, Preadd.comp_zero]
  | zero => rfl
  | @add f g _ _ i j =>
    change (Pt X → Pt Y) at f g
    change f _ u + g _ u = _
    rw [i,j, add_zero]
  | @neg f _ i =>
    change (Pt X → Pt Y) at f
    change -f _ u = _
    rw [i, neg_zero]

theorem test {f g : Pt X → Pt Y} (hf : (model C).Linear f) (hg : (model C).Linear g)
    (hit : ∀ s : Deg C, ∃ (t : Deg C) (x : ctx t ⟶ˢ X), Disjoint s t ∧
      (∀ a b : ctx s ⊗ˢ X ⟶ˢ Y,
        a ∘ˢ (ctx s).id ⊗ʰ x = b ∘ˢ (ctx s).id ⊗ʰ x → a = b) ∧
      f (DFinsupp.single t x) = g (DFinsupp.single t x))
    (p : Pt X) :
    f p = g p := by
  have add_f : ∀ p q, f (p + q) = f p + f q := hf.map_add
  have add_g : ∀ p q, g (p + q) = g p + g q := hg.map_add
  induction p using pt_ind with
  | zero =>
    exact (map_zero (AddMonoidHom.mk' f add_f)).trans
      (map_zero (AddMonoidHom.mk' g add_g)).symm
  | add _ _ i j => rw [add_f, add_g, i,j]
  | single r a =>
    ext u
    by_cases h : ∃ s, J s r u
    · obtain ⟨s,j⟩ := h
      obtain ⟨A,hA⟩ := linear_coeff hf s
      obtain ⟨B,hB⟩ := linear_coeff hg s
      obtain ⟨t,x,d,hx,e⟩ := hit s
      have e' := congrArg (fun p : Pt Y => p (s ∪ t)) e
      rw [hA (join_union d), hB (join_union d), ← Hom.assoc, ← Hom.assoc] at e'
      rw [hA j, hB j, hx A B ((join_union d).split.cancel_right e')]
    · rw [linear_miss hf h, linear_miss hg h]

theorem test_iso {f g : Pt X → Pt Y} (hf : (model C).Linear f) (hg : (model C).Linear g)
    (hit : ∀ s : Deg C, ∃ (t : Deg C) (x : ctx t ≅ˢ X), Disjoint s t ∧
      f (DFinsupp.single t x.hom) = g (DFinsupp.single t x.hom)) :
    ∀ p, f p = g p :=
  test hf hg fun s => by
    obtain ⟨t,x,d,e⟩ := hit s
    exact ⟨t,x.hom,d,(fun _ _ => ((Iso.refl (ctx s)).tens x).cancel_right),e⟩

theorem regular (C : SMC) [C.Tensor] [C.Preadd] : (model C).Regular where
  faithful {X Y f g} h := by
    obtain ⟨s,_,⟨x⟩⟩ := fresh X ∅
    change ∀ p : Pt X, act f p = act g p at h
    apply x.cancel_right
    have e := congrArg (fun p : Pt Y => p s) (h (DFinsupp.single s x.hom))
    simpa using e
  ext_unit hf hg h := test_iso hf hg fun s =>
    ⟨∅, emptyIso C, Finset.disjoint_empty_right s, h⟩
  ext_tens {X Y Z f g} hf hg h := test_iso hf hg fun s => by
    obtain ⟨r,d,⟨x⟩⟩ := fresh X s
    obtain ⟨t,d',⟨y⟩⟩ := fresh Y (s ∪ r)
    rw [Finset.disjoint_union_left] at d'
    let j := join_union d'.2
    refine ⟨r ∪ t, j.split.trans (x.tens y), Finset.disjoint_union_right.mpr ⟨d,d'.1⟩, ?_⟩
    rw [Iso.trans_hom, Iso.tens_hom, ← j.tens]
    exact h _ _
  add_act {X Y} f g x := by
    change act (f+g) x = act f x + act g x
    ext; simp
  act_injective {X Y} f h := by
    change Function.Injective (act f)
    intro x y e
    ext s
    exact h (congrArg (fun p : Pt Y => p s) e)
  spans_act {X Y} f h := by
    intro Z a b ha hb hab
    refine test ha hb fun s => ?_
    obtain ⟨t,d,⟨x⟩⟩ := fresh X s
    refine ⟨t,f ∘ˢ x.hom,d,?_,?_⟩
    · intro p q e
      apply h (ctx s)
      apply ((Iso.refl (ctx s)).tens x).cancel_right
      simpa using e
    · rw [← act_single]
      exact hab _

end Generics

/-- There is a regular (in particular, separating and additive) probe. -/
public theorem exists_regular_probe (C : SMC) [C.Tensor] [C.Preadd] :
    ∃ P : Probe C, P.Regular :=
  ⟨Generics.model C, Generics.regular C⟩

end OAI.NumberTheory.BSD.Cat.SMC
