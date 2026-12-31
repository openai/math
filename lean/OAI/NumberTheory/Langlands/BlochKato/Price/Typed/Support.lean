module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Typed.Defs
public import OAI.NumberTheory.Langlands.BlochKato.Price.BaseOps

/-!
# Format corners and enlargements
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Typed
open Filter
open scoped Classical

variable {O I K : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}
variable {S : s → Site O} {X Y Z : Fmt S}

lemma cover {α : Type} {P : α → Prop} (h : ∀ᶠ i in cofinite, P i) :
    ∀ᶠ p : Finset α in atTop, ∀ i ∉ p, P i := by
  rw [eventually_cofinite] at h
  filter_upwards [eventually_ge_atTop h.toFinset] with p hp i hi
  exact of_not_not fun hh => hi (hp (h.mem_toFinset.mpr hh))

lemma Mor.eventually_source (f : Mor X Y) :
    ∀ᶠ p : Finset s in atTop, ∀ i ∉ p, f i = X i :=
  cover ((f.fin.and X.fin).mono fun _ h => h.1.trans h.2.symm)

namespace Fmt

def Holds (X : Fmt S) (i) (a : (S i).R) : Prop :=
  X i * a = a ∧ a * X i = a

lemma holds_self (X : Fmt S) (i) : X.Holds i (X i) := ⟨X.idem i, X.idem i⟩

variable {i : s} {a b : (S i).R}

lemma Holds.mul (ha : X.Holds i a) (hb : X.Holds i b) : X.Holds i (a*b) :=
  ⟨by rw [← mul_assoc, ha.1], by rw [mul_assoc, hb.2]⟩

lemma Holds.mono' (ha : X.Holds i a) (h : Y.Holds i (X i)) : Y.Holds i a :=
  ⟨by rw [← ha.1, ← mul_assoc, h.1], by rw [← ha.2, mul_assoc, h.2]⟩

instance : Preorder (Fmt S) where
  le X Y := ∀ i, Y.Holds i (X i)
  le_refl := holds_self
  le_trans _ _ _ h g i := (h i).mono' (g i)

lemma Holds.mono (ha : X.Holds i a) (h : X ≤ Y) : Y.Holds i a :=
  ha.mono' (h i)

lemma mul_le_mul {W} (h : X ≤ Y) (g : Z ≤ W) : X * Z ≤ Y * W :=
  fun i => ⟨by simp [(S i).tt, (h i).1, (g i).1],
            by simp [(S i).tt, (h i).2, (g i).2]⟩

/-- Make format customized on a finite patch. -/
lemma on_patch {p : Finset s} {P : ∀ i, (S i).R → Prop}
    (h : ∀ i ∈ p, ∃ x, (S i).Obj x ∧ P i x) :
    ∃ X : Fmt S, (∀ i ∈ p, P i (X i)) ∧ ∀ i ∉ p, X i = (S i).e := by
  choose f hf hg using h
  let x i := if hi : i ∈ p then f i hi else (S i).e
  have obj i : (S i).Obj (x i) := by
    unfold x
    split
    · apply hf
    · exact (S i).obj_e
  have fin : ∀ᶠ i in cofinite, x i = (S i).e :=
    eventually_cofinite.mpr (p.finite_toSet.subset (fun _ h => of_not_not fun h' => h (dite_eq_right h')))
  exact ⟨⟨x,obj,fin⟩, fun i hi => by simpa [x, hi] using hg i hi, fun i hi => dite_eq_right hi⟩

lemma widen (X : Fmt S) (p : Finset s) (a : ∀ i, (S i).R) :
    ∃ Y : Fmt S, (∀ i ∈ p, Y.Holds i (X i) ∧ Y.Holds i (a i)) ∧
      ∀ i ∉ p, Y i = (S i).e :=
  on_patch (P := fun i y =>
      (y * X i = X i ∧ X i * y = X i) ∧ y * a i = a i ∧ a i * y = a i)
    (fun i _ => (S i).units _ _)

instance : IsDirectedOrder (Fmt S) := by
  constructor
  intro X Y
  obtain ⟨p,hp⟩ := (cover (X.fin.and Y.fin)).exists
  obtain ⟨Z,h,e⟩ := widen X p Y
  suffices ∀ i, Z.Holds i (X i) ∧ Z.Holds i (Y i) from
    ⟨Z, fun i => (this i).1, fun i => (this i).2⟩
  intro i
  by_cases hi : i ∈ p
  · exact h i hi
  rw [(hp i hi).1, (hp i hi).2, ← e i hi]
  exact ⟨Z.holds_self i, Z.holds_self i⟩

instance : Nonempty (Fmt S) := ⟨1⟩

lemma eventually_holds (i) (a : (S i).R) : ∀ᶠ X : Fmt S in atTop, X.Holds i a := by
  obtain ⟨Y,h,_⟩ := widen (1 : Fmt S) {i} (Function.update (1 : Fmt S) i a)
  have : Y.Holds i a := by simpa using (h i (by simp)).2
  exact (eventually_ge_atTop Y).mono fun _ => this.mono

end Fmt

namespace Mor

def incl (h : X ≤ Y) : Mor X Y :=
  ⟨X, fun i => (h i).1, X.idem, X.fin⟩

@[simp] lemma incl_apply (h : X ≤ Y) (i) : incl h i = X i := rfl

def meet (X Y : Fmt S) : Mor X Y :=
  ⟨fun i => Y i * X i, fun i => by rw [← mul_assoc, Y.idem],
    fun i => by rw [mul_assoc, X.idem],
    (X.fin.and Y.fin).mono fun i h => by rw [h.1,h.2,(S i).idem (S i).obj_e]⟩

@[simp] lemma meet_apply (X Y : Fmt S) (i) : meet X Y i = Y i * X i := rfl

def patch {p : Finset s} {a : ∀ i, (S i).R} (h : ∀ i ∈ p, X.Holds i (a i)) : Mor X X :=
  ⟨fun i => if i ∈ p then a i else X i,
    fun i => by split; apply (h i ‹_›).1; apply X.idem,
    fun i => by split; apply (h i ‹_›).2; apply X.idem, by
      have h' : ∀ᶠ i in cofinite, i ∉ p := by simp [eventually_cofinite]
      filter_upwards [X.fin,h'] with i e hi
      rw [ite_eq_right hi,e]⟩

@[simp] lemma patch_apply {p} {a : ∀ i, (S i).R} (h : ∀ i ∈ p, X.Holds i (a i)) (i) :
    patch h i = if i ∈ p then a i else X i := rfl

variable {i : s} {a : (S i).R}

def slot (h : X.Holds i a) : Mor X X :=
  patch (p := {i}) (a := Function.update X i a) (by simpa)

@[simp] lemma slot_same (h : X.Holds i a) : slot h i = a := by simp [slot]

@[simp] lemma slot_ne (h : X.Holds i a) {j} (ne : j ≠ i) :
    slot h j = X j := by simp [slot,ne]

end Mor

variable {C : Base O K s} {A B : Fmt C.S} {x : C.V}

lemma Fixed.mono (hx : Fixed C A x) (h : A ≤ B) : Fixed C B x := by
  intro i
  rw [← hx i, C.act_act, (h i).1]

lemma Fixed.eventually_on (hx : Fixed C A x) :
    ∀ᶠ p : Finset s in atTop, C.On p x := by
  filter_upwards [cover A.fin] with p hp i hi
  rw [← hp i hi, hx i]

lemma fixed_some (h : C.Valid) (v) : ∃ A, Fixed C A v := by
  obtain ⟨p,hp⟩ := h.localize v
  obtain ⟨A,r,e⟩ := Fmt.on_patch (p := p) (P := fun i a => C.act i a v = v)
    (fun i _ => h.support i v)
  exact ⟨A, fun i => if hi : i ∈ p then r i hi else by rw [e i hi, hp i hi]⟩

lemma Fixed.op_eventually (hx : Fixed C A x) {p : Finset s} {f : C.Maps}
    (h : ∀ i ∉ p, f i = A i) :
    ∀ᶠ q in atTop, C.op q f x = C.op p f x := by
  filter_upwards [eventually_ge_atTop p] with q hq
  exact C.op_of_subset hq fun i _ hi => by rw [h i hi, hx i]

end Typed
end OAI.NumberTheory.Langlands.BlochKato.Price
