module

public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Near
import OAI.NumberTheory.HeckeWeil.T.Basic.Gen

/-!
# Table of decks

Internal layer to deduce consequences of Ink and to work towards printers.
An inked printer yields exactly such a table, and one can also construct
tables before discussing any pairing or geometry.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Print
open OAI.NumberTheory.HeckeWeil.T OAI.NumberTheory.HeckeWeil.G Stamp Filter Printer Moment
open scoped Classical

variable {I : Type 1} {K : Type} [Field K] [CharZero K]

/-- Table of decks. -/
structure Table (S : Setup K I) where
  /-- Plate whose elements are decks. -/
  X : Rows I → Plate
  deck (A : Rows I) : (∀ i, Gen K (A i)) → X A
  perm {A B : Rows I} : A.Gate B → X A → X B
  prod {A B : Rows I} : X A → X B → X (A.prod B)
  stk (P : Slots) {A : Rows I} : (P → X A) → X (copies P A)
  mix (P : Slots) {A : Rows I} : P.GLQ → X (copies P A) → X (copies P A)

  repr {A} (x : X A) : ∃ y, Near S.u y ∧ deck A y = x
  deck_le_iff {A} {x y} (hx : Near S.u x) (hy : Near S.u y) :
    deck A x ≤ deck A y ↔ Before (A := A) S x y
  deck_wire (A) : deck A (fun _ => Gen.wire K _ 0) = (X A).o
  deck_shift {A} {x} (hx : Near S.u x) (r) :
    deck A (fun i => (x i).shift r) = (X A).lift (deck A x) r
  deck_concat {A : Rows I} (x : Bool → ∀ i, Gen K (A i)) (hx : ∀ b, Near S.u (x b)) :
    deck A (fun i => Gen.concat ∅ (fun b => x b i)) =
      deck A (x false) ⊔ deck A (x true)
  deck_perm {A B : Rows I} (g : A.Gate B) {x} (hx : Near S.u x) :
    deck B (fun i => (x i).rows (g i).symm) = perm g (deck A x)
  deck_prod {A B} {x y} (hx : Near S.u x) (hy : Near S.u y) :
    deck (Rows.prod A B) (fun i => (x i).prod (y i)) = prod (deck A x) (deck B y)
  deck_stack (P : Slots) {A : Rows I} (x : P → ∀ i, Gen K (A i)) (hx : ∀ j, Near S.u (x j)) :
    deck (copies P A) (fun i => stackGen P fun j => x j i) =
      stk P (fun j => deck A (x j))
  deck_mix (P : Slots) {A} (g : P.GLQ) {x} (hx : Near S.u x) :
    deck (copies P A) (fun i => mixGen P g (x i)) = mix P g (deck _ x)



variable {S : Setup K I}

/-- Any inked printer yields a table. -/
abbrev Printer.table [Nonempty I] {τ : Type} {D : Decor τ}
    (F : Printer S D) [F.Ink] : Table S :=
  ⟨F.X, F.deck, F.perm, F.prod, F.stk, F.mix,
    Ink.repr, Ink.deck_le_iff, Ink.deck_wire, Ink.deck_shift, Ink.deck_concat,
    Ink.deck_perm, Ink.deck_prod, Ink.deck_stack, Ink.deck_mix⟩


namespace Table

variable (T : Table S) {A B C : Rows I}

theorem le_of_before {x y : Slip K A} (h : Before S x y) : T.deck A x ≤ T.deck A y :=
  (T.deck_le_iff h.near_out h.near_in).mpr h

theorem deck_iso {x y : Slip K A} (hx : Near S.u x)
    (h : ∀ᶠ i in S.u, ∃ e, (x i).Iso (y i) e) :
    T.deck A x = T.deck A y := by
  refine le_antisymm (T.le_of_before (.iso hx h)) (T.le_of_before (.iso (hx.iso h) ?_))
  filter_upwards [h] with i ⟨e, he⟩ using ⟨_, he.symm⟩

theorem deck_eq_of_eventually {x y : Slip K A} (hx : Near S.u x)
    (h : ∀ᶠ i in S.u, x i = y i) : T.deck A x = T.deck A y := by
  refine T.deck_iso hx ?_
  filter_upwards [h] with _ he
  rw [he]
  exact ⟨Equiv.refl _, fun _ _ _ => .rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem deck_concat_le_iff {J : Type} [Finite J] (x : J → Slip K A)
    (hx : ∀ j, Near S.u (x j)) {s : I → Sites} (hs : CloseSites S.u s) (y : T.X A) :
    T.deck A (fun i => Gen.concat (s i) (fun j => x j i)) ≤ y ↔ ∀ j, T.deck A (x j) ≤ y := by
  refine ⟨fun h j => (T.le_of_before (.branch hx hs j)).trans h, ?_⟩

  obtain ⟨z, hz, rfl⟩ := T.repr y
  exact fun h => T.le_of_before (.concat hz (fun j => (T.deck_le_iff (hx j) hz).mp (h j)) hs)

theorem deck_concat_sup' {J : Type} [Fintype J] [Nonempty J] (x : J → Slip K A)
    (hx : ∀ j, Near S.u (x j)) {s : I → Sites} (hs : CloseSites S.u s) :
    T.deck A (fun i => Gen.concat (s i) (fun j => x j i)) =
      Finset.univ.sup' Finset.univ_nonempty (fun j => T.deck A (x j)) := by
  apply eq_of_forall_ge_iff
  intro y
  rw [T.deck_concat_le_iff x hx hs, Finset.sup'_le_iff]
  simp

theorem deck_concat_bool (x : Bool → Slip K A)
    (hx : ∀ j, Near S.u (x j)) {s : I → Sites} (hs : CloseSites S.u s) :
    T.deck A (fun i => Gen.concat (s i) (fun j => x j i)) =
      T.deck A (x false) ⊔ T.deck A (x true) := by
  apply eq_of_forall_ge_iff
  intro y
  rw [T.deck_concat_le_iff x hx hs, Bool.forall_bool, sup_le_iff]

theorem zero_le {x : Slip K A} (hx : Near S.u x) (zero : ∀ᶠ i in S.u, (x i).T = 0)
    (y : T.X A) : T.deck A x ≤ y := by
  obtain ⟨z, hz, rfl⟩ := T.repr y
  exact T.le_of_before (.zero hx hz zero)


def back (x : T.X A) : Slip K A := (T.repr x).choose

theorem near_back (x : T.X A) : Near S.u (T.back x) := (T.repr x).choose_spec.1
theorem deck_back (x : T.X A) : T.deck A (T.back x) = x := (T.repr x).choose_spec.2

/-! ## Pushing rows -/

end Table

/-- Internal row matrices. -/
abbrev RowsMat (K : Type) (A B : Rows I) := ∀ i, Matrix (B i) (A i) K

namespace Table
variable (T : Table S) {A B C : Rows I}

def push (m : RowsMat K A B) (x : T.X A) : T.X B :=
  T.deck B (fun i => (T.back x i).left (m i))

theorem push_deck (m : RowsMat K A B) {x} (hx : Near S.u x) :
    T.push m (T.deck A x) = T.deck B (fun i => (x i).left (m i)) := by
  exact le_antisymm
    (T.le_of_before (((T.deck_le_iff (T.near_back _) hx).mp (T.deck_back _).le).left m))
    (T.le_of_before (((T.deck_le_iff hx (T.near_back _)).mp (T.deck_back _).ge).left m))

theorem push_comp (n : RowsMat K B C) (m : RowsMat K A B) (x : T.X A) :
    T.push (fun i => n i * m i) x = T.push n (T.push m x) := by
  obtain ⟨x, hx, rfl⟩ := T.repr x
  rw [T.push_deck _ hx, T.push_deck m hx, T.push_deck n (hx.left m)]
  congr 1
  funext i
  simp [Gen.left, Matrix.mul_assoc]


theorem push_id (x : T.X A) : T.push (fun _ => 1) x = x := by
  obtain ⟨x, hx, rfl⟩ := T.repr x
  rw [T.push_deck _ hx]
  simp [Gen.left]

theorem push_zero (x : T.X A) (y : T.X B) : T.push 0 x ≤ y := by
  exact T.zero_le ((T.near_back x).left (0 : RowsMat K A B)) (.of_forall fun i => Matrix.zero_mul _) y

theorem push_lift (m : RowsMat K A B) (x : T.X A) (r : ℝ) :
    T.push m ((T.X A).lift x r) = (T.X B).lift (T.push m x) r := by
  obtain ⟨x, hx, rfl⟩ := T.repr x
  rw [← T.deck_shift hx, T.push_deck _ (hx.shift _), T.push_deck m hx,
    ← T.deck_shift (hx.left m)]
  rfl

theorem push_mono (m : RowsMat K A B) : Monotone (T.push m) := by
  intro x y
  obtain ⟨x, hx, rfl⟩ := T.repr x
  obtain ⟨y, hy, rfl⟩ := T.repr y
  rw [T.push_deck m hx, T.push_deck m hy, T.deck_le_iff hx hy]
  exact fun h => T.le_of_before (h.left m)


theorem push_add (m n : RowsMat K A B) (x : T.X A) :
    T.push (m + n) x ≤ T.push m x ⊔ T.push n x := by
  obtain ⟨x, hx, rfl⟩ := T.repr x
  rw [T.push_deck _ hx, T.push_deck m hx, T.push_deck n hx]
  have aux (a b : T.X B) : (∀ y, b ≤ y → a ≤ y) → a ≤ b := fun h => h _ le_rfl
  apply aux
  intro y
  obtain ⟨y, hy, rfl⟩ := T.repr y
  rw [sup_le_iff, T.deck_le_iff (hx.left m) hy, T.deck_le_iff (hx.left n) hy]
  rintro ⟨hm, hn⟩
  refine T.le_of_before (.of_sum (hx.left (m + n)) hy
    (fun (b : Bool) i => (if b then n else m) i * (x i).T) ?_ ?_)
  · refine .of_forall fun i => ?_
    rw [Fintype.sum_bool, add_comm]
    exact Matrix.add_mul ..
  · rintro (_ | _)
    · exact hm
    · exact hn


/-- Two inputs represented together. -/
theorem repr_two (x y : T.X A) :
    ∃ z : Bool → Slip K A, (∀ b, Near S.u (z b)) ∧ T.deck A (z false) = x ∧
      T.deck A (z true) = y :=
  ⟨fun b => T.back (if b then y else x), fun _ => T.near_back _, T.deck_back _, T.deck_back _⟩

theorem push_sup (m : RowsMat K A B) (x y : T.X A) :
    T.push m (x ⊔ y) = T.push m x ⊔ T.push m y := by
  obtain ⟨x, hx, rfl, rfl⟩ := T.repr_two x y
  rw [← T.deck_concat x hx, T.push_deck m (.concat hx .empty),
    T.push_deck m (hx false), T.push_deck m (hx true),
    ← T.deck_concat (fun b i => (x b i).left (m i)) (fun b => (hx b).left m)]
  rfl


end Table

/-- Row matrix sending basis forward. -/
def sendMat (K : Type) [Zero K] [One K] {A B : Rows I} (f : ∀ i, A i → B i) : RowsMat K A B :=
  fun i => Matrix.of fun b a => if b = f i a then 1 else 0

/-- Gate matrix. -/
def gateMat (K : Type) [Zero K] [One K] {A B : Rows I} (g : A.Gate B) : RowsMat K A B :=
  sendMat K fun i => g i

variable {A B C D : Rows I}

omit [CharZero K] in
theorem gateMat_mul (g : A.Gate B) (i) {X : Type} (m : Matrix (A i) X K) (b x) :
    (gateMat K g i * m) b x = m ((g i).symm b) x := by
  simp [gateMat, sendMat, Matrix.mul_apply, ← Equiv.symm_apply_eq, ite_mul]

omit [CharZero K] in
theorem mul_gateMat (g : A.Gate B) (i) {X : Type} (m : Matrix X (B i) K) (x a) :
    (m * gateMat K g i) x a = m x (g i a) := by
  simp [gateMat, sendMat, Matrix.mul_apply, mul_ite]

namespace Table
variable (T : Table S)


theorem push_gate (g : A.Gate B) (x : T.X A) :
    T.push (gateMat K g) x = T.perm g x := by
  obtain ⟨x, hx, rfl⟩ := T.repr x
  rw [T.push_deck _ hx, ← T.deck_perm g hx]
  congr 1
  funext i
  unfold Gen.left Gen.rows
  congr 1
  ext b a
  exact gateMat_mul ..

theorem perm_push (g : A.Gate B) (h : C.Gate D) (m : RowsMat K A C) (n : RowsMat K B D)
    (e : ∀ i c a, m i c a = n i (h i c) (g i a)) (x : T.X A) :
    T.perm h (T.push m x) = T.push n (T.perm g x) := by
  rw [← T.push_gate, ← T.push_gate, ← T.push_comp, ← T.push_comp]
  congr 1
  funext i
  ext d a
  rw [gateMat_mul, mul_gateMat, e, Equiv.apply_symm_apply]

theorem perm_refl (x : T.X A) : T.perm (.refl A) x = x := by
  obtain ⟨x, hx, rfl⟩ := T.repr x
  rw [← T.deck_perm _ hx]
  rfl

theorem perm_trans (g : A.Gate B) (h : B.Gate C) (x : T.X A) :
    T.perm (g.trans h) x = T.perm h (T.perm g x) := by
  obtain ⟨x, hx, rfl⟩ := T.repr x
  rw [← T.deck_perm _ hx, ← T.deck_perm g hx,
    ← T.deck_perm h (hx.rows (fun i => (g i).symm))]
  rfl


theorem perm_cancel (g : A.Gate B) (x : T.X A) :
    T.perm g.symm (T.perm g x) = x := by
  have he : g.trans g.symm = .refl _ := funext fun i => (g i).self_trans_symm
  rw [← T.perm_trans, he, T.perm_refl]

theorem perm_cancel' (g : A.Gate B) (x : T.X B) :
    T.perm g (T.perm g.symm x) = x :=
  T.perm_cancel g.symm x

theorem perm_injective (g : A.Gate B) : Function.Injective (T.perm g) :=
  Function.LeftInverse.injective (T.perm_cancel g)

theorem perm_of_eventually {g h : A.Gate B} (he : ∀ᶠ i in S.u, g i = h i) (x : T.X A) :
    T.perm g x = T.perm h x := by
  obtain ⟨x, hx, rfl⟩ := T.repr x
  rw [← T.deck_perm g hx, ← T.deck_perm h hx]
  refine T.deck_eq_of_eventually (hx.rows _) ?_
  filter_upwards [he] with i e
  rw [e]

theorem perm_o (g : A.Gate B) : T.perm g (T.X A).o = (T.X B).o := by
  rw [← T.deck_wire, ← T.deck_perm g .wire, ← T.deck_wire]
  symm
  refine T.deck_iso .wire (.of_forall fun i => ⟨(g i).symm, ?_, fun _ => rfl, ?_⟩)
  · intro p x y
    exact imp_congr_right fun _ => (g i).symm.injective.eq_iff.symm
  · intro b x
    change B i at x
    change (1 : Matrix _ _ K) b x = (1 : Matrix _ _ K) ((g i).symm b) ((g i).symm x)
    simp [Matrix.one_apply]


theorem perm_lift (g : A.Gate B) (x : T.X A) (r : ℝ) :
    T.perm g ((T.X A).lift x r) = (T.X B).lift (T.perm g x) r := by
  rw [← T.push_gate, ← T.push_gate, T.push_lift]

theorem perm_sup (g : A.Gate B) (x y : T.X A) :
    T.perm g (x ⊔ y) = T.perm g x ⊔ T.perm g y := by
  simp only [← T.push_gate, T.push_sup]

theorem perm_sup' {J : Type} {s : Finset J} (hs : s.Nonempty) (g : A.Gate B) (x : J → T.X A) :
    T.perm g (s.sup' hs x) = s.sup' hs (fun j => T.perm g (x j)) :=
  Finset.apply_sup'_eq_sup'_comp hs _ (T.perm_sup g)

theorem perm_mono (g : A.Gate B) : Monotone (T.perm g) := by
  intro x y h
  rw [← T.push_gate, ← T.push_gate]
  exact T.push_mono _ h

end Table
end OAI.NumberTheory.BSD.RADCOM.Print
