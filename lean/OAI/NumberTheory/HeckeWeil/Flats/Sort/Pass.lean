module
public import Mathlib.Data.Fin.Tuple.Sort

/-!
Bitonic sorting networks, with explicit XOR partners. (Batcher's method.)

Split positions in two halves by most significant bit.
Analyze on Prop-valued input by thresholding (`natural`).
Recurrence for the `network` sorting arbitrary inputs:

* Run recursive network on both halves.
* Compare-exchange between halves with a reversal (`pivot`, flip = true).
* Now each half is a `Tent`: bitonic up to shift. Separately sort
  the halves by `merge`, which suffices since all keys in the first
  half are at most all keys in the second half.

To sort a `Tent`, compare-exchange between halves without reversal.
Then again we have a `Tent` in each half, and separation.

The key lemma for combining is `pivot_sort` (covers both choices).
Layers derived recursively are run on both halves simultaneously
(`Pass.lift`); thus a single pivot counts as just one layer.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats.Bitonic

abbrev Pos (h : ℕ) := Fin (2 ^ h)

/-- One layer: XOR mask gives partner; a single index bit distinguishes
which of a pair of positions should receive the smaller record. -/
structure Pass (h : ℕ) where
  bit : Fin h
  mask : Pos h
  hit : mask.val.testBit bit = true

variable {h : ℕ} {R : Type}

namespace Pass

def peer (p : Pass h) (i : Pos h) : Pos h :=
  ⟨i.val ^^^ p.mask.val, Nat.xor_lt_two_pow i.isLt p.mask.isLt⟩

def high (p : Pass h) (i : Pos h) := i.val.testBit p.bit

@[simp] theorem peer_peer (p : Pass h) (i : Pos h) : p.peer (p.peer i) = i := by
  apply Fin.ext
  simp [peer, Nat.xor_assoc]

@[simp] theorem high_peer (p : Pass h) (i : Pos h) : p.high (p.peer i) = !p.high i := by
  simp [high, peer, p.hit]

open scoped Classical

def step (p : Pass h) (le : R → R → Prop) (x : Pos h → R) (i : Pos h) : R :=
  let a := x i
  let b := x (p.peer i)
  if (if p.high i then le b a else le a b) then a else b

theorem perm (p : Pass h) (le : R → R → Prop) (x : Pos h → R) :
    ∃ e : Equiv.Perm (Pos h), p.step le x = x ∘ e := by
  let ok i := if p.high i then le (x (p.peer i)) (x i) else le (x i) (x (p.peer i))
  have ho i : ok (p.peer i) = ok i := by
    cases h : p.high i <;> simp [ok, h]
  let f i := if ok i then i else p.peer i
  have hi : Function.Involutive f := by
    intro i
    by_cases e : ok i <;> simp [f, e, ho]
  refine ⟨hi.toPerm, ?_⟩
  funext i
  change (if ok i then x i else x (p.peer i)) = x (f i)
  simp [f, apply_ite x]

end Pass

def act : List (Pass h) → (R → R → Prop) → (Pos h → R) → Pos h → R
  | [], _, x => x
  | p :: ps, le, x => act ps le (p.step le x)

theorem perm (ps : List (Pass h)) (le : R → R → Prop) (x : Pos h → R) :
    ∃ e : Equiv.Perm (Pos h), act ps le x = x ∘ e := by
  induction ps generalizing x with
  | nil => exact ⟨Equiv.refl _, rfl⟩
  | cons p ps ih =>
    obtain ⟨a, ha⟩ := p.perm le x
    obtain ⟨b, hb⟩ := ih (p.step le x)
    exact ⟨b.trans a, by rw [act, hb, ha]; rfl⟩

/-- Preserve all thresholds. -/
theorem natural (ps : List (Pass h)) (le : R → R → Prop) (x : Pos h → R) (f : R → Prop)
    (hf : ∀ a b, f a → ¬ f b → ¬ le a b ∧ le b a) :
    f ∘ act ps le x = act ps (· ≤ ·) (f ∘ x) := by
  classical
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    have eq : f ∘ p.step le x = p.step (· ≤ ·) (f ∘ x) := by
      funext i
      simp only [Function.comp_apply, Pass.step, apply_ite f, le_Prop_eq]
      generalize x i = a, x (p.peer i) = b
      have := hf a b
      have := hf b a
      grind
    rw [act, act, ih, eq]

theorem act_append (ps qs : List (Pass h)) (le : R → R → Prop) (x : Pos h → R) :
    act (ps ++ qs) le x = act qs le (act ps le x) := by
  induction ps generalizing x with
  | nil => rfl
  | cons _ _ ih => exact ih _

def half (b : Bool) (i : Pos h) : Pos (h + 1) :=
  ⟨if b then 2 ^ h + i.val else i.val, by rw [pow_succ]; split <;> omega⟩

theorem exists_half (i : Pos (h + 1)) : ∃ (b : Bool) (j : Pos h), i = half b j := by
  have := pow_succ (2 : ℕ) h
  by_cases hw : i.val < 2 ^ h
  · exact ⟨false, ⟨i.val, hw⟩, rfl⟩
  · refine ⟨true, ⟨i.val - 2 ^ h, by omega⟩, Fin.ext ?_⟩
    dsimp [half]; omega

@[simp] theorem half_le {b : Bool} {i j : Pos h} : half b i ≤ half b j ↔ i ≤ j := by
  simp only [Fin.le_def]
  cases b <;> dsimp [half] <;> omega

theorem half_lt (i j : Pos h) : half false i < half true j :=
  Fin.lt_def.mpr (by dsimp [half]; omega)

theorem glue {α : Type*} [Preorder α] (x : Pos (h + 1) → α)
    (hl : Monotone (x ∘ half false))
    (hr : Monotone (x ∘ half true))
    (sep : ∀ i j, (x ∘ half false) i ≤ (x ∘ half true) j) : Monotone x := by
  intro i j
  obtain ⟨b, i, rfl⟩ := exists_half i
  obtain ⟨c, j, rfl⟩ := exists_half j
  cases b <;> cases c <;> intro le
  · exact hl (half_le.mp le)
  · exact sep i j
  · exact False.elim ((half_lt ..).not_ge le)
  · exact hr (half_le.mp le)

theorem half_high (b : Bool) (i : Pos h) : (half b i).val.testBit h = b := by
  cases b <;> dsimp [half]
  · exact Nat.testBit_lt_two_pow i.isLt
  · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow i.isLt]; rfl

theorem half_low (b : Bool) (i : Pos h) {j : ℕ} (hj : j < h) :
    (half b i).val.testBit j = i.val.testBit j := by
  cases b
  · rfl
  · exact Nat.testBit_two_pow_add_gt hj _

theorem bits_ext {x y : Pos (h + 1)} (hi : x.val.testBit h = y.val.testBit h)
    (lo : ∀ j < h, x.val.testBit j = y.val.testBit j) : x = y := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  rcases lt_trichotomy j h with hj | rfl | hj
  · exact lo _ hj
  · exact hi
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show h + 1 ≤ j from hj)
    rw [Nat.testBit_lt_two_pow (x.isLt.trans_le this),
      Nat.testBit_lt_two_pow (y.isLt.trans_le this)]

def Pass.lift (p : Pass h) : Pass (h + 1) :=
  ⟨p.bit.castSucc, half false p.mask, p.hit⟩

open scoped Classical

theorem step_lift (p : Pass h) (le : R → R → Prop) (x : Pos (h + 1) → R) (b : Bool) :
    p.lift.step le x ∘ half b = p.step le (x ∘ half b) := by
  funext i
  have high : p.lift.high (half b i) = p.high i := half_low _ _ p.bit.isLt
  have peer : p.lift.peer (half b i) = half b (p.peer i) := by
    apply bits_ext
    · simp [Pass.peer, Pass.lift, half_high]
    · intro j hj
      simp [Pass.peer, Pass.lift, half_low _ _ hj]
  simp [Pass.step, high, peer]

theorem act_lift (ps : List (Pass h)) (le : R → R → Prop) (x : Pos (h + 1) → R) (b : Bool) :
    act (ps.map Pass.lift) le x ∘ half b = act ps le (x ∘ half b) := by
  induction ps generalizing x with
  | nil => rfl
  | cons _ _ ih => rw [List.map_cons, act, ih, step_lift, act]

def reverse (flip : Bool) (i : Pos h) := if flip then Fin.rev i else i

@[simp] theorem reverse_reverse (flip : Bool) (i : Pos h) :
    reverse flip (reverse flip i) = i := by cases flip <;> simp [reverse]

def pivot (h : ℕ) (flip : Bool) : Pass (h + 1) :=
  let zero : Pos h := ⟨0, Nat.two_pow_pos _⟩
  ⟨Fin.last _, half true (reverse flip zero), half_high ..⟩

theorem high_pivot (flip b : Bool) (i : Pos h) :
    (pivot h flip).high (half b i) = b := half_high b i

theorem bit_reverse (flip : Bool) (i : Pos h) (j : ℕ) (hj : j < h) :
    (reverse flip i).val.testBit j = xor (i.val.testBit j) flip := by
  cases flip
  · simp [reverse]
  · change (2 ^ h - (i.val + 1)).testBit j = _
    simp [Nat.testBit_two_pow_sub_succ i.isLt, hj]

theorem peer_pivot (flip b : Bool) (i : Pos h) :
    (pivot h flip).peer (half b i) = half (!b) (reverse flip i) := by
  apply bits_ext
  · simp [pivot, Pass.peer, half_high]
  · intro j hj
    simp [pivot, Pass.peer, half_low _ _ hj, bit_reverse _ _ _ hj]

theorem pivot_false (flip : Bool) (x : Pos (h + 1) → Prop) :
    (pivot h flip).step (· ≤ ·) x ∘ half false =
      fun i => x (half false i) ∧ x (half true (reverse flip i)) := by
  funext i
  simp [Pass.step, high_pivot, peer_pivot, le_Prop_eq]
  split <;> grind

theorem pivot_true (flip : Bool) (x : Pos (h + 1) → Prop) :
    (pivot h flip).step (· ≤ ·) x ∘ half true =
      fun i => x (half false (reverse flip i)) ∨ x (half true i) := by
  funext i
  simp [Pass.step, high_pivot, peer_pivot, le_Prop_eq]
  split <;> grind

def Cup (x : Pos h → Prop) :=
  ∀ ⦃i j k⦄, i ≤ j → j ≤ k → x i → x k → x j

/-- Positions where the value is True form an interval, or those
where it is False do. -/
def Tent (x : Pos h → Prop) := Cup x ∨ Cup (fun i => ¬ x i)

theorem Cup.tent {x : Pos h → Prop} (a : Cup x) : Tent x := .inl a

theorem Tent.not {x : Pos h → Prop} (a : Tent x) : Tent (fun i => ¬ x i) := by
  rcases a with a | a
  · exact .inr (by simpa using a)
  · exact .inl a

theorem Tent.reverse {x : Pos h → Prop} (a : Tent x) (f : Bool) :
    Tent (x ∘ reverse f) := by
  cases f
  · exact a
  have anti : Antitone (@Bitonic.reverse h true) :=
    fun _ _ le => Fin.rev_le_rev.mpr le
  rcases a with a | a
  · exact .inl (fun _ _ _ p q e g => a (anti q) (anti p) g e)
  · exact .inr (fun _ _ _ p q e g => a (anti q) (anti p) g e)

/-- Comparing left and right arrays l,r along matching indices, we
got a tent in each half and full separation. -/
structure Part (l r : Pos h → Prop) : Prop where
  left : Tent (fun i => l i ∧ r i)
  right : Tent (fun i => l i ∨ r i)
  sep : ∀ i j, l i ∧ r i → l j ∨ r j

theorem Part.opposed {l r : Pos h → Prop} (ml : Monotone l) (mr : Antitone r) :
    Part l r := by
  constructor
  · exact .inl (fun _ _ _ a b e f => ⟨ml a e.1, mr b f.2⟩)
  · right
    rintro i j k a b e f (g | g)
    · exact f (.inl (ml b g))
    · exact e (.inr (mr a g))
  · rintro i j ⟨e, f⟩
    rcases le_total i j with a | a
    · exact .inl (ml a e)
    · exact .inr (mr a f)

theorem Part.complement {l r : Pos h → Prop}
    (a : Part (fun i => ¬ l i) (fun i => ¬ r i)) : Part l r := by
  constructor
  · simpa using a.right.not
  · convert a.left.not using 1; ext; tauto
  · intro i j; have := a.sep j i; tauto

theorem Cup.part {x : Pos (h + 1) → Prop} (a : Cup x) :
    Part (x ∘ half false) (x ∘ half true) := by
  have t b : Cup (x ∘ half b) := fun _ _ _ p q =>
    a (half_le.mpr p) (half_le.mpr q)
  by_cases hl : ∃ i, x (half false i)
  · by_cases hr : ∃ i, x (half true i)
    · obtain ⟨l, el⟩ := hl; obtain ⟨r, er⟩ := hr
      exact Part.opposed
        (fun i j le e => a (half_le.mpr le) (half_lt ..).le e er)
        (fun i j le e => a (half_lt ..).le (half_le.mpr le) el e)
    · push Not at hr
      constructor
      · exact .inl (fun _ _ _ _ _ e => False.elim (hr _ e.2))
      · simpa [Function.comp_def, hr] using (t false).tent
      · exact fun _ _ e => False.elim (hr _ e.2)
  · push Not at hl
    constructor
    · exact .inl (fun _ _ _ _ _ e => False.elim (hl _ e.1))
    · simpa [Function.comp_def, hl] using (t true).tent
    · exact fun _ _ e => False.elim (hl _ e.1)

theorem Tent.part {x : Pos (h + 1) → Prop} (a : Tent x) :
    Part (x ∘ half false) (x ∘ half true) :=
  a.elim Cup.part (fun c => Part.complement c.part)

theorem act_sep (ps : List (Pass h)) (x y : Pos h → Prop)
    (sep : ∀ i j, x i → y j) :
    ∀ i j, act ps (· ≤ ·) x i ≤ act ps (· ≤ ·) y j := by
  rw [(perm ps (· ≤ ·) x).choose_spec, (perm ps (· ≤ ·) y).choose_spec]
  exact fun _ _ => sep _ _

theorem pivot_sort (ps : List (Pass h))
    (sort : ∀ x, Tent x → Monotone (act ps (· ≤ ·) x))
    (flip : Bool) (x : Pos (h + 1) → Prop)
    (part : Part (x ∘ half false) ((x ∘ half true) ∘ reverse flip)) :
    Monotone (act (pivot h flip :: ps.map Pass.lift) (· ≤ ·) x) := by
  rw [act]
  apply glue
  · rw [act_lift, pivot_false]
    exact sort _ part.left
  · rw [act_lift, pivot_true]
    apply sort
    simpa [Function.comp_def] using part.right.reverse flip
  · rw [act_lift, act_lift, pivot_false, pivot_true]
    exact act_sep _ _ _ (fun i j => by simpa using part.sep i (reverse flip j))

def merge : (h : ℕ) → List (Pass h)
  | 0 => []
  | h + 1 => pivot h false :: (merge h).map Pass.lift

theorem merge_sort (h : ℕ) :
    ∀ x, Tent x → Monotone (act (merge h) (· ≤ ·) x) := by
  induction h with
  | zero =>
    intro _ _ i j _
    have e : i = j := Subsingleton.elim (α := Fin 1) i j
    rw [e]
  | succ h ih =>
    intro x t
    exact pivot_sort _ ih false x t.part

def network : (h : ℕ) → List (Pass h)
  | 0 => []
  | h + 1 => (network h).map Pass.lift ++ (pivot h true :: (merge h).map Pass.lift)

theorem length_network : (network h).length ≤ h ^ 2 := by
  have hm (d) : (merge d).length = d := by
    induction d with
    | zero => rfl
    | succ _ ih => simp [merge, ih]
  induction h with
  | zero => simp [network]
  | succ _ ih =>
    simp [network, hm, pow_two, Nat.add_mul, Nat.mul_add]
    rw [pow_two] at ih
    omega

theorem network_sort (x : Pos h → Prop) :
    Monotone (act (network h) (· ≤ ·) x) := by
  induction h with
  | zero =>
    intro i j _
    rw [show i = j from Subsingleton.elim (α := Fin 1) i j]
  | succ h ih =>
    rw [network, act_append]
    apply pivot_sort _ (merge_sort _)
    rw [act_lift, act_lift]
    exact Part.opposed (ih _) (fun _ _ le => ih _ (Fin.rev_le_rev.mpr le))

theorem sorted {α : Type*} [LinearOrder α] (key : R → α) (x : Pos h → R) :
    Monotone (key ∘ act (network h) (fun a b => key a ≤ key b) x) := by
  let y := act (network h) (fun a b => key a ≤ key b) x
  intro i j le
  have m : Monotone ((fun a => key (y i) ≤ key a) ∘ y) := by
    generalize key (y i) = c
    unfold y
    rw [natural]
    · exact network_sort _
    · exact fun a b ca cb =>
        ⟨fun ab => cb (ca.trans ab), (le_of_not_ge cb).trans ca⟩
  exact m le le_rfl

end OAI.NumberTheory.HeckeWeil.Flats.Bitonic
