module

public import Mathlib.Basic.Finite.Prod

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CB

variable {α : Type}

abbrev StringOf (w : α → ℕ) (A : Type) := (x : α) → Fin (w x) → A

structure Source (w : α → ℕ) (I X : Type) where
  tag : α → I
  cells : StringOf w X
  pos (x) : 0 < w x

namespace Source

variable {w : α → ℕ} {I X : Type} (u : Source w I X)

abbrev first (b : Bool) {n : ℕ} : Fin (n + 1) := bif b then .last _ else 0

abbrev cut (b : Bool) {n : ℕ} (i : Fin n) := bif b then i.succ else i.castSucc

/-- A finite automaton over the input. Also bundles its state as a function
of position on the input instances. Forward if `b = false`. -/
structure Scan (b : Bool) where
  S : Type
  [fin : Finite S]
  init : I → S
  step : I → X → S → S
  atCut : (x : α) → Fin (w x + 1) → S
  start (x) : atCut x (first b) = init (u.tag x)
  next (x i) : atCut x (cut (!b) i) = step (u.tag x) (u.cells x i) (atCut x (cut b i))

attribute [instance] Scan.fin

variable {A B C : Type}

/-- Regular scalar output. -/
def Scalar (f : α → A) : Prop :=
  ∃ (l : u.Scan false) (g : I → l.S → A),
    ∀ x, f x = g (u.tag x) (l.atCut x (.last _))

/-- Regular vector output. -/
def Vec (v : StringOf w A) : Prop :=
  ∃ (l : u.Scan false) (r : u.Scan true) (g : I → X → l.S → r.S → A),
    ∀ x i, v x i =
      g (u.tag x) (u.cells x i) (l.atCut x i.castSucc) (r.atCut x i.succ)

variable {b : Bool}

private def Scan.trivial : u.Scan b where
  S := Unit
  init _ := ()
  step _ _ _ := ()
  atCut _ _ := ()
  start _ := rfl
  next _ _ := rfl

theorem tag_scalar : u.Scalar u.tag :=
  ⟨.trivial u, fun i _ => i, fun _ => rfl⟩

theorem cells_vec : u.Vec u.cells :=
  ⟨.trivial u, .trivial u, fun _ a _ _ => a, fun _ _ => rfl⟩

variable {u}

def Scan.prod (l r : u.Scan b) : u.Scan b where
  S := l.S × r.S
  init i := (l.init i, r.init i)
  step i a s := (l.step i a s.1, r.step i a s.2)
  atCut x i := (l.atCut x i, r.atCut x i)
  start x := Prod.ext (l.start x) (r.start x)
  next x i := Prod.ext (l.next x i) (r.next x i)

section

variable {f : α → A} {g : α → B}

theorem Scalar.congr {f' : α → A} (h : u.Scalar f)
    (e : ∀ x, f x = f' x) : u.Scalar f' :=
  funext e ▸ h

theorem Scalar.map (h : u.Scalar f) (r : A → B) :
    u.Scalar (fun x => r (f x)) := by
  obtain ⟨l, p, hp⟩ := h
  exact ⟨l, fun i s => r (p i s), fun x => congrArg r (hp x)⟩

theorem Scalar.pair (h : u.Scalar f) (k : u.Scalar g) :
    u.Scalar (fun x => (f x, g x)) := by
  obtain ⟨l, p, hp⟩ := h
  obtain ⟨m, q, hq⟩ := k
  exact ⟨l.prod m, fun i s => (p i s.1, q i s.2), fun x => Prod.ext (hp x) (hq x)⟩

theorem Scalar.map₂ (h : u.Scalar f) (k : u.Scalar g) (r : A → B → C) :
    u.Scalar (fun x => r (f x) (g x)) :=
  (h.pair k).map fun p => r p.1 p.2

theorem Scalar.const (a : A) : u.Scalar (fun _ => a) :=
  u.tag_scalar.map (fun _ => a)

end

section

variable {f : StringOf w A} {g : StringOf w B}

theorem Vec.congr {f' : StringOf w A} (h : u.Vec f)
    (e : ∀ x i, f x i = f' x i) : u.Vec f' :=
  (funext (fun x => funext (e x))) ▸ h

theorem Vec.map (h : u.Vec f) (s : A → B) :
    u.Vec (fun x i => s (f x i)) := by
  obtain ⟨l, r, p, hp⟩ := h
  exact ⟨l, r, fun i a j k => s (p i a j k), fun x i => congrArg s (hp x i)⟩

theorem Vec.pair (h : u.Vec f) (k : u.Vec g) :
    u.Vec (fun x i => (f x i, g x i)) := by
  obtain ⟨l, r, p, hp⟩ := h
  obtain ⟨m, n, q, hq⟩ := k
  exact ⟨l.prod m, r.prod n, fun i a j t => (p i a j.1 t.1, q i a j.2 t.2),
    fun x i => Prod.ext (hp x i) (hq x i)⟩

theorem Vec.map₂ (h : u.Vec f) (k : u.Vec g) (r : A → B → C) :
    u.Vec (fun x i => r (f x i) (g x i)) :=
  (h.pair k).map fun p => r p.1 p.2

theorem Vec.const (a : A) : u.Vec (fun _ _ => a) :=
  u.cells_vec.map (fun _ => a)

end

section

variable {ι : Type} [Finite ι] {D : ι → Type}

private def Scan.pi (l : ι → u.Scan b) : u.Scan b where
  S := (j : ι) → (l j).S
  init i j := (l j).init i
  step i a s j := (l j).step i a (s j)
  atCut x i j := (l j).atCut x i
  start x := funext (fun j => (l j).start x)
  next x i := funext (fun j => (l j).next x i)

theorem Scalar.pi {f : α → (j : ι) → D j}
    (h : ∀ j, u.Scalar (fun x => f x j)) : u.Scalar f := by
  choose l g hg using h
  exact ⟨.pi l, fun i s j => g j i (s j), fun x => funext (fun j => hg j x)⟩

theorem Vec.pi {f : StringOf w ((j : ι) → D j)}
    (h : ∀ j, u.Vec (fun x i => f x i j)) : u.Vec f := by
  choose l r g hg using h
  exact ⟨.pi l, .pi r, fun t a s z j => g j t a (s j) (z j),
    fun x i => funext (fun j => hg j x i)⟩

end

/-! ## Constructing automata -/

private def fold (b : Bool) {n : ℕ} (s : A) (f : Fin n → A → A) :
    Fin (n + 1) → A :=
  bif b then Fin.reverseInduction s f else Fin.induction s f

private theorem fold_first (b : Bool) {n : ℕ} (s : A) (f : Fin n → A → A) :
    fold b s f (first b) = s := by
  cases b
  · rfl
  · exact Fin.reverseInduction_last

private theorem fold_cut (b : Bool) {n : ℕ} (s : A) (f : Fin n → A → A) (i) :
    fold b s f (cut (!b) i) = f i (fold b s f (cut b i)) := by
  cases b
  · exact Fin.induction_succ ..
  · exact Fin.reverseInduction_castSucc i

private theorem all_cuts {n : ℕ} {p : Fin (n + 1) → Prop} (b : Bool)
    (init : p (first b)) (step : ∀ i, p (cut b i) → p (cut (!b) i)) :
    ∀ i, p i := by
  cases b
  · exact Fin.induction init step
  · exact Fin.reverseInduction init step

theorem Scan.left_start (l : u.Scan false) (x) : l.atCut x 0 = l.init (u.tag x) := l.start x

theorem Scan.left_next (l : u.Scan false) (x) (i : Fin (w x)) :
    l.atCut x i.succ = l.step (u.tag x) (u.cells x i) (l.atCut x i.castSucc) :=
  l.next x i

theorem Scan.right_start (r : u.Scan true) (x) :
    r.atCut x (.last _) = r.init (u.tag x) := r.start x

theorem Scan.right_next (r : u.Scan true) (x) (i : Fin (w x)) :
    r.atCut x i.castSucc = r.step (u.tag x) (u.cells x i) (r.atCut x i.succ) :=
  r.next x i

/-! ## Broadcasting a scalar -/

theorem Scalar.vec {f : α → A} (h : u.Scalar f) :
    u.Vec (fun x _ => f x) := by
  obtain ⟨l, g, hg⟩ := h
  -- map from left state at a cut to final left state
  let step := fun i a (s : l.S → l.S) => s ∘ l.step i a
  let suf := fun x => fold true id (fun i => step (u.tag x) (u.cells x i))
  have suf_next (x) (i : Fin (w x)) :
      suf x i.castSucc = suf x i.succ ∘ l.step (u.tag x) (u.cells x i) :=
    fold_cut true _ _ i
  have suf_last (x) : suf x (.last _) = id := fold_first true _ _
  let r : u.Scan true := {
    S := l.S → l.S
    init := fun _ => id
    step := step
    atCut := suf
    start := suf_last
    next := suf_next
  }
  have spec (x i) : suf x i (l.atCut x i) = l.atCut x (.last _) := by
    induction i using Fin.reverseInduction with
    | last => rw [suf_last]; rfl
    | cast i ih =>
      rw [suf_next, Function.comp_apply, ← l.left_next]
      exact ih
  refine ⟨l, r, fun i a s (t : l.S → l.S) => g i (t (l.step i a s)), fun x i => ?_⟩
  change f x = g _ (suf x _ (l.step _ _ (l.atCut x i.castSucc)))
  rw [← l.left_next, hg x, ← spec x i.succ]

/-! ## Scanning regular vectors -/

/-- Evaluate a recurrence driven by a bimachine's output. To predict
the value at a cut we need one additional automaton (reading in direction
`b`, same as the recurrence), together with the original opposite automaton.
-/
private theorem predict [Finite A]
    (l : u.Scan b) (r : u.Scan (!b))
    (s : (x : α) → Fin (w x + 1) → A)
    (init : A) (step : I → X → l.S → r.S → A → A)
    (hs : ∀ x, s x (first b) = init)
    (ht : ∀ x i, s x (cut (!b) i) =
      step (u.tag x) (u.cells x i)
        (l.atCut x (cut b i)) (r.atCut x (cut (!b) i)) (s x (cut b i))) :
    ∃ (m : u.Scan b) (read : m.S → r.S → A), ∀ x i,
      s x i = read (m.atCut x i) (r.atCut x i) := by
  let update := fun j a t (g : r.S → A) (z : r.S) =>
    step j a t z (g (r.step j a z))
  let table := fun x => fold b (fun _ => init) (fun i =>
    update (u.tag x) (u.cells x i) (l.atCut x (cut b i)))
  have start (x) : table x (first b) = fun _ => init := fold_first ..
  have next (x i) : table x (cut (!b) i) =
      update (u.tag x) (u.cells x i) (l.atCut x (cut b i)) (table x (cut b i)) :=
    fold_cut b _ _ i
  let m : u.Scan b := {
    S := l.S × (r.S → A)
    init := fun j => (l.init j, fun _ => init)
    step := fun j a p => (l.step j a p.1, update j a p.1 p.2)
    atCut := fun x i => (l.atCut x i, table x i)
    start := fun x => Prod.ext (l.start x) (start x)
    next := fun x i => Prod.ext (l.next x i) (next x i)
  }
  refine ⟨m, fun p => p.2, fun x => ?_⟩
  change ∀ i, s x i = table x i (r.atCut x i)
  refine all_cuts b ?_ ?_
  · rw [hs, start]
  · intro i ih
    have h := r.next x i
    rw [Bool.not_not] at h
    rw [ht, next, ih, h]

/-- Forward scan of a regular vector: the string of states and the final
state are regular. -/
theorem Vec.scan {f : StringOf w A} (h : u.Vec f) [Finite B]
    (s : (x : α) → Fin (w x + 1) → B)
    (init : B) (step : A → B → B)
    (hs : ∀ x, s x 0 = init)
    (ht : ∀ x (i : Fin (w x)), s x i.succ = step (f x i) (s x i.castSucc)) :
    u.Vec (fun x i => s x i.castSucc) ∧ u.Scalar (fun x => s x (.last _)) := by
  obtain ⟨l, r, g, hg⟩ := h
  obtain ⟨m, read, h⟩ := predict l r s init (fun j a t z => step (g j a t z)) hs
    (fun x i => by have H := ht x i; rw [hg] at H; exact H)
  constructor
  · refine ⟨m, r, fun j a t z => read t (r.step j a z), fun x i => ?_⟩
    have H := h x i.castSucc
    rw [r.right_next] at H
    exact H
  · refine ⟨m, fun j t => read t (r.init j), fun x => ?_⟩
    have H := h x (.last _)
    rw [r.right_start] at H
    exact H

/-- Backward scan of a regular vector. -/
theorem Vec.scanRight {f : StringOf w A} (h : u.Vec f) [Finite B]
    (s : (x : α) → Fin (w x + 1) → B)
    (init : B) (step : A → B → B)
    (hs : ∀ x, s x (.last _) = init)
    (ht : ∀ x (i : Fin (w x)), s x i.castSucc = step (f x i) (s x i.succ)) :
    u.Vec (fun x i => s x i.succ) := by
  obtain ⟨l, r, g, hg⟩ := h
  obtain ⟨m, read, h⟩ := predict r l s init (fun j a t z => step (g j a z t)) hs
    (fun x i => by have H := ht x i; rw [hg] at H; exact H)
  refine ⟨l, m, fun j a t z => read z (l.step j a t), fun x i => ?_⟩
  have H := h x i.succ
  rw [l.left_next] at H
  exact H

/-! ## Scalar observations -/

/-- First cell index. -/
def zero (u : Source w I X) (x : α) : Fin (w x) := ⟨0, u.pos x⟩

theorem zero_flag (u : Source w I X) :
    u.Vec (fun _ i => i.1 == 0) := by
  refine ((u.cells_vec.scan (fun _ i => i.1 == 0) true
    (fun _ _ => false) (fun _ => rfl) ?_).1)
  intro x i
  simp

theorem Vec.first [Finite A] [Nonempty A] {f : StringOf w A} (h : u.Vec f) :
    u.Scalar (fun x => f x (u.zero x)) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  let s := fun x (i : Fin (w x + 1)) => if i.1 = 0 then a else f x (u.zero x)
  refine Scalar.congr ((h.pair u.zero_flag).scan s a
    (fun p z => bif p.2 then p.1 else z) (fun _ => rfl) ?_).2 ?_
  · intro x i
    by_cases hi : i.1 = 0
    · have : i = u.zero x := Fin.ext hi
      simpa [s, hi] using congrArg (f x) this.symm
    · rw [show (i.1 == 0) = false by simpa using hi]
      exact (ite_eq_right (Nat.succ_ne_zero i.1)).trans (ite_eq_right hi).symm
  · intro x
    exact ite_eq_right (Nat.ne_zero_of_lt (u.pos x))

theorem Vec.all {f : StringOf w Bool} (h : u.Vec f) :
    u.Scalar (fun x => decide (∀ i, f x i)) := by
  let s := fun x (j : Fin (w x + 1)) => decide (∀ i : Fin (w x), i.1 < j.1 → f x i)
  refine Scalar.congr (h.scan s true (fun a b => a && b) (by simp [s]) ?_).2 ?_
  · intro x i
    apply Bool.eq_iff_iff.mpr
    simp only [s, decide_eq_true_eq, Bool.and_eq_true, Fin.val_succ, Fin.val_castSucc]
    constructor
    · intro h
      exact ⟨h _ (Nat.lt_succ_self _), fun j hj => h j (Nat.lt_succ_of_lt hj)⟩
    · rintro ⟨hi, h⟩ j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | he
      · exact h _ hlt
      · exact (Fin.ext he).symm ▸ hi
  · intro x
    apply Bool.eq_iff_iff.mpr
    simp [s]

end Source

/-! ## Tracks

Encode a width-indexed datum by a string. `Source.Has` says an output
datum is regular via such encoding. We use pointwise product encodings
(i.e., multiple tracks).
-/

structure Track (F : ℕ → Type) where
  Cell : Type
  [fin : Finite Cell]
  cells {n : ℕ} : F n → Fin n → Cell
  inj {n} : 0 < n → Function.Injective (@cells n)

attribute [instance] Track.fin

variable {F G : ℕ → Type}

namespace Track

def rep (A : Type) [Finite A] : Track (fun _ => A) where
  Cell := A
  cells a _ := a
  inj h _ _ e := congrFun e ⟨0, h⟩

def bits : Track BitVec where
  Cell := Bool
  cells a i := a.getLsbD i
  inj _ _ _ e := BitVec.eq_of_getLsbD_eq (fun i hi => congrFun e ⟨i, hi⟩)

def prod (t : Track F) (v : Track G) : Track (fun n => F n × G n) where
  Cell := t.Cell × v.Cell
  cells p i := (t.cells p.1 i, v.cells p.2 i)
  inj h _ _ e :=
    Prod.ext (t.inj h <| funext (fun i => congrArg Prod.fst (congrFun e i)))
      (v.inj h <| funext (fun i => congrArg Prod.snd (congrFun e i)))

def arr (t : Track F) (ι : Type) [Finite ι] : Track (fun n => ι → F n) where
  Cell := ι → t.Cell
  cells f i j := t.cells (f j) i
  inj h _ _ e :=
    funext (fun j => t.inj h <| funext (fun i => congrFun (congrFun e i) j))

end Track

namespace Source

variable {w : α → ℕ} {I X : Type} {u : Source w I X}
variable {t : Track F} {v : Track G} {A : Type}

def Has (u : Source w I X) (t : Track F) (f : ∀ x, F (w x)) : Prop :=
  u.Vec (fun x => t.cells (f x))

variable {f f' : ∀ x, F (w x)} {g : ∀ x, G (w x)}

theorem Has.vec (h : u.Has t f) : u.Vec (fun x => t.cells (f x)) := h

theorem Has.congr (h : u.Has t f) (e : ∀ x, f x = f' x) : u.Has t f' :=
  funext e ▸ h

theorem Scalar.has [Finite A] {y : α → A} (h : u.Scalar y) : u.Has (.rep A) y :=
  h.vec

theorem Has.scalar [Finite A] [Nonempty A] {y : α → A} (h : u.Has (.rep A) y) :
    u.Scalar y :=
  Vec.first (f := fun x _ => y x) h

theorem Has.pair (h : u.Has t f) (k : u.Has v g) :
    u.Has (t.prod v) (fun x => (f x, g x)) :=
  h.vec.pair k.vec

theorem Has.fst {p} (h : u.Has (t.prod v) p) : u.Has t (fun x => (p x).1) :=
  h.vec.map Prod.fst

theorem Has.snd {p} (h : u.Has (t.prod v) p) : u.Has v (fun x => (p x).2) :=
  h.vec.map Prod.snd

theorem Has.pi {ι : Type} [Finite ι] {y : ∀ x, ι → F (w x)}
    (h : ∀ j, u.Has t (fun x => y x j)) :
    u.Has (t.arr ι) y :=
  Vec.pi (f := fun x i j => t.cells (y x j) i) h

theorem Has.get {ι : Type} [Finite ι] {y} (h : u.Has (t.arr ι) y) (j : ι) :
    u.Has t (fun x => y x j) :=
  h.vec.map (fun z => z j)

theorem Has.switch {ι : Type} [Finite ι] {j : α → ι}
    (h : u.Scalar j) {y : ∀ x, ι → F (w x)} (k : ∀ a, u.Has t (fun x => y x a)) :
    u.Has t (fun x => y x (j x)) :=
  (Has.pi k).vec.map₂ h.vec (fun z a => z a)

theorem Has.cond {b : α → Bool} (h : u.Scalar b) (k : u.Has t f) (l : u.Has t f') :
    u.Has t (fun x => bif b x then f x else f' x) :=
  Has.switch (y := fun x c => bif c then f x else f' x) h (by rintro (_ | _); exact l; exact k)

theorem Has.ite {p : α → Prop} [DecidablePred p]
    (h : u.Scalar (fun x => decide (p x))) (k : u.Has t f) (l : u.Has t f') :
    u.Has t (fun x => if p x then f x else f' x) :=
  (Has.cond h k l).congr (fun x => by by_cases e : p x <;> simp [e])

theorem Has.eq (h : u.Has t f) (k : u.Has t f') [∀ x, Decidable (f x = f' x)] :
    u.Scalar (fun x => decide (f x = f' x)) := by
  classical
  refine Scalar.congr (h.vec.map₂ k.vec (fun a b => decide (a = b))).all (fun x => ?_)
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨fun h => t.inj (u.pos x) (funext h), fun h _ => by rw [h]⟩

/-! ### Bit vector operations -/

section
variable {a b : (x : α) → BitVec (w x)}

theorem Has.bits (h : u.Has .bits a) : u.Vec (fun x i => (a x).getLsbD i) := h

theorem Has.low (h : u.Has .bits a) :
    u.Scalar (fun x => (a x).getLsbD 0) :=
  h.bits.first

theorem Has.of_bits (h : u.Vec (fun x i => (a x).getLsbD i)) : u.Has .bits a := h

theorem Has.zero : u.Has .bits (fun _ => 0) :=
  of_bits <| (Vec.const false).congr (fun _ _ => BitVec.getLsbD_zero.symm)

theorem Has.one : u.Has .bits (fun _ => 1) := by
  refine of_bits <| u.zero_flag.congr (fun x i => ?_)
  change (i.val == 0) = (1#(w x)).getLsbD i
  rw [BitVec.getLsbD_one, decide_eq_true (u.pos x), Bool.true_and]
  exact Bool.eq_iff_iff.mpr (by simp)

theorem Has.not (h : u.Has .bits a) : u.Has .bits (fun x => ~~~(a x)) := by
  refine of_bits <| (h.bits.map Bool.not).congr (fun x i => ?_)
  rw [BitVec.getLsbD_not, decide_eq_true i.isLt, Bool.true_and]

theorem Has.and (h : u.Has .bits a) (k : u.Has .bits b) :
    u.Has .bits (fun x => a x &&& b x) :=
  of_bits <| (h.bits.map₂ k.bits Bool.and).congr (fun _ _ => BitVec.getLsbD_and.symm)

theorem Has.xor (h : u.Has .bits a) (k : u.Has .bits b) :
    u.Has .bits (fun x => a x ^^^ b x) :=
  of_bits <| (h.bits.map₂ k.bits Bool.xor).congr (fun _ _ => BitVec.getLsbD_xor.symm)

private theorem Has.carry (h : u.Has .bits a) (k : u.Has .bits b) (c : Bool) :
    u.Vec (fun x i => BitVec.carry i (a x) (b x) c) ∧
    u.Scalar (fun x => BitVec.carry (w x) (a x) (b x) c) :=
  (h.bits.pair k.bits).scan
    (fun x i => BitVec.carry i (a x) (b x) c) c (fun p => Bool.atLeastTwo p.1 p.2)
    (fun _ => BitVec.carry_zero) (fun _ i => BitVec.carry_succ i _ _ _)

theorem Has.ult (h : u.Has .bits a) (k : u.Has .bits b) :
    u.Scalar (fun x => (a x).ult (b x)) :=
  ((h.carry k.not true).2.map Bool.not).congr (fun _ => (BitVec.ult_eq_not_carry ..).symm)

theorem Has.add (h : u.Has .bits a) (k : u.Has .bits b) :
    u.Has .bits (fun x => a x + b x) :=
  of_bits <|
    (h.bits.map₂ (k.bits.map₂ (h.carry k false).1 Bool.xor) Bool.xor).congr
      (fun _ i => (BitVec.getLsbD_add i.isLt ..).symm)

theorem Has.sub (h : u.Has .bits a) (k : u.Has .bits b) :
    u.Has .bits (fun x => a x - b x) :=
  (h.add (k.not.add .one)).congr (fun x => by
    rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
    rfl)

theorem Has.ofNat (n : ℕ) : u.Has .bits (fun _ => BitVec.ofNat _ n) := by
  induction n with
  | zero => exact .zero
  | succ n ih => exact (ih.add .one).congr (fun _ => (BitVec.ofNat_add ..).symm)

theorem Has.shr (h : u.Has .bits a) :
    u.Has .bits (fun x => a x >>> (1 : ℕ)) := by
  refine of_bits <|
    (h.bits.scanRight (fun x i => (a x).getLsbD i) false (fun c _ => c)
      ?_ (fun _ _ => rfl)).congr (fun x i => ?_)
  · simp
  · rw [BitVec.getLsbD_ushiftRight, Fin.val_succ, Nat.add_comm]

end
end Source
end OAI.MathematicalPhysics.NewtonianGravity.Three.CB
