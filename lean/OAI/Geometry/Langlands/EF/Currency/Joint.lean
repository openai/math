module

public import OAI.Geometry.Langlands.EF.Currency.Pattern
import OAI.Geometry.Langlands.EF.DSLClosure
import OAI.Geometry.Langlands.EF.FS.FastSum
import OAI.Geometry.Langlands.EF.Currency.Soft

/-!
# Gluing local gates through currency wires

First substitutions in parallel indexed by I. Their supply
wires split into coin wires E and filler F. Then a second
substitution replaces those coins, giving wires G.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Currency

open Template

namespace Joint

variable {I S V D E F G : Type}

/-- Replicated ports placed on common vertices. -/
def ports (f : I → S → V) (p : D → Bool → S) (i : I × D) (b : Bool) : V :=
  f i.1 (p i.2 b)

def copies (I : Type) (x : D → ℕ) (i : I × D) : ℕ := x i.2

def coins (I : Type) (y : E ⊕ F → ℕ) : I × E → ℕ := copies I (fun e => y (.inl e))

/-- Inner edges: first fillers, and loops used to join the
two substitutions at coin endpoints. -/
abbrev Inner (I E F : Type) := I × F ⊕ (I × E) × Bool

/-- Combined supply wires. -/
abbrev Outer (I E F G : Type) := Inner I E F ⊕ G

def innerSize (I : Type) (y : E ⊕ F → ℕ) : Inner I E F → ℕ
  | .inl i => y (.inr i.2)
  | .inr z => coins I y z.1

def size (I : Type) (y : E ⊕ F → ℕ) (z : G → ℕ) : Outer I E F G → ℕ :=
  Sum.elim (innerSize I y) z

def via (f : I → S → V) (q : E ⊕ F → Bool → S) : I × E → Bool → V :=
  ports f (fun e => q (.inl e))

def ends (f : I → S → V) (q : E ⊕ F → Bool → S) (r : G → Bool → V) :
    Outer I E F G → Bool → V
  | .inl (.inl i), b => f i.1 (q (.inr i.2) b)
  | .inl (.inr a), _ => via f q a.1 a.2
  | .inr e, b => r e b

variable {f : I → S → V} {p : D → Bool → S}
    {q : E ⊕ F → Bool → S} {r : G → Bool → V}
    {x : D → ℕ} {y : E ⊕ F → ℕ} {z : G → ℕ}
    (g : I → Gates p q x y) (h : Gates (via f q) r (coins I y) z)

/- Wire readers -/

def arc (u : Pegs (copies I x)) (i : I) : Pegs x :=
  fun d => u (i,d)

def inside (w : Pegs (size I y z)) : Pegs (innerSize I y) :=
  fun e => w (.inl e)

def outside (w : Pegs (size I y z)) : Pegs z := fun e => w (.inr e)

def first (w : Pegs (innerSize I y)) (i : I) : Pegs y
  | .inl e, b => w (.inr ((i,e),b)) false
  | .inr e, b => w (.inl (i,e)) b

def second (w : Pegs (innerSize I y)) : Pegs (coins I y) :=
  fun i b => w (.inr (i,b)) true

private lemma prod_le_one {A : Type} [Finite A] {f : A → ℤ} (bound : ∀ i, |f i| ≤ 1) :
    |∏ᶠ i, f i| ≤ 1 := by
  rw [FS.abs_prod]
  exact (FS.prod_le (fun _ => abs_nonneg _) bound).trans (by simp)

variable [Finite I] [Finite S]

open Classical in
def join : Gates (ports f p) (ends f q r) (copies I x) (size I y z) where
  table v u w :=
    (∏ᶠ i : I × S, if v = f i.1 i.2 then
        (g i.1).table i.2 (arc u i.1) (first (inside w) i.1)
      else 1) *
    h.table v (second (inside w)) (outside w)
  bound v u w := by
    rw [abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) _).trans (h.bound ..)
    apply prod_le_one
    intro i
    split
    · exact Gates.bound ..
    · simp
  agree := by
    intro v u u' w w' hu hw
    refine congrArg₂ _ (finprod_congr ?_) ?_
    · intro i
      split
      · rename_i eq
        subst v
        apply Gates.agree
        · intro d b hd
          exact hu (i.1,d) b (congrArg _ hd)
        · rintro (e|e) b he
          · exact hw (.inl (.inr ((i.1,e),b))) false (congrArg _ he)
          · exact hw (.inl (.inl (i.1,e))) b (congrArg _ he)
      · rfl
    · exact h.agree
        (fun i b hv => hw (.inl (.inr (i,b))) true hv)
        (fun e b hv => hw (.inr e) b hv)

variable [Finite V]

/-- If combined value is nonzero somewhere, all individual
tables are also nonzero somewhere. -/
lemma live {u} (hn : (join g h).value u ≠ 0) :
    (∀ i s, ∃ a b, (g i).table s a b ≠ 0) ∧
    ∀ v, ∃ a b, h.table v a b ≠ 0 := by
  classical
  obtain ⟨w, hw⟩ := FS.exists_ne_of_sum_ne hn
  have hh := FS.ne_of_prod_ne hw
  simp only [join, mul_ne_zero_iff] at hh
  refine ⟨fun i s => ?_, fun v => ⟨_, _, (hh v).2⟩⟩
  have e := FS.ne_of_prod_ne (hh (f i s)).1 (i,s)
  simp only [↓reduceIte] at e
  exact ⟨_, _, e⟩

variable (u : Pegs (copies I x))

private def coeff (w : Pegs (innerSize I y)) : ℤ :=
  ∏ᶠ i : I × S, (g i.1).table i.2 (arc u i.1) (first w i.1)

private theorem prod_eq (w) :
    (∏ᶠ v, (join g h).table v u w) =
      coeff g u (inside w) *
      ∏ᶠ v, h.table v (second (inside w)) (outside w) := by
  classical
  simp only [join, FS.prod_mul]
  rw [FS.prod_comm]
  refine congrArg₂ _ (finprod_congr fun i => ?_) rfl
  exact FS.prod_delta (fun _ => _) _

variable [Finite E] [Finite F] [Finite G]

private theorem value :
    (join g h).value u =
      ∑ᶠ w, coeff g u (paired w) * h.value (second (paired w)) := by
  let e : Strings (size I y z) ≃ (Strings (innerSize I y) × Strings z) := {
    toFun w := (fun i => w (.inl i), fun i => w (.inr i))
    invFun := fun t => Sum.rec t.1 t.2
    left_inv _ := funext (by rintro (_|_) <;> rfl)
    right_inv _ := rfl
  }
  simp only [Gates.value, prod_eq, FS.mul_sum]
  rw [← finsum_comp_equiv e.symm, FS.sum_prod_type]
  rfl

private def up (a : I → Strings y) : Strings (innerSize I y)
  | .inl i => a i.1 (.inr i.2)
  | .inr t => a t.1.1 (.inl t.1.2)

private def down (w : Strings (innerSize I y)) (i : I) : Strings y :=
  fun e => first (paired w) i e false

private theorem output :
    ∏ᶠ i, (g i).value (arc u i) =
      ∑ᶠ w, coeff g u (paired w) * wireId (second (paired w)) := by
  simp only [Gates.value, FS.prod_sum]
  let lhs (a : I → Strings y) :=
    ∏ᶠ i, ∏ᶠ s, (g i).table s (arc u i) (paired (a i))
  let rhs w := coeff g u (paired w) * wireId (second (paired w))
  have eq a : lhs a = rhs (up a) := by
    have t i : first (paired (up a)) i = paired (a i) := by
      funext e b
      cases e <;> rfl
    have one : wireId (second (paired (up a))) = 1 := ite_eq_left (fun _ => rfl)
    unfold lhs rhs
    rw [one, mul_one, coeff, FS.prod_prod_type]
    simp_rw [t]
  change ∑ᶠ a, lhs a = ∑ᶠ w, rhs w
  refine FS.sum_bij_inv (fun a _ => up a) (fun w _ => down w)
    (fun a _ => ⟨eq a, fun _ => funext fun _ => funext ?_⟩) ?_
  · rintro (_|_) <;> rfl
  intro w hw
  have right : up (down w) = w := by
    have hn := right_ne_zero_of_mul hw
    unfold wireId at hn
    split at hn
    · rename_i hp
      funext e
      rcases e with _|⟨i, _|_⟩
      · rfl
      · rfl
      · exact hp i
    · contradiction
  exact ⟨by rw [eq, right]; exact hw, right⟩

/-- Substitute second gates into first with two-bar identity
(general amplitudes and collection happen elsewhere). -/
theorem substitute {A : Type} [Finite A] {b : A → Obar.Pair} {t : A → G → ℕ}
    (l : ∀ a, Gates (via f q) r (coins I y) (t a))
    (id : ∀ w, Soft b (wireId w) (fun a => (l a).value w)) :
    Soft b (∏ᶠ i, (g i).value (arc u i)) (fun a => (join g (l a)).value u) := by
  rw [output]
  simp only [value]
  exact Soft.sum fun _ => (id _).scale _

variable [Finite D] {α : Type} [Bits α] {vol : ℕ}

/-- TV bound per gate with an extra parameter leg. -/
def Small {p : D → Bool → V} {q : E → Bool → V} {y : E → ℕ}
    (vol : ℕ) (a : α → Gates p q x y) : Prop :=
  ∀ v, TV vol (fun t : α × Pegs x × Pegs y => (a t.1).table v t.2.1 t.2.2)

omit [Finite V] in
lemma Small.run {p : D → Bool → V} {q : E → Bool → V} {y : E → ℕ}
    {a : α → Gates p q x y} (h : Small vol a)
    {β : Type} [Bits β] {param : β → α} {u : β → Pegs x} {w : β → Pegs y}
    (v : V) (hp : Rewire param) (hu : Rewire u) (hw : Rewire w) :
    TV vol (fun t => (a (param t)).table v (u t) (w t)) :=
  (h v).rewire (hp.pair (hu.pair hw))

private lemma read_peg {y : E → ℕ} {w : α → Pegs y} (h : Rewire w) (e : E) (b : Bool) :
    Rewire (fun t => w t e b) :=
  (Rewire.eval b).comp ((Rewire.eval e).comp h)

private lemma tv_prod {t : I → α → ℤ} (h : ∀ i, TV vol (t i)) :
    TV (Nat.card I * vol) (fun a => ∏ᶠ i, t i a) := by
  simpa only [FS.sum_const, smul_eq_mul] using TV.finprod h

omit [Finite V] in
theorem small_join
    {firstGates : I → α → Gates p q x y}
    {secondGates : α → Gates (via f q) r (coins I y) z}
    (hg : ∀ i, Small vol (firstGates i)) (hh : Small vol secondGates) :
    Small ((Nat.card (I × S) + 1) * vol)
      (fun t => join (fun i => firstGates i t) (secondGates t)) := by
  classical
  intro v
  let M := α × Pegs (copies I x) × Pegs (size I y z)
  have ru : Rewire (fun t : M => t.2.1) := Rewire.fst.comp .snd
  have rw' : Rewire (fun t : M => t.2.2) := Rewire.snd.comp .snd
  rw [add_mul, one_mul]
  simp only [join]
  refine TV.mul (tv_prod ?_) ?_
  · intro i
    by_cases e : v = f i.1 i.2
    · simp only [ite_eq_left e]
      refine (hg i.1).run i.2 .fst ?_ ?_
      · exact .pi fun d => .pi fun b => read_peg ru (i.1,d) b
      · refine .pi fun k => .pi fun b => ?_
        cases k with
        | inl k => exact read_peg rw' (.inl (.inr ((i.1,k),b))) false
        | inr k => exact read_peg rw' (.inl (.inl (i.1,k))) b
    · simp only [ite_eq_right e]
      exact TV.one.mono (Nat.zero_le _)
  · refine hh.run v .fst ?_ ?_
    · exact .pi fun i => .pi fun b => read_peg rw' (.inl (.inr (i,b))) true
    · exact .pi fun k => .pi fun b => read_peg rw' (.inr k) b

end Joint

end OAI.Geometry.Langlands.EF.Currency
