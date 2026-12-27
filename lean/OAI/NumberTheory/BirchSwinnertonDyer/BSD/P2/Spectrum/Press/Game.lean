module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Press.Engine

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

namespace Press

open Gauss
open scoped Classical

universe u v
variable {d L : Type} [Fintype d] [Fintype L]
variable {R : Type v} [Ring R] [Algebra ℚ R] {pos : L → Point d}


open Real (exp log)
open Fintype (card)

structure Game (L : Type) (R : Type v) where
  D : L → Type v
  entry : (∀ l, D l) → R
  score : (∀ l, D l) → ℝ

namespace Game

variable (g : Game L R)

abbrev Profile := ∀ l, g.D l

/-- Choices per leg for each copy, indexed by a grid axis at that leg. -/
abbrev Sel (I : Type) (A : Grid L) := ∀ l, A l → I → g.D l

variable {I : Type} {A : Grid L}

abbrev profile (s : g.Sel I A) (x : A.ix) (i : I) : g.Profile :=
  fun l => s l (x l) i

def table {p : SVal d} {K} (w : Power R pos p K I) (s : g.Sel I A)
    (x : A.ix) : w.G := w.π (fun i => g.entry (g.profile s x i))

def val {p : SVal d} {K} (w : Power R pos p K I) (s : g.Sel I A) : ℝ :=
  w.val A (g.table w s)

def Earn [Fintype I] (s : g.Sel I A) (b : ℝ) : Prop :=
  ∀ x, b ≤ ∑ i, g.score (g.profile s x i)

/-- Upper bound on log-pressure: normalized log-value plus score, per copy,
may not exceed `p`. -/
def Cap (E : Engine R pos) (p : ℝ) : Prop :=
  ∀ ⦃I : Type⦄ [Fintype I] [Nonempty I] {w : E.Wt I}, E.ok w →
    ∀ {A} (s : g.Sel I A) {b}, g.Earn s b →
      g.val w s ≤ exp (card I * p - b)

variable {g}
variable {E : Engine R pos} {p q : ℝ}

/-- It will suffice to prove bounds on positive selectors. -/
theorem cap_pos (h :
    ∀ ⦃I : Type⦄ [Fintype I] [Nonempty I] {w : E.Wt I}, E.ok w →
      ∀ {A} (s : g.Sel I A) {b}, g.Earn s b → 0 < g.val w s →
        g.val w s ≤ exp (card I * p - b)) :
    g.Cap E p := by
  intro I _ _ w hw A s b he
  rcases le_or_gt (g.val w s) 0 with h0|h0
  · exact h0.trans (Real.exp_pos _).le
  · exact h hw s he h0

theorem Cap.mono (h : g.Cap E p) (hp : p ≤ q) : g.Cap E q := by
  intro I _ _ w hw A s b he
  exact (h hw s he).trans (Real.exp_le_exp.mpr (by gcongr))

theorem le_exp_iff [Fintype I] [Nonempty I] {x b : ℝ} (hx : 0 < x) :
    x ≤ exp (card I * p - b) ↔ (log x + b) / card I ≤ p := by
  have := Fintype.card_pos (α := I)
  rw [← Real.log_le_iff_le_exp hx, div_le_iff₀ (by positivity), mul_comm, le_sub_iff_add_le]

/-- One play giving the identity with zero score. -/
def Seed (g : Game L R) : Prop :=
  ∃ x, g.entry x = 1 ∧ g.score x = 0

theorem Cap.nonneg (h : g.Cap E p) (hx : g.Seed) : 0 ≤ p := by
  obtain ⟨x, h1, h0⟩ := hx
  obtain ⟨w, hw⟩ := E.unit
  let A : Grid L := fun _ => slot Unit
  let s : g.Sel Unit A := fun l _ _ => x l
  have he : g.Earn s 0 := fun _ => by change 0 ≤ ∑ _ : Unit, g.score x; simp [h0]
  have eq : g.table w s = fun _ => (1 : ℚ) • (1 : w.G) := by
    ext
    change w.π (fun _ => g.entry x) = _
    rw [h1, w.π_one, one_smul]
  have v := h hw s he
  have : Nonempty A.ix := ⟨fun _ => ()⟩
  rw [val, eq, w.scalar A (fun _ => 1), E.geom.toScalar.one] at v
  simpa using v

omit [Fintype d] in
theorem exists_ne_zero {pp : SVal d} {K} {w : Power R pos pp K I} {s : g.Sel I A}
    (h : 0 < g.val w s) : ∃ x, g.table w s x ≠ 0 := by
  by_contra! hn
  have : g.table w s = 0 := funext hn
  rw [val, this, w.zero] at h
  exact h.false

/-- The most basic comparison. -/
theorem cap_map {h : Game L R} (hh : h.Cap E p) (f : ∀ l, g.D l → h.D l)
    (hmap : ∀ x, g.entry x = h.entry (fun l => f l (x l)) ∧
      g.score x ≤ h.score (fun l => f l (x l))) :
    g.Cap E p := by
  intro I _ _ w hw A s b he
  let t : h.Sel I A := fun l x i => f l (s l x i)
  have eq : g.table w s = h.table w t := by
    ext x
    exact congrArg w.π (funext fun i => (hmap _).1)
  rw [val, eq]
  exact hh hw t fun x => (he x).trans (Finset.sum_le_sum fun i _ => (hmap _).2)

/-! ## Amplification -/

variable (g)

def join {J : Type} {B : Grid L} (s : g.Sel I A) (t : g.Sel J B) :
    g.Sel (I ⊕ J) (A.pair B) :=
  fun l x => Sum.elim (s l x.1) (t l x.2)

variable {g}

omit [Fintype L] [Ring R] [Algebra ℚ R] in
theorem Earn.join [Fintype I] {s : g.Sel I A} {b} (hs : g.Earn s b)
    {J : Type} [Fintype J] {B : Grid L} {t : g.Sel J B} {c} (ht : g.Earn t c) :
    g.Earn (g.join s t) (b + c) := by
  intro x
  rw [Fintype.sum_sum_type]
  exact add_le_add (hs (Grid.fst x)) (ht (Grid.snd x))

omit [Fintype d] in
theorem concat {J : Type} {B : Grid L} {pp : SVal d} {K}
    {w : Power R pos pp K I} {v : Power R pos pp K J} {u}
    (hv : w.Concat v u) (s : g.Sel I A) (t : g.Sel J B) :
    g.val u (g.join s t) = g.val w s * g.val v t := by
  refine Eq.trans ?_ (hv A B
    (fun x i => g.entry (g.profile s x i)) (fun y j => g.entry (g.profile t y j)))
  unfold val Power.eval
  apply congrArg
  funext x
  unfold table
  apply congrArg
  funext i
  cases i <;> rfl

theorem amplify [Fintype I] [Nonempty I] {w : E.Wt I} (hw : E.ok w) {s : g.Sel I A}
    {b} (he : g.Earn s b) (n : ℕ) (hn : 0 < n) :
    ∃ (J : Type) (_ : Fintype J) (v : E.Wt J) (B : Grid L) (t : g.Sel J B),
      Nonempty J ∧ card J = n * card I ∧ E.ok v ∧
      g.Earn t (n * b) ∧ g.val v t = g.val w s ^ n ∧
      (∀ l x j, ∃ y i, t l x j = s l y i) := by
  induction n, hn using Nat.le_induction with
  | base =>
      exact ⟨I, inferInstance, w, A, s, inferInstance, (one_mul _).symm, hw, by simpa,
        by rw [pow_one], fun l x i => ⟨x,i,rfl⟩⟩
  | succ n _ ih =>
      obtain ⟨J, _, v, B, t, _, hc, hv, ht, eq, hsub⟩ := ih
      obtain ⟨u, hu, h⟩ := E.concat v w hv hw
      refine ⟨_, inferInstance, u, _, g.join t s, inferInstance,
        by rw [Fintype.card_sum, hc, Nat.succ_mul], hu, ?_, ?_, ?_⟩
      · rw [Nat.cast_succ, add_mul, one_mul]; exact ht.join he
      · rw [concat h, eq, pow_succ]
      · rintro l x (j|i)
        · exact hsub l x.1 j
        · exact ⟨x.2,i,rfl⟩

end Game
end Press
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
