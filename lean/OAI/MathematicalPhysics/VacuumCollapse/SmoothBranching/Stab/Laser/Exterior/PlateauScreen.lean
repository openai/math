module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Scale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Plateau.Plateau

/-!
# Saturation of screen bounds
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Topology Ultra
open scoped ContDiff
open scoped FastInstances

def WideBudget (b : Budget) : Prop :=
  Plateau (fun x : Hy (ℝ × ℝ) => x.1 ≲[b] x.2)

theorem wide_sub (w : Scale) : WideBudget w.sub := by
  refine ⟨fun n x => |x.1| ≤ w.K ^ (1 / (n+1 : ℝ)) * |x.2|, fun x => ?_⟩
  refine w.sub_iff.trans ?_
  refine ⟨fun h n => h _ (by positivity), ?_⟩
  intro h ε he
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
  filter_upwards [h n, w.huge.one_lt] with i g hk
  exact g.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hk.le hn.le) (abs_nonneg _))

theorem wide_slim (w : Scale) : WideBudget w.slim :=
  wide_sub ⟨w.L, w.L_huge⟩

namespace WideBudget

variable {b : Budget}

theorem pair (h : WideBudget b) {X : Type*} (f g : Hy (X → ℝ)) :
    Plateau (fun x : Hy X => f x ≲[b] g x) :=
  Plateau.pull h (fun x => (f x, g x))

theorem absorb (h : WideBudget b) (c : ℕ → Hy ℝ) (hc : ∀ i, c i ≲[b] 1) :
    ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (1 ≤ C) ∧ ∀ i, Ev (|c i| ≤ C) := by
  let p : ℕ → Hy ℝ → Prop :=
    fun i C => C ≲[b] 1 ∧ Ev (1 ≤ C ∧ |c i| ≤ C)
  have pl : ∀ i, Plateau (p i) :=
    fun i => (h.pair id (fun _ => 1)).and (.ev (fun x => 1 ≤ x ∧ |c i| ≤ x))
  suffices g : ∀ n, ∃ x : Hy ℝ, ∀ i ≤ n, p i x by
    obtain ⟨x, hx⟩ := Plateau.diag pl g
    exact ⟨x, (hx 0).1, (hx 0).2.mono (fun h => h.1), fun i => (hx i).2.mono fun h => h.2⟩
  intro n
  induction n with
  | zero =>
    refine ⟨1 + |c 0|, fun i hi => ?_⟩
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    refine ⟨.add .rfl (hc _).abs, .of_forall ?_⟩
    exact ⟨le_add_of_nonneg_right (abs_nonneg _), le_add_of_nonneg_left zero_le_one⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨xb, xe⟩ := hx n le_rfl
    refine ⟨x + |c (n+1)|, fun i hi => ⟨xb.add (hc _).abs, ?_⟩⟩
    rcases hi.eq_or_lt with rfl | hi
    · exact xe.mono fun q =>
        ⟨q.1.trans (le_add_of_nonneg_right (abs_nonneg _)),
         le_add_of_nonneg_left (zero_le_one.trans q.1)⟩
    · exact (hx i (Nat.lt_succ_iff.mp hi)).2.mono fun q =>
        ⟨q.1.trans (le_add_of_nonneg_right (abs_nonneg _)),
         q.2.trans (le_add_of_nonneg_right (abs_nonneg _))⟩

theorem loose (h : WideBudget b) : Screen.Loose b := by
  intro I _ c hc
  cases isEmpty_or_nonempty I
  · exact ⟨1, .rfl, .of_forall le_rfl, fun i => isEmptyElim i⟩
  obtain ⟨f, sf⟩ := exists_surjective_nat I
  obtain ⟨C, cb, cp, cs⟩ := h.absorb (fun i => c (f i)) (fun _ => hc _)
  refine ⟨C, cb, cp, fun i => ?_⟩
  obtain ⟨i, rfl⟩ := sf i
  exact .of_abs_le ((cs i).mono fun h => h.trans (le_abs_self _))

variable {Y X E : Type}
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem jet (h : WideBudget b) (a : Hy (X → ℝ)) (f : Hy (X → Y → E)) (y : Hy (X → Y)) :
    Plateau (fun x : Hy X => AllJetAt b (a x) (f x) (y x)) := by
  unfold AllJetAt
  apply Plateau.countable
  intro n
  refine Plateau.congr ((Plateau.ev (fun x => ContDiffAt ℝ n (f x) (y x))).and
    (h.pair (fun x => jnorm n (f x) (y x)) a)) ?_
  intro x
  exact ⟨fun q => ⟨q.1, q.2⟩, fun q => ⟨q.cd, q.bound⟩⟩

theorem tests (h : WideBudget b) (W : Hy (Window X Y)) (A : Hy ℝ) :
    Plateau (fun f : Hy (X → E) => Tests W b A f) := by
  unfold Tests
  apply Plateau.all
  refine Plateau.imp ((Plateau.ev fun z : (X → E) × Zoom X Y => ¬ z.2 ∈ W).congr
    fun _ => ev_not) ?_
  exact h.jet (X := (X → E) × Zoom X Y)
    (fun z => A * z.2.wt) (fun z y => z.1 (z.2.see y)) (fun z => z.2.atPt)

end WideBudget

namespace Screen.Valid

variable {P R : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [AddCommGroup R] [Module ℝ R]
variable {G : Screen R} {b : Budget}

theorem plateau_family (v : G.Valid) (h : WideBudget b) (A : Hy ℝ) (U : Hy (Set P)) :
    Plateau (G.family b A U) := by
  induction v with
  | @window X Y E _ _ _ _ W =>
    exact ((h.tests (Window.joint W U) A (E := E)).pull Function.uncurry).congr
      (fun _ => tests_joint)
  | @each _ _ _ t _ =>
    apply Plateau.countable
    intro n
    exact Plateau.ev (fun f : P → _ => ∀ p ∈ U, t n (f p))
  | @require _ _ _ t _ =>
    exact Plateau.ev (fun f : P → _ => ∀ p ∈ U, t (f p))
  | @pull _ _ _ _ _ _ _ L _ _ ih =>
    exact ih.pull (fun (f : P → _) p => L (f p))
  | and _ _ ih ih' => exact ih.and ih'
  | all _ ih => exact Plateau.countable ih

theorem fplateau (v : G.Valid) (h : WideBudget b) (A : Hy ℝ) (U : Hy (Set P)) :
    Plateau (G.FamilyOk b A U) :=
  ((v.plateau_family h A U).and (.ev (G.stdFamily U))).congr
    (fun _ => ⟨fun q => ⟨q.1, q.2⟩, fun q => ⟨q.hi, q.lo⟩⟩)

theorem plateau (v : G.Valid) (h : WideBudget b) (A : Hy ℝ) :
    Plateau (G.Ok b A) :=
  ((v.fplateau h A (P := ℝ) Set.univ).pull (fun r _ => r)).congr
    (fun _ => ⟨fun q => v.slice q (p := 0) (.of_forall trivial), fun q => v.family q⟩)

end Screen.Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior
