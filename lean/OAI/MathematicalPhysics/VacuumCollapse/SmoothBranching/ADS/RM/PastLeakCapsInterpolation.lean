module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughWidth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.ReflectDecay

/-!
# Width interpolation

The width estimates have a single amplitude cost through all
*standard* orders. For Hermitian generators on a test domain, this
is a useful way to automatically get precision estimates: if a
desired precision is missed by a power of the big parameter,
Cauchy–Schwarz amplifies the discrepancy with every doubling of
the word length. See `Width.restore`.

Also some elementary calculus of words and widths.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

public section

open Ultra Micro

variable {I : Type} {α : Type*} {D : Hy (CField I) → Prop}
variable {G : Hy (α → COp I I)} {x : Hy (CField I)}
variable {b : Budget} {A B H : Hy ℝ}

theorem Width.letter (hw : Width b A G x) (a : α) :
    OBall b 1 (G a x) A := by
  simpa using hw [a]

theorem Width.weave (hw : Width b A G x)
    (d : TestDom D) (h : ∀ a, Ready D D (G a)) (hx : D x) (m : List α) :
    Width b A G (wordsOp (m.map G) x) :=
  fun l => (hw (l ++ m)).congr (wordsOp_append_ap d h l m hx)

theorem Width.next_letter (hw : Width b A G x)
    (h : ∀ a, Ready D D (G a)) (hx : D x) (a : α) :
    Width b A G (G a x) := by
  simpa using hw.weave (h a).left h hx [a]

theorem wordsOp_dag (d : TestDom D)
    (h : ∀ a, Ready D D (G a)) (hd : ∀ a, Ev ((G a)† = G a)) (l : List α) :
    Ev ((wordsOp (l.map G))† = wordsOp (l.reverse.map G)) := by
  induction l with
  | nil => exact .of_forall (by simp)
  | cons a l ih =>
    filter_upwards [ih, hd a, wordsOp_append d h l.reverse [a]] with _ hl ha happ
    rw [List.map_cons, wordsOp_cons, MatOp.dag_mul, hl, ha, List.reverse_cons, happ]
    simp

/-- Restore precision costs for all words if the family is known to have
a polynomial amplitude bound. -/
theorem Width.restore (hw : Width (Budget.subpow 0 H) A G x)
    (d : TestDom D) (h : ∀ a, Ready D D (G a)) (hd : ∀ a, Ev ((G a)† = G a)) (hx : D x)
    (ha : A ≲[.poly 0 H] 1) (ax : OBall (.subpow 0 H) 1 x B) (hb : 1 ≲[.poly 0 H] B) :
    Width (Budget.subpow 0 H) B G x := by
  intro l
  refine RBall.iff.mpr ⟨(hw l).fits, ?_⟩
  refine Budget.restore_amp _ hb ha (fun l => (hw l).norm) (fun m => ⟨m.reverse ++ m, ?_⟩) l
  have hm := ready_wordsOp d h m
  refine Budget.Bound.trans ?_ (ax.norm.mul .rfl)
  refine .of_le (.of_forall (sq_nonneg _)) ?_
  filter_upwards [wordsOp_dag d h hd m, wordsOp_append_ap d h m.reverse m hx,
    hm.law hx (hm.ap hx), ax.fits, (hw m).fits, (hw (m.reverse ++ m)).fits] with
    _ he happ hlaw hx hy hz
  have ineq := hx.self.pair_le_one hz.self
  rw [happ, ← he, ← hlaw, hy.pair_self, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)] at ineq
  rwa [happ, ← he]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
