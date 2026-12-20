module

public import OAI.NumberTheory.EllipticRank.Geo.Solo
public import OAI.NumberTheory.EllipticRank.Geo.Parade

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

open Rise
namespace Step
variable (f : Step p)

variable (σ : Design p)

/-- Bare gate (solo with zero phases). -/
def bare := (f.solo 0).table f

private theorem passes_bare {b x v z} (h : f.Passes σ b x v z) : f.bare z x v = 1 := by
  obtain ⟨u,rfl,i,j⟩ := h.address
  let y : Flash p := (b,⟨f,u⟩)
  have a := f.across h.left.2 h.right.2 h.shared
  have w : Recipe.Path f x y z :=
    ⟨rfl,⟨h.left.1,h.left.2.1.1⟩,⟨h.right.1,h.right.2.1.1⟩,a.1⟩
  have jump : (f.solo 0).jump f x y z = some 0 :=
    ite_eq_left (show y.step = f ∧ f.a.read x.tape = y.col ∧ f.a.read z.tape = y.row from ⟨rfl,i,j⟩)
  change (f.solo 0).table f z x (.inr y) = 1
  rw [w.table,jump,show x.ph = z.ph from a.2]
  simp

private theorem bare_passes {z x : Slot p} {v} (hx : Seat (f.testX σ) x)
    (hz : Seat (f.testZ σ) z) (ne : f.bare z x v ≠ 0) :
    ∃ b, f.Passes σ b x v z := by
  obtain ⟨y,rfl,k,a,jump,phase⟩ := Recipe.edge ne
  unfold Recipe.jump solo at jump
  split at jump <;> try contradiction
  rename_i h
  obtain ⟨e,i,j⟩ := h
  have : a = 0 := (Option.some.inj jump).symm
  subst a f
  rw [spin_zero] at phase
  exact ⟨_,⟨k.src.1,hx.2⟩,⟨k.dst.1,hz.2⟩,
    (y.step.strand_eq k.src.2 k.dst.2).mpr ⟨k.wipe,phase.symm⟩,
    y.pitch,rfl,i,j⟩

/-- Criterion for a corner agreeing with a ready gate on test inputs,
witnessed as follows: restriction between test masks equals the padded
parade gate restricted at input (as gates, no representation yet). Thus `test_ready` will give
injectivity of bare on the test input. -/
theorem test_gate :
    ∃ g Q, Ready p.e p.stock p.L⁻¹ g ∧
      onGate Q f.bare (Seat (f.testX σ)) = p.stock.pre g (diag (Seat (f.testX σ))) := by
  refine ⟨_,Seat (f.testZ σ),(f.parade σ).ready,?_⟩
  funext z x v
  rw [onGate_eval,diag.pre]
  by_cases hx : Seat (f.testX σ) x
  · rw [ite_eq_left hx,(f.parade σ).seat_table hx,Piece.table]
    by_cases h : (f.parade σ).star.edge x v z
    · rw [ite_eq_left h]
      obtain ⟨b,pas⟩ : ∃ b, f.Passes σ b x v z := h
      rw [ite_eq_left (And.intro hx (show Seat (f.testZ σ) z from
        ⟨pas.right.1.false,pas.right.2⟩))]
      exact f.passes_bare σ pas
    rw [ite_eq_right h]
    split
    · rename_i hz
      by_contra e
      exact h (f.bare_passes σ hx hz.2 e)
    rfl
  simp [hx]

def ok : Mask p :=
  fun x => f.r.Good f.suite (f.pass x.tape) (x.loc 1)

/-- Retention mask. -/
def theta (d : Fin p.tests) : Mask p :=
  fun x => f.r.keepX (f.suite d) (f.pass x.tape) (x.loc 1)

def scan (d : Fin p.tests) (m : ℕ) (x : Node p) :=
  f.r.scan (f.suite d) m (f.pass x.tape) (x.loc 1)

theorem focus_theta (d) :
    focus (Seat f.input) (f.theta d) = Seat (f.testX (f.suite d)) := by
  funext x; exact propext and_assoc

theorem focus_not_ok :
    focus (Seat f.input) (fun x => ¬ f.ok x) = Seat (f.lost f.suite) := by
  funext x; exact propext and_assoc

theorem coverage (x) (h : f.ok x) :
    f.r.beta ≤ (Nat.card {d // f.theta d x} : ℝ)/Nat.card (Fin p.tests) := by
  have g : f.r.beta ≤ freq (fun d => f.theta d x) := h.2.2
  rw [freq,Fintype.expect_eq_sum_div_card,sum_yn_card] at g
  rwa [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]

theorem start (d x y) : f.scan d 0 x = f.scan d 0 y := f.r.scan_start ..

theorem next (d) (i : Fin p.e.d) {x y} (hx : f.ok x) (hy : f.ok y)
    (e : f.scan d i x = f.scan d i y)
    (h : |f.posX x i - f.posX y i| ≤ p.precision⁻¹) :
    f.scan d (i.val+1) x = f.scan d (i.val+1) y := f.r.scan_next hx hy e h

theorem final {d x} : f.theta d x ↔ f.scan d p.e.d x ≠ none := f.r.scan_final

end Step
end OAI.NumberTheory.EllipticRank.Geo
