module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Trip
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Parse

/-! # Checking the passenger equations -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry
open Spike ED Poles ArithmeticGeometry.Langlands.Script Compiler
open scoped Scalar

variable {P V : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
  {n : ℕ}

open Spec.Word

variable {C : Ac.{0}} [Abel C] [Scalar C] [Division] [TorsionData]
  [AddCommGroup V] {b : Board C (Fin n) P V} {D : Desk b}
  {s : Setup P V} {m : Motor D s.h n}
variable {d : Ruler} {r : Token P V → Stencil (Fin n) D.R}

section
omit [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P] [AddCommGroup V]

private theorem y_drive (e : Bool ↪ ℕ) (a : Block P V) (j) :
    (drive e a j).y := by
  rcases a with ⟨_,_,_,_|_⟩ <;> exact trivial

theorem champ_y {e c} {q : Doc P V} (hq : ChampEq e c q) : ∀ t ∈ q.vars, t.y := by
  cases hq with
  | inverse => simp [vars_diff, Token.y]
  | linear =>
    intro t ht
    simp only [mem_vars_bilinear, mem_listOf] at ht
    rcases ht with ⟨_, ⟨_,rfl⟩, rfl|rfl⟩ <;> trivial
  | block =>
    simp [vars_bilinear, y_drive]
    exact ⟨trivial,trivial,trivial⟩

private theorem champ_guard {e c} {q : Doc P V} (hq : ChampEq e c q)
    (hl : ∀ t ∈ q.vars, t.level ≤ n) : ∀ i, e i < n := by
  rw [← bound_le]
  cases hq with
  | inverse => exact hl (.inv e c) (by simp [vars_diff])
  | linear =>
    apply hl (.x e c c.sel)
    rw [mem_vars_bilinear]
    exact ⟨_, (mem_listOf _ _).2 ⟨c.sel,rfl⟩, .inr rfl⟩
  | block i j => exact hl (.z e c i) (by simp [vars_bilinear])

end

namespace Trip

variable (tr : Trip s m d r)
include tr

private theorem on_scalar (i x) : (r (.scalar x)).On i :=
  (tr.ticket (.scalar x)).hem.onAxis fun _ _ => by rw [fare_zero _ rfl, Pi.zero_apply]

private theorem on_poi {t} {i : Fin n} {p} (ht : charge s.h t = Pad.poi i p) :
    (r t).On i :=
  (tr.ticket t).hem.onAxis fun _ hk => by simp [fare_axial _ ht, hk]

variable (e : Bool ↪ Fin n)

private theorem drive_good (a : Block P V) (j) :
    (r (drive (up e) a j)).On (e a.axis) ∧
    (r (drive (up e) a j)).total = m.driver e a j := by
  rcases a with ⟨i,p,_,_|l⟩
  · exact ⟨tr.on_poi rfl, tr.move _ (e i).isLt p⟩
  · exact ⟨tr.on_poi rfl, tr.tag _ (e i).isLt p l.v l.width (l.theta j)⟩

private theorem folds {c q} (hc : s.Triggered (up e) c)
    (hq : ChampEq (up e) c q) : Checked r q := by
  have ne (a) : e a ≠ e (!a) := e.injective.ne (by cases a <;> decide)
  have : Nonempty (Fin n) := ⟨e false⟩
  have hw := tr.coach e c hc
  cases hq with
  | inverse =>
    refine .exact _ ?_ ?_
    · simp [vars_diff]
      exact ⟨thin_hem (hw.x c.sel) (by simp [xFee, hc.valid.pole]),
        thin_hem hw.inv (by simp [invFee])⟩
    · rw [eval_diff_zero]
      simp only [Spec.Word.eval, Int.cast_one]
      exact hw.inverse
  | linear i =>
    refine .fold _ _ _ (ne false) ?_ ?_ ?_
    · intro p hp
      obtain ⟨_, rfl⟩ := (mem_listOf _ _).1 hp
      exact tr.on_scalar _ _
    · intro p hp
      obtain ⟨j, rfl⟩ := (mem_listOf _ _).1 hp
      exact pair_hem (hw.x j) false
    · intro k
      rw [sum_listOf]
      simp only [tr.scalar, ← Algebra.smul_def]
      exact hw.linear (e (!false)) k i
  | block i j =>
    let a := (c.block i).axis
    have hd := tr.drive_good e (c.block i) j
    refine .fold _ _ _ (ne a) ?_ ?_ ?_
    · intro p hp
      rw [List.mem_cons, List.mem_singleton] at hp
      rcases hp with rfl|rfl
      · exact hd.1
      · exact tr.on_scalar _ _
    · intro p hp
      rw [List.mem_cons, List.mem_singleton] at hp
      rcases hp with rfl|rfl
      · exact pair_hem (hw.z i) a
      · exact pair_hem (hw.x ⟨i,j⟩) a
    · intro k
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        hd.2, tr.scalar, map_neg, map_one, neg_one_mul, ← sub_eq_add_neg, sub_eq_zero]
      exact hw.block i j _ k (ne a).symm

theorem champ {e c q} (hc : s.Triggered e c) (hq : ChampEq e c q)
    (hl : ∀ t ∈ q.vars, t.level ≤ n) : Checked r q :=
  tr.folds (down e (champ_guard hq hl)) hc hq
