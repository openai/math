module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Reservoir
import OAI.NumberTheory.Langlands.ArithmeticIntersections.EvalDebt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank

/-!
# Stabilization of prices

Codimension splits at any cut into codimension pulled back along prefix
and codimension pushed along suffix. Pushed actual contains specialized.
At duration 2D, pushed actual and specialized agree in codimension on the D
suffix. Pushing from even longer durations still gives that codimension, by
sandwiching. Thus codimensions increase linearly forever.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Reservoir

open RowGeometry
open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {p : Nat.Primes} {h : P.Eval p → G} {e : P.Eval p}
variable {cap f g : Profile G} {w D a b c : ℝ}

section

variable {v : Place R} (e : v.Eval) {X Y Z : R.C} {S T A B : Sb X}

/-- Change of window by a cut. -/
lemma split_col (ac : a ≤ c) (cb : c ≤ b) (X : R.C) (W : Sb ((v.reduce a b).obj X)) :
    e.gap ⊤ W =
      e.gap ⊤ ((v.slide a c a b X).pull W) +
      e.gap ⊤ ((v.slide a b c b X).push W) := by
  have hx := v.isLocal_reduce a b X
  rw [← e.gap_gc (v.isLocal_reduce ..) hx, Mor.push_top,
    (v.slide_exact ac cb X).range, ← (v.slide_suffix_epic ac b X).range, ← Mor.push_top,
    e.gap_gc hx (v.isLocal_reduce ..),Mor.pull_push]
  simp only [e.gap_eq hx, top_sup_eq]
  rw [sup_comm W]
  ring

lemma col_anti (hx : v.IsLocal X) (le : S ≤ T) : e.gap ⊤ T ≤ e.gap ⊤ S :=
  e.gap_mono hx le_rfl le

end

variable [LengthComplete R.G] (res : Reservoir l h e cap w D)
include res
local notation "A" => l.actual p w
local notation "S" => l.spKernel p w
local notation "π" => fun a c b => Place.slide (P.place p) a b c b (Bundle.obj (t.T w))


lemma split (ac : a ≤ c) (cb : c ≤ b) (f) :
    e.gap ⊤ (A a b f) = e.gap ⊤ (A a c f) + e.gap ⊤ ((π a c b).push (A a b f)) := by
  rw [split_col e ac cb _ (A a b f),res.v.pull_actual_prefix res.hw ac cb]

lemma contains (ac : a ≤ c) (cb : c ≤ b) (f) :
    S c b f ≤ (π a c b).push (A a b f) := by
  refine le_trans ?_ ((π a c b).push_mono (res.v.sp_le_actual res.hw ..))
  have := res.v.tape.places.spec res.v.mem
  unfold spKernel PrimePlaces.sp
  exact (Specialization.slide_suffix_push_sp _ ac cb _ _).ge

lemma nested {x} (ax : a ≤ x) (xc : x ≤ c) (cb : c ≤ b) (f) :
    (π a c b).push (A a b f) ≤ (π x c b).push (A x b f) := by
  have hi := (π x c b).push_mono (res.v.push_actual_suffix_le res.hw ax (xc.trans cb) f)
  dsimp only at hi
  rw [← Mor.seq_push,Place.slide_seq_slide _ ax le_rfl xc le_rfl] at hi
  exact hi

lemma suffix_D (le : f ≤ cap) (long : 2*D ≤ b-a) :
    e.gap ⊤ ((π a (b-D) b).push (A a b f)) = t.mult * (D*f.mass) := by
  let x := b-2*D
  have pos := res.pos
  have ax : a ≤ x := by dsimp [x]; linarith
  have xc : x ≤ b-D := by dsimp [x]; linarith
  have cb : b-D ≤ b := by linarith
  have s := res.split xc cb f
  have dur : b-x = 2*D := by dsimp [x]; ring
  have short : b-D-x = D := by dsimp [x]; ring
  rw [res.close (xc.trans cb) le dur.le (.inl (by linarith)),
    res.close xc le (by linarith) (.inl short.ge),dur,short] at s
  apply le_antisymm
  · refine (col_anti e (Place.isLocal_reduce ..)
      (res.contains (ax.trans xc) cb f)).trans_eq ?_
    rw [res.sp cb le, sub_sub_cancel]
  · refine le_trans ?_ (col_anti e (Place.isLocal_reduce ..)
      (res.nested ax xc cb f))
    linarith

lemma price (ab : a ≤ b) (le : f ≤ cap) (pay : Mature p (h e) D (b-a) f) :
    e.gap ⊤ (A a b f) = t.mult * ((b-a)*f.mass - contact p (h e) f) := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/D)
  rw [div_lt_iff₀ res.pos] at hn
  induction n generalizing b with
  | zero => simp at hn; linarith
  | succ n ih =>
    rcases le_total (b-a) (2*D) with short|long
    · exact res.close ab le short pay
    have := res.pos
    have ac : a ≤ b-D := by linarith
    have cb : b-D ≤ b := by linarith
    push_cast at hn
    rw [res.split ac cb, res.suffix_D le long, ih ac (.inl (by linarith)) (by linarith)]
    ring

lemma suffix_eq (ac : a ≤ c) (cb : c ≤ b) (le : f ≤ cap) (paid : D ≤ c-a) :
    e.gap ⊤ ((π a c b).push (A a b f)) = e.gap ⊤ (S c b f) := by
  rw [res.sp cb le]
  have s := res.split ac cb f
  rw [res.price (ac.trans cb) le (.inl (by linarith)),
    res.price ac le (.inl paid)] at s
  linarith

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Reservoir
