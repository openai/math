module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Sector
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BatchFeedback
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BatchStructural
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Preservation of port operation laws
-/

public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac IsoA
open Tensor (Format)

variable {C : Ac.{0}} [Tensor C]

open Envelope

variable {H : Type} [Zero H] {p : Price C H} {good : C → Prop}
  {A B X Y : Ports C} {x : Job H A B} {y : Job H X Y}


namespace Price.Raw

variable (hp : p.Raw good)
include hp

private lemma sector_transport (hx : x.Ok good) {G : Format (H × ℝ) x.L} {g}
    (hy : Allowed good X Y G x.s g)
    (read : ∀ z, ∃ w, ∀ i j, G.eqAt w i j → x.F.eqAt z i j)
    (cost : ∀ (r : Shape) (P : Set (r.pos → x.L)),
      p.val (X.pow r) (Y.pow r) (.pi fun _ => G) 0 (P.indicator (powEntries X Y r g)) =
        ((x.pow r).mask P).val p.stripped) :
    p.score.val X Y G x.s g = x.val p.score := by
  let y : Job H X Y := ⟨_, G, x.s, g⟩
  refine eq_of_forall_ge_iff (a := y.val p.score) ?_
  intro c
  rw [hp.sector_any (x := y) hy x.F hx.scores read, hp.sector hx]
  refine forall_congr' fun r => forall_congr' fun _ => forall_congr' fun j => ?_
  have h : ((y.pow r).mask (x.F.sector j)).val p.stripped = _ := cost r _
  rw [h]

lemma score_translate (hx : x.Ok good) (t : ℝ) :
    p.score.val (A.mapTime (· + t)) (B.mapTime (· + t))
      (x.F.map fun z => (z.1, z.2+t)) x.s x.f = x.val p.score := by
  let φ := fun z : H × ℝ => (z.1, z.2+t)
  refine hp.sector_transport hx
    ⟨hx.source, hx.target, hx.scores.map _, fun i =>
      (hx.runs i).mapTime (fun _ _ h => add_le_add_left h _)⟩
    (fun z => ⟨φ z, fun _ _ h => h _ rfl⟩) ?_
  intro r P
  have eq : Format.pi (fun _ : r.pos => x.F.map φ) = (x.pow r).F.map φ :=
    Format.ext fun _ _ _ => ⟨fun h w e i => h i w e, fun h i w e => h w e i⟩
  rw [eq]
  exact hp.translate (Job.mask_ok (hp.base.pow_ok hx _) _).forget t

lemma score_rewire (hx : x.Ok good) {a b} (ha : Rewire X A a) (hb : Rewire B Y b) :
    p.score.val X Y x.F x.s (fun i => a.hom ≫ₐ x.f i ≫ₐ b.hom) = x.val p.score := by
  refine hp.sector_transport hx (hx.rewire ha hb) (fun z => ⟨z, fun _ _ => id⟩) ?_
  intro r P
  refine Eq.trans ?_ (hp.rewire (Job.mask_ok (hp.base.pow_ok hx r) P).forget
    (ha.batch r) (hb.batch r))
  apply congrArg
  funext j
  by_cases hj : j ∈ P
  · simp [hj, powEntries, batch_seq, Job.pow, Job.pack]
    rfl
  · simp [hj]

lemma score_feedback {Z : Ports C} {x : Job H (A ⊗ₚ Z) (B ⊗ₚ Z)}
    (hx : x.Ok good) {g} (hg : ∀ i, Runs A B (g i))
    (feed : ∀ i, Feedback Z.obj (x.f i) (g i)) :
    p.score.val A B x.F x.s g ≤ x.val p.score := by
  let y : Job H A B := ⟨_, x.F, x.s, g⟩
  have hy : y.Ok good := ⟨hx.source.left, hx.target.left, hx.scores, hg⟩
  refine (hp.sector hy _).mpr ?_
  intro r _ j
  let P := x.F.sector (ι := r.pos) j
  refine le_trans (add_le_add ?_ le_rfl) (hp.sector_lower hx j)
  refine hp.feedback (Z := Z.pow r) (Job.mask_ok (hp.base.pow_ok hx r) P).forget
    (Job.mask_ok (hp.base.pow_ok hy r) P).runs ?_
  intro k
  change Feedback _ (P.indicator _ k) (P.indicator _ k)
  classical
  rw [Set.indicator_apply, Set.indicator_apply]
  split
  · exact Feedback.batch A B Z (fun i => feed (k i))
  · exact .zero

end Price.Raw

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
