module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Concert.Logbook
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail.Car
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Specialize

/-!
Reading incidental records in a tensor leg.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Concert

set_option autoImplicit false

open PF Arith Thin _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped PrimeCentral Ac
open Real (log)


open Tensor (Format)

section Token
variable {C : Ac.{0}} [Tensor C] {good : C → Prop} {H : Type} [Zero H]
  {I L X Y : Type} [Finite I] [Finite L] [Finite X] [Finite Y]
  {A B : Ports C} {F : Format (H × ℝ) I} {s : I → ℝ}
  {f : L → I → Mor A.obj B.obj}
  (p : Scene C H good)

theorem token_records
    (h : Legal good A B F s f)
    {u : H × ℝ} {x : L → X} {y : L → Y}
    (d : ∀ l m i j, f l i ≠ 0 → f m j ≠ 0 →
      F.eqAt u i j → y l = y m → x l = x m) :
    p.token A B F s f * (p.record u y).val * (p.record u x).val =
      p.token A B F s f * (p.record u y).val := by
  let J := {z : L × I // f z.1 z.2 ≠ 0}
  let a (j : J) := j.1.2
  let r (j : J) := j.1.1
  let g (j : J) := f (r j) (a j)
  have expand : p.token A B F s f =
      (p.arrow A B g * p.tag F s a).push r := by
    rw [p.push_arrow_tag ⟨h.source,h.target,fun _ => h.runs ..⟩ h.scores]
    congr 1
    funext l i
    symm
    by_cases hi : f l i = 0
    · rw [hi]
      apply gather_zero
      rintro ⟨_,hn⟩ e
      cases e
      contradiction
    · exact gather_single (⟨_,hi⟩ : J) rfl (fun _ e ne => (ne (Subtype.ext e)).elim)

  rw [expand, ← Probe.projection, ← Probe.projection]
  simp only [mul_assoc,Scene.val_record,Scene.pull_score]
  congr 2
  rw [Scene.score_mul, Scene.score, Scene.score]
  rw [p.tag_mul h.scores (.single ..), p.tag_mul h.scores (.single ..)]
  apply p.tag_eq
  · simpa using h.scores.prod (.single u (0 : Y × X → ℝ))
  · exact h.scores.prod (.single ..)
  swap
  · intro; simp
  intro v j k
  simp only [Format.prod_eqAt, Format.single_eqAt, Prod.mk.injEq]
  refine and_congr_right fun he => ?_
  refine ⟨fun hh hj => (hh hj).1, fun hh hj => ⟨hh hj, ?_⟩⟩
  subst v
  exact d _ _ _ _ j.2 k.2 he (hh rfl)


end Token

variable {R : Base} [SlopeTensor R.R] [∀ v : R.ground, v.val.Central]
  {N : Type} {r₀ : Roster R N} {S : Station r₀}
  {L X Y : Type} [Finite L] [Finite X] [Finite Y]
  {c : ℝ → S.samples.Pack L}
  {u : Book N} {x : L → X} {y : L → Y}

set_option backward.isDefEq.respectTransparency.types false in
/-- Incidental reading with side information. In any product
with the play, if already logging a signal at a site, any signal
determined by it together with the small-tag value at that site
(on nonzero entries) is also logged. -/
theorem Logged.play (e : Play R N L)
    (d : ∀ l m i j, e.f l i ≠ 0 → e.f m j ≠ 0 →
      e.F.eqAt u i j → y l = y m → x l = x m)
    (h : Logged (S.play e * c) u y) :
    Logged (S.play e * c) u x := by
  intro t ht
  let Xr := S.samples.record (u.dilate t) x
  let Yr := S.samples.record (u.dilate t) y
  have key : S.play e t * Yr * Xr = S.play e t * Yr := by
    funext p i
    change ((r₀.localD p i).token _ _ _ _ _ *
      ((r₀.localD p i).record (u.dilate t) y).val) *
      ((r₀.localD p i).record (u.dilate t) x).val = _
    apply token_records
    · exact ⟨e.legal.source, e.legal.target, (e.legal.scores.mul t).map _,
        fun _ _ => ((e.legal.runs _ _).mapTime (fun _ _ hv =>
          mul_le_mul_of_nonneg_left hv ht.le)).specialize _⟩

    · intro l m i j hi hj he
      exact d l m i j (fun z => hi (by rw [z]; exact atPlace_zero _))
        (fun z => hj (by rw [z]; exact atPlace_zero _)) (he u rfl)
  rw [← h t ht, Pi.mul_apply, mul_right_comm _ (c t), mul_right_comm _ (c t)]
  rw [key]

open Clips Folio

theorem Logged.car {I : Type} [Finite I] {α β : Shape} {k : Rail.Car R L I α β}
    {e : k.Seat N} (w : k.Valid e)
    (d : ∀ l m i j, k.f l i ≠ 0 → k.f m j ≠ 0 →
      e.format.eqAt u i j → y l = y m → x l = x m)
    (h : Logged (S.play w.play * c) u y) :
    Logged (S.play w.play * c) u x := by
  refine h.play _ ?_
  have rule l i (hi : k.print l i ≠ 0) : k.f l i.2.1 ≠ 0 := by
    intro z
    apply hi
    unfold Rail.Car.print Stair.printG Clips.stamp
    rw [z]
    simp
  exact fun l m i j hi hj ht =>
    d l m _ _ (rule l i hi) (rule m j hj) ht.2.1



end Concert

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
