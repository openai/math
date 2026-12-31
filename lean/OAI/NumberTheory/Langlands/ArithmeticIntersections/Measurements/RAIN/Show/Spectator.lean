module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Setup
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Center
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Show.Stable
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Kit.KitLive
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.BillOps

/-!
Augmenting a show with varying record scores and spectator.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN

open Oscillator OC Literal Vertical Filter

variable {p : ℕ} [Fact p.Prime] {N : Type} {L : Type}

open Catalogue

variable {H T : Type} [Finite L] {c : LocalScene p N}

def Show.credit (sh : Show c L H T) (u : H → QpBar p) (s : T → ℝ) : Probe c.D.data L :=
  total c sh.cash (sh.kit u s) (sh.stamp s)

namespace Show

variable [Process] [Helpers]

/-- Add tagged legs and a fixed probe. -/
lemma tagging (sh : Show c L H T) (q : Probe c.D.data L) {I : Type} [Finite I]
    (F : Tensor.Format (Book N) I) (v : L → I)
    {score : (T → ℝ) → I → ℝ} (ok : ∀ s, F.LocalSum (score s))
    (scores : ∀ i, Scoring (fun s => score s i)) :
    ∃ sh' : Show c L H T, ∀ u s,
      sh'.credit u s = q * c.D.tag F (score s) v * sh.credit u s := by
  let A (s) : Tag N := { Val := I, fmt := F, score := score s, ok := ok s }
  let sh' : Show c L H T :=
    { sh with
      static := (Stamp.code (A 0) v).pair sh.static
      legal := (Stamp.legal_code ..).pair sh.legal
      score := fun s i => score s i.1 + sh.score s i.2
      format := fun s => (ok s).prod (sh.format s)
      scores := fun i => (scores _).add (sh.scores _)
      cash := q * sh.cash }
  refine ⟨sh', fun u s => ?_⟩
  change total c (q * sh.cash) (sh.kit u s) ((Stamp.code (A s) v).pair (sh.stamp s)) = _
  rw [total_mul_bg, total_code sh.kit_good (sh.stamp_legal s), ← mul_assoc]
  rfl

lemma recording (sh : Show c L H T) (rs : List (Memo N L T)) :
    ∃ sh' : Show c L H T, ∀ u s,
      sh'.credit u s = records c s rs * sh.credit u s := by
  induction rs with
  | nil => exact ⟨sh, fun _ _ => (one_mul _).symm⟩
  | cons r rs ih =>
    obtain ⟨w, h⟩ := ih
    obtain ⟨y, k⟩ := w.tagging 1 (.single r.x) r.v (fun _ => .single ..) r.scores
    exact ⟨y, fun u s => by rw [k, one_mul, h, ← mul_assoc]; rfl⟩

omit [Helpers] in
/-- Reindex on labels. -/
lemma pulling (sh : Show c L H T) {M : Type} [Finite M] (f : M → L) :
    ∃ sh' : Show c M H T, ∀ u s,
      sh'.credit u s = (sh.credit u s).pull f := by
  classical
  let g (v : Version c L T) : Version c M T := { v with val := v.val ∘ f }
  let h (r : Line p L H T) : Line p M H T := { r with z := fun j => r.z j ∘ f }
  let sh' : Show c M H T :=
    { sh with
      base := sh.base.pull f
      good := sh.good.pull _
      versions := g '' sh.versions
      proper := by rintro _ ⟨v, hv, rfl⟩; exact (sh.proper _ hv).pull _
      lines := sh.lines.image h
      live := by
        intro r hr
        obtain ⟨r, h0, rfl⟩ := Finset.mem_image.mp hr
        exact fun j => (sh.live r h0 j).pull _
      static := sh.static.pull f
      legal := sh.legal.pull _
      cash := sh.cash.pull f }
  refine ⟨sh', fun u s => ?_⟩
  have fleet (r : Line p L H T) :
      (h r).fleet c u s = (fun a => a.pull f) '' r.fleet c u s :=
    (pull_full c.frame (0, r.time) (r.request u) (r.score s) f).symm
  have kitEq : sh'.kit u s = (sh.kit u s).pull f := by
    simp only [kit, Kit.pull_add, sh', Set.image_image]
    apply congrArg (Kit.add _)
    ext a
    simp only [Set.mem_ofPred, Finset.mem_image, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, ha⟩
      rw [fleet] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      exact ⟨b, ⟨r, hr, hb⟩, rfl⟩
    · rintro ⟨b, ⟨r, hr, hb⟩, rfl⟩
      exact ⟨h r, ⟨r, hr, rfl⟩, by rw [fleet]; exact ⟨b, hb, rfl⟩⟩
  rw [credit, kitEq]
  exact total_pull sh.kit_good (sh.stamp_legal _) f

/-- Use label expansion and the tagging trick.
Note spectator allowed varying small-leg scores. -/
lemma spectating (sh : Show c L H T) (e : Extra c L T) :
    ∃ sh' : Show c (L × e.I) H T, ∀ u s,
      sh'.pay u s = (e.cash s * sh.credit u s).price := by
  obtain ⟨w, h⟩ := sh.pulling (Prod.fst (β := e.I))
  obtain ⟨y, k⟩ := w.tagging
    (c.D.arrow e.A e.B (fun i => e.g i.1 i.2))
    e.F Prod.snd (fun s => (e.legal s).scores) e.scores
  refine ⟨y, fun u s => ?_⟩
  change (y.credit u s).price = _
  rw [k, h, Extra.cash, c.D.token_expand (e.legal _), Probe.price_push_mul]

end Show

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN
