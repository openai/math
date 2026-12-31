module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Draft.Playback
import OAI.NumberTheory.Langlands.ArithmeticIntersections.RunCorrect
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Tape.TapeValid

/-! # Coverage by spanning -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection
open EN Arith

variable {B : Base} {K : LabelKit} {o : Loom K} {T : Meters.Script K}
    [HaveSun] [Full B.R] {S : Stage B o} {E : Set Nat.Primes}

/-- Points are in parallel sets. -/
structure Run.Aligned {F} (P : Run B T F) (E : Set Nat.Primes) : Prop where
  sample {p} (hp : p ∈ E) (i : T.samples.Name p) :
    GeoParallel ((P.casting p).anchor _) (P.sample i)
  shot (i) : GeoParallel (P.line _) (P.shot i)

/-- Ambient requirement: alignment is automatic from correctness. -/
@[expose] def Stage.Aiming (S : Stage B o) : Prop :=
  ∀ {t} {T : Meters.Script K} (P : Run B T (S.regs t)) {E : Set Nat.Primes},
    E.Nonempty → P.Fired E o.rate t → P.Correct E o.rate t → P.Aligned E

namespace Draft.Spans
variable {D : Draft S} [D.lift.Good]

theorem covers (h : D.Spans) {P : Tape S T} (w : P.Fired E)
    (a : ∀ t, (P.run t).Aligned E) :
    ∃ M : Sky.Screen B D.sky T, (D.record M).Agrees P E := by
  classical
  have gs (i) : ∃ x, ∀ t, D.gen t x = P.shot t i :=
    h.gen _ (w.shotCoh i) (fun t => by rw [h.line]; exact (a t).shot i)
      (fun t => w.shotGaussian t i)
  have ll (p) (i : T.samples.Name p) :
      ∃ x, p ∈ E → ∀ t, D.loc t (B.prime p) x = P.sample t i := by
    by_cases hp : p ∈ E
    · have e (t A) : (D.loc t (B.prime p)).line A = ((P.run t).casting p).anchor A := by
        funext r
        change (D.lift.loc t (B.prime p)).line A r = _
        rw [← D.lift.solar_line]
        change (B.prime p).canSun ((D.gen t).line A r) = _
        rw [h.line]
        rfl
      obtain ⟨x, hx⟩ := h.loc _ _ (w.sampleCoh hp i)
        (fun t => by rw [e]; exact (a t).sample hp i)
        (fun t => Filter.Eventually.of_forall fun ω => w.sampleGaussian t hp ω i)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun hpe => (hp hpe).elim⟩
  choose s hs using gs
  choose l hl using ll
  exact ⟨⟨fun {p} => l p, s⟩, fun t _ hp i => hl _ i hp t, fun t i => hs i t⟩

theorem valid (h : D.Spans) (hs : S.Valid) (a : S.Aiming)
    (hm : D.sky.Mirror) (hr : ∀ A, D.sky.gen.rate A = o.rate A) :
    D.Valid where
  lift := inferInstance
  mirror := hm
  rate := hr
  anchor := h.anchor
  play _ := h.play
  coverage P _ hE w := by
    obtain ⟨M, e⟩ := h.covers w.toFired (fun t =>
      a _ hE (w.toFired.run hs t) (w.correct t))
    exact ⟨M, valid_of_record h.anchor hr (w.congr e.symm), e⟩

end Draft.Spans

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection
