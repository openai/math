module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Challenge
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Parse
import OAI.NumberTheory.Langlands.BlochKato.TP.Motion
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Row
import OAI.NumberTheory.Langlands.ED.Torsion.TorsionBasic

/-! # Obtaining the world and mark axioms from pad formation -/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry

open Pad Poles Spec.Word ED ED.Torsion
variable {P V R : Type} [CommRing R] [Algebra K0 R]
  [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
  [Division] [TorsionData] [AddCommGroup V]

theorem actors (s : Setup P V) (r : Token P V → R)
    (hr : Rules s Set.univ r) (he : ∀ q, s.Eqn q → q.eval r = 0) :
    ∃ m : ℕ → V → Mark R, (∀ i v d f, (m i v).eval d f = r (.eval i v d f)) ∧
      (∀ i v, (m i v).Regular) ∧ (∀ i, m i 0 = Mark.zero R) := by
  let m (i v) : Mark R := {
    eval := fun d => {
      toFun := fun f => r (.eval i v d f)
      map_add' := fun f g => by
        simpa [eval_diff_zero] using he _ (.driver (.eval_add i v d f g))
      map_smul' := fun c f => by
        simpa [eval_diff_zero, hr.scalar, Algebra.smul_def (A := R)] using
          he _ (.driver (.eval_smul i v d f c))
    }
  }
  refine ⟨m,fun _ _ _ _ => rfl,?_,?_⟩
  · intro i v
    constructor
    · simpa [m, eval_diff_zero] using he _ (.driver (.eval_one i v))
    · intro d e f g hf hg
      simpa [m, eval_diff_zero] using he _ (.driver (.eval_mul i v hf hg))
  · intro i
    rw [show m i 0 = Mark.mk _ from rfl, Mark.zero]
    refine congrArg _ (funext fun d => LinearMap.ext fun f => ?_)
    change r (.eval i 0 d f) = algebraMap _ _ (f 0)
    simpa [eval_diff_zero, hr.scalar] using he _ (.driver (.eval_zero i d f))

variable [IsOrderedAddMonoid P] [Module Torsion.P V] [TorsionLaws]

theorem draft_scroll (s : Setup P V) (hs : s.env.Valid s.h) (r : Token P V → R)
    (hr : Rules s Set.univ r) (he : ∀ q, s.Eqn q → q.eval r = 0)
    (B : Budget R (Cost P)) (E : Point) [Module E.R R] [B.toSpectrum.Resonates E]
    (ht : ∀ t, Stamp B E (charge s.h t) (r t)) :
    ∃ m, Scroll (Chart.ofPoles P) B E s.h m ∧
      ∀ i v d f, (m i v).eval d f = r (.eval i v d f) := by
  obtain ⟨m,h,hreg,hz⟩ := actors s r hr he
  refine ⟨m, ⟨?_, ?_, hreg, hz, ?_, ?_, hr.motion B E ht⟩, h⟩
  · intro x; rw [← hr.scalar]; exact ht (.scalar x)
  · intro i v d f; rw [Chart.H_ofPoles, smul_H, h]; exact ht _
  · intro i v w ι _ d e f a b c ha hb hc hm
    cases isEmpty_or_nonempty ι
    · simp
    · simp only [h]
      simpa only [eval_sniffWord] using he _ (.driver (.sniff i v w ha hb hc hm))
  · intro i v p hp hw
    let l : Lens V := ⟨v, false, 0, Fin.elim0⟩
    have hl : l.Valid := by
      rintro ((_ | _)|x)
      · change thetaFn ^ 2 ∈ unary 2
        rw [sq, show (2 : ℚ) = 1 + 1 by norm_num]
        exact unary_mul unary_theta unary_theta
      · exact unary_thetaX
      · exact Fin.elim0 x
    have cost : l.cost s.h = 2 * s.h v := by simp [l, Lens.cost, Lens.width]
    have hw' : 2 * l.cost s.h < width p := by
      rw [cost, ← mul_assoc]
      norm_num; exact hw
    obtain ⟨a,ha,hb⟩ := hr.row hs trivial trivial i trivial p hp l hl hw'
    have cost' (j) : Stamp B E (poi i (p - (2 * s.h v) • (Chart.ofPoles P).H)) (a j) := by
      obtain ⟨f,g,k,he,hd⟩ := hb j
      rw [Chart.H_ofPoles, smul_H, ← cost, ← hd, he]
      exact ((ht f).mul (ht g)).mul (ht k)
    refine ⟨a false, a true, ?_, cost' false, cost' true⟩
    rw [h, h, mul_comm (a false), mul_comm (a true), add_comm]
    rw [Fintype.sum_bool] at ha
    exact ha

public theorem engrave (s : Setup P V) (hs : s.env.Valid s.h) {w}
    (X : Cosmic (Chart.ofPoles P) w s.script) :
    ∃ W : World (Chart.ofPoles P) w s.h, W.toSpace = X.toSpace ∧ Engraved s W := by
  have he : ∀ q, s.Eqn q → q.eval X.letter = 0 := X.singing.eval
  obtain ⟨a,hr⟩ := rules_global he
  have ht : ∀ t, Stamp X.B X.E (charge s.h t) (X.letter t) :=
    fun t => ⟨X.singing.static t,X.singing.fixed t,X.singing.mem t⟩
  obtain ⟨m,h,h'⟩ := draft_scroll s hs _ hr he X.B X.E ht
  exact ⟨⟨X.toSpace, m, X.excellent, h⟩, rfl, X.letter, ht, hr, hr.rows hs trivial trivial, h'⟩
