module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Focus
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Snapshot.Forecast
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Show.Stable
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Gauss
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Kit.KitLive
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Salon.Combinators

/-!
# Forecasting one leg
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN

open Oscillator OC Literal Vertical Filter

variable {p : ℕ} [Fact p.Prime] {N : Type} {L : Type}

open Salon
open scoped NNRat
variable {c : LocalScene p N} {H T : Type} [Finite L]
variable {sh : Show c L H T}

namespace Query

open MvPolynomial
variable (r : Query sh) (B : ℝ)

/-- Weights from base Gauss bounds. -/
def baseline (v : r.line.X) : ℝ :=
  (exists_gauss_all sh.base.osc.base (r.line.z v)).choose

abbrev script (k : Bool) : Salon.Script p c.s H :=
  ⟨r.line.X, r.line.poly, r.baseline, (r.line.scores.bounded B).choose, c.frame.len (r.weight k)⟩

lemma linear (k : Bool) : (r.script B k).Linear := by
  obtain ⟨n,hn⟩ := exists_nat_gt (r.weight k)
  exact ⟨n, .of_forall fun i =>
    (c.frame.len_mono hn.le i).trans (by
      rw [Frame.len_natCast]
      exact Nat.mul_le_mul_left n (c.frame.k_le i))⟩

abbrev evalLine (l : L) : Poly p r.line.X →ₐ[QpBar p] Poly p Var :=
  aeval (fun v => r.line.z v l)

lemma eval_signal (k : Bool) (u : H → QpBar p) (l : L) :
    r.evalLine l ((r.script B k).signal u) = r.line.request u l := by
  rw [Salon.Script.signal, Line.request, comp_aeval_apply]
  congr 2
  funext v
  cases v with
  | inl v => exact aeval_X _ _
  | inr v => exact aeval_C _ _

abbrev substVars (a : Reading p H T) :=
  Sum.elim r.line.z (fun _ : Unit => r.line.request a.input)
abbrev prices (a : Reading p H T) :=
  Sum.elim r.baseline (fun _ : Unit => r.line.score a.score)

lemma eval_plug (k : Bool) (a : Reading p H T) (poly) (l : L) :
    r.evalLine l ((r.script B k).plug a.input poly) =
      aeval (fun v => r.substVars a v l) poly := by
  rw [Salon.Script.plug, comp_aeval_apply]
  congr 2
  funext v
  cases v with
  | inl v => exact aeval_X _ _
  | inr v => exact r.eval_signal B k a.input l

lemma vars_live (a : Reading p H T) (v) :
    (sh.kit a.input a.score).Live r.line.time (r.substVars a v) := by
  cases v with
  | inl v => exact (sh.live _ r.mem v).extend sh.sub_kit sh.good sh.kit_good
  | inr _ => exact sh.live_request r.mem

lemma vars_supply [GateStartAPI] [Nontrivial N] (a : Reading p H T) (v) :
    Supply c 1 (sh.kit a.input a.score) (0,r.line.time) (r.substVars a v) (r.prices a v) := by
  cases v with
  | inl v =>
      exact (GateStartAPI.law ..).supply_default sh.kit_good (r.vars_live a (.inl v))
        (exists_gauss_all sh.base.osc.base (r.line.z v)).choose_spec
  | inr _ => exact sh.full r.mem

lemma session (a : Reading p H T) (P : Spool p c.s) (b : P.J → Reading p H T)
    (hb : ∀ d, (b d).Bound B) (k : Bool)
    (h : (r.script B k).Granted c.frame P a.input (fun d => (b d).input)) :
    let g := r.leg a.input (Reading.score (p := p) (H := H))
    ∃ y : P.J → Post c.s (Poly p (r.line.X ⊕ Unit)),
      (∀ d, Post.Safe c.frame (y d) (r.prices (b d)) (g.score (b d) k)) ∧
      ∀ l, P.Leads 1 (g.val l k)
        (fun d i j m => aeval (fun v => r.substVars (b d) v l) (y d i j m)) := by
  obtain ⟨y, hy, works⟩ := h
  refine ⟨y,fun d => ?_,fun l => ?_⟩
  · rw [score]
    refine works d _ _
      ((le_abs_self _).trans ((r.line.scores.bounded B).choose_spec _ (hb d).2.1)) ?_
    intro ε he
    filter_upwards [c.frame.cast_len (r.weight k)] with i hi
    rw [hi, mul_right_comm _ (c.frame.k i : ℝ)]
    gcongr
    exact sub_le_self _ he.le
  · rw [funext (r.val a.input (Reading.score (p := p) (H := H)) l k)]
    simpa only [AlgHom.toLinearMap_apply, map_pow, eval_signal, ← r.eval_plug B k] using!
      hy.map (r.evalLine l).toLinearMap

end Query

namespace Focus

abbrev tile (f : Focus sh) (a : Reading p H T) := f.snap Reading.input Reading.score a

lemma predicts [GateStartAPI] [Nontrivial N] (f : Focus sh) (B : ℝ)
    (a : Reading p H T) (P : Spool p c.s) (b : P.J → Reading p H T)
    (hb : ∀ d, (b d).Bound B)
    (scripts : ∀ j k, ((f.query j).script B k).Granted c.frame P a.input
      (fun d => (b d).input)) :
    (f.tile a).Predicts P b 1 := by
  intro j
  let r := f.query j
  choose y safe leads using fun k => r.session B a P b hb k (scripts j k)
  exact ⟨⟨_,fun d => r.substVars (b d), fun d => r.prices (b d),
    fun d => r.vars_live (b d), fun d => r.vars_supply (b d), fun d k => y k d,
    fun d k => safe k d, fun l k => leads k l⟩⟩

end Focus

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN
