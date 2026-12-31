module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Replica
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Snapshot.Forecast
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Snapshot.Soundness
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Salon.Combinators
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Kit.KitLive
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Stock
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.KitTransport

/-!
# Forecasts replicate to product transfers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN

open Oscillator OC Literal Vertical Filter

variable {p : ℕ} [Fact p.Prime] {N : Type} {L : Type}

open Salon MvPolynomial

namespace Snapshot

variable {c : LocalScene p N} {B J L' : Type} {τ : J → ℝ} [Finite L] [Finite L']
variable {x y : Snapshot c B τ L} {P : Spool p c.s} {b : P.J → B} {m n : ℕ}

namespace Predicts

lemma pull (h : x.Predicts P b n) (f : L' → L) : (x.pull f).Predicts P b n := by
  intro j
  obtain ⟨F⟩ := h j
  exact ⟨⟨F.X, fun d i => F.z d i ∘ f, F.weight, fun d i => (F.live d i).pull f,
    fun d i => by simpa only [Probe.pull_one] using! (F.supply d i).pull f,
    F.piece, F.safe, fun l => F.leads (f l)⟩⟩

variable [Fintype J]

lemma rename [Process] [Helpers] (h : x.Predicts P b n) (hx : x.WF) (e : Equiv.Perm Var) :
    (x.rename e).Predicts P b n := by
  intro j
  obtain ⟨F⟩ := h j
  let r := MvPolynomial.rename (R := QpBar p) e
  refine ⟨⟨F.X, fun d i l => r (F.z d i l), F.weight,
    fun d i => (F.live d i).rename (hx.good _) e, fun d i => (F.supply d i).rename e,
    F.piece, F.safe, fun l u => ?_⟩⟩
  simpa only [AlgHom.toLinearMap_apply, comp_aeval_apply] using!
    (F.leads l u).map r.toLinearMap

lemma blend (h : x.Predicts P b n) (g : y.Predicts P b m)
    (hx : x.WF) (hy : y.WF) (hd : Disjoint x.osc.dom y.osc.dom) :
    (x.blend y).Predicts P b (n+m) := by
  intro j
  obtain ⟨F⟩ := h j
  obtain ⟨G⟩ := g j
  have a := (hx.blend hy hd).good
  have l v : (x.kit v).Sub ((x.blend y).kit v) := Kit.sub_union_left (B := y.kit v)
  have r v : (y.kit v).Sub ((x.blend y).kit v) := (compat hd v).sub_union_right
  refine ⟨⟨F.X ⊕ G.X, fun d => Sum.elim (F.z d) (G.z d),
    fun d => Sum.elim (F.weight d) (G.weight d), ?_, ?_,
    fun d u i k t => MvPolynomial.rename Sum.inl (F.piece d u.1 i k t) *
      MvPolynomial.rename Sum.inr (G.piece d u.2 i k t), ?_, ?_⟩⟩
  · rintro d (v|v)
    · exact (F.live d v).extend (l _) (hx.good _) (a _)
    · exact (G.live d v).extend (r _) (hy.good _) (a _)
  · rintro d (v|v)
    · exact (F.supply d v).extend (l _) (a _)
    · exact (G.supply d v).extend (r _) (a _)
  · intro d u
    apply Post.Safe.mul
    · apply (F.safe d u.1).rename; exact fun _ => le_rfl
    · apply (G.safe d u.2).rename; exact fun _ => le_rfl
  · intro v u
    simp only [map_mul, aeval_rename]
    exact (F.leads v u.1).mul (G.leads v u.2)

end Predicts

lemma Replica.predicts [Process] [Helpers] [Fintype J]
    {z : Snapshot c B τ L'} (h : Replica x n z) (hx : x.WF)
    (hp : x.Predicts P b 1) : z.Predicts P b n := by
  induction h with
  | single => exact hp
  | pull f _ ih => exact ih.pull f
  | rename e h ih => exact ih.rename (h.wf hx) e
  | blend h g hd ih ik => exact ih.blend ik (h.wf hx) (g.wf hx) hd

end Snapshot

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN
