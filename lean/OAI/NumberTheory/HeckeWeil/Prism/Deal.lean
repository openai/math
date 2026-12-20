module

public import OAI.NumberTheory.HeckeWeil.Prism.Trace
public import OAI.NumberTheory.HeckeWeil.Prism.Sale.Soft
public import OAI.NumberTheory.HeckeWeil.T.FeeAPI
public import OAI.NumberTheory.HeckeWeil.T.Basic.Gen

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open T Filter Topology OAI.NumberTheory.Transcendence.Tensor

variable {K R : Type} [Field K] {T : Tariff K}

/-- Interpreting as packet. -/
@[reducible]
def ticket (g : Gen K R) : Feature Plane (R → K) :=
  ⟨g.X, g.view, g.sep, g.s, g.hs, fun x i => g.T i x⟩

/-- As packet at physical coordinates. -/
@[reducible]
def seat (r : ℝ) (g : Gen K R) : Feat (R → K) :=
  (ticket g).move (cloud r)

/-- Include row query. -/
@[reducible]
def stub (r : ℝ) (g : Gen K R) (J : ℝ) (u : R → ℝ := 0) : Feat K :=
  (podium K J u).onF (seat r g)

variable [Quiet T] [Price.ScoreRules] [Finite R] [Nonempty R]

attribute [local instance] Quiet.full

variable (P : Price Site T)

lemma sale_stub_fee (r : ℝ) {g : Gen K R} (hg : g.Full) (J : ℝ) (u : R → ℝ) :
    sale P (stub r g J u) = ↑(P.feeReal r g J u) := by
  have : Finite (stub r g J u).X := inferInstanceAs (Finite (R × g.X))
  rw [SaleProof.sale_finite, Feature.score]
  rw [← P.scoreReal_mk (stub r g J u).sep _ (show (stub r g J u).val ≠ 0 from hg.tensor_ne_zero)]
  rfl

lemma sale_stub (r : ℝ) {g : Gen K R} (hg : g.Full) (J : ℝ) :
    sale P (stub r g J) = ↑(P.hubReal r g J) := by
  rw [sale_stub_fee P r hg, Price.feeReal]
  rw [show (fun i : R × g.X => (0 : R → ℝ) i.1 + g.s i.2) = g.s ∘ Prod.snd from
    funext fun _ => zero_add _]
  rfl

lemma ask_seat (r : ℝ) {g : Gen K R} (hg : g.Full) (J : ℝ) :
    (seat r g).ask P J = P.hubReal r g J := by
  change (sale P (stub r g J)).toReal = _
  rw [sale_stub P r hg, EReal.toReal_coe]

lemma vol_seat (r : ℝ) {g : Gen K R} (hg : g.Full) :
    (seat r g).vol P = P.vol r g := by
  rw [Feature.vol, Price.vol, ite_eq_left (by assumption : Nonempty R)]
  simp only [ask_seat P r hg, show T.c = 0 from ite_eq_right Quiet.ultra, add_zero]
  rfl

omit [Price.ScoreRules] [Nonempty R] in
lemma hub_limit [Law.VolRules] (r : ℝ) {g : Gen K R} (hg : g.Full) :
    Tendsto (fun J => P.hubReal r g J - J * Real.log (Nat.card R))
      atTop (𝓝 (P.vol r g)) := by
  have h := (Law.dirac P).vol_limit r hg
  simp only [show T.c = 0 from ite_eq_right Quiet.ultra, add_zero] at h
  exact h

end OAI.NumberTheory.HeckeWeil.Prism
