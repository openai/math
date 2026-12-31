module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyTheory.EnergyAPI

/-! Elementary chart facts. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open scoped Matrix.Norms.Elementwise ENNReal

variable {L : Type*} [CompleteLattice L] [Ranked L] {ι : Type} [Fintype ι]

namespace Chart

variable (c : Chart L ι)

omit [Ranked L] in section

@[simp] theorem d_bot (X) : c.d X ⊥ = 0 := by simp [d, deg_bot]

theorem d_add (X Y) : c.d (X+Y) = c.d X + c.d Y :=
  funext fun x => (c.deg x).map_add _ _

theorem d_smul (a : ℝ) (X) : c.d (a • X) = a • c.d X :=
  funext fun x => (c.deg x).map_smul _ _

theorem goodRaw {X} (hx : X ∈ tests ι) : GoodRaw c.reg (c.d X) where
  bot := c.reg_bot
  top := c.reg_top
  sup := c.reg_sup
  inf := c.reg_inf
  zero := c.d_bot X
  bounded := c.bounded X hx
  supermod := c.supermod X hx

theorem raw {X} (hx : X ∈ tests ι) : IsRaw c.reg (c.d X) :=
  (c.goodRaw hx).toIsRaw

end

theorem state_w (κ e) {n} (G : FlagChain L n) {X} (hx : X ∈ tests ι) :
    (c.state κ e G).w X = (c.gW G X).toReal := by simp [state, State.w, State.mk, hx]

end Chart

namespace Models

variable {P : L → Prop} {d : L → ℝ} {D : Degree L}

theorem ne_bot (h : Models P d D) {x} : D x ≠ ⊥ ↔ P x := by
  by_cases hx : P x
  · simp [h.on hx, hx]
  · simp [h.off hx, hx]

theorem unique {D' : Degree L} (h : Models P d D) (h' : Models P d D') : D = D' := by
  ext x
  by_cases hx : P x
  · rw [h.on hx, h'.on hx]
  · rw [h.off hx, h'.off hx]

theorem level [MetricSpace L] [RankMetric L]
    (h : Models P d D) (r : ℝ) : IsClosed {x | P x ∧ r ≤ d x} := by
  convert D.upperSemicontinuous.isClosed_preimage r using 1
  ext x
  change (P x ∧ r ≤ d x) ↔ ↑r ≤ D x
  by_cases hx : P x
  · simp [hx, h.on hx]
  · simp [hx, h.off hx]

theorem of_level [m : MetricSpace L] [RankMetric L] (h : GoodRaw P d)
    (hl : ∀ r : ℝ, IsClosed {x | P x ∧ r ≤ d x}) : ∃ D, Models P d D := by
  cases (metric_eq_ranked (m := m))
  let := Ranked.metricSpace L
  classical
  let f (x : L) : EReal := if P x then d x else ⊥
  have hf (x) : f x ≠ ⊤ := by unfold f; split <;> simp
  refine ⟨⟨f, by simp [f,h.bot,h.zero], by simp [f,h.top], ?_, ?_, ?_⟩,
    ⟨fun hx => ite_eq_left hx, fun hx => ite_eq_right hx⟩⟩
  · obtain ⟨C,hC⟩ := h.bounded
    refine ⟨C, fun x => ?_⟩
    unfold f
    split
    · exact_mod_cast hC x (by assumption)
    · exact bot_le
  · intro x y
    by_cases hx : P x; swap
    · simp [f,hx]
    by_cases hy : P y; swap
    · simp [f,hy]
    simp only [f, ite_eq_left hx, ite_eq_left hy, ite_eq_left (h.sup hx hy), ite_eq_left (h.inf hx hy)]
    exact_mod_cast h.supermod hx hy
  · apply upperSemicontinuous_iff_isClosed_preimage.mpr
    intro r
    induction r with
    | bot => simp
    | top =>
      convert isClosed_empty using 1
      ext x; simp [hf]
    | coe r =>
      convert hl r using 1
      ext x
      by_cases hx : P x <;> simp [f,hx]

