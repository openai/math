module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecificLimits.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open SharedCat Filter Topology

variable {α β : Type*} {L K : Type*}
variable [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
variable [CompleteLattice K] [MetricSpace K] [LengthLattice K] [CompleteSpace K]

variable {φ : L → K}

namespace Score

/-- The membership constraint. -/
def ramp (Z : Score K) (n : ℕ) :=
  (Z.scale (((n : ℝ)+1)^2)).shift (n+1)

omit [MetricSpace K] [LengthLattice K] [CompleteSpace K] in
lemma level_ramp (Z : Score K) (n : ℕ) (t) :
    (Z.ramp n).level t = Z.level ((t-(n+1))/(n+1)^2) := by
  rw [ramp, level_shift, level_scale _ (by positivity)]

lemma tendsto_ramp (Z : Score K) (t : ℝ) :
    Tendsto (fun n => (Z.ramp n).level t) atTop (𝓝 (Z.level 0)) := by
  have hn : Tendsto (fun n : ℕ => (t-(n+1))/(n+1)^2) atTop (𝓝[<] (0:ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      convert ((h.pow 2).const_mul t).sub h using 1
      · ext n
        field_simp
      · simp
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)] with n h
      change (t-(n+1))/(n+1)^2 < 0
      exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  simp only [level_ramp]
  exact (Z.tendsto_level_left 0).comp hn

lemma masked_inf_ramp (h : IsEnlargement φ)
    {Z : Score K} (hz : Z.level 0 = φ ⊤) {f : Score L} {g : Score K}
    (hl : ∀ t, g.level t ⊓ φ ⊤ = φ (f.level t)) (hb : g.Bounded) :
    Masked φ f (fun n => g ⊓ Z.ramp n) := by
  obtain ⟨_,b,-,hb⟩ := hb
  apply Masked.of_level h (fun _ => inf_le_left.trans hb)
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop b)] with n hn
    intro t
    rcases le_or_gt t b with ht|ht
    · rw [level_inf, level_ramp, ← hl, ← hz]
      exact inf_le_inf le_rfl (Z.antitone (div_nonpos_of_nonpos_of_nonneg (by linarith)
        (by positivity)))
    · rw [← hl]
      refine inf_le_left.trans ((hb t).trans ?_)
      rw [level_const, _root_.ite_eq_right ht.not_ge]
      exact bot_le
  · intro t
    rw [← hl, ← hz]
    exact tendsto_const_nhds.inf_nhds (Z.tendsto_ramp t)

lemma masked_const_inf_ramp (h : IsEnlargement φ)
    {Z : Score K} (hz : Z.level 0 = φ ⊤) (b : ℝ) :
    Masked φ (const b) (fun n => const b ⊓ Z.ramp n) := by
  refine masked_inf_ramp h hz ?_ (.const _)
  intro t
  rw [level_const, level_const]; split <;> simp [h.bot]

end Score

namespace Term

def ramp (Z : Term β) (n : ℕ) : Term β :=
  (Z.scale (((n : ℝ)+1)^2)).shift (n+1)

@[simp] lemma vars_ramp (Z : Term β) (n : ℕ) : (ramp Z n).vars = Z.vars := rfl

/-- Approximate evaluation in the smaller system. -/
def maskWith (Z : Term β) (k : α → Term β) : Term α → ℕ → Term β
  | atom a, n => (k a).inf (Z.ramp n)
  | const c, n => (const c).inf (Z.ramp n)
  | shift e c, n => (Z.maskWith k e n).shift c
  | scale e c, n =>
      let b := (Z.maskWith k e n).scale c
      if 0 < c then b else b.inf (Z.ramp n)
  | inf e f, n => (Z.maskWith k e n).inf (Z.maskWith k f n)
  | add e f, n => (Z.maskWith k e n).add (Z.maskWith k f n)

lemma vars_maskWith [DecidableEq β] (Z : Term β) (k : α → Term β) (e) (n) :
    (Z.maskWith k e n).vars = (e.bind k).vars ∪ Z.vars := by
  induction e <;> simp [maskWith, vars_inf, vars_add, *]
  · split <;> simp [vars_inf, *, Finset.union_assoc]
  · ext; simp; tauto
  · ext; simp; tauto

lemma mem_vars_maskWith (Z : Term β) (k : α → Term β) (e) (n) (b) :
    b ∈ (Z.maskWith k e n).vars ↔ (∃ a ∈ e.vars, b ∈ (k a).vars) ∨ b ∈ Z.vars := by
  classical
  rw [vars_maskWith, Finset.mem_union, mem_vars_bind]

variable {v : α → Score L}

lemma masked_maskWith (e : Term α) (h : IsEnlargement φ)
    {w : β → Score K} {Z : Term β} (hz : (Z.eval w).level 0 = φ ⊤)
    {k : α → Term β} (hb : ∀ a ∈ e.vars, ((k a).eval w).Bounded)
    (hk : ∀ a ∈ e.vars, ∀ t, ((k a).eval w).level t ⊓ φ ⊤ = φ ((v a).level t)) :
    Score.Masked φ (e.eval v) (fun n => (Z.maskWith k e n).eval w) := by
  induction e with
  | atom a => exact Score.masked_inf_ramp h hz (hk a (by simp)) (hb a (by simp))
  | const c => exact Score.masked_const_inf_ramp h hz c
  | shift e c ih => exact (ih hb hk).shift c
  | scale e c ih =>
    rcases lt_or_ge 0 c with hc|hc
    · simp only [maskWith, _root_.ite_eq_left hc]
      exact (ih hb hk).scale hc
    · simp only [maskWith, _root_.ite_eq_right hc.not_gt, eval, Score.scale_of_nonpos _ hc]
      exact Score.masked_const_inf_ramp h hz 0
  | inf e f ih jh =>
    exact .inf h (ih (fun a ha => hb a (by simp [ha])) (fun a ha => hk a (by simp [ha])))
      (jh (fun a ha => hb a (by simp [ha])) (fun a ha => hk a (by simp [ha])))
  | add e f ih jh =>
    exact .add h (ih (fun a ha => hb a (by simp [ha])) (fun a ha => hk a (by simp [ha])))
      (jh (fun a ha => hb a (by simp [ha])) (fun a ha => hk a (by simp [ha])))

end Term

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
