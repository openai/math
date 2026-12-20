module

public import Mathlib.Topology.Order.WithTop
public import OAI.NumberTheory.BSD.Prob.Energy.Defs
import OAI.NumberTheory.BSD.C11.D.Surface.Layer
import OAI.NumberTheory.BSD.C11.D.Surface.Integral

/-!
# Regularity from a lower bound on decreasing test spreads
-/

set_option autoImplicit false
namespace OAI.NumberTheory.BSD.Degree
open MeasureTheory Filter HeckeWeil.AR ShaFiniteness
open scoped NNReal Topology

/-- If spread scores decrease to the degree and keep a common lower bound
on a flag, the flag is regular there and keeps that lower bound. -/
public theorem le_spread_of_scores {L : Type*} [RankLat L] (D : Degree L)
    (f : ℕ → L → ℝ) (hb : ∀ n, f n ⊥ = 0) (ht : ∀ n, f n ⊤ = D.d ⊤)
    (hlip : ∀ n, ∃ C, LipschitzWith C (f n))
    (ha : Antitone f)
    (hlim : ∀ x, Tendsto (fun n => (f n x : WithBot ℝ)) atTop (𝓝 (D.extd x)))
    (P : F L) (c : ℝ) (hc : ∀ n, c ≤ ShaFiniteness.spread (f n) P) :
    D.Regular P ∧ c ≤ D.spread P := by
  have a : Antitone (fun n => layer (f n) P) := by
    intro n m hnm t
    change layer (f m) P t ≤ layer (f n) P t
    rw [layer, layer, ht, ht]
    exact sub_le_sub (ha hnm _) le_rfl
  obtain ⟨g,hg,t,le⟩ := C11.D.Surface.integral_ge_of_antitone _
    (fun n => integrable_layer_lipschitz (hlip n).choose_spec (hb n) P)
    a c hc
  have both : ∀ᵐ x : ℝ, D.reg (cut P x) ∧ g x = layer D.d P x := by
    filter_upwards [t] with x hx
    let k := if x ≤ 0 then D.d ⊤ else 0
    have hx' : Tendsto (fun n => f n (cut P x)) atTop (𝓝 (g x + k)) := by
      simpa [layer, ht, k] using hx.add_const k
    have e : D.extd (cut P x) = ((g x + k : ℝ) : WithBot ℝ) :=
      tendsto_nhds_unique (hlim _) ((WithBot.continuous_coe.tendsto _).comp hx')
    have hreg := D.extd_ne_bot.mp (by rw [e]; exact WithBot.coe_ne_bot)
    rw [D.extd_eq hreg] at e
    exact ⟨hreg, (eq_sub_iff_add_eq.mpr (WithBot.coe_inj.mp e).symm)⟩
  have eq : g =ᵐ[volume] layer D.d P := both.mono fun _ h => h.2
  exact ⟨⟨both.mono fun _ h => h.1, hg.congr eq⟩,
    le.trans_eq (integral_congr_ae eq)⟩

end OAI.NumberTheory.BSD.Degree
