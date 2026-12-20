module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Shell

/-!
# Price saturation by adding a long wire

From a given ledger, suppose we can buy a wire at a known incremental
price. Deduce a lower bound on the ledger's cost by taking longer and
longer wires in the axial direction of the shell.
-/

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk.Down

open Filter MeasureTheory OAI.NumberTheory.RankCircuits Spectrum Momentum Topology
open scoped RealInnerProductSpace

variable {S : Scene} (F : Frame S) {p : Nat.Primes} (d : Day S p)
  {α : Type} [Finite α] [Nonempty α]
  {Ω : Set F.M} (sh : Shell p Ω) (x : F.M)

include sh

lemma sat_wire (w : ℝ) (hw : w = Real.log (Nat.card α) / Real.log p.val)
    (v : F.M) :
    cost d (stamp S p (F.site (x+v)) (@id α) + stamp S p (F.site (x-v)) id)
      = ↑(∫ u in Ω, w * |⟪v,u⟫| ∂Λ _) := by
  have e : (fun u => |⟪v,u⟫|) = fun u => ⟪v,u⟫⁺ + ⟪-v,u⟫⁺ := by
    funext u
    rw [inner_neg_left]
    exact (posPart_add_negPart _).symm
  have i (v : F.M) : IntegrableOn (fun u => ⟪v,u⟫⁺) Ω (Λ _) := (sh.inner_int v).pos_part
  have r : dist (x+v) (x-v) = 2 * ‖v‖ := by
    rw [dist_eq_norm, show x+v-(x-v) = (2:ℝ) • v by rw [two_smul]; abel, norm_smul]
    norm_num
  have pos : 0 < Real.log p.val := Real.log_pos (by exact_mod_cast p.property.one_lt)
  rw [cost_stamp_pair d (.apt F.apt (x+v) (x-v)), integral_const_mul, e,
    integral_add (i v) (i (-v)), sh.inner_pos,
    sh.inner_pos, norm_neg, hw, r]
  congr 1
  field_simp
  ring

/-- Saturation. -/
public lemma saturate (l : Ledger S p α)
    (g : F.M → ℝ)
    (w : ℝ) (hw : w = Real.log (Nat.card α) / Real.log p.val)
    (fee : F.M → F.M → ℝ) (int : ∀ v, IntegrableOn (fee v) Ω (Λ _))
    (buyWire : ∀ v, stamp S p (F.site (x+v)) (@id α) + stamp S p (F.site (x-v)) id ≤
      l + cash (∫ u in Ω, fee v u ∂Λ _))
    (dom : F.M → ℝ) (i : IntegrableOn dom Ω (Λ _))
    (b : ∀ v u, u ∈ Ω → |w * |⟪v,u⟫| - fee v u| ≤ dom u)
    (stable : ∀ u ∈ Ω, ∃ R, ∀ v, R ≤ |⟪v,u⟫| → w * |⟪v,u⟫| - fee v u = g u) :
    (↑(∫ u in Ω, g u ∂Λ _) : EReal) ≤ cost d l := by
  have j (v : F.M) : IntegrableOn (fun u => w * |⟪v,u⟫|) Ω (Λ _) :=
    (sh.inner_int v).abs.const_mul _
  have point (v : F.M) :
      (↑(∫ u in Ω, w * |⟪v,u⟫| - fee v u ∂Λ _) : EReal) ≤ cost d l := by
    have h := buyWire v
    rw [← neg_neg (∫ u in Ω, fee v u ∂Λ _), ← cash_move] at h
    have t := cost_mono d h
    rw [cost_cash, sat_wire F d sh x w hw] at t
    rwa [integral_sub (j v) (int v), sub_eq_add_neg, EReal.coe_add]

  obtain ⟨r,hr⟩ : ∃ r : F.M, ∀ u ∈ Ω, 0 < |⟪r,u⟫| := by
    obtain ⟨r,_,a,h,rfl⟩ := sh
    exact ⟨r, fun _ hu => h.trans hu.1⟩
  let V (n : ℕ) := (n:ℝ) • r
  refine le_of_tendsto' (x := atTop) ?_ (fun n => point (V n))
  apply EReal.tendsto_coe.mpr
  apply tendsto_integral_of_dominated_convergence dom
    (fun n => ((j _).sub (int _)).aestronglyMeasurable) i
  · intro n
    filter_upwards [ae_restrict_mem sh.meas] with u hu
    exact b _ u hu
  · filter_upwards [ae_restrict_mem sh.meas] with u hu
    obtain ⟨R,h⟩ := stable u hu
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [((tendsto_natCast_atTop_atTop.atTop_mul_const
      (hr u hu)).eventually (eventually_ge_atTop R))] with n hn
    refine (h (V n) ?_).symm
    unfold V
    rw [real_inner_smul_left, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact hn

end OAI.NumberTheory.BSD.RADCOM.Dusk.Down
