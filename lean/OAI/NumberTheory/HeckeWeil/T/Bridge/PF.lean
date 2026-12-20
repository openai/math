module
public import OAI.NumberTheory.HeckeWeil.T.Bridge.Hub

/-!
# Compensated volume inequality
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor Arith
open Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {H : ExactPrice Site K} {t : ℝ} {ht : 0 < t}

open Gen

namespace Thermal
open Bottleneck
variable (τ : Thermal H big ht) {S : Finset (Place K)}
variable {R I : Type} [Finite R] [Finite I] {s : Finset Plane}

variable {g : Gen K R} {b : g.X → I}

lemma paid (r : ℝ) (hS : Admissible S) (hg : g.Full) :
    Tendsto (fun J => weight S * H.law.hubReal r g J - hot τ S g r J + t / 2 * capacity R)
      atTop (𝓝 (-(∑ v ∈ S, v.weight *
        ((τ.localLaw v).vol r (g.map (emb v)) - H.law.vol r g)))) := by
  have lim := tendsto_finsetSum S (fun v _ =>
    (((τ.localLaw v).net_lim r (hg.map (emb v))).sub (H.law.net_lim r hg)).const_mul v.weight)
  refine lim.neg.congr (fun J => ?_)
  rw [hot, weight, ← Shuttle.sum_c hS ht, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Law.net, Law.net, rent, rent, (Tariff.cold K).c_nonarch not_false, capacity]
  ring

omit [NumberField K] in
lemma cold_two (H : ExactPrice Site K) (r : ℝ) {g' : Gen K R}
    (hg : g.Full) (hg' : g'.Full) (x y : ℝ) :
    Tendsto (fun J => H.law.hubReal r g (J + x) + (y - x) * capacity R -
        H.law.hubReal r g' (J + y))
      atTop (𝓝 (H.law.vol r g - H.law.vol r g')) := by
  have t (a : ℝ) : Tendsto (· + a) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  refine (((H.law.net_lim r hg).comp (t x)).sub ((H.law.net_lim r hg').comp (t y))).congr
    (fun J => ?_)
  rw [Function.comp_apply, Function.comp_apply, Law.net, Law.net, rent, rent, capacity]
  ring

lemma pf [Nonempty R] (r : ℝ) (hS : Admissible S) (hg : g.Full) (hs : g.In s)
    (hint : ∀ v : Place K, v ∉ S → ∀ i x, v.abv (g.T i x) ≤ 1)
    (tile : g.TilesBy b) (w : I → ℝ) (hw : ∑ᶠ x, Real.exp (-w (b x)) ≤ Nat.card R)
    {η : ℝ} (hη : 0 < η) {u : g.X → ℝ} (hu : g.view.Score u)
    (eqn : ∀ x, u x = g.s x + η * w (b x)) {d : ℝ} (hd : 0 < d) :
    -(∑ v ∈ S, v.weight) *
      (2 * d * ((H.law.vol r (g.rescore u hu) - H.law.vol r g) / η) +
        20 * tariffUnit r t s * Real.log (Nat.card I)) -
      t ^ 2 / d * Real.log (Nat.card g.X) ≤
    ∑ v ∈ S, v.weight * ((τ.localLaw v).vol r (g.map (emb v)) - H.law.vol r g) := by
  have lhs := τ.paid r hS hg
  have bias := cold_two H r (show (g.rescore u hu).Full from hg) hg (2 * d) (2 * d)
  have err := cold_two H r hg hg 0 (2 * d)
  simp only [sub_self, zero_mul, add_zero] at bias
  simp only [add_zero, sub_zero, sub_self] at err
  have e : Tendsto (fun J : ℝ => J⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have debt := ((bias.add e).div_const η).const_mul (2 * d)
  have extra := (e.add_const (2 * loss r t s I)).const_mul 2
  have rhs := (((debt.add extra).add (err.abs.const_mul 2)).const_mul (weight S)).add_const
    (t ^ 2 / d * capacity g.X)
  have limit := le_of_tendsto_of_tendsto lhs rhs
    ((eventually_gt_atTop 0).mono (fun J hJ =>
      finite_hub τ r hS hg hs hint tile w hw hη hu eqn hd J _ rfl (inv_pos.mpr hJ)))
  rw [abs_zero] at limit
  have nn := mul_nonneg (weight_nn S) (loss_nn r ht s I)
  unfold loss capacity weight at nn limit
  linear_combination limit + 16 * nn

end Thermal

end OAI.NumberTheory.HeckeWeil.T
