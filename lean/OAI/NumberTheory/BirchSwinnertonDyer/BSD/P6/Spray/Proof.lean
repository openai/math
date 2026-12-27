module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Flash
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Grain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Baseline
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Moment.Theorem

/-!
# The power comparison

Take ultralimits of the single moments. By geometric comparison
these work for *any* Ray. Put together with the paired comparison:
this tests the distinguished discrepancy against those very edges we
got by twisting the ordered Kummer cup.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Plate

namespace BSD.P6.Spray

open BSD.Common Filter _root_.Topology Topology
open scoped BSD.Common.Analytic

open Esis Polar Edge Garden

attribute [local instance] kiteFact

open Sing Scint

variable {p : Nat.Primes} {s : Stair p} {g : Tail s} {d₀ : Smoother s} {t : ℕ}

namespace Shard

variable (r : Shard d₀)

lemma moment_tw (j) (σ) :
    PadicInt.toZModPow j ((cyc ℚ p σ).val ^ (t+1)) = (r.moment Vista.qq j t).tw σ := by
  rw [map_pow, cyc_toZModPow, tw_moment, MonoidHom.pow_apply]
  rfl

variable {r} {x : (vine (s.D 0) t).B here ℤ_[p]}
  (hx : Print (vine (s.D 0) t) p x (fun j => (r.moment Vista.qq j t).betti))
include hx

lemma print_deg : ((vine (s.D 0) t).B here _).Deg ((t+1:ℕ):ℤ) x :=
  hx.deg (Et.ft _ _) (fun j => by
    rw [← r.deg_moment Vista.qq j t]
    exact (r.moment Vista.qq j t).deg_betti)

lemma print_signed (h) :
    ((family (s.D 0) t).turn h).B here _ x = h.sign • x :=
  (hx.B ((family (s.D 0) t).turn h)).unique (Et.ft _ _) (hx.zsmul h.sign) fun j =>
    (betti_pull (r.moment Vista.qq j t) ((family (s.D 0) t).turn h)).symm.trans
      ((congrArg betti (r.moment_signed Vista.qq j t h)).trans (betti_iscale ..))

lemma print_fixed (σ) :
    (cyc ℚ p σ).val ^ (t+1) •
      (vine (s.D 0) t).gact (algebraMap ℚ Qbar) _ σ x = x := by
  refine ((hx.gact σ).smul ((cyc ℚ p σ).val ^ (t+1))).unique (Et.ft _ _) hx fun j => ?_
  have h := (r.moment Vista.qq j t).fixed_betti σ
  rw [Vista.act_qq, ← moment_tw] at h
  exact h

lemma print_eq {a}
    (ha : (family (s.D 0) t).Ray (bean (t+1) d₀.c (r.P 0)) a) :
    bCoeff _ (algebraMap ℤ_[p] ℚ_[p]).toAddMonoidHom x =
      bCoeff _ (algebraMap ℚ ℚ_[p]).toAddMonoidHom a := by
  refine Moment.geometric_moment r x (print_deg hx) (print_signed hx) (print_fixed hx)
    (fun n => ?_) ha
  obtain ⟨j, f, e⟩ := (hx n).exists
  exact ⟨j, f, _, r.moment_film Vista.qq j t, e⟩

omit hx in
/-- Existence of the integral limiting moment; agrees after inverting p with
any Eisenstein input as in `Ray`. -/
theorem prints (r : Shard d₀) (t : ℕ) :
    ∃ x, Print (vine (s.D 0) t) p x (fun j => (r.moment Vista.qq j t).betti) ∧
      ∀ a, (family (s.D 0) t).Ray (bean (t+1) d₀.c (r.P 0)) a →
        bCoeff _ (algebraMap ℤ_[p] ℚ_[p]).toAddMonoidHom x =
          bCoeff _ (algebraMap ℚ ℚ_[p]).toAddMonoidHom a := by
  obtain ⟨x, hx⟩ := Print.exists (vine (s.D 0) t) p (fun j => (r.moment Vista.qq j t).betti)
  exact ⟨x, hx, fun _ ha => print_eq hx ha⟩

end Shard

variable (k : Kite g)

namespace Kite

/-- A pointwise ultralimit of rising edges is still an actual
rising edge at every finite level. -/
lemma sends_print
    {e : ∀ j : ℕ, GalAbs ℚ → (vine (s.D 0) 0).B here (ZMod (p.val ^ j))}
    (he : ∀ j, (k.rise Vista.qq t j).Sends (e j))
    {y : GalAbs ℚ → (vine (s.D 0) 0).B here ℤ_[p]}
    (hy : ∀ σ, Print (vine (s.D 0) 0) p (y σ) (fun j => e j σ))
    (n : ℕ) :
    (k.rise Vista.qq t n).Sends
      (fun σ => bCoeff _ (PadicInt.toZModPow n).toAddMonoidHom (y σ)) := by
  refine Tint.reduce_functions (S := (Dia.of (vine (s.D 0) 0)).pt here) (p := p) (y := e)
    hy n (k.rise Vista.qq t n).finite_sends ?_
  intro j h
  have he' := (he j).coeff (ZMod.castHom (pow_dvd_pow p.val h) (ZMod (p.val ^ n)))
  rw [k.coeff_rise Vista.qq t h] at he'
  exact he'

end Kite

variable {E : EC ℚ}

-- Stated with t positive as in the application; the discrepancy
-- calculation itself for this lantern does not need positivity.
theorem Kite.power_comparison_impl (k : Kite g) (φ : Pose s E) {t : ℕ} (_ht : 0 < t) :
    ∃ z : GalAbs ℚ → Betti (E.pt here) ℤ_[p],
      (∀ j, ∃ y, (k.rise Vista.qq t j).Sends y ∧ ∀ σ,
        bCoeff _ (PadicInt.toZModPow j).toAddMonoidHom (z σ) =
          (φ.feedsLow 0 here).pour _ (y σ)) ∧
      ∀ a b, (family (s.D 0) t).Ray (bean (t+1) g.l.c (k.P 0)) a →
        (family (s.D 0) t).Ray (bean (t+1) g.r.c (s.Q 0)) b →
        (family (s.D 0) t).lantern.Lit (φ.feedsHigh t here) p a b
          (fun σ => bCoeff _ (algebraMap ℤ_[p] ℚ_[p]).toAddMonoidHom
            ((-1:ℤ)^(t*(t+1)/2+t) • z σ)) := by
  -- Finite-level edges
  choose f e hf he poured using fun j => k.paired_comparison Vista.qq j t φ
  -- Pointwise ultralimits
  choose x hx using fun σ => Print.exists (vine (s.D 0) t) p (fun j => f j σ)
  choose y hy using fun σ => Print.exists (vine (s.D 0) 0) p (fun j => e j σ)
  refine ⟨fun σ => (φ.feedsLow 0 here).pour _ (y σ),
    fun j => ⟨_, k.sends_print he hy j,
      fun σ => ((φ.feedsLow 0 here).pour_bCoeff ..).symm⟩, ?_⟩
  -- Poured comparison still holds
  have hp σ : (φ.feedsHigh t here).pour _ (x σ) =
      (-1:ℤ)^(t*(t+1)/2+t) • (φ.feedsLow 0 here).pour _ (y σ) :=
    ((hx σ).pour E.qp (φ.feedsHigh t here)).unique (Et.ft _ _)
      (((hy σ).pour E.qp (φ.feedsLow 0 here)).zsmul _) (fun j => poured j σ)
  -- Slant comparison at the ultralimit
  obtain ⟨_, hc, hc'⟩ := k.left.prints t
  obtain ⟨_, hd, hd'⟩ := k.right.prints t
  have htw j σ : PadicInt.toZModPow j ((cyc ℚ p σ).val ^ (2*(t+1))) =
      (k.left.moment Vista.qq j t * k.right.moment Vista.qq j t).tw σ := by
    rw [tw_mul, MonoidHom.mul_apply, ← Shard.moment_tw, ← Shard.moment_tw,
      two_mul, pow_add, map_mul]
  obtain ⟨u, outU, inU⟩ := limit_slant (family (s.D 0) t).lantern
    (fun j => k.left.moment Vista.qq j t) (fun j => k.right.moment Vista.qq j t)
    (τ := fun σ => (cyc ℚ p σ).val ^ (2*(t+1))) htw
    (fun j => slant_comparison _ _ _ (k.left.moment_signed Vista.qq j t)
      (k.right.moment_signed Vista.qq j t) (hf j))
    hc hd hx
  -- Divide the lift by the total mass
  intro a b ha hb
  dsimp only
  simp_rw [← hp]
  exact (family (s.D 0) t).lantern.lit_of_integral
    (φ.feedsHigh t here) p (hc' _ ha) (hd' _ hb) u x outU inU

end BSD.P6.Spray

end OAI.NumberTheory.BirchSwinnertonDyer
