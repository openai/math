module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.Spec
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.API
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.API
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.Accounting
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Supports
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.PsiPL
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Derived
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Support

/-!
# Price secant for pulse saturation

A two-cost argument. Use a conditioning probe on Y to enable
propagation and depth transfer. We probe o at a varying scale t
and use two nearby points:

* At c this is free over the conditioning probe.
* At c(1+σ) we can transmit a boosted depth to b on the target region.

The mirror budget constrains how cheaply this latter depth can be
available. By extrapolation we will get a lower bound at the
desired scale τ, hence also on the finite read cost.

See `Accounting` for controlling the two costs (of conditioning
and completion) and this extrapolation itself. Here we implement
the argument with the probe rules.
-/

open OAI.NumberTheory.Transcendence.Tensor
open Filter Topology

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open Probes

namespace Secant

variable {q : ℕ} (p : Params q)

/-! ## Probes -/

private def coord (i : Fin 2) : PL := ⟨fun P => P i, by
  convert IsPL.pair ⟨PiLp.single 2 i (1 : ℝ), 0⟩ using 1
  ext; simp [EuclideanSpace.inner_single_left]⟩

private def divPL (f : PL) (r : ℝ) : PL := ⟨fun P => f P / r, by
  simp only [div_eq_inv_mul]
  exact f.isPL.smul r⁻¹⟩

private def taperPL (a : ℝ) (f : PL) : PL :=
  p.psiPL f ⊓ (p.B ^ 4 • ((f - PL.const (1 + a)) ⊓ (PL.const (q - a) - f))) ⊔ 0

private lemma probe_taper {a : ℝ} (ha : 0 ≤ a) {f : PL} (hf : f 0 = 0) :
    IsProbe (taperPL p a f) where
  nonneg _ := taper_nonneg p
  bounded := ⟨q, fun _ => taper_bdd p ha⟩
  vanishes := by
    change ∀ᶠ P in 𝓝 0, taper p a (f P) = 0
    filter_upwards [f.continuous.continuousAt (x := 0) |>.eventually
      (gt_mem_nhds (show f 0 < 1 + a by rw [hf]; positivity))] with P h
    exact le_antisymm (le_of_not_gt fun e => h.not_ge (taper_pos p e).1.le) (taper_nonneg p)

/-- The conditioning probe `seed`, used on Y. -/
private def xProfile : PL := p.c • taperPL p 0 (coord 0)

private lemma probe_x : IsProbe (xProfile p) :=
  (probe_taper p le_rfl rfl).smul p.c_pos.le

/-- Wave profile Φ used to probe the output (at varying scales).
Cut with the aperture profile F directly since we don't need
a saturation statement throughout the upper cone. -/
private def wave (F : Profile) : PL :=
  F.toPL ⊓ ((p.k : ℝ) • taperPL p p.eta (divPL (coord 0) p.k))

private lemma wave_apply (F : Profile) (P : Plane) :
    wave p F P = min (F P) (p.k * taper p p.eta (P 0 / p.k)) := rfl

private lemma probe_wave (F : Profile) : IsProbe (wave p F) := by
  have h : divPL (coord 0) p.k 0 = 0 := zero_div _
  have ht := (probe_taper p p.eta_pos.le h).smul (kpos p).le
  refine ⟨fun P => le_min (F.nonneg P) (ht.nonneg P), ?_, ?_⟩
  · obtain ⟨b, hb⟩ := ht.bounded
    exact ⟨b, fun P => min_le_of_right_le (hb P)⟩
  · filter_upwards [ht.vanishes] with P hP
    rw [wave, PL.inf_apply, hP]
    exact min_eq_right (F.nonneg P)

private def rhoPL : PL :=
  divPL (|coord 0| ⊔ divPL |coord 1| (p.T + 1)) p.k

/-! ## Comparing profiles to depths -/

private lemma x_ge_base (P : Plane) : p.seedBase P ≤ xProfile p P := by
  rw [Params.seedBase]
  split
  · rename_i h
    change _ ≤ p.c * taper p 0 (P 0)
    rw [taper_eq p le_rfl (by simpa using h.1) (by simpa using h.2)]
  · exact (probe_x p).nonneg P

private lemma wave_le_seed (F : Profile) (P : Plane) :
    (p.c • wave p F) P ≤ max (p.seedDep p.k P) 0 := by
  rw [PL.smul_apply, wave_apply]
  apply (mul_le_mul_of_nonneg_left (min_le_right _ _) p.c_pos.le).trans
  obtain h | h := le_or_gt (taper p p.eta (P 0 / p.k)) 0
  · rw [le_antisymm h (taper_nonneg p), mul_zero, mul_zero]
    exact le_max_right _ _
  obtain ⟨h₁, h₂, h₃⟩ := taper_pos p h
  have := p.eta_pos
  apply le_max_of_le_left
  rw [Params.seedDep, ite_eq_left ⟨by linarith, by linarith⟩, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left h₃ (mul_nonneg p.c_pos.le (kpos p).le)

private def plus := p.c * (1 + p.sigma)

private lemma plus_nonneg : 0 ≤ plus p :=
  mul_nonneg p.c_pos.le (add_nonneg zero_le_one p.sigma_pos.le)

private lemma target_le {F : Profile} (hap : ApertureProfile F) {P : Plane}
    (ht : P ∈ target p) :
    depth p P ≤ min ((plus p • wave p F) P) (p.boostDep P) := by
  have hb : P ∈ p.boostRegion := by
    obtain ⟨hs, h₁, h₂⟩ := ht.2
    exact ⟨target_band p ht, (le_div_iff₀ hs).mpr (by linarith),
      le_trans ((div_le_iff₀ hs).mpr h₂) (T_ge p)⟩
  have hw : (p.k : ℝ) * p.psi (P 0 / p.k) ≤ P 0 :=
    (mul_comm _ _).le.trans ((le_div_iff₀ (kpos p)).mp
      (p.psi_upper (div_nonneg ht.2.1.le (kpos p).le)))
  rw [PL.smul_apply, wave_apply, taper_band p ht p.eta_pos.le le_rfl,
    hap.eqOn ht.2, min_eq_right hw, Params.boostDep, Set.indicator_of_mem hb,
    plus, ← mul_assoc, min_self]
  exact depth_boosted p ht

private lemma yWall_le (P : Plane) : yWall p P ≤ p.Kin.support P := by
  suffices p.W * yWall p P ≤ p.Kin.support P from
    (le_mul_of_one_le_left (le_max_right _ _) (W_ge p)).trans this
  simp only [yWall, mul_max_of_nonneg _ _ p.W_pos.le, mul_zero]
  exact max_le (max_le (p.Kin_diagonal P) ((p.Kcom_lower P).trans
    (Cell.support_mono p.Kcom_le_Kin P))) (p.Kin.support_nonneg P)

/-! ## Conditioned depths -/

variable {p} {n : ℕ} {E : Type} {V : View Plane E}
  {s : Setup p V n (ZMod q)} {o : Sig n E (ZMod q)}

section
variable (prop : ProbePropagation)
variable {D : Depth q E} (hs : D.Supports V)
variable (hx : ∀ j, D.Has (D.ι (s.Y j)) (xProfile p))
include prop hs hx

private lemma seeded : s.Seeded D :=
  prop.seed s hs (fun j => (hx j).mono (x_ge_base p))

/-- Output is already available at scale c. -/
private lemma output_depth (ho : Pulse s o) (F : Profile) (j) :
    D.Has (D.ι (o j)) (p.c • wave p F : PL) :=
  (seeded prop hs hx ho.derived le_rfl (by omega) j).nonneg.mono (wave_le_seed p F)

/-- Depth transmitted to b, given output at the boosted scale. -/
private lemma transmitted [Fact q.Prime] (transfer : DepthTransfer) (ho : Pulse s o)
    {F : Profile} (hap : ApertureProfile F) (j)
    (hw : D.Has (D.ι (o j)) (plus p • wave p F : PL)) :
    D.Has (D.ι (s.b j)) (depth p) := by
  -- The three sources of depth are the common wall, baseline, and o − (o − b).
  have dw : D.Has (D.ι (s.b j)) (wall p) :=
    (hs (s.held_b j)).mono (fun P => max_le (p.Kcom_horizontal P) (p.Kcom.support_nonneg P))
  have db : D.Has (D.ι (s.b j)) (baseline p) :=
    prop.base s hs (fun t u => (le_abs_self _).trans
      ((taper_lipschitz p 0).dist_le_mul t u)) hx j
  have dt := hw.sub (transfer ho hs (seeded prop hs hx) j)
  rw [Pi.sub_apply, ← map_sub, sub_sub_cancel] at dt
  refine ((dw.sup db).sup dt).mono fun P => ?_
  by_cases ht : P ∈ target p
  · exact le_max_of_le_right (target_le p hap ht)
  apply le_max_of_le_left
  rcases le_total (P 0) 0 with h | h
  · exact le_max_of_le_left (depth_wall p h).le
  · exact le_max_of_le_right (depth_baseline p h ht)

end

end Secant

/-! ## Prices -/

open Secant
open Function (swap)

/-- The price secant for pulse saturation. -/
public theorem pulseSaturation (prop : ProbePropagation) (transfer : DepthTransfer)
    (rules : Rulebook) : PulseSaturation := by
  intro q _ p hB τ ht ht' n E _ _ V s o ho J mirror F hap
  obtain ⟨R⟩ := rules q J E V
  let X := singleBand (swap s.Y) (xProfile p)
  let O (t : ℝ) := singleBand (swap o) (t • wave p F)
  have hX : Good X := .singleBand _ (probe_x p)
  have hw := probe_wave p F
  have hO {t : ℝ} (h : 0 ≤ t) : Good (O t) := .singleBand _ (hw.smul h)
  -- Conditioning costs at most 'charge' per lane.
  have addX {B} (h : Good B) : R.cost (X ∪ B) ≤ R.cost B + n * charge p := by
    have hinc := R.inc_band h (probe_x p) (swap s.Y) (measurable_yWall p)
      (fun _ => le_max_right _ _) (fun j => (R.supports B (s.hY j)).mono (yWall_le p))
    rwa [Nat.card_fin, Set.union_comm] at hinc
  refine price_secant p hB ht ht' (E := fun t => R.cost (X ∪ O t))
    (R.convex hX hw (swap o)) ?_ ?_ ?_
  · -- Free conditioned extension at the base scale.
    have hu : R.cost X ≤ n * charge p := by
      simpa only [Set.union_empty, R.empty, zero_add] using addX Good.empty
    have hf := hw.smul p.c_pos.le
    have hinc := R.inc_band hX hf (swap o) (PL.continuous _).measurable hf.nonneg
      (output_depth prop (R.supports X) (R.request_band _ (Set.Subset.refl X)) ho F)
    apply le_trans _ hu
    simpa using hinc
  · -- Use transmission to save on completion at the boosted scale.
    have hb := hX.union (hO (plus_nonneg p))
    have hc := R.complete hb (swap s.b) (measurable_depth p) (depth_nonneg p)
      (fun j => transmitted prop (R.supports _) (R.request_band _ Set.subset_union_left)
        transfer ho hap j (R.request_band _ Set.subset_union_right j))
      !₂[-1, 1] (rhoPL p) (rho_smul p) (fun _ => rho_pos p)
    have hi (P : Plane) : inner ℝ !₂[-1, 1] P = P 1 - P 0 := by
      simp [plane_inner, sub_eq_add_neg, add_comm]
    apply le_trans mirror
    simpa only [hi, Nat.card_fin] using! hc
  · -- The finite read pays for the unconditioned output probes.
    have ht0 : 0 ≤ τ := (inv_nonneg.mpr p.B_pos.le).trans ht
    refine (addX (hO ht0)).trans (add_le_add (R.compare _ (hw.smul ht0) _ ?_) le_rfl)
    intro P
    rw [F.scale_apply ht0]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) ht0

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
