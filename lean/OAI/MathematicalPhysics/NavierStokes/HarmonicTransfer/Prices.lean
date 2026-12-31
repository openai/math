module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Density.AreaCoordinatesOnDisks
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PlaneAv
public import OAI.Analysis.AsymptoticField.OpenImage
import OAI.Analysis.AsymptoticField.Implicit
import OAI.Analysis.AsymptoticField.Proper

/-!
# Prices for the disk density correction

First a general calculus (`Pricing.Fare`) for local planar charts with
archimedean costs. A fare of e.g. `clogN ^ n` says that steps of size
`(clogN ^ n)⁻¹` are affordable for all positive-order jets; it also
controls the inverse Jacobian determinant.

Then densities. We flatten an `Ink` (density with global positive lower
bound and priced jets on limited inputs) at explicit price. In particular,
at unit price we recover the ordinary-scale result (`Density.avr`).
For the maps jointly with a parameter there needn't be joint jet
control; continuity and differentiability in that parameter are handled
independently of our prices (`Moment`).
-/

open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Meridian

open Analysis.AsymptoticField Set
open scoped FastNormed FastCol FastAv Topology

variable [Scale]

namespace Pricing

/-!
## Jet bounds on coupons of explicit archimedean cost

For uniformity of the exponent in the folding geometry (`FoldingLayer.Geo`), we need
more than polylog Lipschitz estimates. We track all spatial orders
together, using steps of an explicitly priced size.

A local orientation-preserving chart has `Fare C` (for an amount C ≳ 1) if:
* its positive-order jets on steps ≼ₐ C⁻¹ have size ≼ₐ 1;
* its Jacobian dominates C⁻¹.

This composes at product cost. We prove explicit power costs for
inversion; we also give utilities to price composites of scalar jets.
-/

section
variable {X X₀ : Type} [Model X (fun _ => X₀)] [NormedAddCommGroup X₀] {r s : 𝓡}

abbrev coin (r : 𝓡) : Set X := VScale.arch.ball r

lemma coin_le (h : s ≼ₐ r) : (coin s : Set X) ⊆ coin r :=
  fun d (hd : cmag d ≼ₐ s) => show cmag d ≼ₐ r by actrop [hd, h]

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [NormedSpace ℝ X₀] [ModelNorm X (fun _ => X₀)]
variable {Y Y₀ : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [Model Y (fun _ => Y₀)] [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
  [ModelNorm Y (fun _ => Y₀)]

/-- Spatial jets at radius r valued at most A to all orders. -/
abbrev JetBill (r : 𝓡) (f : X → Y) (x : X) (A : 𝓡) :=
  VJet .arch (coin r) f x A

/-- Like `JetBill`, but ignoring value (order zero). -/
abbrev Toll (r : 𝓡) (f : X → Y) (x : X) (A : 𝓡) :=
  VJetOffset .arch (coin r) f x A

variable {A B : 𝓡} {f : X → Y} {x : X}

/-- Save on output by shrinking the coupon radius. -/
lemma _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.VJetOffset.save
    (hf : Toll r f x A) (hs : s ≼ₐ r) (hb : (s / r) * A ≼ₐ B) :
    Toll s f x B :=
  ((hf.shrink_ball (show s / r ≼ₐ 1 by ctrop [hs])).mono_set
    (coin_le (by ctrop [hs]))).mono hb

lemma _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.VJetOffset.wide
    (hf : Toll r f x A) (hr : r ≠ 0) (d : X) :
    JetBill r (dirDerivWithin univ d f) x (cmag d / r * A) := by
  refine hf.dirDerivWithin_span (VSpan.of_scaled (R := r) (by actrop [hr]) ?_)
  intro p hp
  change cmag _ ≼ₐ r
  actrop [hp]

end

lemma ciBill {r C : 𝓡} {f : Plane → 𝓡 → 𝓡} {x}
    (hf : Regular (fun p : Plane × 𝓡 => f p.1 p.2))
    (hc : ∀ t ∈ Icc (0 : 𝓡) 1, JetBill r (fun y => f y t) x C) :
    JetBill r (fun y => intervalIntegral 0 1 (f y)) x C := by
  simpa only [sub_zero, one_mul] using VJet.ci (f := f) hf.onSet
    isOpen_univ (mem_univ x) (fun t (ht : t ∈ uIcc 0 1) => hc t (by simpa using ht))

/-- Local chart price: positive orientation; jet and inverse-Jacobian bounds. -/
structure Fare (C : 𝓡) (f : Plane → Plane) (x : Plane) : Prop where
  high : 1 ≼ₐ C
  toll : Toll C⁻¹ f x 1
  pos : 0 < jac f x
  fat : C⁻¹ ≼ₐ jac f x

namespace Fare

variable {C D : 𝓡} {f g : Plane → Plane} {x : Plane}

lemma diff (h : Fare C f x) : DifferentiableAt 𝓡 f x := h.toll.reg.diff

lemma mono (h : Fare C f x) (hb : C ≼ₐ D) : Fare D f x where
  high := by ctrop [h.high, hb]
  toll := h.toll.mono_set (coin_le (by ctrop [hb, h.high]))
  pos := h.pos
  fat := by ctrop [h.high, h.fat, hb]

lemma congr (h : Fare C f x) (he : g =ᶠ[𝓝 x] f) : Fare C g x where
  high := h.high
  toll := h.toll.congr he
  pos := (jac_congr he).symm ▸ h.pos
  fat := (jac_congr he).symm ▸ h.fat

lemma comp (h : Fare D g (f x)) (k : Fare C f x) :
    Fare (C * D) (fun y => g (f y)) x where
  high := by ctrop [h.high, k.high]
  toll := h.toll.comp (Asymptotic.VJetOffset.save k.toll
    (by ctrop [h.high, k.high]) (by ctrop [k.high])).map
  pos := by rw [jac_comp h.diff k.diff]; exact mul_pos h.pos k.pos
  fat := by rw [jac_comp h.diff k.diff]; ctrop [h.fat, k.fat]

lemma jac_jet (h : Fare C f x) :
    JetBill C⁻¹ (jac f) x (C ^ 2) := by
  have hn : C⁻¹ ≠ 0 := by ctrop [h.high]
  refine ((Asymptotic.VJet.wedge (Asymptotic.VJetOffset.wide h.toll hn (1, 0))
    (Asymptotic.VJetOffset.wide h.toll hn (0, 1))).mono (by ptrop)).congr ?_
  filter_upwards with _ using by simp [jac, dirDerivWithin_univ]

lemma upper (h : Fare C f x) : jac f x ≼ₐ C ^ 2 := h.jac_jet.scalar

lemma linear (h : Fare C f x) (d) : cmag (fderiv 𝓡 f x d) ≼ₐ C * cmag d := by
  rw [← dirDerivWithin_univ]
  ptrop [(Asymptotic.VJetOffset.wide h.toll (by ctrop [h.high]) d).eval]

lemma lower (h : Fare C f x) (d) :
    cmag d ≼ₐ C ^ 2 * cmag (fderiv 𝓡 f x d) := by
  have e := wedge_fderiv f x d (perp d)
  rw [wedge_perp, dot_self] at e
  ptrop [e, h.fat, h.high, h.linear (perp d)]

/-- Invoking the implicit jet bound with an anisotropic set: measure input
directions by the size of their image under the linearization. Higher
derivatives are then controlled by quadratic shrinking. -/
lemma inverse {y} (h : Fare C f (g y)) (hg : RegularAt g y)
    (he : (fun z => f (g z)) =ᶠ[𝓝 y] fun z => z) :
    Fare (C ^ 6) g y := by
  have E : jac f (g y) * jac g y = 1 := by
    rw [← jac_comp h.diff hg.diff, jac_congr he, jac_id]
  refine ⟨by ctrop [h.high], ?_, pos_of_mul_pos_right (by rw [E]; norm_num) h.pos.le,
    by ctrop [E, h.upper, h.high]⟩
  let Q := {d | cmag (fderiv 𝓡 f (g y) d) ≼ₐ (C ^ 6)⁻¹}
  have hs : Q ⊆ coin ((C ^ 4)⁻¹) := by
    intro d hd
    change cmag _ ≼ₐ _ at hd ⊢
    ptrop [h.lower d, hd, h.high]
  have hn : C⁻¹ ≠ 0 := by ctrop [h.high]
  have hp : VJetOffset .arch Q f (g y) (C ^ 6)⁻¹ := by
    refine .of_dirDerivWithin h.toll.reg (fun d hd => ?_)
    have hu : cmag d ≼ₐ (C ^ 4)⁻¹ := hs hd
    exact ((Asymptotic.VJetOffset.save
      (Asymptotic.VJetOffset.wide h.toll hn d).offset (by ctrop [h.high])
      (by ctrop [hu, h.high])).vjet (by rw [dirDerivWithin_univ]; exact hd)).mono_set hs
  have ho : (0 : Plane) ∈ coin ((C ^ 6)⁻¹) := by change cmag _ ≼ₐ _; ptrop
  have hi := PositiveOrderJetBound.id (x := y) ho (Subset.refl _)
  have hx : PositiveOrderJetBound (coin ((C ^ 6)⁻¹)) g y Q :=
    vjet_map_of_comp hg hp.map (hi.congr he) (fun _ h => h)
  exact CJetMap.vOffset (hx.mono (hs.trans (coin_le (by ctrop [h.high]))))

/-- Recover the second factor's price from the first factor's and the composite's. -/
lemma descend (h : Fare C f x) (k : Fare D (fun y => g (f y)) x) :
    Fare (C ^ 6 * D) g (f x) := by
  obtain ⟨a, ha, e, d⟩ := h.toll.reg.exists_inverse (bijective_of_jac h.pos.ne')
  have ea : a (f x) = x := e.eq_of_nhds
  have hb := (show Fare C f (a (f x)) by rwa [ea]).inverse ha d
  have hc : Fare D (fun y => g (f y)) (a (f x)) := by rwa [ea]
  exact (hc.comp hb).congr (d.symm.fun_comp g)

end Fare

/-!
## Estimates for the density correction

A priced ink is a positive density with a global lower bound and
jet estimates (at the same cost). The density correction is itself
an affordably priced chart on bounded sets.
-/

/-- Density with specified jet bounds and lower bound. -/
structure Ink (C : 𝓡) (d : Plane → 𝓡) : Prop extends Density.Positive d where
  high : 1 ≼ₐ C
  lower (x) : C⁻¹ ≼ₐ d x
  bill {x} : Limited x → JetBill C⁻¹ d x C

namespace Ink

open Density

variable {C : 𝓡} {d : Plane → 𝓡} (h : Ink C d)

include h

lemma avg_low (x) : C⁻¹ ≼ₐ avg d x := by
  have hn := (ni_orbit h.reg x).mono (subset_univ (Icc 0 1))
  obtain ⟨t, _, ht⟩ := kSet_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hn
  have e : d (rot t x) ≤ avg d x := by
    simpa [avg] using intervalIntegral_mono (f := fun _ => d (rot t x)) zero_le_one
      (by fun_prop) hn (fun _ hy => ht hy)
  ctrop [h.lower (rot t x), h.pos (rot t x), e]

lemma disk_low (x) : C⁻¹ ≼ₐ diskAvg d x := by
  have hn : NearlyInternalOn (fun t : 𝓡 => avg d (t • x)) (Icc 0 1) :=
    (regular_avg h.reg).ni.after (by fun_prop)
  obtain ⟨t, _, ht⟩ := kSet_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hn
  have e : avg d (t • x) ≤ diskAvg d x := by
    rw [← intervalIntegral_weight (avg d (t • x))]
    exact intervalIntegral_mono zero_le_one (by fun_prop) (ni_ray h.reg x).onSet
      (fun _ hy => mul_le_mul_of_nonneg_left (ht hy) (mul_nonneg zero_le_two hy.1))
  ctrop [h.avg_low (t • x), h.avg_pos (t • x), e]

lemma factor_low (x) : C⁻¹ ≼ₐ factor d x := by
  ctrop [h.high, h.disk_low x, h.sq_factor x]

lemma inward (x) : cmag x ≼ₐ C * cmag (Density.map d x) := by
  ptrop [h.factor_low x, h.high, Positive.rsq_map (ρ := d) x]

lemma nonsingular (x) : Function.Bijective (fderiv 𝓡 (Density.map d) x) :=
  bijective_of_jac (by rw [h.jac_eq]; exact (h.pos _).ne')

lemma bij : Function.Bijective (Density.map d) := by
  refine h.regular_map.bijective_proper h.nonsingular fun S hS => ?_
  obtain ⟨R, hR⟩ := hS.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨‖C‖ * R, fun x hx => ?_⟩
  have h1 := Arch.norm_le (h.inward x)
  rw [norm_cmag, norm_mul, norm_cmag] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (hR _ hx) (norm_nonneg _))

lemma inv_regular : Regular (Function.invFun (Density.map d)) :=
  h.regular_map.regular_leftInv h.bij.2 (Function.leftInverse_invFun h.bij.1) h.nonsingular

variable {x : Plane} (hx : Limited x)
include hx

private lemma orbitBill (t) :
    JetBill C⁻¹ (fun y => d (rot t y)) x C := by
  have hor : Toll C⁻¹ (rot t) x C⁻¹ := by
    apply (Asymptotic.VJet.rot (VJetOffset.id (Subset.refl _)).offset (.const t)).congr
    filter_upwards with y using (rot_sub_right ..).symm
  exact (h.bill (by ptrop [hx])).comp hor.map

lemma avg_bill : JetBill C⁻¹ (Density.avg d) x C := by
  unfold Density.avg
  exact ciBill (h.reg.after (by fun_prop)) (fun _ _ => h.orbitBill hx _)

lemma moment_bill : JetBill C⁻¹ (Density.moment d) x C := by
  unfold Density.moment
  refine ciBill (RegularOn.mul (by fun_prop) (h.reg.after (by fun_prop))) (fun t ht => ?_)
  exact ((VJet.const (A := 1) (by ptrop [ht.1, ht.2])).mul (h.orbitBill hx t)).mono (by ctrop)

lemma disk_bill : JetBill C⁻¹ (Density.diskAvg d) x C := by
  unfold Density.diskAvg
  refine ciBill (RegularOn.mul (by fun_prop) ((Density.regular_avg h.reg).after (by fun_prop)))
    (fun t ht => ?_)
  have hor : Toll C⁻¹ (fun y => t • y) x C⁻¹ :=
    ((VJetOffset.id (Subset.refl _)).const_smul t).mono (by ctrop [ht.1, ht.2])
  exact ((VJet.const (A := 1) (by ptrop [ht.1, ht.2])).mul
    ((h.avg_bill (by ptrop [hx, ht.1, ht.2])).comp hor.map)).mono (by ctrop)

lemma factor_bill : JetBill ((C ^ 3)⁻¹) (Density.factor d) x C :=
  ((Asymptotic.VJetOffset.save (h.disk_bill hx).offset (by ctrop [h.high])
    (by ctrop [h.high, h.disk_low x])).csqrt (h.disk_pos x)).mono
      (by ctrop [h.high, h.disk_pos x, (h.disk_bill hx).scalar])

lemma phase_bill : JetBill ((C ^ 3)⁻¹) (phase d) x (C ^ 2) := by
  have ha := h.avg_low x
  have h₁ : JetBill ((C ^ 3)⁻¹) (Density.avg d) x (Density.avg d x) :=
    (Asymptotic.VJetOffset.save (h.avg_bill hx).offset (by ctrop [h.high])
      (by ctrop [h.high, ha])).vjet (by ptrop)
  have h₂ := (h.moment_bill hx).mono_set (coin_le (show (C ^ 3)⁻¹ ≼ₐ C⁻¹ by ctrop [h.high]))
  exact (h₂.div h₁ (h.avg_pos x).ne' (by ctrop)).mono (by ctrop [h.high, ha])

lemma phase_toll : Toll ((C ^ 5)⁻¹) (phase d) x 1 :=
  Asymptotic.VJetOffset.save (h.phase_bill hx).offset (by ctrop [h.high]) (by ctrop [h.high])

lemma map_bill : JetBill ((C ^ 5)⁻¹) (Density.map d) x (C * 1) := by
  have hf := (h.factor_bill hx).mono_set
    (coin_le (show (C ^ 5)⁻¹ ≼ₐ (C ^ 3)⁻¹ by ctrop [h.high]))
  exact hf.smul (Asymptotic.VJet.rot (VJet.id hx (coin_le (by ctrop [h.high]))) (h.phase_toll hx))

/-- Price the flattening map by estimating its radial factor and angular shift. -/
lemma map_fare : Fare (C ^ 6) (Density.map d) x where
  high := by ctrop [h.high]
  toll := Asymptotic.VJetOffset.save (h.map_bill hx).offset (by ctrop [h.high]) (by ctrop [h.high])
  pos := by rw [h.jac_eq]; exact h.pos _
  fat := by rw [h.jac_eq]; ctrop [h.lower x, h.high]

end Ink

end Pricing

namespace Density

/-! ## Ordinary-scale specialization -/

open Pricing

/-- Ink with a unit budget, i.e. an ordinary-scale density. -/
abbrev Ordinary := Ink 1

variable {ρ : Plane → 𝓡}

/-- Supply an ink at unit cost. Use e.g. `.map_avr`, `.jac_eq`, `.bij` on the result. -/
theorem avr (reg : Regular ρ) (av : AvReg ρ)
    (pos : ∀ x, 0 < ρ x) (fat : ∀ x, 1 ≼ₐ ρ x) : Ordinary ρ := by
  refine ⟨⟨reg, pos⟩, by ctrop, by rwa [inv_one], fun hx => ?_⟩
  rw [inv_one]
  exact (av hx).vjet

namespace Ordinary

private lemma of_bill {X X₀ : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [Model X (fun _ => X₀)] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [ModelNorm X (fun _ => X₀)] [FiniteDimensional ℝ X₀]
    {f : Plane → X} (hf : Regular f) (hb : ∀ x, Limited x → JetBill 1 f x 1) : AvReg f :=
  fun _ hx => .intro ⟨_, Filter.univ_mem, hf⟩ (hx.eventually.mono hb)

variable (h : Ordinary ρ)
include h

lemma factor_avr : AvReg (factor ρ) :=
  of_bill h.regular_factor (fun _ hx => by simpa using h.factor_bill hx)

lemma map_avr : AvReg (map ρ) :=
  of_bill h.regular_map (fun _ hx => by simpa using h.map_bill hx)

lemma fat (x) : 1 ≼ₐ factor ρ x := by simpa using h.factor_low x

lemma inv_avr : AvReg (Function.invFun (map ρ)) := by
  refine of_bill h.inv_regular fun x hx => ?_
  have hi := Function.rightInverse_invFun h.bij.2
  let y := Function.invFun (map ρ) x
  have hy : Limited y := by
    have he := h.inward y
    rw [show map ρ y = x from hi x] at he
    ptrop [he, hx]
  have hf := (h.map_fare hy).inverse (h.inv_regular.atPoint (x := x))
    (Filter.Eventually.of_forall hi)
  simpa using hf.toll.vjet hy

end Ordinary

theorem map_inner {x : Plane}
    (h : ∀ y, rsq y ≤ rsq x → ρ y = 1) : map ρ x = x := by
  simpa using map_of_const 1 h

theorem map_outer_jac {M : Plane → Plane} (reg : Regular M) {x : Plane}
    (h : ∀ y, rsq x ≤ rsq y → M y = y) : map (jac M) x = x := by
  rw [map_jac_eq_of_exterior reg (G := fun y => y) (by fun_prop) h]
  exact map_inner (fun _ _ => jac_id _)

end Density

end HarmonicTransfer.Meridian

end

end OAI.MathematicalPhysics.NavierStokes
