module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough.Patch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcRescale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.API
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.CalcSymBootstrap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.Mixed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntJetBound
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.CalcSymTransition
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySymbol
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySize
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack

/-!
# Tile-scale bounds and high estimate

Coarse geometry controls every coefficient at the tile scale with
a small derivative cost per order. These are symbol calculus
estimates, with no need for precision in the constant factors
on exponents.

These estimates and tile pricing will buy the high estimate (`unit`),
for boost to all orders with a low-norm remainder on the same slanted
domain up to the outlet. This formulation is for fields of normalized size.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough

open scoped Dominance Est Price

set_option autoImplicit false
@[expose] public section
noncomputable section

open Torus.Fold
open Torus.Fold renaming space → foldSpace
open Patch ER
open Set Filter Topology
open scoped Accelerate EstAuto

namespace Calm
open scoped VDom

variable {K : Scale} {p : ℋ Patch} {δ : ℝ} (h : Calm K p δ)
include h

lemma regular (z : ℋ (X 4)) (m : Ev (z ∈ p.land)) :
    K.g.Adm (tensor p.c.B.g (p.φ z)) where
  temporal := by evt [h.ok, m] with g a; exact g.temp_reg a
  size := Scale.Bd.zero_iff.mp (h.reg _ m)

lemma big : Ev (1 ≤ p.k) := h.ok.mono fun hh => hh.one

lemma period_bd : K.Bd (10*δ) p.period := by
  unfold period; dominance only [h.size]

lemma period_big : Ev (1 ≤ p.period) := h.ok.mono fun hh => hh.period_ge

lemma inv_bd : K.Bd 0 p.k⁻¹ := by dominance only [h.big]

lemma width_bd (i) : K.Bd δ (p.c.width i) := by
  vdom [h.size, h.ok.mono (fun hh => (hh.size i).2),
    h.ok.mono (fun hh => hh.toValid.width_pos hh.pos i)]

lemma A_bd : K.Bd (10*δ) p.A := by
  apply Scale.Bd.pi; intro i
  apply Scale.Bd.pi; intro j
  dsimp only [A, scale]
  by_cases e : τ i = j <;> simp only [e, ↓reduceIte]
  · by_cases f : i = 1 <;> simp only [f, ↓reduceIte]
    · dominance only [h.nonneg]
    · exact h.period_bd
  · dominance

lemma R_bd : K.Bd 0 p.R := by
  apply Scale.Bd.pi; intro i
  apply Scale.Bd.pi; intro j
  dsimp only [R, scale]
  by_cases e : τ i = j <;> simp only [e, ↓reduceIte]
  · by_cases f : j = 1 <;> simp only [f, ↓reduceIte] <;> dominance only [h.period_big]
  · dominance

open scoped SymbolEst.Linear in
lemma lift_sym (z : ℋ (X 4)) (b : ℝ) :
    K.Wander b (10*δ-b) p.lift z := by
  have m : K.Bd (10*δ) (p.A.clm) := .of_dom (h.A_bd.dom.clm Mat.clmEquiv.toContinuousLinearMap)
  have v := (Gauge.Drift.kid (K := K) (d := b) z).kmap m
  change K.Wander _ _ (fun y => p.c.lo + p.A.clm y) _
  est

variable {z : ℋ (X 4)} (hz : Ev (z ∈ p.land))
include hz

lemma z_bd : K.Bd δ z := by
  have d : K.Bd δ (p.lift z - p.c.lo) := by
    apply Scale.Bd.pi; intro i
    have s : Ev (|(p.lift z - p.c.lo) i| ≤ 2 * p.k) := by
      evt [hz, h.ok] with a b; exact b.offset a i
    dominance only [h.size, s]
  have e : K.Bd δ (p.R.mv (p.lift z - p.c.lo)) := by est [h.R_bd]
  exact e.congr (h.ok.mono fun hh => hh.tile_lift z)

/-! ## Primitive bounds -/

/-- Primitive controlled after pullback, at cost from applying `lift`. -/
lemma primitive {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Box → X 4 → E} (f : Proto F) :
    K.Sym (11*δ) δ (fun y => F p.c.B (p.lift y)) z := by
  have lift : K.Wander (11*δ) (-δ) p.lift z := (h.lift_sym z _).kmono (by price)
  refine lift.kthen (.kmk (.of_ev ?_) ?_)
  · evt [hz, h.ok] with a b; exact f.reg _ b.box _ (b.sub a)
  · intro w
    have b : Ev (‖pds w (F p.c.B) (p.lift z)‖ ≤ p.k ^ (w.length+1)) := by
      evt [h.ok, hz, h.coarse w] with g a b
      exact f.bd _ g.box _ (g.sub a) _ _ (b _ a)
    dominance only [h.size, b]

lemma g_ten_sym : K.Sym (11*δ) δ (fun y => p.c.B.g (p.φ y)) z :=
  h.primitive hz proto_g

lemma aux_sym : K.Sym (11*δ) δ (fun y => p.c.B.a (p.φ y)) z :=
  h.primitive hz proto_aux

lemma tensor_sym : K.Sym (11*δ) δ (fun y => tensor p.c.B.g (p.φ y)) z :=
  .pi fun _ => .pi fun _ => (h.g_ten_sym hz).apply _

lemma inv_sym : K.Sym (11*δ) δ (fun y => (tensor p.c.B.g (p.φ y)).inv) z :=
  h.primitive hz proto_u

lemma frame_sym : K.Sym (11*δ) δ p.frame z := by
  unfold frame
  est [h.primitive hz proto_fr, h.R_bd.dom]

/-! ## Changes of coordinates -/

lemma jac_germ : Ev (jac p.φ =ᶠ[𝓝 z] fun y => (p.c.B.J (p.lift y)).mm p.A) := by
  evt [h.ok, hz] with g a
  exact g.φ_jac_germ a

lemma jac_sym : K.Sym (11*δ) (11*δ) (jac p.φ) z := by
  refine Gauge.Sym.congr ?_ (h.jac_germ hz)
  est [h.primitive hz proto_jac, h.A_bd.dom]

lemma jac_inv_sym : K.Sym (11*δ) δ (fun y => (jac p.φ y).inv) z := by
  have m : K.Sym (11*δ) δ (fun y => p.R.mm (p.c.B.J (p.lift y)).inv) z := by
    est [h.primitive hz proto_jinv, h.R_bd.dom]
  apply m.congr
  evt [h.ok, h.jac_germ hz] with g a
  filter_upwards [a] with y e
  rw [e, Mat.inv_mm, g.inv_A]

lemma φ_sym : K.Wander (11*δ) 0 p.φ z := by
  apply Gauge.Drift.kof_pd
  · exact .of_ev (h.ok.mp (hz.mono fun a g => g.φ_cat a))
  · intro i; rw [zero_add]
    exact .pi fun j => ((h.jac_sym hz).apply j).apply i

lemma back : Ev (p.ψ (p.φ z) = z) := by
  evt [h.ok, hz] with g a
  exact (g.inv_germ a).self_of_nhds

lemma back_land : Ev (p.ψ (p.φ z) ∈ p.land) := by
  evt [h.back hz, hz] with e a; rwa [e]

lemma back_φ : Ev (p.φ ∘ p.ψ =ᶠ[𝓝 (p.φ z)] id) := by
  evt [h.ok, hz] with g a
  exact eventually_of_mem (g.box.open_patch.mem_nhds (g.at_patch a)) fun _ => g.φψ

lemma ψ_jac : Ev (jac p.ψ =ᶠ[𝓝 (p.φ z)] fun x => (jac p.φ (p.ψ x)).inv) := by
  evt [h.ok, hz, h.back_φ hz] with g a e
  filter_upwards [g.box.open_patch.mem_nhds (g.at_patch a), e.eventuallyEq_nhds] with x xd ex
  have m' : p.lift (p.ψ x) ∈ p.c.B.dom := by
    obtain ⟨y, hy, rfl⟩ := xd
    rwa [ψ, Function.comp_apply, g.box.inv_y hy, g.lift_tile]
  have c : CAt ⊤ p.φ (p.ψ x) := (g.box.smooth_y _ m').chain (p.lift_cat _)
  symm
  exact Mat.inv_eq_right_inv (by rw [← jac_comp (c.diff le_top) ((g.ψ_cat xd).diff le_top),
    jac_congr ex, jac_id])

lemma ψ_sym : K.Wander (12*δ) (-(11*δ)) p.ψ (p.φ z) := by
  apply Gauge.Drift.bootstrap
  · evt [h.ok, hz] with g a
    exact (((g.ψ_cat (g.at_patch a)).lower (l := 1) le_top).ev (by simp)).mono fun _ t => t.diff1
  intro n _ ih i
  have j : K.g.Sym n (jac p.ψ) (p.φ z) (fun _ => K.val ^ (12*δ)) (K.val ^ δ) :=
    (((h.jac_inv_sym (h.back_land hz)).lower le_top).comp
      (ih.fits fun _ => by dominance only)).congr (h.ψ_jac hz)
  exact .pi fun k => ((j.apply k).apply i).mono (by dominance only)

/-! ## Regular inputs and reduced coefficients -/

lemma g_bd : K.Bd 0 (p.c.B.g (p.φ z)) :=
  Scale.Bd.zero_iff.mpr (((h.regular z hz).bd.clm packCLM).congr (.all (pack_unpack _)))

lemma g_reg : K.Sym (13*δ) 0 p.c.B.g (p.φ z) := by
  apply Gauge.Drift.ksym _ (h.g_bd hz)
  have d : K.Wander (12*δ) δ p.c.B.g (p.φ z) :=
    ((h.ψ_sym hz).kthen (h.g_ten_sym (h.back_land hz))).drift.congr (by
      evt [h.back_φ hz] with e
      exact (e.fun_comp p.c.B.g).symm)
  exact d.kpay (by price only [h.nonneg]) (by price)

lemma a_reg : K.Sym (13*δ) δ p.c.B.a (p.φ z) := by
  apply (((h.ψ_sym hz).kthen (h.aux_sym (h.back_land hz))).congr _).kcost (by price only [h.nonneg])
  evt [h.back_φ hz] with e
  exact (e.fun_comp p.c.B.a).symm

omit h hz in
lemma input_scaled {b : Box} (y : X 4) (r : ℝ) :
    ((b.frozen.input b.g y).scale r).g = b.g y := by
  ext
  change r ^ 0 * _ = _
  rw [pow_zero, one_mul]
  rfl

/-- Rescale the inputs so values are subpower, using also the subpower
regular conditioning. Then we can apply the coefficient estimates at unit scale. -/
lemma input_sym : K.g.Sym ⊤ (fun y =>
    (p.c.B.frozen.input p.c.B.g y).scale (K.val ^ (-20*δ))) (p.φ z)
      (fun _ => K.val ^ (13*δ)) 1 := by
  have g := h.g_reg hz
  have a := h.a_reg hz
  have d := h.nonneg
  apply Gauge.Sym.pi
  have r : K.g.Dom (K.val ^ (-20*δ)) (K.val ^ (-20*δ)) := .refl
  intro i
  cases i
  case' data j => cases j
  all_goals
    dsimp only [Inp.scale, Frozen.input, Inp.mk, Frozen.data, Data.mk, Box.frozen,
      IdI.weight, IdD.weight, hes4, grad4, Pi.zero_apply]
    est

private lemma regular_scaled (s : Shape) : K.g.Sym ⊤
    (fun y => rescale (K.val ^ (-20*δ)) (p.c.B.wave s y)) (p.φ z)
    (fun _ => K.val ^ (13*δ)) 1 := by
  have t : K.g.Adm (unpack ((p.c.B.frozen.input p.c.B.g (p.φ z)).scale
      (K.val ^ (-20*δ))).g) := by
    simp_rw [input_scaled]
    exact h.regular z hz
  have q := (h.input_sym hz).twin
  cases s with
  | c => simpa only [Inp.cCoeff_scale] using! (Inp.cCoeff_twin q t t).left
  | x => simpa only [Inp.xCoeff_scale] using! (Inp.xCoeff_twin q t t).left
  | red => simpa only [Inp.eCoeff_scale] using! (Inp.eCoeff_twin q t t).left

omit h hz in
private lemma unscale {ι : Type} [Fintype ι] {r : ℝ} (hr : r ≠ 0) (a : Wave.Coeff ι) :
    rescale r⁻¹ (rescale r a) = a := by
  refine Prod.ext rfl (funext ?_)
  rintro (_|i) <;> simp [rescale, hr]

lemma regular_wave (s : Shape) : K.Sym (13*δ) (40*δ) (p.c.B.wave s) (p.φ z) := by
  have j := h.regular_scaled hz s
  have u : K.Sym (13*δ) (40*δ)
      (fun y => rescale (K.val ^ (-20*δ))⁻¹ (rescale (K.val ^ (-20*δ)) (p.c.B.wave s y))) (p.φ z) := by
    refine (j.fst.mono (by dominance only [h.nonneg])).prodMk (.pi ?_)
    rintro (_|i)
    · exact ((Gauge.Sym.const .refl).smul (j.snd.apply none)).mono (by dominance only)
    · exact ((Gauge.Sym.const .refl).smul (j.snd.apply (some i))).mono (by dominance only [h.nonneg])
  exact u.congr (.all (Eventually.of_forall fun _ =>
    (unscale (Real.rpow_pos_of_pos K.pos _).ne' _).symm))

lemma wave_sym (s : Shape) :
    K.Sym (24*δ) (40*δ) (fun y => p.c.B.wave s (p.φ y)) z := by
  have q : K.Wander (24*δ) (-(13*δ)) p.φ z :=
    (h.φ_sym hz).kpay (by price only [h.nonneg]) (by price)
  exact q.kthen (h.regular_wave hz s)

/-! ## Tile coefficients -/

lemma g_sym : K.Sym (11*δ) (24*δ) p.g z := by
  change K.Sym _ _ (fun y =>
    ((p.c.B.depth (p.lift y))⁻¹ •
      (tensor p.c.B.g (p.φ y)).pull (p.c.B.J (p.lift y))).pull p.A) _
  est [h.primitive hz proto_depth_inv, h.tensor_sym hz, h.primitive hz proto_jac, h.A_bd.dom]

lemma g_inv_sym : K.Sym (11*δ) (4*δ) (fun y => (p.g y).inv) z := by
  have m : K.Sym (11*δ) (4*δ) (fun y =>
      (p.c.B.depth (p.lift y) •
        (tensor p.c.B.g (p.φ y)).inv.pull (p.c.B.J (p.lift y)).inv.tp).pull p.R.tp) z := by
    est [h.primitive hz proto_depth, h.inv_sym hz, h.primitive hz proto_jinv,
      (show K.Bd 0 p.R.tp from h.R_bd.tp).dom]
  apply m.congr
  evt [h.ok] with a
  refine Eventually.of_forall fun y => ?_
  dsimp only
  rw [g, Box.metric, Mat.inv_pull, Mat.inv_smul, inv_inv, Mat.inv_pull, a.inv_A]
  rfl

lemma gtt_lo : K.Lo (-δ) ((p.g z).inv 0 0) := by
  have m : Ev (p.k⁻¹ ≤ |(p.g z).inv 0 0|) := by
    evt [h.ok, hz] with g a
    rw [g.gtt a]
    price only [g.lt_pos a, g.lt_lb a]
  dominance only [m, h.size, h.big]

lemma gtt_sym : K.Sym (16*δ) δ (fun y => ((p.g y).inv 0 0)⁻¹) z := by
  have d : K.Wander (16*δ) (-δ) (fun y => (p.g y).inv 0 0) z :=
    (((h.g_inv_sym hz).apply 0).apply 0).drift.kpay (by price only [h.nonneg]) (by price)
  have e : K.g.Dom (K.val ^ (-δ)) ‖(p.g z).inv 0 0‖ := by dominance only [h.gtt_lo hz]
  exact (((d.mono e).sym .self_norm).inv .refl (by dominance only [h.gtt_lo hz])).mono
    (by dominance only [e])

open Wave

lemma wp_sym : K.Sym (16*δ) (5*δ) (fun y => wpOf (p.g y)) z := by
  unfold wpOf Mat.shift
  simp_rw [div_eq_mul_inv]
  est [h.g_inv_sym hz, h.gtt_sym hz, h.nonneg]

lemma factor_sym : K.Sym (16*δ) (3*δ) p.factor z := by
  unfold factor
  est [h.primitive hz proto_depth, h.gtt_sym hz, h.inv_sym hz, h.nonneg]

lemma ell_sym : K.Sym (16*δ) (5*δ) (fun y => (wpOf (p.g y)).ell) z := by
  dsimp only [WP.ell, WP.d, WP.c]
  est [h.wp_sym hz, h.nonneg]

lemma bend_sym (i) : K.Sym (16*δ) (27*δ) (fun y => p.bend y i) z := by
  dsimp only [bend, pds, List.foldr]
  est [h.ell_sym hz, fun j k => ((h.φ_sym hz).kpd k).kpd j, h.nonneg]

lemma coeff_sym (s : Shape) : K.Sym (24*δ) (50*δ) (p.coeff s) z := by
  have d := h.nonneg
  have low := (h.wave_sym hz s).snd
  have t := h.factor_sym hz
  unfold coeff
  refine (((h.wp_sym hz).kcost (by price)).kmono (by price)).prodMk (.pi ?_)
  rintro (_|i) <;> dsimp only [Coeff.low]
  · est
  · est [h.jac_inv_sym hz, h.bend_sym hz]

lemma temporal_bd : K.Bd (24*δ) (temporalSize (p.g z)) := by
  have n : Ev (0 ≤ -(p.g z).inv 0 0) := by
    evt [h.ok, hz] with g a; rw [g.gtt a]; price only [g.lt_pos a]
  unfold temporalSize Mat.lapse
  dominance! only [(h.g_sym hz).kval, (h.g_inv_sym hz).kval, h.gtt_lo hz, h.nonneg, n]

/-! ## Localization -/

omit hz
open Gauge Real

omit h in
lemma transition {d : ℕ} {b : ℝ} {f : ℋ (X d → ℝ)} {x : ℋ (X d)}
    (g : K.Wander b 0 f x) : K.Sym b 0 (fun y => smoothTransition (f y)) x := by
  unfold Scale.Wander at g
  unfold Scale.Sym
  simp_rw [Real.rpow_zero] at g ⊢
  exact g.smoothTransition
open scoped SymbolEst.Linear in
lemma gate_sym (a : X 4) (z : ℋ (X 4)) : K.Sym (11*δ) 0 (p.gate a) z := by
  unfold gate
  have d : K.Bd δ p.gap⁻¹ := by unfold gap; dominance only [h.size]
  refine (Sym.prod _ (s := fun _ => K.val ^ (0:ℝ)) ?_).mono ?_
  · intro i _
    simp_rw [div_eq_mul_inv]
    refine Sym.kmul₀ (transition ?_) (transition ?_) <;>
      est [h.lift_sym z (11*δ), d.dom]
  · simp only [rpow_zero, Finset.prod_const_one]; exact Dom.refl

lemma outside (hz : Ev (z ∉ p.land)) {a : X 4} (ha : ∀ i, a i ≤ 10) :
    Ev (p.gate a =ᶠ[𝓝 z] 0) := by
  evt [h.ok, hz] with g n
  have c : IsClosed p.land :=
    isClosed_Icc.preimage (continuous_iff_continuousAt.mpr fun _ => (p.lift_cat _).continuousAt)
  exact eventually_of_mem (c.isOpen_compl.mem_nhds n) fun _ w => g.gate_zero w ha

include hz in
lemma id_sym : K.Sym (11*δ) δ (fun y => y) z :=
  ((Drift.kid z).kmono (by price only [h.nonneg])).ksym (h.z_bd hz)

lemma cover {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} {F : ℋ (X 4 → E)}
    (value : Ev (z ∈ p.land) → K.Sym (11*δ) c F z) :
    K.Sym (11*δ) c (fun y => p.gate (fun _ => 8) y • F y) z := by
  by_cases a : Ev (z ∈ p.land)
  · exact (h.gate_sym _ z).ksmul₀ (value a)
  rw [← Ev.not_iff] at a
  refine (Sym.const (Dom.zero (E := E))).congr ?_
  evt [h.outside a (a := fun _ => 8) (by intro; norm_num)] with b
  filter_upwards [b] with y e; rw [e, Pi.zero_apply, zero_smul]

lemma retract_sym (z : ℋ (X 4)) : K.Sym (11*δ) δ p.retract z :=
  h.cover fun a => h.id_sym a

include hz in
lemma roof_sym : K.Sym (11*δ) (11*δ) p.roof z := by
  change K.Sym _ _ (fun y => p.roof y) _
  simp_rw [roof_eq]
  have id (i) : K.Sym (11*δ) δ (fun y => y i) z := (h.id_sym hz).apply i
  est [h.period_bd.dom, (h.width_bd 0).dom, h.inv_bd.dom, h.nonneg]

lemma out_sym (z : ℋ (X 4)) : K.Sym (11*δ) (11*δ) p.out z :=
  h.cover fun a => h.roof_sym a

lemma ins_sym (z : ℋ (X 4)) : K.Sym (11*δ) (11*δ) p.ins z := by
  unfold ins
  est [h.gate_sym (fun _ => 2) z, h.nonneg]

open Slab

omit h in
lemma fold_sym {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {w : ℋ (St E)}
    (g : K.Sym a b w.val (foldSpace z)) : K.Sym a b w.val z := by
  have d : K.Wander a (-a) (fun y => y + stepT (wind (X.tail z))) z :=
    (Drift.kid z).add (Drift.const _)
  exact (d.kthen g).congr (.all (Eventually.of_forall fun _ => (w.per _ _).symm))

lemma outlet_sym (z : ℋ (X 4)) : K.Sym (11*δ) (11*δ) p.outlet.val z :=
  fold_sym ((h.out_sym _).congr (h.ok.mono fun g => g.out_ext.agrees (fold_central z)))

lemma inlet_sym (z : ℋ (X 4)) : K.Sym (11*δ) (11*δ) p.inlet.val z :=
  fold_sym ((h.ins_sym _).congr (h.ok.mono fun g => g.ins_ext.agrees (fold_central z)))

lemma base_sym (s : Shape) (z : ℋ (X 4)) :
    K.Sym (50*δ) (50*δ) (p.setup s).base.val z := by
  have d : K.Wander (50*δ) (-(24*δ)) p.retract (foldSpace z) :=
    (h.retract_sym _).drift.kpay (by price only [h.nonneg]) (by price only [h.nonneg])
  exact fold_sym ((d.kthen (h.coeff_sym (h.ok.mono fun g => g.retract_mem _) s)).congr
    (h.ok.mono fun g => (g.base_ext s).agrees (fold_central z)))

/-! ## Tile setting -/

open Ultra

omit h in
lemma margin_lt (K : Scale) : Ev (margin K.val < 1) := by
  unfold margin; dominance only

lemma fits (s : Shape) : Ev (Ultra.Fits K.val (p.setup s)) := by
  evt [h.ok, margin_lt K] with g m
  intro t x u a
  have ta : X.tail (X.cons t x) = x := by funext i; simp [X.tail, X.cons]
  have c : central (X.cons t x) := by rwa [central, ta]
  have n : -1 < p.inlet (X.cons t x) := (neg_lt_neg m).trans_le u.2
  have b := g.small (g.field_sub (g.in_field c n))
  rw [ta] at b
  price only [Real.two_le_pi, b, m]

/-- If δ small enough, the setting has the geometry needed for the
very high frequency estimates. -/
lemma mild {b : ℝ} (cost : 50*δ ≤ b) (s : Shape) :
    Mild K b (p.setup s) where
  fits := h.fits s
  quiet w y := ((h.base_sym s y).kword w).mono (by price)
  outlet w y := ((h.outlet_sym y).kword w).mono (by price only [cost, h.nonneg])
  inlet w y := ((h.inlet_sym y).kword w).mono (by price only [cost, h.nonneg])
  hyper := {
    wave := h.ok.mono fun g => g.is_wave s
    small := fun y => (h.base_sym s y).fst.kval.mono cost
    gap := fun y ξ => by
      obtain ⟨z, a⟩ := Ev.exists_iff.mp (h.ok.mono fun g => g.placed s y)
      have d := h.temporal_bd (a.mono fun e => e.1)
      have q : Ev (‖ξ‖^2 ≤ temporalSize (p.g z)^2 * ((p.setup s).base y).p.quad ξ) := by
        evt [h.ok, a] with g a
        rw [a.2]
        exact (g.temp a.1).wpOf_quad_lo ξ
      dominance only [d, q, cost, h.nonneg]
  }

omit h in
lemma outlet_fderiv {p : Patch} (g : p.Ok) (y v : X 4) (m : foldSpace y ∈ p.field) :
    fderiv ℝ p.outlet y v = p.period * v 1 + v 0 * p.k⁻¹ ^ 4 := by
  let s := stepT (wind (X.tail y))
  have a := fderiv_comp_add_right (f := p.outlet.val) s (x := y) (𝕜 := ℝ)
  have per : (fun z => p.outlet (z + s)) = p.outlet.val := funext fun _ => p.outlet.per _ _
  rw [per] at a
  rw [a, ← show foldSpace y = y + s from rfl, (g.out_field m).fderiv_eq]
  have l (i : Fin 4) := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt
    (x := foldSpace y)
  have d := ((((l 1).const_mul p.period).sub_const (p.c.width 0)).add_const (p.k⁻¹ / 2)).add
    ((l 0).mul_const (p.k⁻¹ ^ 4))
  rw [funext p.roof_eq, mul_comm (v 0)]
  exact congrArg (· v) d.fderiv

lemma outflow (cost : δ ≤ 0.01) (s : Shape) :
    Ev (∀ S, OutflowAt K.val (p.setup s) S) := by
  have m : Ev (margin K.val ≤ p.k⁻¹ ^ 4) := by
    unfold margin; dominance only [h.size, h.big, cost]
  evt [h.ok, m, margin_lt K] with g b a
  intro S y _ _ i
  have c : -1 < p.inlet (foldSpace y) := by
    rw [read_fold]; exact (neg_lt_neg a).trans_le i
  have f := g.in_field (fold_central y) c
  have l := g.field_sub f
  have q : ((p.setup s).base y).p = wpOf (p.g (foldSpace y)) := by
    rw [← read_fold, (g.base_eq s f).self_of_nhds]; rfl
  obtain ⟨v, r, t, e⟩ := rise_eq (g.temp l) q (p.setup s).outlet
  rw [e]
  change _ ≤ fderiv ℝ p.outlet y v
  rw [outlet_fderiv g y v f, r, one_mul]
  exact b.trans (le_add_of_nonneg_left (mul_nonneg g.period_pos.le (g.outward l t)))

end Calm

open Ultra

/-- Lane priced for a single corridor. All exponent cost may go
into endpoint powers since the (normalized) duration is bounded. -/
def lane : Lane := ⟨0, 0, 0, le_rfl⟩

/-- Conditions at a tile scale, for applying the tile improvement. -/
structure Ready (s : Shape) (K : Scale) (p : ℋ Patch) (δ : ℝ) : Prop extends Calm K p δ where
  cost : 50*δ ≤ Ultra.slope
  time : Ev (p.top ≤ Real.log K.val)
  rays : Rays K (p.setup s) lane false

end
end

/-!
# Boost by tile improvement

Assume now the flight-pricing hypothesis. We prove the high estimate
with low-norm remainder, in tile powers. We apply `Ultra.improve` at
arbitrary fixed high order; to feed the hypothesis on seam data pairs,
we use Cauchy data clipped a little below the outlet. To get around
the moderation hypothesis use linearity and scale by the biggest
high seam norm, arguing by contradiction.

First we prepare bounds on forcing and the low norm.
-/

noncomputable section

open Torus.Fold
open Torus.Fold renaming space → foldSpace
open Patch Ultra Slab
open Set Filter Topology
open scoped Accelerate EstAuto

variable {K : Scale} {p : ℋ Patch} {δ : ℝ} {s : Shape} {j : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma Ready.tiny (h : Ready s K p δ) : δ ≤ 1/100 :=
  by price only [h.cost, Ultra.slope_le_small]

abbrev window (p : Patch) := Icc 0 p.top
open Slab.SM
section Jets
variable {x : ℋ (X 4)} {v : ℋ (X 4 → X 4)} {f : ℋ (X 4 → E)} {b : ℝ}

/-- Symbol bound with slope 3, through order j. -/
abbrev Paid (K : Scale) (j : ℕ) (b : ℝ) (f : ℋ (X 4 → E)) (x : ℋ (X 4)) :=
  K.g.Sym j f x (fun _ => K.val ^ (3:ℝ)) (K.val ^ b)

lemma Paid.word (g : Paid K j b f x) (w) (hw : w.length ≤ j) :
    K.Bd (b + 3*w.length) (pds w f x) := by
  refine Scale.of_dom_bd (g.bound w (by exact_mod_cast hw)) ?_
  simpa [mul_comm] using ((K.pow_mag b).mul ((K.pow_mag 3).pow w.length)).bd

lemma Paid.derivs {u : ℋ (St E)} (g : Paid K j b u.val (foldSpace x)) (w) (hw : w.length ≤ j) :
    K.Bd (b + 3*w.length) (derivs w u x) :=
  (g.word w hw).congr (.all (by intro; rw [← derivs_apply, read_fold]))

lemma paid_slice [FiniteDimensional ℝ E] {t : ℋ ℝ} {u : ℋ (St E)}
    (g : ∀ z : ℋ (X 4), Ev (central z) → Ev (z 0 = t) → Paid K j b u.val z) :
    HB K j (b + 3*j) (slice t u) :=
  .of_slice fun w hw x =>
    ((g _ (.all (fold_central _)) (.all (space_head (X.cons t x)))).derivs w hw).mono (by price)

lemma paid_zero (g : Ev (f =ᶠ[𝓝 x] 0)) : Paid K j b f x :=
  (Gauge.Sym.const (Gauge.Dom.zero (E := E))).congr g

lemma paid_comp (hv : K.Wander 3 0 v x)
    (sm : Ev (CAt ⊤ f (v x)))
    (hf : ∀ w, w.length ≤ j → K.Bd b (pds w f (v x))) :
    Paid K j b (fun y => f (v y)) x := by
  have h : K.g.Sym j f (v x) (fun _ => 1) (K.val ^ b) :=
    ⟨(UCAt.of_ev sm).lower le_top, fun w hw _ => by
      simpa using (hf w (by exact_mod_cast hw)).dom⟩
  exact h.comp ((hv.lower le_top).fits fun _ => by dominance only)

lemma unit_bd {D : ℋ (Set (X 4))} (hf : Ev (Upr f D j 1)) (mx : Ev (x ∈ D)) (w)
    (hw : w.length ≤ j) : K.Bd 0 (pds w f x) := by
  have b : Ev (‖pds w f x‖ ≤ 1) := by evt [hf, mx]; exact hf x mx w hw
  dominance only [b]

end Jets
lemma Ready.paid_φ (g : Ready s K p δ) {z : ℋ (X 4)} (m : Ev (z ∈ p.land)) :
    K.Wander 3 0 p.φ z :=
  (g.toCalm.φ_sym m).kcost (by price only [g.tiny])

/-- In this setting run an experiment with normalizations on physical
solution and forcing. In particular we can pay for one low norm
of the torus solution, in the negative-outlet region (`first`). -/
structure Test (K : Scale) (p : ℋ Patch) (δ : ℝ) (n : ℕ)
    (Z : ℋ (Set (X 4))) (f : ℋ (Field s)) (u : ℋ (FieldT s)) : Prop
    extends Ready s K p δ where
  level : 2 ≤ n
  exp : Ev (p.Experiment Z f u)
  force : Ev (Upr f p.c.pts n 1)
  low : Ev (Upr (p.result u) (p.c.inside p.k) 1 1)

variable {n : ℕ} {Z : ℋ (Set (X 4))} {f : ℋ (Field s)} {u : ℋ (FieldT s)}
  {z : ℋ (X 4)}

namespace Test
variable (h : Test K p δ n Z f u)
include h

lemma seed (c : Ev (central z)) (time : Ev (z 0 ∈ window p)) :
    Paid K n 1 (p.drive u).val z := by
  by_cases m : Ev (z ∉ p.band thin)
  · exact paid_zero (by evt [h.exp, c, m] with e c m; exact e.seed.quiet _ c m)
  rw [Ev.not_iff, not_not] at m
  have zlot : Ev (z ∈ p.lot) := by
    evt [h.ok, time, m] with g a b; exact g.thin_lot b a
  have l : Ev (z ∈ p.land) := by
    evt [h.ok, zlot] with g a; exact g.field_sub (g.lot_sub a)
  have m : Ev (p.φ z ∈ p.c.pts) := zlot.mono fun a => ⟨_, a, rfl⟩
  have r := paid_comp (h.toReady.paid_φ l) (by
    evt [h.exp, m] with e a; exact e.nice.cat a) (unit_bd (K := K) h.force m)
  refine Gauge.Sym.congr ?_ (show Ev ((p.drive u).val =ᶠ[𝓝 z]
      fun y => p.gate thin y • p.factor y • f (p.φ y)) by
    evt [h.exp, zlot] with e a; exact e.seed.hit _ a)
  unfold Paid at r
  est [h.toCalm.gate_sym thin z, h.toCalm.factor_sym l, h.toReady.tiny]

lemma seed_word (time : Ev (z 0 ∈ window p)) (w) (hw : w.length ≤ n) :
    K.Bd (1+3*w.length) (derivs w (p.drive u) z) :=
  (h.seed (.all (fold_central z)) (by evt [time]; rwa [space_head])).derivs w hw

lemma first (c : Ev (central z)) (time : Ev (z 0 ∈ window p)) (o : Ev (p.outlet z < 0)) :
    Paid K 1 0 u.val z := by
  by_cases nz : Ev (¬live u z)
  · unfold live at nz
    push Not at nz
    exact (Gauge.Drift.build1 (.of_ev (.all u.cat))
      (fun i => Gauge.Dom.zero.congr (nz.mono fun b => (b.2 i).symm))).sym
      (Gauge.Dom.zero.congr (nz.mono fun b => b.1.symm))
  rw [Ev.not_iff, not_not] at nz
  have a : Ev (z ∈ p.hear) := by
    evt [h.exp, c, time, o, nz] with e c t o nz; exact (e.active c t o nz).1
  have l : Ev (z ∈ p.land) := by
    evt [h.ok, a] with g b; exact g.field_sub (g.lot_sub (hear_iff.mp b).1)
  have m : Ev (p.φ z ∈ p.c.inside p.k) := by
    evt [h.ok, a] with g b; rw [← g.hear_image]; exact ⟨_, b, rfl⟩
  exact (paid_comp (h.toReady.paid_φ l) (by
    evt [h.exp, m] with e b; exact e.solves.nice.cat b)
    (unit_bd h.low m)).congr (by
      evt [h.exp, l] with e b; exact (e.germ b).symm)

end Test

lemma Patch.Experiment.off {p : Patch} {Z : Set (X 4)} {f : Field s} {u : FieldT s}
    (e : p.Experiment Z f u) {z : X 4} (time : z 0 ∈ window p) (m : p.inlet z < 1) :
    (p.drive u) z = 0 ∧ (p.outlet z < 0 → u z = 0 ∧ SM.deriv 0 u z = 0) := by
  rw [← read_fold (p.drive u), ← read_fold p.outlet, ← read_fold u, ← read_fold (SM.deriv 0 u)]
  rw [← read_fold] at m
  rw [← space_head z] at time
  have n : foldSpace z ∉ p.lot := fun a => m.ne (e.toOk.in_lot a)
  refine ⟨not_ne_iff.mp fun nz => n (e.toOk.seed_origin e.nice e.seed
    (fold_central z) time nz).1, fun o => ?_⟩
  have b : ¬live u (foldSpace z) := fun nz =>
    n (hear_iff.mp (e.active (fold_central z) time o nz).1).1
  exact ⟨not_ne_iff.mp fun nz => b (.inl nz), not_ne_iff.mp fun nz => b (.inr ⟨0, nz⟩)⟩

/-! ## Clipped data -/

/-- To clip torus data, use a cutoff to negative outlet at the tile
scale specified by `Ultra.Improve`. -/
def veil (K : ℝ) (p : Patch) : St ℝ where
  val z := Real.smoothTransition (-1 - p.outlet z * (2 * K ^ (2:ℝ)))
  per z k := by simp only [p.outlet.per]
  smooth := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (p.outlet.smooth.mul contDiff_const))

lemma veil_one {k : ℝ} {p : Patch} (hk : 0 < k) {z}
    (hz : p.outlet z < -(k ^ (-2:ℝ))) : veil k p z = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [Real.rpow_neg hk.le] at hz
  have h := mul_lt_mul_of_pos_right hz (Real.rpow_pos_of_pos hk (2:ℝ))
  rw [neg_mul, inv_mul_cancel₀ (Real.rpow_pos_of_pos hk _).ne'] at h
  linarith only [h]

lemma veil_gone {k : ℝ} {p : Patch} (hk : 0 < k) {z}
    (hz : ¬p.outlet z < 0) : (veil k p).val =ᶠ[𝓝 z] 0 := by
  have c := continuous_const (y := (-1:ℝ)) |>.sub (p.outlet.smooth.continuous.mul
    (continuous_const (y := 2 * k ^ (2:ℝ))))
  have m : -1 - p.outlet z * (2 * k ^ (2:ℝ)) < 0 := by
    price only [hz, Real.rpow_pos_of_pos hk (2:ℝ)]
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds m)] with y b
  exact Real.smoothTransition.zero_of_nonpos b.le

open scoped SymbolEst.Linear in
lemma Ready.veil_sym (h : Ready s K p δ) (z : ℋ (X 4)) :
    K.Sym 3 0 (veil K.val p).val z := by
  have d : K.Wander 3 (-2) p.outlet.val z :=
    (h.toCalm.outlet_sym z).drift.kpay (by price only [h.tiny]) (by price only [h.tiny])
  apply Calm.transition
  est [Gauge.Dom.refl (G := K.g) (a := K.val ^ (2:ℝ))]

lemma Ready.veil_hb (h : Ready s K p δ) (t : ℋ ℝ) (n : ℕ) :
    HB K n (3*n) (slice t (veil K.val p)) :=
  (paid_slice (b := 0) (fun z _ _ => (h.veil_sym z).lower le_top)).mono (by price)
def cut (k : ℝ) (p : Patch) (t : ℝ) : Ultra.Data E →ₗ[ℝ] Ultra.Data E :=
  let m := SM.mult (E := E) (slice t (veil k p))
  m.prodMap m

lemma cut_at (k p t) (d : Ultra.Data E) (x) :
    atPt x (cut k p t d) = veil k p (X.cons t x) • atPt x d := rfl

/-- Clipped data pair from a solution. -/
abbrev snap (k : ℝ) (p : Patch) (u : St E) (t : ℝ) := cut k p t (data t u)

section
variable {k : ℝ} {p : Patch} {t : ℝ} (hk : 0 < k)
include hk

lemma snap_agree (s : Shape) (u : St E) :
    Agree (p.setup s) t (-(k ^ (-2 : ℝ))) (data t u) (snap k p u t) :=
  fun x o => by rw [snap, cut_at, veil_one hk o, one_smul]

lemma cut_agree {d q : Ultra.Data E} (a : Agree (p.setup s) t 0 d q) :
    cut k p t d = cut k p t q := by
  have v (x) : atPt x (cut k p t d) = atPt x (cut k p t q) := by
    rw [cut_at, cut_at]
    by_cases o : p.outlet (X.cons t x) < 0
    · rw [a x o]
    · simp [(veil_gone hk o).self_of_nhds]
  exact Prod.ext (SM.ext fun x => congrArg Prod.fst (v x))
    (SM.ext fun x => congrArg Prod.snd (v x))

end

variable {t : ℋ ℝ}

lemma Ready.cut_cost [FiniteDimensional ℝ E] (h : Ready s K p δ) (hn : 2 ≤ n)
    {d : ℋ (Ultra.Data E)} {b : ℝ} (hd : YB K n b d) :
    YB K n (3*n+b) (cut K.val p t d) :=
  let v := h.veil_hb t n
  yb (v.bil hd.fst (.lsmul ℝ ℝ) hn)
     (v.bilin hd.snd (.lsmul ℝ ℝ) (by omega) le_rfl (by omega))

/-! ### First norm of clipped data -/

lemma snap_A (k : ℝ) (p) (u : St E) (t) :
    (snap k p u t).1 = slice t (SM.mult (veil k p) u) := rfl

lemma snap_B (k : ℝ) (p) (u : St E) (t) :
    (snap k p u t).2 = slice t (SM.mult (veil k p) (SM.deriv 0 u)) := rfl

lemma Ready.clip [FiniteDimensional ℝ E] (h : Ready s K p δ)
    {b : ℝ} {v : ℋ (St E)}
    (g : ∀ z : ℋ (X 4), Ev (central z) → Ev (z 0 = t) → Ev (p.outlet z < 0) →
      Paid K j b v.val z) :
    HB K j (b + 3*j) (slice t (SM.mult (veil K.val p) v)) := by
  refine paid_slice fun z c e => ?_
  by_cases o : Ev (p.outlet z < 0)
  · exact (((h.veil_sym z).lower le_top).smul (g z c e o)).mono (by dominance only)
  rw [← Ev.not_iff] at o
  apply paid_zero
  evt [o]
  filter_upwards [veil_gone K.pos o] with y a
  simp [SM.mult_apply, a]

lemma Test.lowY (h : Test K p δ n Z f u) (time : Ev (t ∈ window p)) :
    YB K 1 3 (snap K.val p u t) := by
  have i (z : ℋ (X 4)) (c : Ev (central z)) (e : Ev (z 0 = t)) :=
    h.first c (by evt [time, e]; rwa [e])
  apply yb
  · simp_rw [snap_A]
    exact (h.toReady.clip i).mono (by price)
  · simp_rw [snap_B]
    refine (h.toReady.clip (b := 3) ?_).mono (by norm_num)
    intro z c e o
    exact ((i z c e o).pd 0 (by decide)).mono (by dominance only)

/-! ### A priori finite bound -/

lemma slice_bounded [FiniteDimensional ℝ E] (u : St E) (n : ℕ)
    (I : Set ℝ) (c : IsCompact I) :
    ∃ M, ∀ t ∈ I, H n (slice t u) ≤ M := by
  have b := Torus.isBounded_cube 3
  have d := c.prod b.isCompact_closure
  obtain ⟨M, h⟩ := bounded_upr (d.image X.continuous_cons) (fun _ _ => u.cat) n
  refine ⟨_, fun t ht => (hNorm_jet (n := n) (s := Torus.cube 3) (f := (slice t u).val)
    (fun _ _ => (slice t u).cat.lower le_top)
    ((b.subset interior_subset).measure_lt_top).ne
    ?_ (le_max_right M 0)).2⟩
  intro w hw x hx
  rw [← derivs_apply, derivs_slice]
  rw [slice_apply, derivs_apply]
  exact (h _ ⟨(t, x), ⟨ht, subset_closure (interior_subset hx)⟩, rfl⟩ _ (by simpa)).trans
    (le_max_left _ _)

lemma half_top {α : Type} {S : Set α} (h : S.Nonempty) (v : α → ℝ)
    (hn : ∀ x, 0 ≤ v x) (b : BddAbove (v '' S)) :
    ∃ x ∈ S, ∀ y ∈ S, v y ≤ 2 * v x := by
  have u y (hy : y ∈ S) := le_csSup b (mem_image_of_mem v hy)
  rcases le_or_gt (sSup (v '' S)) 0 with c|c
  · obtain ⟨x, hx⟩ := h
    exact ⟨x, hx, fun y hy => (u y hy).trans (c.trans (by price only [hn x]))⟩
  · obtain ⟨_, ⟨x, hx, rfl⟩, z⟩ := exists_lt_of_lt_csSup (h.image v) (half_lt_self c)
    exact ⟨x, hx, fun y hy => (u y hy).trans (by price! only [z])⟩

lemma snap_max [FiniteDimensional ℝ E] (k : ℝ) {p : Patch} (g : p.Ok)
    (u : St E) (n : ℕ) :
    ∃ t ∈ window p, ∀ r ∈ window p, Y n (snap k p u r) ≤ 2 * Y n (snap k p u t) := by
  let m := SM.mult (E := E) (veil k p)
  obtain ⟨a, h⟩ := slice_bounded (m u) n (window p) isCompact_Icc
  obtain ⟨b, j⟩ := slice_bounded (m (SM.deriv 0 u)) (n-1) (window p) isCompact_Icc
  apply half_top (nonempty_Icc.2 g.top_pos.le) (fun t => Y n (snap k p u t)) (fun _ => Y_nonneg ..)
  exact ⟨a+b, by rintro _ ⟨t, ht, rfl⟩; exact add_le_add (h t ht) (j t ht)⟩

/-! ### Application and scaling argument -/

lemma snap_smul (k : ℝ) (p) (u : St E) (t) (c : ℝ) :
    snap k p (c • u) t = c • snap k p u t := by simp [snap]

namespace Test
variable (h : Test K p δ n Z f u)
include h

/-- Extension with high order bound, given moderate clipped norms
at that order. This is where we apply `Ultra.improve`:
provide `snap` as the proposed extensions throughout,
with inlet support by `Experiment.off` and low norm bound by `lowY`. -/
lemma up
    (high : ∀ r : ℋ ℝ, Ev (r ∈ window p) → K.Modt (Y n (snap K.val p u r)))
    (time : Ev (t ∈ window p)) :
    ∃ q : ℋ (Ultra.Data (s.Idx → ℝ)), Ev (Agree (p.setup s) t 0 (data t u) q) ∧
      YB K n (3*n + Ultra.cost*(n+1)) q := by
  have hn := h.level
  have imp := improve (h.toCalm.mild h.cost s) h.rays hn zero_lt_one
  have d : Ev (snap K.val p u 0 = 0) := by
    evt [h.exp] with e; rw [snap, e.data, map_zero]
  refine (imp 0 t ?_ ?_ u (p.drive u) (snap K.val p u) (3*n) ?_ ?_ ?_ ?_ ?_ ?_).imp
    (fun q c => ⟨c.1, by simpa [lane, Lane.cost, Lane.rate] using! c.2⟩)
  · evt [time, h.time] with j l
    rw [sub_zero, one_mul]; exact ⟨j.1, j.2.trans l⟩
  · exact (h.toCalm.outflow (by price only [h.toReady.tiny]) s).mono fun a => a _
  · exact .all fun y _ _ => congrFun (p.drive_eq u) y
  · evt [h.exp, time, Calm.margin_lt K] with e j m
    intro r hr x hx
    have w : X.cons r x 0 ∈ window p := by rw [X.cons_zero]; exact ⟨hr.1, hr.2.trans j.2⟩
    obtain ⟨v, n⟩ := e.off w (hx.trans m)
    have z (o : p.outlet (X.cons r x) < 0) : atPt x (data r u) = 0 :=
      Prod.ext (n o).1 (n o).2
    refine ⟨?_, v, z⟩
    rw [snap, cut_at]
    by_cases o : p.outlet (X.cons r x) < 0
    · rw [z o, smul_zero]
    · rw [(veil_gone K.pos o).self_of_nhds, Pi.zero_apply, zero_smul]
  · evt []; exact fun _ _ => snap_agree K.pos s u
  · evt [h.exp, d] with e v; rw [e.data, v]; exact fun _ _ => rfl
  · exact Scale.Bd.zero.congr (by evt [d]; rw [d, Y_zero])
  · intro r hr
    have w : Ev (r ∈ window p) := by evt [time, hr] with j i; exact ⟨i.1, i.2.trans j.2⟩
    refine ⟨?_, (h.lowY w).mono (by price), high r w⟩
    refine (paid_slice (j := n-1) (b := 1) ?_).mono ?_
    · exact fun z c e => (h.seed c (by evt [e, w]; rwa [e])).lower
        (by exact_mod_cast Nat.sub_le n 1)
    · rw [Nat.cast_sub (by omega)]
      price

lemma shrink {d : ℋ ℝ} (big : Ev (1 ≤ d)) :
    Test K p δ n Z (d⁻¹ • f) (d⁻¹ • u) := by
  refine { h with exp := h.exp.mono fun g => g.smul _, force := ?_, low := ?_ }
  · evt [h.exp, h.force, big] with g a b
    exact (upr_iff g.nice (zero_lt_one.trans_le b)).mpr (a.mono (by simpa))
  · evt [h.exp, h.low, big] with g a b
    exact (upr_iff g.solves.nice (zero_lt_one.trans_le b)).mpr (a.mono (by simpa))

/-- Supply the missing moderation hypothesis. Scale down by the
largest high clipped norm (or almost), apply `up` and cut again. -/
lemma high : ∀ r : ℋ ℝ, Ev (r ∈ window p) → K.Modt (Y n (snap K.val p u r)) := by
  obtain ⟨r, e⟩ := Ev.exists_iff.mp (h.ok.mono fun g => snap_max K.val g u n)
  have tr := e.mono fun e => e.1
  let M : ℋ ℝ := Y n (snap K.val p u r)
  have control (v : ℋ ℝ) (hv : Ev (v ∈ window p)) :
      Ev (|Y n (snap K.val p u v)| ≤ 2 * M) := by
    evt [hv, e]; rw [abs_of_nonneg (Y_nonneg ..)]; exact e.2 v hv

  suffices K.Modt M by
    intro v hv
    dominance +zeta only [control v hv, this]
  by_contra bad
  -- Scale so the high norm at r is moderate but still too big.
  let a : ℝ := 3*n + (3*n + Ultra.cost*(n+1))
  let d : ℋ ℝ := M / K.val^(a+1)
  have big : Ev (1 ≤ d) := by dominance +zeta only [Ev.all (Y_nonneg n (snap K.val p u r)), bad]
  have rescale (v : ℋ ℝ) :
      Ev (Y n (snap K.val p (d⁻¹ • u) v) = d⁻¹ * Y n (snap K.val p u v)) := by
    evt [big]; rw [snap_smul, Y_smul, abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le big))]
  obtain ⟨q, eQ, w⟩ := (h.shrink big).up (fun v hv => by
    dominance +zeta only [rescale v, control v hv]) tr
  have c : K.Bd a (Y n (snap K.val p (d⁻¹ • u) r)) :=
    (h.toReady.cut_cost (t := r) h.level w).raw.congr
      (eQ.mono fun g => congrArg _ (cut_agree K.pos g).symm)
  dominance +zeta only [c, rescale r, big, bad]

end Test

/-! ### From a data extension to mixed derivatives -/

lemma spatial_word (w : List (Fin 4)) (c : w.count 0 = 0) :
    ∃ v : List (Fin 3), w = v.map Fin.succ := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons i w ih =>
    cases i using Fin.cases with
    | zero => simp at c
    | succ i =>
      obtain ⟨v, rfl⟩ := ih (by simpa using c)
      exact ⟨i :: v, rfl⟩

lemma read_spatial [FiniteDimensional ℝ E] {u : ℋ (St E)} {q : ℋ (Sp E)}
    {b : ℝ} (h : HB K n b q)
    (e : Ev (q.val =ᶠ[𝓝 (X.tail z)] (slice (z 0) u).val))
    {w : List (Fin 4)} (len : w.length + 2 ≤ n) (c : w.count 0 = 0) :
    K.Bd b (derivs w u z) := by
  obtain ⟨v, rfl⟩ := spatial_word w c
  simp only [List.length_map] at len
  apply ((h.derivs v (m := 2) (by omega)).eval le_rfl (X.tail z)).congr
  evt [e]; rw [derivs_congr v e, derivs_slice, slice_apply, X.cons_tail]

lemma agree_germ {p : Patch} {z} (o : p.outlet z < 0)
    {d q : Ultra.Data E} (e : Agree (p.setup s) (z 0) 0 d q) :
    ∀ᶠ x in 𝓝 (X.tail z), atPt x q = atPt x d := by
  have c : Continuous (fun x => p.outlet (X.cons (z 0) x)) :=
    p.outlet.smooth.continuous.comp (X.continuous_cons.comp (continuous_const.prodMk continuous_id))
  have l : p.outlet (X.cons (z 0) (X.tail z)) < 0 := by rwa [X.cons_tail]
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds l)] with x a
  exact (e x a).symm

lemma read_data {q : ℋ (Ultra.Data (s.Idx → ℝ))}
    {b : ℝ} (h : YB K n b q) (o : Ev (p.outlet z < 0))
    (e : Ev (Agree (p.setup s) (z 0) 0 (data (z 0) u) q))
    {w : List (Fin 4)} (len : w.length + 2 ≤ n) (c : w.count 0 ≤ 1) :
    K.Bd b (derivs w u z) := by
  rcases (w.count 0).eq_zero_or_pos with a | a
  · exact read_spatial h.fst (by
      evt [o, e]; exact (agree_germ o e).mono fun _ i => congrArg Prod.fst i) len a
  · have r := perm_time a
    rw [r.length_eq, List.length_append, List.length_singleton] at len
    simp_rw [derivs_perm r, derivs_append]
    refine read_spatial h.snd ?_ (by omega) (by rw [List.count_erase_self]; omega)
    evt [o, e]; exact (agree_germ o e).mono fun _ i => congrArg Prod.snd i

/-- Spacetime derivative bound at negative outlet from the extension:
full data spatially (`read_data`), then equation. -/
lemma Test.mixed (h : Test K p δ n Z f u)
    (time : Ev (z 0 ∈ window p)) (o : Ev (p.outlet z < 0))
    (w) (len : w.length ≤ n-2) :
    K.Bd ((Ultra.cost+5)*(n+1)) (pds w u z) := by
  obtain ⟨q, e, d⟩ := h.up h.high time
  have a := h.toCalm.mild h.cost s
  have eqn : Ev (applyOp (p.setup s).base u = p.drive u) := .all rfl
  simp_rw [← derivs_apply]
  refine (recover_point eqn zero_le_one le_rfl (x := 1) (b := 3*n+Ultra.cost*(n+1))
    ?_ ?_ ?_ ?_ n w len ((List.count_le_length ..).trans (by omega))).mono ?_
  · exact fun i _ => (a.quiet.derivs i z).mono (by price only [slope_le_small])
  · exact (a.hyper.small z).mono (by price only [slope_le_small])
  · exact fun i l => (h.seed_word time i (by omega)).mono
      (by price only [show i.length ≤ n by omega, one_le_cost])
  · exact fun i l c => (read_data d o e (by have := h.level; omega) c).mono (by price)
  · price only [show w.length ≤ n by omega]

lemma Test.final (h : Test K p δ (j+2) Z f u) (a : Ev (z ∈ p.hear))
    (w) (len : w.length ≤ j) :
    K.Bd ((Ultra.cost+8)*(j+3)) (pds w (p.result u) (p.φ z)) := by
  have l : Ev (z ∈ p.land) := by
    evt [h.ok, a] with e a; exact e.field_sub (e.lot_sub (hear_iff.mp a).1)
  have d : K.Wander 3 0 p.ψ (p.φ z) :=
    (h.toCalm.ψ_sym l).kpay (by price only [h.toReady.tiny]) (by price only [h.toReady.tiny])
  have m : Ev (p.ψ (p.φ z) ∈ p.hear) := by
    evt [a, h.toCalm.back l] with a b; rwa [b]
  have t := m.mono fun i => lot_time (hear_iff.mp i).1
  have o : Ev (p.outlet (p.ψ (p.φ z)) < 0) := by
    evt [h.ok, m] with e m; exact e.hear_neg m
  exact (Paid.word (paid_comp (f := u.val) d (.all u.cat) (h.mixed t o)) w (by omega)).mono
    (by push_cast; price only [len])

/-! ### Uniform high estimate -/

@[expose] public def UnitTest (s : Shape) (p : Patch) (j : ℕ) (P : ℝ) :=
  ∀ Z (f : Field s) u, p.Experiment Z f u →
    Upr f p.c.pts (j+2) 1 → Upr (p.result u) (p.c.inside p.k) 1 1 →
    Upr (p.result u) (p.c.inside p.k) j P

/-- The normalized high estimate (uniform in the experiment). -/
public lemma unit (g : Ready s K p δ) (j : ℕ) :
    Ev (UnitTest s p j (K.val ^ ((Ultra.cost+9)*(j+3)))) := by
  refine Ev.forall_iff.mpr fun Z => Ev.forall_iff.mpr fun f =>
    Ev.forall_imp.mpr fun u exp => Ev.imp_iff.mpr fun src => Ev.imp_iff.mpr fun low => ?_
  have h : Test K p δ (j+2) Z f u := ⟨g, by omega, exp, src, low⟩
  refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun m => ?_
  have a : Ev (y ∈ p.φ '' p.hear) := by
    evt [g.ok, m] with e m; rwa [e.hear_image]
  obtain ⟨z, v⟩ := Ev.exists_iff.mp a
  refine Ev.forall_words (fun w len => ?_)
  apply (h.final (v.mono fun i => i.1) w len).congr (v.mono fun i => congrArg _ i.2) _
  price

@[expose] public def patch (k : ℝ) (c : Corridor) : Patch := ⟨k, c⟩

variable {ps : List Probe} {d : ℕ} {c : ℋ Corridor}

public lemma Good.patch_ok (g : Good ps d K c) :
    Ev (patch K.val c).Ok := by
  evt [g.valid, g.coarse [], K.large 10] with v q k
  exact ⟨v.mono K.pos (Nat.zero_le _) (List.nil_subset _), k, q⟩

public lemma Good.calm (g : Good ps d K c)
    {r : ℝ} {T : Scale} (pw : K.Powers r T) :
    Calm T (patch K.val c) r⁻¹ where
  nonneg := (inv_pos.mpr pw.pos).le
  ok := g.patch_ok
  size := (T.pow_mag r⁻¹).bd.congr (.all pw.symm.eq.symm)
  coarse := g.coarse
  reg z land := by
    obtain ⟨B, a⟩ := g.regular
    refine Scale.Bd.zero_iff.mpr (.of_temporalSize_le (C := B) ?_)
    evt [a, land]
    exact a _ land

public lemma Patch.Ok.short_duration {p : Patch} (g : p.Ok) :
    p.top ≤ Real.log p.k := by
  have h := g.time
  rw [pow_zero, one_mul] at h
  unfold Patch.top
  price! only [h, g.toValid.width_pos g.pos 0]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough
