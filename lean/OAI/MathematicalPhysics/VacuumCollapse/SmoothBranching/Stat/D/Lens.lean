module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Shadow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DRowFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.ChartBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatDMassIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltra

/-!
# Observables of the wave covariance and the smooth stress calculation

We relate the mean of the launched waves to a diagonal reading of their
horizontal covariances. Genuine means include differentiation of the
final waves. Our observable is instead computed in the chart directly
from the slice covariance matrix of the state. The reading uses the
synthesis symbols and includes the damping and stress contraction.

We can read using the full quantization, or with another gate, paying
only negligible differences.

At the base, or for slowly varying background perturbations,
the stress agrees to high order with the transported gas stress.
This is proved here as follows:

* For soft enough inputs, the predicted covariance has the
  smooth parity property thanks to Egorov. So do the jet symbols
  after phases are removed. At the reading, the parity implies we
  can compute with principal symbols only, through second-order errors.
* By the stress identity of the chosen polarization, and replacing
  a frequency sum by an integral, the principal computation recovers
  the stress of the transported density.
* The spectral brightness result turns this into the mean identity
  with the gas. Then overspill lets us use slightly less soft inputs,
  and prediction agrees well enough with actual means on these inputs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section

open Ultra Micro Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open EAlg Troupe
open scoped Matrix

abbrev Lens := Matrix JetIx JetIx ℂ

def exposeRaw : C2 →L[ℝ] Lens →L[ℝ] Ten ℝ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (pairJets.compr₂ twiceRe))

theorem expose_eq (b : C2) (M : Lens) :
    exposeRaw b M = twiceRe (pairJets b M) := rfl

attribute [irreducible] exposeRaw

theorem expose_est {b : Budget} {m : Hy C2} {M : Hy Lens} {A B : Hy ℝ}
    (h : ‖m‖ ≲[b] A) (g : ‖M‖ ≲[b] B) : ‖exposeRaw m M‖ ≲[b] A*B :=
  Pay.app (Pay.map _ h) g

variable [Freq]
local notation "N" => Freq.N
local notation "ε" => N⁻¹

def dial [UIdx] (d : Core) (w : Tensor) : V 4 → C2 :=
  Cyl.puncture (sprayRow d w ε)

namespace Venue

variable [Duhamel] [Wave.Data]

/-- True exposure computed from wave fields. -/
def picture [UIdx] (v : Venue) (δ : ℝ) (u : Seed) (x : V 4) : Lens :=
  ∑ j ∈ v.c.rowsAt x, (v.stage δ).correlation N v.c u j x x

theorem Valid.picture_mean {v : Family Venue} (h : Valid v) (δ : ℝ) (w : Hy Tensor) (u : Hy Seed) :
    Ev ((v.cast δ).mean v.d w u = fun x => exposeRaw (dial v.d w x) (v.picture δ u x)) := by
  obtain ⟨_, he⟩ := h.exact δ
  filter_upwards [h.valid.works, he, h.apart, Freq.tame.nz] with _ hc hv ha hn
  funext x
  rw [cast, hv.mean hn hc v.d w u (ha x), picture]
  by_cases hx : x = 0
  · simp only [hx, hc.rowsAt_zero, Finset.sum_empty, map_zero]
  · simp only [expose_eq, dial, Cyl.puncture_eq _ hx, map_sum]

end Venue

/-! ## Passing to physical fields -/

section

section
omit [Freq]

theorem aperture {c : Chart} (hc : c.Works) {y : V 4} (hy : lamp c y ≠ 0) :
    y ∈ c.zone (1/10) := hc.cut_mem lamp_width (mul_ne_zero_iff.mp hy).1

theorem cap_aperture {c : Chart} {y : V 4} (hy : y ∈ c.zone (1/10)) : y 0 ∈ propCap :=
  ⟨(by norm_num : (-1:ℝ)/9 ≤ -((1+1/10)/10)).trans (abs_le.mp hy.1).1,
   (abs_le.mp hy.1).2.trans (by norm_num)⟩

theorem dim_light {b : Budget} (c : Hy Chart) (y : Hy (V 4)) : (lamp c y)^2 ≲[b] 1 :=
  .of_le (.of_forall (sq_nonneg _)) (.of_forall (pow_le_one₀
    (mul_nonneg (c.cut_nonneg ..) (c.damp_pos ..).le)
    ((mul_le_of_le_one_left (c.damp_pos ..).le (c.cut_le_one ..)).trans (c.damp_le_one ..))))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def album (c : Chart) : (ℤ → V 4 → E) →ₗ[ℝ] (V 4 → E) where
  toFun Y x := ∑ j ∈ c.rowsAt x, (lamp c (c.coords j x))^2 • Y j (c.coords j x)
  map_add' _ _ := by
    funext; simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' a _ := by
    funext; simp only [Pi.smul_apply, smul_comm _ a, Finset.smul_sum,
      RingHom.id_apply]

theorem album_apply (c : Chart) (Y : ℤ → V 4 → E) (x : V 4) :
    album c Y x = ∑ j ∈ c.rowsAt x, (lamp c (c.coords j x))^2 • Y j (c.coords j x) := rfl

attribute [irreducible] album

end

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem through_lamp {c : Hy Chart} (hc : Chart.Valid c) (y : Hy (V 4)) (x : Hy E) (A : Hy ℝ)
    (hx : Ev (y ∈ c.zone (1/10)) → ‖x‖ ≲ₛ A) :
    ‖(lamp c y)^2 • x‖ ≲ₛ A := by
  by_cases h : Ev (lamp c y ≠ 0)
  · have hm : Ev (y ∈ c.zone (1/10)) := by
      filter_upwards [hc.works, h] with _ hc hy using aperture hc hy
    simpa only [one_mul] using Pay.rsmul (dim_light c y) (hx hm)
  · refine .trans (.of_ev_eq ?_) (show 0 ≲ₛ A by fgrow [])
    filter_upwards [ev_not.mpr h] with _ hz
    simp [not_not.mp hz]

theorem album_bound [Later] {c : Hy Chart} {Y : Hy (ℤ → V 4 → E)} {A : Hy ℝ}
    (hc : Chart.Valid c) (x : Hy (V 4))
    (h : ∀ (j : Hy ℤ) (y : Hy (V 4)), Ev (y ∈ c.zone (1/10)) → ‖Y j y‖ ≲ₛ A) :
    ‖album c Y x‖ ≲ₛ A := by
  simp only [album_apply]
  exact rows_sum hc x fun j => through_lamp hc _ _ _ (h j _)

end

/-! ## Reading with synthesis operators -/

abbrev Pickup := MSym 3 SymIx JetIx

section
variable [UIdx]

/-- Reading at a spatial point. -/
def capture (c : Chart) (x : V 3) (u : Pickup) (C : ChordOp) : Lens :=
  let U := playOp c 0 u
  glimpse N x x ((U ∘ₗ C) ∘ₗ adj U)

/-- Reading using full quantization. -/
def vivid (x : V 3) (u : Pickup) (C : ChordOp) : Lens :=
  let U := op capFreq 0 u
  glimpse N x x ((U ∘ₗ C) ∘ₗ adj U)

theorem capture_sub (c : Chart) (x : V 3) (u : Pickup) (C D : ChordOp) :
    capture c x u C - capture c x u D = capture c x u (C - D) := by
  simp only [capture, LinearMap.comp_sub, LinearMap.sub_comp, map_sub]

theorem vivid_sub (x : V 3) (u : Pickup) (C D : ChordOp) :
    vivid x u C - vivid x u D = vivid x u (C - D) := by
  simp only [vivid, LinearMap.comp_sub, LinearMap.sub_comp, map_sub]

end

namespace Shell
variable [Later] [SymbolAPI] {c : Hy Chart} {q A : Hy ℝ}
    {u : Hy Pickup} {C : Hy ChordOp}

theorem snap (h : Shell c q 1 u) (hC : Price c .op C A) (x : Hy (V 3)) :
    ‖capture c x u C‖ ≲ₛ A := by
  have hu := h.price 0
  simpa only [capture, one_mul, mul_one] using
    ((hu.comp hC).comp hu.star).kernel (light_fence h.valid) x x

theorem print [HardAPI] (h : Shell c q 1 u) (hC : Price c .op C 1) (x : Hy (V 3)) :
    Tiny ‖capture c x u C - vivid x u C‖ := by
  simp only [capture, vivid, ← map_sub]
  have ha := (Price.wide (h.price 0) h.valid).mono subpow_le_poly
  have hb := (h.wide 0).mono subpow_le_poly
  have hc := (Price.wide hC h.valid).mono subpow_le_poly
  refine dust_kernel (((ha.comp hc).comp ha.star).sub ((hb.comp hc).comp hb.star)).crate ?_ x x
  have hd := h.dust 0
  have hl := (hd.comp hc.ob).comp ha.star.ob
  have hr := hd.adj
  simp only [inv_one] at hr
  have hs := hl.add ((hb.comp hc).ob.comp_right hr)
  simpa only [one_mul, adj_sub, LinearMap.comp_sub, LinearMap.sub_comp, sub_add_sub_cancel] using hs

end Shell

def silkscreen : Jets ℂ →L[ℝ] Jets ℂ →L[ℝ] Lens :=
  let L := LinearMap.mk₂ ℝ (fun x y : Jets ℂ => Matrix.vecMulVec x (star y))
    (by intros; ext; simp [Matrix.vecMulVec_apply, add_mul])
    (by intros; ext; simp)
    (by intros; ext; simp [Matrix.vecMulVec_apply, mul_add])
    (by intros; ext; simp)
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ L)

local notation "a₀" => noiseWeight N

theorem vivid_eq [UIdx] {Ω : Type} [Fintype Ω] (y : V 4) (a : Wave.Synth) (z : Prompt Ω) :
    vivid (sp y) (a (y 0)) (gramOp (stack z (y 0))) =
      a₀^2 • ∑ s, silkscreen (Wave.send capFreq a (z s) y) (Wave.send capFreq a (z s) y) := by
  let U := op capFreq 0 (a (y 0))
  let Z := stack z (y 0)
  have h : Crate rafters U := crate_op ..
  have e : (U ∘ₗ gramOp Z) ∘ₗ adj U = gramOp (U ∘ₗ Z) := by
    unfold gramOp
    rw [adj_comp_of_inSupp h.inp (finite_hatch ..)]
    rfl
  rw [vivid, e, glimpse, LinearMap.smul_apply]
  congr 1
  ext i j
  rw [physKernelL_apply, gramOp, (h.out.comp Z).physKernel_comp_adj, Matrix.sum_apply]
  simp only [LinearMap.comp_apply, Z, stack_unit, Wave.send, act_apply]
  rfl

theorem lamp_vivid [UIdx] {Ω : Type} [Fintype Ω] (c : Chart) (j : ℤ) (x : V 4)
    (a : Wave.Synth) (z : Prompt Ω) :
    let y := c.coords j x
    (lamp c y)^2 • vivid (sp y) (a (y 0)) (gramOp (stack z (y 0))) =
      a₀^2 • ∑ s, silkscreen
        (Wave.see c j (Wave.send capFreq a (z s)) x)
        (Wave.see c j (Wave.send capFreq a (z s)) x) := by
  dsimp only
  rw [vivid_eq, smul_comm _ (a₀^2)]
  simp only [Wave.see, map_smul, smul_apply, ← Finset.smul_sum,
    smul_smul, sq]

theorem noise_cost : ↑(Fintype.card NoiseSlot) ≲ₛ N ^ 12 := by
  exact .trans (.of_le (.of_forall (Nat.cast_nonneg _)) noise_card) (by fgrow [])

omit [Freq] in
theorem pay_chain {E : Type} [NormedAddCommGroup E] {b : Budget}
    {A : Hy ℝ} {x y z : Hy E} (h : ‖x-y‖ ≲[b] A) (g : ‖y-z‖ ≲[b] A) :
    ‖x-z‖ ≲[b] A := by
  simpa only [sub_add_sub_cancel] using Pay.add h g

local notation "err" => N ^ (-480 : ℝ)

private theorem noisy {f g : Family (NoiseSlot → Jets ℂ)}
    (hf : ∀ s : Family NoiseSlot, ‖f s‖ ≲ₛ N ^ (1.5 : ℝ))
    (h : ∀ s : Family NoiseSlot, ‖f s - g s‖ ≲ₛ N ^ (-500 : ℝ)) :
    ‖a₀^2 • ∑ s, silkscreen (f s) (f s) - a₀^2 • ∑ s, silkscreen (g s) (g s)‖ ≲ₛ err := by
  have hg (s : Family NoiseSlot) : ‖g s‖ ≲ₛ N ^ (1.5 : ℝ) := by
    have hm := Pay.neg ((h s).trans (show _ ≲ₛ N ^ (1.5 : ℝ) by
      fgrow [Freq.huge.pos, Freq.large]))
    simpa only [neg_sub, sub_add_cancel] using Pay.add hm (hf s)
  simp only [← smul_sub, ← Finset.sum_sub_distrib]
  refine .trans (Pay.rsmul (.refl _) (GRel.norm_hsum_const
    (r := N ^ (1.5 : ℝ) * N ^ (-500 : ℝ)) fun s _ => ?_)) ?_
  · apply pay_chain (y := silkscreen (f s) (g s))
    · simp only [← map_sub]
      exact Pay.app (Pay.map _ (hf s)) (h s)
    · simpa only [map_sub, sub_apply, mul_comm] using
        Pay.app (Pay.map silkscreen (h s)) (hg s)
  · unfold noiseWeight
    simp only [Finset.card_univ]
    fgrow [Freq.huge.pos, Freq.large, noise_cost]

namespace Venue

variable [Wave.Data]
section
variable [UIdx] (v : Venue)

def preview (u : Seed) (j : ℤ) (y : V 4) : Lens :=
  capture v.c (sp y) (v.jets j u (y 0)) (v.forecast j u (y 0))

def anticipate (w : Tensor) (u : Seed) : Tensor :=
  fun x => exposeRaw (dial v.d w x) (album v.c (v.preview u) x)

def recording [Duhamel] (δ : ℝ) (u : Seed) (j : ℤ) (y : V 4) : Lens :=
  capture v.c (sp y) (v.jets j u (y 0)) (v.cloud δ j u (y 0))

end

local notation "κ" => knee N

namespace Active

variable [Later] [Wave.API]
    {v : Family Venue} {δ : ℝ} {u : Hy Seed} (h : Active v δ u)
include h

theorem jet_shell (j : Hy ℤ) (t : Hy ℝ) : Shell v.c κ 1 (v.jets j u t) :=
  (h.response j).J.shell h.valid knee_gap .one t

variable [Duhamel] [Wave.CenterAPI] [Wave.Stitches] [PacketAPI] [HardAPI] [SymbolAPI]
    [DuhamelAPI] [TravelAPI] [BridgeAPI]

private theorem fidelity (j : Hy ℤ) (x : Hy (V 4)) :
    ‖(v.stage δ).correlation N v.c u j x x -
      (lamp v.c (v.c.coords j x))^2 • v.recording δ u j (v.c.coords j x)‖ ≲ₛ err := by
  let y : Hy (V 4) := v.c.coords j x
  apply pay_chain (y := (lamp v.c y)^2 • vivid (sp y) (v.jets j u (y 0)) (v.cloud δ j u (y 0)))
  · simp only [cloud, y, lamp_vivid]
    exact noisy (fun s => (h.slot_nice j s).val x) fun s => h.slot j s x
  simp only [y, ← smul_sub]
  refine through_lamp h.valid y _ _ fun _ => ?_
  refine .trans (.of_ev_eq (.of_forall (norm_sub_rev ..))) ?_
  simp only [recording]
  have hd := (h.jet_shell j (y 0)).print (h.price j (y 0)) (sp y)
  unfold y at hd
  fgrow [hd, Freq.tame, Freq.huge.pos]

theorem picture_quality (x : Hy (V 4)) :
    ‖v.picture δ u x - album v.c (v.recording δ u) x‖ ≲ₛ err := by
  simp only [picture, album_apply, ← Finset.sum_sub_distrib]
  exact rows_sum h.valid x fun j => h.fidelity j x

theorem anticipation (x : Hy (V 4)) (w : Hy Tensor) (hw : ‖dial v.d w x‖ ≲ₛ 1) :
    ‖(v.cast δ).mean v.d w u x - v.anticipate w u x‖ ≲ₛ err := by
  have he : ‖v.picture δ u x - album v.c (v.preview u) x‖ ≲ₛ err := by
    apply pay_chain (h.picture_quality x)
    simp only [← Pi.sub_apply, ← map_sub]
    refine album_bound h.valid x fun j y hy => ?_
    simp only [Pi.sub_apply, preview, recording, capture_sub]
    exact ((h.jet_shell j (y 0)).snap (h.close j (hy.mono cap_aperture)) _).trans
      (by fgrow [Freq.huge.pos, Freq.large])
  have hs := expose_est hw he
  simp only [one_mul, map_sub] at hs
  refine .trans (.of_ev_eq ?_) hs
  filter_upwards [h.picture_mean δ w u] with _ hm
  rw [hm]; rfl

end Active
end Venue
end

/-! ## The stress dial

We split its weighted expansion. The first correction for soft inputs
is of odd degree in paired derivatives.
-/

section

open Ultra Micro Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open EAlg Troupe

def forefront (g : Tensor) : V 4 → C2 := Cyl.puncture fun x => quadTop (g x)

private def frozen : C2 →L[ℝ] C2 :=
  LinearMap.toContinuousLinearMap {
    toFun := weight₂ 0
    map_add' _ _ := by funext; simp only [weight₂, Pi.add_apply, smul_add]
    map_smul' a _ := by funext; simp only [weight₂, Pi.smul_apply, smul_comm _ a,
      RingHom.id_apply]
  }

private theorem frozen_apply (c : C2) : frozen c = weight₂ 0 c := rfl

private theorem front_apply (d : Core) (x : V 4) :
    forefront d.g x = frozen (d.quadField x) := by
  rw [forefront, Core.quadField]
  by_cases hx : x = 0
  · simp only [hx, Cyl.puncture_at_zero, map_zero]
  rw [Cyl.puncture_eq _ hx, Cyl.puncture_eq _ hx, frozen_apply, weight_quad_zero,
    ← d.row_g0]

private def pickGrade (k : ℕ) : C2 →L[ℝ] C2 :=
  LinearMap.toContinuousLinearMap {
    toFun m i j := if i.1.order + j.1.order = k then m i j else 0
    map_add' _ _ := by funext; simp only [Pi.add_apply]; split <;> simp
    map_smul' a _ := by funext; simp only [Pi.smul_apply, RingHom.id_apply]; split <;> simp
  }

private theorem pickGrade_apply (k : ℕ) (m : C2) (i j : JetIx) :
    pickGrade k m i j = if i.1.order + j.1.order = k then m i j else 0 := rfl

private theorem wt_expand (r : ℝ) (m : C2) :
    weight₂ r m = frozen m + r • pickGrade 1 m + r^2 • pickGrade 0 m := by
  funext i j
  simp only [frozen_apply, weight₂, Pi.add_apply, Pi.smul_apply, pickGrade_apply]
  match i.1.order + j.1.order with
  | 0 | 1 | n+2 => simp

def insertDial : C3 →L[ℝ] Jets ℝ →L[ℝ] C2 :=
  let C := LinearMap.mk₂ ℝ (fun c : C3 => fun u : Jets ℝ => contract c u)
    (fun _ _ _ => add_contract ..) (fun _ _ _ => smul_contract ..)
    (fun _ _ _ => contract_add ..) (fun _ _ _ => contract_smul ..)
  (3 : ℝ) • LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ C)

variable [Freq]
local notation "N" => Freq.N
local notation "ε" => N⁻¹

section
variable [UIdx]

theorem dial_eq (d : Core) (w : Tensor) (x : V 4) :
    dial d w x = weight₂ ε (d.quadField x) +
      insertDial (weight₃ ε (d.cubicField x)) ((jPhys w x).scale ε) := by
  rw [dial, Core.quadField, Core.cubicField]
  by_cases hx : x = 0
  · simp only [hx, Cyl.puncture_at_zero]
    have e₂ : weight₂ ε 0 = 0 := by funext; simp [weight₂]
    have e₃ : weight₃ ε 0 = 0 := by funext; simp [weight₃]
    simp [e₂, e₃]
  simp only [Cyl.puncture_eq _ hx, sprayRow, quadShift, weight_quad, weight_cubic]
  rfl

theorem dial_base (d : Core) (x : V 4) :
    dial d 0 x = weight₂ ε (d.quadField x) := by
  rw [dial_eq, jPhys_zero, show Jets.scale ε (0 : Jets ℝ) = 0 from funext fun _ => smul_zero _, map_zero, add_zero]

theorem dial_drift (d : Core) (w : Tensor) (x : V 4) :
    dial d w x - dial d 0 x =
      insertDial (weight₃ ε (d.cubicField x)) ((jPhys w x).scale ε) := by
  rw [dial_base, dial_eq, add_sub_cancel_left]

end

namespace Background

variable {d : Hy Core} (h : Background d)
include h

omit h in
private theorem inv_bd : ε ≲ₛ 1 := by fgrow [Freq.large]

variable [Later]

theorem dial_calm : CNice subpow 1 1 (dial d 0) :=
  ((h.quadField.mono_budget sharp_le).weight₂ inv_bd).congr
    (.of_forall (funext fun x => (dial_base d x).symm))

theorem dial_third : CNice subpow 1 1 (fun x => weight₃ ε (d.cubicField x)) :=
  (h.cubicField.mono_budget sharp_le).weight₃ inv_bd

theorem dial_walk {A : Hy ℝ} {w : Hy Tensor} (hw : CNice subpow N A w) :
    CNice subpow N A (dial d w - dial d 0) := by
  have hn := Freq.high.scale.lower
  have hu := h.dial_third.mono_freq (.of_forall one_ne_zero) hn
  have hs := hu.bilinear insertDial (hw.phys_inv hn)
  simp only [one_mul] at hs
  exact hs.congr (.of_forall (funext fun x => (dial_drift d w x).symm))

theorem dial_turn {w : Hy Tensor} (hw : CNice subpow N 1 w) :
    CNice subpow N 1 (dial d w) := by
  simpa only [sub_add_cancel] using (h.dial_walk hw).add
    (h.dial_calm.mono_freq (.of_forall one_ne_zero) Freq.high.scale.lower)

theorem front : CNice subpow 1 1 (forefront d.g) :=
  ((h.quadField.mono_budget sharp_le).map frozen).congr
    (.of_forall (funext fun x => (front_apply d x).symm))

theorem front_near : CNice subpow 1 ε (dial d 0 - forefront d.g) := by
  have h₁ := h.quadField.mono_budget sharp_le
  have ho := (h₁.map (pickGrade 1)).const_smul (.refl ε)
  have hz := (h₁.map (pickGrade 0)).const_smul (show ε^2 ≲ₛ ε by fgrow [inv_bd])
  simp only [mul_one] at ho hz
  refine (ho.add hz).congr (.of_forall (funext fun x => ?_))
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, front_apply, dial_base, wt_expand]
  abel

end Background

private theorem soft_expand [Later] {g w : Hy (Jets ℝ)}
    (h : Halo 2 {j | j.Regular} g) (hr : Ev g.Regular) (hw : ‖w‖ ≲ₛ ε) :
    ‖quadShift g w - quad (g + w)‖ ≲ₛ ε^2 ∧ ‖quadShift g w‖ ≲ₛ 1 := by
  have hz : ‖g+w - g‖ ≺[sharp] 1 := by
    simp only [add_sub_cancel_left]
    fgrow [sharp_le, hw, Freq.large]
  have ht (z : Hy (Jets ℝ)) (hm : ‖z-g‖ ≺[sharp] 1) :
      JetAt sharp 2 1 quad z :=
    (h.perturb_norm hm).jetAt (fun _ hi => (quad_cd hi).of_le le_top)
  have he := (taylor_of_halo ht hz).mono sharp_le
  simp only [add_sub_cancel_left] at he
  have hs : ‖quadShift g w - quad (g + w)‖ ≲ₛ ε^2 := by
    refine .trans (.of_ev_eq ?_) (he.trans (hw.pow 2))
    filter_upwards [hr] with _ hr
    rw [quadShift, fderiv_quad hr, sub_sub, norm_sub_rev]
  have hb := ((ht _ hz).mono_budget sharp_le).val
  have hu := Pay.add (hs.trans (show ε^2 ≲ₛ 1 by fgrow [Freq.large])) hb
  exact ⟨hs, by simpa only [sub_add_cancel] using hu⟩

def BandOrder (k : ℕ) (c : C2) : Prop :=
  ∀ i j : JetIx, i.1.order + j.1.order ≠ k → c i j = 0

structure DialPhase (b q : Hy C2) : Prop where
  bound : ‖b‖ ≲ₛ 1
  hom : Ev (BandOrder 2 q)
  shift : ∃ r : Hy C2, Ev (BandOrder 1 r) ∧ ‖r‖ ≲ₛ ε ∧ ‖b-q-r‖ ≲ₛ ε^2

theorem Background.phase [Later] {d : Hy Core} {w : Hy Tensor} {x : Hy (V 4)}
    (h : Background d) (hw : CNice subpow 1 ε w) (hx : Ev (x ≠ 0)) :
    DialPhase (dial d w x) (quadTop ((d.g + w) x)) := by
  let g : Hy (Jets ℝ) := (d.row x).g
  let p : Hy (Jets ℝ) := jPhys w x
  have hg : Halo 2 {j | j.Regular} g := (h.row_halo hx).map (fun _ _ => continuousAt_fst)
    (fun _ ha => (RowArg.Admissible.regular ha).reg)
  have hr : Ev g.Regular := (h.row_mem hx).mono (fun ha => ha.regular.reg)
  obtain ⟨he, hu⟩ := soft_expand (w := p) hg hr (hw.phys_one.val x)
  refine ⟨?_, .of_forall (quadTop_homogeneous _), ?_⟩
  · exact (h.dial_turn ((hw.mono (by fgrow [Freq.large])).mono_freq
      (.of_forall one_ne_zero) Freq.high.scale.lower)).val x
  · have fee (k : ℕ) (a : Hy ℝ) : ‖a • pickGrade k (quadShift g p)‖ ≲ₛ a := by
      simpa only [mul_one] using Pay.rsmul (.refl a) (Pay.map (pickGrade k) hu)
    refine ⟨_, ?_, fee 1 ε, ?_⟩
    · exact .of_forall fun i j hij => by simp only [Pi.smul_apply, pickGrade_apply,
        ite_eq_right hij, smul_zero]
    · refine .trans (.of_ev_eq ?_) (Pay.add (Pay.map frozen he) (fee 0 (ε^2)))
      filter_upwards [hx] with _ hx
      have hp : (g + p).part .val = (d.g + w) x := by
        rw [Jets.part_add, Pi.add_apply, ← d.row_g0]
        simp only [p, jPhys_pos w hx, jham_val]
        rfl
      have hq : frozen (quad (g+p)) = quadTop ((d.g+w) x) := by
        rw [frozen_apply, weight_quad_zero, hp]
      have hb : dial d w x = weight₂ ε (quadShift g p) := by
        rw [dial, Cyl.puncture_eq _ hx, sprayRow, weight_quadShift]
      rw [map_sub, hq, hb, wt_expand]
      congr 1; abel

end

section
open Ultra Micro Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open EAlg Troupe
open scoped Matrix ComplexConjugate

/-! ## Quarter-turns and smooth readings

Each row of the jet symbol carries a phase according to its derivative
order. We remove these phases so as to reduce to the parity calculus.
-/

private def beat (i : JetIx) : ℂ := Complex.I ^ i.1.order

private def turn : Lens →L[ℝ] Lens :=
  LinearMap.toContinuousLinearMap {
    toFun m := Matrix.of fun i j => (beat i * conj (beat j)) * m i j
    map_add' _ _ := Matrix.ext fun _ _ => mul_add ..
    map_smul' r m := Matrix.ext fun i j => mul_smul_comm r _ (m i j) }

private theorem turn_entry (m : Lens) (i j : JetIx) :
    turn m i j = (beat i * conj (beat j)) * m i j := rfl

private theorem strip_entry (u : Matrix JetIx SymIx ℂ) (i : JetIx) (j : SymIx) :
    u i j = beat i * Wave.strip u i j := by
  rw [Wave.strip, Matrix.of_apply, beat, ← mul_assoc, ← mul_pow,
      mul_neg, Complex.I_mul_I, neg_neg, one_pow, one_mul]

private abbrev unturn (u : Pickup) : Pickup := fun z => Wave.strip (u z)

private theorem strip_hat (u : Pickup) (k : Λ 3) (ξ : V 3) (i : JetIx) (j : SymIx) :
    xhat u k ξ i j = beat i * xhat (unturn u) k ξ i j := by
  have e : (fun x => u (x, ξ) i j) = beat i • (fun x => unturn u (x, ξ) i j) :=
    funext fun x => strip_entry ..
  simp only [xhat, manalyze_apply, e, map_smul, Pi.smul_apply, smul_eq_mul]

private abbrev turns : Arr (Λ 3 × JetIx) := fun p => beat p.2

variable [Freq]
local notation "N" => Freq.N

section
variable [UIdx] (c : Chart)

private theorem strip_op (u : Pickup) :
    playOp c 0 u = diagOp turns ∘ₗ playOp c 0 (unturn u) := by
  have hi (w : Pickup) : Crate (fence c) (playOp c 0 w) := gop_crate ..
  refine (hi u).inp.ext ((hi _).inp.comp _) (finite_hatch ..) ?_
  rintro ⟨k,i⟩ ⟨l,j⟩ -
  have e (w : Pickup) : op capFreq 0 w =
      projOp (portBox capFreq) ∘ₗ qt 0 w ∘ₗ projOp (portBox capFreq) := op_eq ..
  simp only [Shell.play_eq, crateOp_eq, e, projOp, mat_diagOp_comp, mat_comp_diagOp,
    mat_qt, turns]
  rw [strip_hat u]
  ring

private theorem turn_capture (x : V 3) (u : Pickup) (C : ChordOp) :
    capture c x u C = turn (capture c x (unturn u) C) := by
  let F := fun w : Pickup => (playOp c 0 w ∘ₗ C) ∘ₗ adj (playOp c 0 w)
  have h (w : Pickup) : Crate (fence c) (F w) :=
    have hi : Crate (fence c) (playOp c 0 w) := gop_crate ..
    ⟨hi.adjoint.inp.comp _, (hi.out.comp _).comp _⟩
  have s : F u = diagOp turns ∘ₗ F (unturn u) ∘ₗ diagOp (star turns) := by
    unfold F
    rw [strip_op c u, adj_diagOp_comp]
    rfl
  ext i j
  change glimpse N x x (F u) i j = turn (glimpse N x x (F (unturn u))) i j
  simp only [turn_entry, glimpse, LinearMap.smul_apply, Matrix.smul_apply, physKernelL_apply]
  rw [mul_smul_comm, (h u).physKernel_sum, (h _).physKernel_sum]
  simp only [Finset.mul_sum, s, mat_diagOp_comp, mat_comp_diagOp, turns,
    Pi.star_apply, RCLike.star_def]
  refine congrArg _ (Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl fun _ _ => ?_))
  ring

end

private abbrev Paper := Matrix JetIx SymIx ℝ

section
omit [Freq]

private theorem turn_mul (u w : Matrix JetIx SymIx ℂ) (v : Matrix SymIx SymIx ℂ)
    (h : ∀ i j, w i j = beat i * u i j) :
    turn (u * v * uᴴ) = w * v * wᴴ := by
  ext i j
  simp only [turn_entry, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum,
    Finset.sum_mul, h, RCLike.star_def, map_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem shut {b : C2} {m : Lens}
    (h : ∀ i j, b i j = 0 ∨ (m i j).re = 0) : exposeRaw b m = 0 := by
  have e : pairJets b (m.map Complex.re) = 0 := by
    rw [pairJets_apply]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    rcases h i j with h|h
    · rw [h, map_zero, smul_zero]
    · rw [Matrix.map_apply, h, zero_smul]
  funext i
  rw [expose_eq, twiceRe_apply, ← pairJets_re, e, Pi.zero_apply, mul_zero]

private theorem odd_phase {i j : JetIx} (h : i.1.order + j.1.order = 1) :
    (beat i * conj (beat j)).re = 0 := by
  unfold beat
  have ha : i.1.order ≤ 1 := by omega
  have hb : j.1.order ≤ 1 := by omega
  interval_cases i.1.order <;> interval_cases j.1.order <;> simp_all

private theorem even_phase {i j : JetIx} (h : i.1.order + j.1.order = 2) :
    (beat i * conj (beat j)).im = 0 := by
  unfold beat
  have ha : i.1.order ≤ 2 := by omega
  have hb : j.1.order ≤ 2 := by omega
  interval_cases i.1.order <;> interval_cases j.1.order <;> simp_all [Complex.I_sq]

private theorem shut_first {r : C2} {v : Lens}
    (hr : BandOrder 1 r) (hv : InPhase v) :
    exposeRaw r (turn v) = 0 :=
  shut fun i j => by
    by_cases h : i.1.order + j.1.order = 1
    · exact Or.inr (by rw [turn_entry, Complex.mul_re, odd_phase h, hv]; ring)
    · exact Or.inl (hr i j h)

private theorem shut_second {r : C2} {v : Lens}
    (hr : BandOrder 2 r) (hv : Quadrature v) :
    exposeRaw r (turn v) = 0 :=
  shut fun i j => by
    by_cases h : i.1.order + j.1.order = 2
    · exact Or.inr (by rw [turn_entry, Complex.mul_re, even_phase h, hv]; ring)
    · exact Or.inl (hr i j h)

end

local notation "ε" => N⁻¹

private theorem DialPhase.expose {b q : Hy C2} (h : DialPhase b q)
    {m v w : Hy Lens} (hv : Ev (InPhase v)) (hv' : ‖v‖ ≲ₛ 1)
    (hw : Ev (Quadrature w)) (hw' : ‖w‖ ≲ₛ ε)
    (hm : ‖m-v-w‖ ≲ₛ ε^2) :
    ‖exposeRaw b (turn m) - exposeRaw q (turn v)‖ ≲ₛ ε^2 := by
  obtain ⟨r,ho,hr,he⟩ := h.shift
  have hd : ‖b-q‖ ≲ₛ ε := by
    simpa only [sub_add_cancel] using Pay.add (he.trans (by fgrow [Freq.large])) hr
  have h₁ := expose_est h.bound (Pay.map turn hm)
  have h₂ := expose_est hd (Pay.map turn hw')
  have h₃ := expose_est he (Pay.map turn hv')
  simp only [one_mul] at h₁
  simp only [← sq] at h₂
  simp only [mul_one] at h₃
  refine .trans (.of_ev_eq ?_) (Pay.add (Pay.add h₁ h₂) h₃)
  filter_upwards [h.hom, ho, hv, hw] with _ hq ho hv hw
  simp only [map_sub, sub_apply, shut_first ho hv, shut_second hq hw]
  congr 1; abel

local notation "a₀" => noiseWeight N

variable [Later] {c : Hy Chart}

theorem fence_card (h : Chart.Valid c) : a₀^2 * ↑(fence c).card ≲ₛ 1 := by
  have hf := light_fence h
  unfold LightGate at hf
  have hs := hf.pow 2
  simp only [Real.sq_sqrt (Nat.cast_nonneg _)] at hs
  fgrow [hs]

theorem fence_sum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hc : Chart.Valid c) {f : Hy (Λ 3 → E)} {A : Hy ℝ}
    (h : ∀ k : Hy (Λ 3), Ev (k ∈ fence c) → ‖f k‖ ≲ₛ A) :
    ‖a₀^2 • ∑ k ∈ fence c, f k‖ ≲ₛ A :=
  (Pay.rsmul (.refl _) (GRel.norm_hsum_const h)).trans (by fgrow [fence_card hc])

section
variable {I J : Type} {a : Hy (MSym 3 I J)}

theorem Shell.read [Fintype I] [Fintype J] {A q : Hy ℝ}
    (h : Shell c q A a) (x : Hy (V 3)) : ‖readout c x a‖ ≲ₛ A :=
  fence_sum h.valid (fun _ _ => (h.compact.good x _).val)

omit [Later] in
private theorem read_phase (ha : Ev (∀ z, InPhase (a z))) (x : Hy (V 3)) :
    Ev (InPhase (readout c x a)) := by
  filter_upwards [ha] with _ ha i j
  simp only [readout, Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul, Complex.mul_im,
    Complex.im_sum, Complex.ofReal_im]
  simp [show ∀ z, (a z i j).im = 0 from fun z => ha z i j]

end

private def ink : Paper →L[ℝ] Matrix JetIx SymIx ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun u := u.map Complex.ofReal
    map_add' _ _ := by ext; simp
    map_smul' _ _ := by ext; simp
  }

private def dyeInk : Paper →L[ℝ] Matrix JetIx SymIx ℂ :=
  Complex.I • ink

/-- Reinsert quarter-turns on leading rows. -/
def pulseInk : Matrix JetIx SymIx ℝ →L[ℝ] Matrix JetIx SymIx ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := Wave.oscillate
    map_add' _ _ := by ext; simp [Wave.oscillate, mul_add]
    map_smul' _ _ := by ext; simp [Wave.oscillate]; ring
  }

omit [Freq] [Later] in
private theorem ink_entry (u : Paper) (i : JetIx) (j : SymIx) :
    ink u i j = u i j := rfl

omit [Freq] [Later] in
private theorem dye_entry (u : Paper) (i : JetIx) (j : SymIx) :
    dyeInk u i j = Complex.I * u i j := rfl

namespace Wave.Bright

variable {b : Budget} {v : Hy (Sym (Matrix JetIx SymIx ℝ))} {J : Hy Synth}

omit [Later] in
theorem oscillation (h : Bright c N b v J) (hc : Chart.Valid c) (t : Hy ℝ) :
    Shell c 1 1 (fun z => oscillate (v t z)) :=
  ((h.prin.toNarrow.shell hc Freq.high.gap .one t).map pulseInk)

omit [Later] in
private theorem coats [SymbolAPI]
    (h : Bright c N b v J) (hc : Chart.Valid c) (t : Hy ℝ) :
    Glaze c 0 (playOp c 0 (unturn (J t))) (fun z => ink (v t z)) := by
  have hs := h.prin.toNarrow.shell hc Freq.high.gap .one t
  have hi := (h.im.toNarrow.shell hc Freq.high.gap Freq.tame.inv t).map dyeInk
  have hr := (h.re.toNarrow.shell hc Freq.high.gap (Freq.tame.pow 2).inv t).map ink
  refine ⟨hs.map ink, .of_forall (fun z i j => by rw [ink_entry, Complex.ofReal_im]),
    _, hi, .of_forall (fun z i j => by simp [dye_entry]), ?_⟩
  simp only [← map_sub]
  simp only [← inv_pow] at hr
  apply Shell.price
  refine hr.congr (.of_forall ?_)
  intro
  funext z
  ext i j
  simp only [unturn, ink_entry, Pi.sub_apply, Matrix.sub_apply, Matrix.map_apply,
    Complex.ofReal_sub, dye_entry]
  apply Complex.ext <;> simp

end Wave.Bright

/-- Principal paired symbol. -/
def silhouette (u : Pickup) (s : Voice) : PS 3 → Lens :=
  fun z => u z * s z * (u z)ᴴ

omit [Later] in
private theorem spin [UIdx] (c : Chart) (v : PS 3 → Paper) (s : Voice) (x : V 3) :
    turn (readout c x (silhouette (fun z => ink (v z)) s)) =
      readout c x (silhouette (fun z => Wave.oscillate (v z)) s) := by
  simp only [readout, silhouette, map_smul, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => turn_mul _ _ _ (fun _ _ => rfl))

/-- Smooth reading estimate. The first-order correction terms do
not contribute: there are quarter-turns according to the derivative
orders, the stripped principal jets are real with imaginary first
correction, and the stress dial has differentiated weight two with first
correction at weight one. -/
theorem DialPhase.focus [SymbolAPI] [PacketAPI] [HardAPI]
    {b q : Hy C2} (h : DialPhase b q)
    {β : Budget} {v : Hy (Wave.Sym (Matrix JetIx SymIx ℝ))} {J : Hy Wave.Synth}
    (hv : Wave.Bright c N β v J)
    {r : ℝ} {C : Hy ChordOp} {s : Hy Voice} (hs : Glaze c r C s)
    (t : Hy ℝ) (x : Hy (V 3)) :
    ‖exposeRaw b (capture c x (J t) C) -
      exposeRaw q (readout c x (silhouette (fun z => Wave.oscillate (v t z)) s))‖
      ≲ₛ ε^2 := by
  have hg := hv.coats hs.shell.valid t
  have hf := (hg.comp hs 0).comp hg.star 0
  obtain ⟨w,hw,hw',he⟩ := hf.diagonal x
  refine .trans (.of_ev_eq ?_) (h.expose (read_phase hf.real x) (hf.shell.read x) hw hw' he)
  exact .of_forall (by intro; rw [turn_capture, ← spin]; rfl)

end

/-! ## Reading the transported density

We now match the leading paired symbol to the gas by
a pointwise stress identity and a lattice-to-integral estimate.
-/

section
open scoped Ultra.Grow
open Ultra Micro Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open EAlg MeasureTheory
open scoped Matrix

variable [Freq]
local notation "N" => Freq.N
local notation "a₀" => noiseWeight N
local notation "ε" => N⁻¹
private abbrev measureUnit := ((2 * Real.pi)^3)⁻¹

private theorem volume_change [UIdx] (hn : 0 < N) (f : V 3 → Ten ℝ) :
    ∫ ξ, f (N • ξ) = a₀^2 • ∫ ξ, f ξ := by
  rw [Measure.integral_comp_smul_of_nonneg _ _ _ (hR := hn.le)]
  have hd : Module.finrank ℝ (V 3) = 3 := by simp [V]
  rw [hd]
  congr 1
  unfold noiseWeight
  rw [← Real.rpow_mul_natCast hn.le, neg_mul, Real.rpow_neg hn.le]
  norm_num

private theorem Shell.insolation {c : Hy Chart} {m : Hy (PS 3 → Lens)} {q : Hy C2}
    (h : Shell c 1 1 m) (hq : ‖q‖ ≲ₛ 1) (x : Hy (V 3)) :
    ‖exposeRaw q (readout c x m) -
        measureUnit • ∫ ξ, exposeRaw q (m (x, N • ξ))‖ ≲ₛ ε^2 := by
  let f : Hy (V 3 → Ten ℝ) := fun ξ => exposeRaw q (m (x, ξ))
  have hd (ξ : Hy (V 3)) : AllJetAt subpow 1 (fun y => f (ξ + N • y)) 0 := by
    have he := h.compact.good x ξ
    unfold GoodAt at he
    have hi : AllJetAt subpow 1 (fun y : V 3 => ((0 : V 3),y)) 0 :=
      .prodMk (.const Pay.zero) (.id Pay.zero)
    simpa only [smul_zero, add_zero, mul_one, f] using
      (hi.comp_left he).clm_comp (Pay.map exposeRaw hq)
  have hs {ξ : Hy (V 3)} (hξ : Ev (f ξ ≠ 0)) : ‖ξ‖ ≲[poly] 1 :=
    Pay.polyBound (h.compact.supp (x := x) (hξ.mono fun h hm => h (by
      unfold f; rw [hm, map_zero]))).1 Freq.tame
  have ht := freqSample Freq.large (.refl _) hd @hs
  have hp : ‖a₀^2 • ((∑' k, f (freq k)) - measureUnit • ∫ ξ, f ξ)‖ ≲ₛ ε ^ 2 := by
    simp only [norm_smul, Real.norm_eq_abs, measureUnit]
    fgrow [ht, Venue.tame_noise, Freq.tame]
  refine .trans (.of_ev_eq ?_) hp
  filter_upwards [Freq.huge.pos, h.supp] with _ hn hm
  have he := volume_change hn f
  have hoff (k : Λ 3) (hk : k ∉ fence c) : f (freq k) = 0 := by
    have h0 : m (x, freq k) = 0 := by
      by_contra hz
      exact hk (mem_fence.mpr
        (Wave.ann_mono (by norm_num : (0 : ℝ) < 8) (by norm_num) (hm _ hz)))
    simp only [f, h0, map_zero]
  unfold f at *
  rw [tsum_eq_sum hoff, readout, map_smul, map_sum, he, smul_sub, smul_comm measureUnit]

private abbrev printBeam [UIdx] (c : Chart) (d : Core) (j : ℤ) (g : Tensor) (F : Launch) (t : ℝ) :=
  silhouette (Wave.beam c N d j g t) (tune c g F j t)

omit [Freq] in
private theorem lit {q : C2} {u : Matrix JetIx SymIx ℂ} {v : Ten ℝ}
    (h : (2 : ℝ) • ∑ l, act₂ q (u.col l) (star (u.col l)) = injectVec ℂ v) :
    exposeRaw q (u*uᴴ) = v := by
  rw [expose_eq, pairJets_mul]
  funext i
  rw [twiceRe_apply]
  have he := congrArg Complex.re (congrFun h i)
  simp only [Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at he
  exact he

private theorem print_entry [Wave.PolarBase] [UIdx] {c : Chart} {d : Core} {g : Tensor}
    {j : ℤ} {y : V 4} (F : Launch) (ξ : V 3) (hn : N ≠ 0)
    (hc : c.Works) (hy : y ∈ c.zone (1/10))
    (hg : Wave.GoodPair (g (c.phys j y)) (d.block (c.phys j y)))
    (hs : song c N g F j (y 0) (sp y, N • ξ) ≠ 0 → N • ξ ∈ Wave.ann c N (1/2)) :
    exposeRaw (quadTop (g (c.phys j y))) (printBeam c d j g F (y 0) (sp y, N • ξ)) =
    -(c.rho y)^2 • spectrum c g F j (y 0) (sp y, ξ) •
      dualTen (Gas.bare (EAlg.mat (g (c.phys j y))) (c.B⁻¹ • ξ)) := by
  let s := song c N g F j (y 0) (sp y, N • ξ)
  have he : s = spectrum c g F j (y 0) (sp y, ξ) := by
    simp only [s, song, dilPhase, inv_smul_smul₀ hn]
  have ht : tune c g F j (y 0) (sp y, N • ξ) = s • 1 := rfl
  rw [printBeam, silhouette, ht, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, map_smul,
    ← he, smul_comm _ s]
  by_cases h : s = 0
  · simp only [h, zero_smul]
  refine congrArg (s • ·) (lit ?_)
  have hξ := hs h
  have hh := Wave.beam_stress (c := c) (d := d) (j := j) (g := g) (p := N) (t := y 0)
    (z := (sp y, N • ξ)) hc
  simp only [tx_sp] at hh
  have hne : c.B⁻¹ • N⁻¹ • N • ξ ≠ 0 :=
    smul_ne_zero (inv_ne_zero hc.bPos.ne') (smul_ne_zero (inv_ne_zero hn)
      (Wave.ann_ne (by norm_num) hξ))
  rw [hh (hc.zone_mono (by norm_num) hy) hg hne
      (Wave.stamp_one hc (hc.zone_mono (by norm_num) hy) hξ), inv_smul_smul₀ hn, map_smul]

private def canopy (c : Chart) (g : Tensor) (F : Launch) (j : ℤ) : Tensor :=
  fun y => measureUnit • (c.rho y)^2 •
    ∫ ξ, spectrum c g F j (y 0) (sp y, ξ) •
      dualTen (Gas.bare (EAlg.mat (g (c.phys j y))) (c.B⁻¹ • ξ))

private theorem DialPhase.small {b q : Hy C2} (h : DialPhase b q) : ‖q‖ ≲ₛ 1 := by
  obtain ⟨r,-,hr,he⟩ := h.shift
  have hd : ‖b-q‖ ≲ₛ 1 := by
    have hb := Pay.add (he.trans (show ε^2 ≲ₛ 1 by fgrow [Freq.large]))
      (hr.trans (by fgrow [Freq.large]))
    simpa only [sub_add_cancel] using hb
  simpa only [neg_sub, sub_add_cancel] using Pay.add (Pay.neg hd) h.bound

private theorem at_zone [Wave.PolarBase] [Later] [TransportAPI]
    {d : Hy Core} (hd : Background d)
    {c : Hy Chart} {g : Hy Tensor} {F : Hy Launch} (h : Singer c N g F) (j : Hy ℤ)
    {y : Hy (V 4)} (hy : Ev (y ∈ c.zone (1/10))) :
    Ev (measureUnit • (∫ ξ,
      exposeRaw (quadTop (g (c.phys j y))) (printBeam c d j g F (y 0) (sp y, N • ξ))) =
      -canopy c g F j y) := by
  have hc := h.pilot.valid
  have ht : Ev (y 0 ∈ Chart.interval) := hy.mono (fun hy => cap_sub (cap_aperture hy))
  have ha : Ev (∀ ξ, song c N g F j (y 0) (sp y, ξ) ≠ 0 → ξ ∈ Wave.ann c N (1/2)) := by
    refine ev_forall.mpr fun ξ => ev_imp.mpr fun hn => Wave.ann_of_mid hc Freq.high
      (by norm_num) ?_
    have hv := (h.supp (z := (sp y, ξ)) (j := j) ht (hn.mono fun hn =>
      subset_tsupport _ hn)).2
    ugrow [hv, hc.age_le_mid (in_interval_small ht)]
  filter_upwards [Freq.tame.nz, hc.works, h.pilot.good, hd.pos, hy, ha]
    with _ hn hc hg hp hy ha
  have hx := hc.phys_ne (hc.zone_mono (by norm_num) hy) j
  have hpair : Wave.GoodPair (g (c.phys j y)) (d.block (c.phys j y)) :=
    ⟨hg _ hx, hp hx⟩
  simp_rw [fun ξ => print_entry F ξ hn hc hy hpair (ha _)]
  rw [integral_smul, neg_smul, smul_neg]
  rfl

omit [Freq] in
private theorem with_canopy {c : Chart} (hc : c.Works) (g : Tensor) (F : Launch)
    (b : V 4 → C2) (Y : ℤ → V 4 → Lens) (x : V 4) :
    exposeRaw (b x) (album c Y x) + shine c g (spectrum c g F) x =
    album c (fun j y => exposeRaw (b (c.phys j y)) (Y j y) - -canopy c g F j y) x := by
  simp only [shine, album_apply, map_sum, map_smul, ← Finset.sum_add_distrib,
    sub_neg_eq_add, canopy, hc.phys_coords, smul_add]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [smul_smul]
  unfold measureUnit
  rw [div_eq_mul_inv, mul_assoc, mul_comm _ ((2 * Real.pi)^3)⁻¹]

namespace Venue.Valid

variable [Wave.Data] [Wave.API] [Wave.CenterAPI] [Wave.PolarBase]
    [Later] [TransportAPI] [SymbolAPI] [HardAPI] [PacketAPI] [EgorovAPI]
    {v : Family Venue} {u : Hy Seed} (h : Valid v) (hu : SoftSeed u)

local notation "g₊" => (v.d.g + Prod.fst u)
local notation "F₊" => (v.d.launch + Prod.snd u)

include h hu

private theorem local_mean (j : Hy ℤ) (y : Hy (V 4)) (hy : Ev (y ∈ v.c.zone (1/10))) :
    ‖exposeRaw (dial v.d u.1 (v.c.phys j y)) (v.preview u j y) - -canopy v.c g₊ F₊ j y‖
      ≲ₛ ε^2 := by
  have hx : Ev (v.c.phys j y ≠ 0) := by
    filter_upwards [h.valid.works, hy] with _ hc hy
    exact hc.phys_ne (hc.zone_mono (by norm_num) hy) j
  have ht : Ev (y 0 ∈ propInterval) := hy.mono (fun hy => cap_sub (cap_aperture hy))
  have htune := h.tuned hu j
  have hg := htune.glaze ht
  have hp := h.bg.phase hu.metric hx
  have hm : Shell v.c 1 1 (printBeam v.c v.d j g₊ F₊ (y 0)) := by
    have ho := htune.bright.oscillation h.valid (y 0)
    have H := (ho.mul hg.shell).mul ho.star
    simp only [mul_one] at H
    exact H
  refine pay_chain (hp.focus htune.bright hg (y 0) (sp y)) ?_
  refine .trans (.of_ev_eq ?_) (hm.insolation hp.small (sp y))
  filter_upwards [at_zone h.bg htune.singer j hy] with _ he
  rw [he]
  rfl

theorem soft_mean [Mass.BrightTheory] (x : Hy (V 4)) :
    ‖v.anticipate u.1 u x + mist v.d u.1 u.2 x‖ ≲ₛ ε^2 := by
  have hs : ‖v.anticipate u.1 u x + shine v.c g₊ (spectrum v.c g₊ F₊) x‖ ≲ₛ ε^2 := by
    refine .trans (.of_ev_eq ?_) (album_bound h.valid x (Y := fun j y =>
      exposeRaw (dial v.d u.1 (v.c.phys j y)) (v.preview u j y) -
        -canopy v.c g₊ F₊ j y) (h.local_mean hu))
    exact h.valid.works.mono fun hc => congrArg norm (with_canopy hc ..)
  have hm := (Mass.BrightTheory.shine_mist h.day hu.metric hu.launch x).trans
    (show _ ≲ₛ ε^2 by fgrow [Freq.huge.pos])
  refine .trans (.of_ev_eq ?_) (Pay.add hs (Pay.neg hm))
  exact .of_forall (by intro; congr 1; abel)

end Venue.Valid

end

section
namespace Venue

open Ultra Micro Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "N" => Freq.N

theorem makeSmoothKit [Wave.Data] [Duhamel] [Wave.API] [Wave.CenterAPI] [Wave.PolarBase]
    [TransportAPI] [SymbolAPI] [HardAPI] [PacketAPI] [EgorovAPI]
    [DuhamelAPI] [TravelAPI] [BridgeAPI] [Wave.Stitches] [Mass.BrightTheory] :
    SmoothKit where
  mean := by
    intro _ _ K v hv
    let p : Hy (Seed → Prop) := fun u => ∀ d ∈ K, ∀ x,
      ‖(v d).anticipate u.1 u x + mist (v d).d u.1 u.2 x‖ ≤ N ^ (-1.8 : ℝ)
    have hp (u : Hy Seed) (hu : SoftSeed u) : Ev (p u) := by
      refine ev_forall.mpr fun d => ev_imp.mpr fun hd => ev_forall.mpr fun x => ?_
      fgrow [(hv hd).soft_mean hu x, Freq.large, Freq.huge.pos]
    obtain ⟨a,ha,hs⟩ := choose_seed p hp
    refine ⟨a,ha,fun ag δ hag he hδ d hd u hu x => ?_⟩
    have hv' : Active (v d) δ u := ⟨hv hd,hδ.1,delta_lt hag hδ,hu.toSmall⟩
    have hw := hu.metric.mono_freq knee_high.scale.tame.nz knee_dist.bound
    have hb := hv'.bg.dial_turn (hw.mono (by fgrow [fee_radius hδ.1, Freq.large]))
    have hc := (hv'.anticipation x _ (hb.val x)).trans
      (show _ ≲ₛ N ^ (-1.8 : ℝ) by fgrow [Freq.large, Freq.huge.pos])
    have he' : ‖(v d).anticipate u.1 u x + mist (v d).d u.1 u.2 x‖ ≲ₛ N ^ (-1.8 : ℝ) := by
      refine .of_le (.of_forall (norm_nonneg _)) ?_
      filter_upwards [hs ag he δ hδ.1 u hu, hd] with _ h hd using h _ hd x
    simpa only [← add_assoc, sub_add_cancel] using Pay.add hc he'

end Venue
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.D.Venue.makeSmoothKit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D
