module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Binding
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Dispersion.Elastic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SingularBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VertMacro
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField.CauchyTransform
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer

open Analysis.AsymptoticField Packet Label Set
open scoped FastCol FastPack

section

variable [Scale] {w : Width} {l : Label} {t y : 𝓡}

namespace Spin

/-- Fourier probe at fixed depth. -/
def yProbe (t : 𝓡) (l : Label) (ξ y : 𝓡) : Ypk →ₗ[𝓒] 𝓒 :=
  (sProbe t l ξ).comp (dipY y).toLinearMap

lemma yProbe_dip (t l ξ y p) :
    yProbe t l ξ y p = sProbe t l ξ (dipY y p) := rfl

lemma yProbe_lift (t l ξ y p) :
    yProbe t l ξ y (liftY p) = sProbe t l ξ p := by rw [yProbe_dip, dipY_liftY]

lemma yProbe_bound (ht : t ∈ timeTile.dom) (hy : y ∈ yBand.dom)
    {p : Ypk} {M : ℝ} (hp : Frozen.YAt p t l M) (ξ) :
    ‖yProbe t l ξ y p‖ ≤ Real.exp (2 * Ex.b) * M := by
  rw [yProbe_dip, sProbe_apply]
  refine probe_bound ht l ξ (fun z _ => ?_)
  rw [dipY_apply _ _ (slab_mem.mpr ht) hy]
  exact hp z y hy

end Spin

namespace Dispersion

open Spin

/-! ## Level slicing and the elastic operator -/

section
variable (l) (ht : t ∈ timeTile.dom) (ξ : 𝓡)
include ht

private lemma y_apply (p : Ypk) (hy : y ∈ yBand.dom) :
    yProbe t l ξ y p =
    intervalIntegral upstream edge (fun z => wave (ω l * t + -ξ * z) * p l ((t, z), y)) := by
  rw [yProbe_dip, sProbe_apply, probe_apply ht]
  exact intervalIntegral_congr (fun _ _ => congrArg _ (dipY_apply p l ⟨ht, trivial⟩ hy))

lemma y_ni (p : Ypk) : NearlyInternalOn (fun y => yProbe t l ξ y p) yBand.dom := by
  refine NearlyInternalOn.congr ?_ (fun y hy => y_apply l ht ξ p hy)
  refine NearlyInternalOn.intervalIntegral_const (.mul (by fun_prop) ?_)
  exact (p l).reg.ni.comp
    (((NearlyInternalOn.const t).prod NearlyInternalOn.id.snd).prod NearlyInternalOn.id.fst)
    (fun _ h => ⟨⟨ht, trivial⟩, h.1⟩)

-- Probing commutes with integration in depth.
private lemma y_int (p : Ypk) (f : Skt)
    {u : 𝓡} {r : 𝓡 → 𝓡} (hr : NearlyInternalOn r (uIcc 0 u)) (hm : MapsTo r (uIcc 0 u) yBand.dom)
    (he : ∀ z, f l (t, z) = intervalIntegral 0 u (fun v => p l ((t, z), r v))) :
    sProbe t l ξ f = intervalIntegral 0 u (fun v => yProbe t l ξ (r v) p) := by
  rw [sProbe_apply, probe_apply ht]
  let F z v := wave (ω l * t + -ξ * z) * p l ((t, z), r v)
  have hs : NearlyInternalOn (fun a => F a.1 a.2) (uIcc upstream edge ×ˢ uIcc 0 u) :=
    .mul (by fun_prop) ((p l).reg.ni.comp
      (((NearlyInternalOn.const t).prod NearlyInternalOn.id.fst).prod
        (hr.comp NearlyInternalOn.id.snd fun _ h => h.2))
      (fun _ h => ⟨⟨ht, trivial⟩, hm h.2⟩))
  refine Eq.trans ?_ ((intervalIntegral_swap (F := F) hs).trans ?_)
  · refine intervalIntegral_congr (fun z _ => ?_)
    rw [he]
    exact (intervalIntegral_const_mul ((p l).reg.ni.comp ((NearlyInternalOn.const (t, z)).prod hr)
      (fun _ h => ⟨⟨ht, trivial⟩, hm h⟩)) _).symm
  · exact intervalIntegral_congr (fun _ hv => (y_apply l ht ξ p (hm hv)).symm)

private lemma total (b : Block) (hb : b.len = 1) (p : Ypk) :
    sProbe t l ξ (intY b p) = intervalIntegral 0 1 (fun y => yProbe t l ξ y p) :=
  y_int l ht ξ p _ .id yBand.uIcc_dom (fun z => by
    rw [intY_apply b p l (x := (t, z)) ⟨ht, trivial⟩, hb])

private lemma y_op (p : Ypk) (hy : y ∈ yBand.dom) :
    yProbe t l ξ y (Elastic.op p) = load (fun v => yProbe t l ξ v p) y := by
  refine (y_int l ht ξ (faceAvg p) (dipY y _) .id (du hy) ?_).trans (intervalIntegral_congr ?_)
  · intro z
    exact (dipY_apply _ l (slab_mem.mpr ht) hy).trans (priY_apply _ _ ⟨ht, trivial⟩ hy)
  · intro v hv
    refine y_int l ht ξ p (dipY v _)
      ((NearlyInternalOn.const v).add ((NearlyInternalOn.const _).mul .id))
      (fun _ => tail_mem (du hy hv)) ?_
    intro z
    exact (dipY_apply _ l (slab_mem.mpr ht) (du hy hv)).trans
      (faceAvg_apply _ _ ⟨ht, trivial⟩ (du hy hv))

end

private lemma y_dz {p : Ypk} (hp : Macro w p) (hl : isK l) (ht : t ∈ timeTile.dom) (ξ y) :
    yProbe t l ξ y (dz p) = cI * ξ * yProbe t l ξ y p := by
  rw [yProbe_dip, (vert_dipY _).dz]
  exact probe_dz ht _ _ (((vert_dipY _).isMacro hp).kTest hl ht)

private lemma y_da (t l ξ y p) : yProbe t l ξ y (da p) = cI * m l * yProbe t l ξ y p := by
  rw [yProbe_dip, sProbe_apply, dipY_coeff, da_apply, map_smul, map_smul]
  rfl

lemma y_pad {p : Ypk} (hp : Macro w p) (hl : isK l) (ht : t ∈ timeTile.dom)
    (ξ) (hy : y ∈ yBand.dom) :
    yProbe t l ξ y (Elastic.pad p) =
      loadFactor ξ * load (fun v => yProbe t l ξ v p) y := by
  have h := Elastic.vert_op.isMacro hp
  rw [Elastic.pad_apply, Elastic.vert_op.dz, Elastic.vert_op.dz,
    LinearMapClass.map_smul_of_tower, Algebra.smul_def, y_dz h.dz hl ht, y_dz h hl ht,
    y_op _ ht _ _ hy]
  rw [← mul_assoc (cI * _), ← sq, mul_pow, cI_sq, loadFactor, div_pow]
  rw [← mul_assoc]
  congr 1
  simp only [map_neg, map_mul, map_div₀, map_pow]
  ring

/-! ## From retarded moment to γ -/

private lemma y_lap {p : Ypk} (hp : Macro w p) (hl : isK l) (ht : t ∈ timeTile.dom) (ξ y) :
    yProbe t l ξ y (dz (dz p) + da (da p)) =
      -((ξ : 𝓒) ^ 2 + (m l : 𝓒) ^ 2) * yProbe t l ξ y p := by
  rw [map_add, y_da, y_da, y_dz hp.dz hl ht, y_dz hp hl ht,
    ← mul_assoc (cI * (ξ : 𝓒)), ← mul_assoc (cI * (m l : 𝓒)), ← add_mul,
    ← sq, ← sq (cI * _), mul_pow, mul_pow, cI_sq, ← mul_add, neg_one_mul]

private lemma speed_jet {f} (hf : IsKPop f) (hl : isK l) (x) :
    JetBound {v | ‖v‖ * (‖ω l‖ * Real.exp Ex.b) ≤ 1} f x (‖K‖⁻¹ ^ 2) := by
  apply ((hf.cjet x).mono (hf.norm_le x)).mono_set
  intro v hv
  exact (mul_le_mul_of_nonneg_left (by rw [hl.norm_ω]; tfast) (norm_nonneg v)).trans hv

section Moment

variable [KPop] [KPopBounds] [Frozen.Data] [Frozen.Moves] [Frozen.Responds]

private lemma retarded (s : Bank) {p : Ypk} (hp : Macro w p) (hk : kp p = p)
    (hl : isK l) (ht : t ∈ timeTile.dom) (ξ) (hy : y ∈ yBand.dom) :
    yProbe t l ξ y (K⁻¹ • Frozen.moment s p) =
      -(densityResponse (recipDensity (ω l) (popK s)) ξ *
        yProbe t l ξ y (dz (dz p) + da (da p))) := by
  have hf := KPopBounds.properties s
  have hu := ((vert_dipY y).isMacro (hp.dz.dz.add hp.da.da)).kTest hl ht
  have hm := ((vert_dipY y).isMacro ((Frozen.Moves.moment_macro s hp).smul K⁻¹)).kTest hl ht
  have h : ‖B‖ / ‖K‖ ≤ Real.exp Ex.b := by tfast
  have hfs : Function.support (popK s) ⊆ Icc (1 / 2) 4 :=
    fun _ hx => Icc_subset_Icc (by norm_num) (by norm_num) (hf.support hx)
  rw [yProbe_dip, yProbe_dip, sProbe_apply, sProbe_apply, probe_eq ht _ _ hu, probe_eq ht _ _ hm,
    mul_left_comm (densityResponse _ _), ← mul_neg]
  congr 1
  refine cft_retarded (by rw [hl.norm_ω]; tfast) (by positivity) (by norm_num) col_half_norm
    (norm_ofNat_col 4)
    (cpowN_pos (1.5 * Ex.b)) (by tfast) hf.reg hfs (speed_jet hf hl)
    hu.test.whole.ni (hu.short.mono h) (hm.short.mono h) ?_ ξ
  intro z hz
  have hd (x) : (t, x) ∈ slab.dom := ⟨ht, trivial⟩
  simp only [dipY_apply _ _ (hd _) hy]
  change K⁻¹ • (Frozen.moment s p l ((t, z), y)) = _
  rw [Frozen.Responds.formula s hp hk _ _ ht _ hy _ hz,
    inv_smul_smul₀ (cpowN_pos _).ne']

private lemma y_moment [Capacity] [Data] [Response]
    (s : Bank) {p : Ypk} (hp : Macro w p) (hk : kp p = p)
    (hl : isK l) (ht : t ∈ timeTile.dom) (ξ) (hy : y ∈ yBand.dom) :
    yProbe t l ξ y (Frozen.moment s p) = gamma s l ξ * yProbe t l ξ y p := by
  have hn : K ≠ 0 := (cpowN_pos _).ne'
  rw [← smul_inv_smul₀ hn (Frozen.moment s p)]
  rw [LinearMapClass.map_smul_of_tower, Algebra.smul_def,
    retarded s hp hk hl ht ξ hy, y_lap hp hl ht, Response.gamma_eq hl, pressureFactor]
  simp only [map_mul, map_add, map_pow, map_intCast]
  rw [neg_mul, mul_neg (densityResponse _ _), neg_neg, mul_left_comm _ (_ + _)]
  simp only [mul_assoc]

end Moment

/-! ## Closure of the loaded response -/

section Eliminate

variable [Capacity] [Data] [Frozen.Data]

/-- Radial and mismatch response on one frequency. -/
structure Record (t : 𝓡) (l : Label) (ξ : 𝓡) (p : Skt) : Prop where
  moment {y : 𝓡} (hy : y ∈ yBand.dom) :
    yProbe t l ξ y (Frozen.outer p) = gamma .spin l ξ * yProbe t l ξ y (Frozen.level p)
  level {y : 𝓡} (hy : y ∈ yBand.dom) :
    ‖yProbe t l ξ y (Frozen.level p)‖ ≤ ‖sProbe t l ξ p‖
  disp : sProbe t l ξ (Frozen.disp p) = symb l ξ * sProbe t l ξ p

/-- Multiplier identity in the frozen model; the band covers all
frequencies needed to reconstruct the packet. -/
class Exact : Prop where
  record {w : Width} {p : Skt} (hp : Macro w p) (hk : kp p = p)
    {l : Label} (hl : isK l) {t : 𝓡} (ht : t ∈ timeTile.dom)
    {ξ} (hx : ξ ∈ band l) : Record t l ξ p

variable [KPop] [KPopBounds] [Response] [Law] [Frozen.Model] [Frozen.Moves] [Frozen.Responds]

private lemma exactLaw : Exact where
  record {w p} hp hk {l} hl {t} ht {ξ} hx := by
    -- Spinning bank: at each level, moment and pressure are
    -- coupled; close the feedback on this frequency.
    have ho := Frozen.Moves.outer_macro hp
    have he (y) (hy : y ∈ yBand.dom) : yProbe t l ξ y (Frozen.outer p) =
        gamma .spin l ξ * yProbe t l ξ y (Frozen.level p) := by
      rw [Frozen.Model.outer_eq,
        y_moment _ (Frozen.Moves.level_macro hp) (Frozen.Moves.level_kp hk) hl ht ξ hy]
    have hf (y) (hy : y ∈ yBand.dom) :
        yProbe t l ξ y (Frozen.level p) = sProbe t l ξ p +
          loadFactor ξ * load (fun v => yProbe t l ξ v (Frozen.outer p)) y := by
      rw [Frozen.Model.level_eq, map_add, yProbe_lift, y_pad ho hl ht ξ hy]
    have hz : ‖(loadFactor ξ : 𝓒)‖ < 1 := by
      rw [norm_algebraMap', loadFactor, norm_neg, norm_mul, norm_pow, norm_div, band_norm hl hx]
      tfast
    obtain ⟨hL, hT⟩ := feedback ((Law.bounds hl).gamma_bound _ hx) hz (y_ni _ ht _ _)
      (fun _ hy => yProbe_bound ht hy (fun _ _ _ => TrigonometricField.norm_apply_le _ _) ξ) he hf
    refine ⟨he _, hL _, ?_⟩

    -- Core bank: pressure is simply the input.
    have hc : intervalIntegral 0 1 (fun y => yProbe t l ξ y (Frozen.moment .core (liftY p))) =
        gamma .core l ξ * sProbe t l ξ p := by
      have hkv : kp (liftY p) = liftY p := by rw [← vert_liftY.kp, hk]
      refine Eq.trans (intervalIntegral_congr (g := fun _ => gamma .core l ξ * sProbe t l ξ p) ?_) ?_
      · intro y hy
        dsimp only
        rw [y_moment _ (vert_liftY.isMacro hp) hkv hl ht ξ (yBand.uIcc_dom hy), yProbe_lift]
      · rw [intervalIntegral_const, sub_zero, one_smul]
    rw [Frozen.Model.disp_eq, map_add, map_add, total _ ht _ _ rfl, total _ ht _ _ rfl,
      probe_imp hp hl ht, hT, hc, Response.symb_eq hl, add_mul, add_mul,
      mul_right_comm (gamma .spin l ξ)]

end Eliminate

/-! ## Inversion -/

variable [Capacity] [Data] [Binding.Data] [Frozen.Data]
  [Exact] [Binding.Frequency] [Binding.Law] [Frozen.Moves]

private lemma push {p} (hp : Macro w p) (hk : kp p = p) (l) :
    Frozen.disp p l = Binding.push l (p l) := by
  by_cases hl : isK l
  · apply TrigonometricField.ext
    rintro ⟨t, z⟩ ⟨ht, _⟩
    have hu := hp.pulse_demod hl
    have hu' := (Binding.Law.moves_push.pulse l hu).kTest_of_demod ht
    have hd := (Frozen.Moves.disp_macro hp).kTest hl ht
    refine sub_eq_zero.mp (norm_le_zero_iff.mp ?_)
    refine probe_inv (f := Frozen.disp p l - Binding.push l (p l)) (hd.sub hu') l ht
      (fun ξ hb => ?_) z
    have hx := band_k.mpr ((hb.trans w.zMax_le).trans one_lt_margin.le)
    rw [map_sub, ← sProbe_apply, (Exact.record hp hk hl ht hx).disp, sProbe_apply,
      probe_eq ht _ _ (hp.kTest hl ht), probe_eq ht _ _ hu',
      Binding.Frequency.cft_push hl hu ht, mul_left_comm, sub_self, norm_zero]
  · rw [kp_off (Frozen.Moves.disp_kp hk) hl, kp_off hk hl, map_zero]

private lemma inversion : Binding.Inverse where
  disp := push
  disp_undo hp hk := Pack.ext fun l => by
    rw [push (Binding.Law.macro_undo hp) (Binding.Law.kp_undo _), Binding.Law.undo_apply]
    by_cases hl : isK l
    · exact Binding.Law.push_back hl (hp.pulse_demod hl)
    · rw [kp_off hk hl, map_zero, map_zero]
  undo_disp hp hk := Pack.ext fun l => by
    rw [Binding.Law.undo_apply, push hp hk]
    by_cases hl : isK l
    · exact Binding.Law.back_push hl (hp.pulse_demod hl)
    · rw [kp_off hk hl, map_zero, map_zero]

end Dispersion
end

namespace Dispersion

theorem bridge :
    WStep (Response Law KPopBounds Frozen.Model
      Frozen.Moves Frozen.Responds) (: Exact) := by
  refine Filter.Eventually.of_forall ?_
  intros
  exact exactLaw

theorem inverse :
    WStep (Exact Binding.Frequency Binding.Law Frozen.Moves) (: Binding.Inverse) := by
  refine Filter.Eventually.of_forall ?_
  intros
  exact inversion

end Dispersion
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
