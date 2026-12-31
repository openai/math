module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cap.Engraved
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cap.Response
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Bore.Platform

/-! # Plate wave and its forward slip

We find the spatial factor of the plate wave velocity using the exact response at
its axial frequency. Upon fast-time averaging to second order (see Bore) this
produces a nonnegative axial drift. We record this speed S and corresponding stream
per area F for use in the bore. They are localized near the wall, with jets
controlled even relative to the value at the point.

Here we work with the **carrier**, the local model before envelopes and modulation.
-/

open OAI.Analysis.AsymptoticField.FourierTransform
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Cap.Plate
open Analysis.AsymptoticField Set Bore
open scoped FastPack

variable [Scale] {x : AsymptoticVector3}

/-! ## Profiles

For the plate velocity v (as distinct from its drift),
stream per area proportional to 2 G; axial velocity has profile
Z = 2 (G + area G'). -/

abbrev δ := Flat.Bessel.D 0 kd

def G (a : 𝓡) := δ * radial 1 kd a
def Z := radial 0 kd

def c := 2 * Rectification.strength / δ
def scale := emissionTimescale * c ^ 2

def F (a : 𝓡) := scale * (2 * G a * Z a)

def S (a : 𝓡) := scale * (Z a ^ 2 + 2 * a * (kd * G a) ^ 2)

theorem pass : Pass kd := by unfold Pass; trop
theorem large : 1 < ‖kd‖ := by trop
theorem δpos : 0 < δ := Flat.Bessel.D_pos ..
theorem scale_nn : 0 ≤ scale := mul_nonneg (cpowN_pos _).le (sq_nonneg _)

theorem reg_G : RegularOn G strip := (RegularOn.const _).mul (pass.reg _)
theorem reg_Z : RegularOn Z strip := pass.reg _

section
variable {a : 𝓡}

theorem Z_eq (ha : a ∈ strip) : Z a = 2 * (G a + a * diff G a) := by
  have e : diff G a = _ := dirDerivWithin_of_hasDerivAt ((pass.derivative 1 ha).const_mul δ)
  rw [e, Z, pass.step 0 ha, G]
  push_cast
  ring

theorem stream (ha : a ∈ strip) : S a = F a + a * diff F a := by
  have g := (reg_G.regAt (op_strip.mem_nhds ha)).cdat 1
  have z : HasRegularDerivAlongAt a 1 Z (kd ^ 2 * G a) :=
    ((reg_Z.regAt (op_strip.mem_nhds ha)).cdat 1).of_eq
      ((pass.diff_radial _ ha).trans (mul_assoc ..))
  have e : diff F a = _ := (((g.const_mul 2).mul z).const_mul scale).eqn
  rw [e, S, F, Z_eq ha]
  ring

theorem jet_Z (ha : a ∈ areas) :
    JetBound {w | ‖w‖ ≤ ‖kd‖⁻¹} Z a ‖Z a‖ :=
  pass.jet_high large _ ha

theorem jet_G (ha : a ∈ areas) :
    JetBound {w | ‖w‖ ≤ ‖kd‖⁻¹} G a ‖G a‖ := by
  unfold G
  rw [norm_mul]
  exact (JetBound.const _).mul (pass.jet_high large _ ha)

theorem norm_Z (ha : a ∈ areas) : ‖Z a‖ ≤ 1 := pass.norm_radial_le _ ha

theorem norm_δ : ‖δ‖ = ‖kd‖⁻¹ := by rw [δ, Flat.Bessel.norm_D, max_eq_right large.le]

theorem norm_G (ha : a ∈ areas) : ‖G a‖ = ‖kd‖⁻¹ * ‖Z a‖ := by
  rw [G, norm_mul, norm_δ, Z, pass.norm_radial _ ha, pass.norm_radial _ ha]

theorem jet_S (ha : a ∈ areas) :
    JetBound {w | ‖w‖ ≤ ‖kd‖⁻¹} S a (‖scale‖ * ‖Z a‖ ^ 2) := by
  have i : JetBound {w | ‖w‖ ≤ ‖kd‖⁻¹} id a 1 :=
    JetBound.id (norm_strip ha.1) (fun _ h => le_trans h (by trop))
  refine ((JetBound.const scale).mul (((jet_Z ha).pow 2).add
    (((JetBound.const 2).mul i).mul (((JetBound.const kd).mul (jet_G ha)).pow 2)))).mono ?_
  trop [norm_G ha]

theorem norm_S (ha : a ∈ areas) : ‖S a‖ = ‖scale‖ * ‖Z a‖ ^ 2 := by
  refine (jet_S ha).norm.antisymm ?_
  rw [← norm_pow, ← norm_mul]
  apply norm_mono (mul_nonneg scale_nn (sq_nonneg _)) (mul_le_mul_of_nonneg_left _ scale_nn)
  have : 0 ≤ a := ha.2
  exact le_add_of_nonneg_right (by positivity)

end

theorem norm_c_sq : ‖c‖ ^ 2 = ‖Bd‖ * ‖kd‖ / ‖emissionTimescale‖ := by
  rw [← norm_pow, c, div_pow, mul_pow, Rectification.strength_sq, norm_div, norm_mul,
    norm_pow, norm_div, norm_mul, Rectification.weight_norm, norm_pow, norm_δ]
  trop

theorem norm_scale : ‖scale‖ = ‖Bd‖ * ‖kd‖ := by
  rw [scale, norm_mul, norm_pow, norm_c_sq]; trop

def slip : PlateSlip where
  S := S
  F := F
  reg := by
    have := reg_G
    have := reg_Z
    unfold S
    fun_prop
  reg_F := (RegularOn.const _).mul (((RegularOn.const _).mul reg_G).mul reg_Z)
  stream _ ha := stream ha.1
  nonneg a ha := by
    apply mul_nonneg scale_nn
    have : 0 ≤ a := ha.2
    positivity
  nonneg_F _ ha := mul_nonneg scale_nn (mul_nonneg
    (mul_nonneg zero_le_two (mul_nonneg δpos.le (pass.nonneg _ ha))) (pass.nonneg _ ha))
  size _ ha := by rw [norm_S ha, norm_scale]; trop [norm_Z ha]
  size_F _ ha := by rw [norm_S ha, F, norm_mul, norm_mul, norm_mul, norm_G ha]; trop
  center _ ha h := by rw [← norm_eq_zero, norm_S ha, Z, pass.screen large _ ha.1 h]; simp
  jet _ ha := by rw [norm_S ha]; exact jet_S ha
  jet_F _ ha := by
    unfold F
    rw [norm_mul, norm_mul, norm_mul]
    exact (JetBound.const _).mul (((JetBound.const 2).mul (jet_G ha)).mul (jet_Z ha))
  stable _ ha _ hb h := by
    have seg := ord_areas.uIcc_subset ha hb
    rw [norm_S ha, norm_S hb, (reg_Z.ni.mono fun _ hy => (seg hy).1).norm_eq_of_cjet
      (fun _ hy => jet_Z (seg hy)) h]
  wall := by
    rw [norm_S wall_areas, Z, radial, Flat.Bessel.iFun_wall, norm_scale]
    simp

/-! ## Plate velocity -/

def polarization (x : AsymptoticVector3) (i : Fin 3) : 𝓒 :=
  if i = 2 then (Z (area x) : 𝓒) else -cI * (↑(kd * G (area x) * x i) : 𝓒)

def v (x : AsymptoticVector3) (i : Fin 3) : 𝓒 :=
  (c : 𝓒) * wave (kd * x 2) * polarization x i

theorem skew_form (x : AsymptoticVector3) :
    SkewForm v (emissionTimescale / (2 * kd)) (fun q => F q.1) (fun _ => 0) (fun _ => 0) x := by
  have sq : (↑c * wave (kd * x 2) : 𝓒) * star (↑c * wave (kd * x 2) : 𝓒) = ↑(c ^ 2) := by
    rw [mul_comm (↑c : 𝓒), polar_pair, pow_two]
  have e := skew_factor (v := v) (x := x) (w := polarization x) sq (fun _ => rfl)
  have z (i : Fin 3) (h : i ≠ 2) :
      skew v (emissionTimescale / (2 * kd)) 2 i x = F (rz x).1 / 2 * x i := by
    rw [e, polarization, polarization, ite_eq_left rfl, ite_eq_right h, cim_mul, cre_ofReal,
      cim_ofReal, cim_star, cim_mul, cim_ofReal, map_neg, map_neg, cre_cI,
      cim_cI, cre_ofReal, F, scale, rz]
    have : kd ≠ 0 := (cpowN_pos _).ne'
    field_simp
    ring
  constructor
  · rw [e, polarization, polarization, ite_eq_right (by decide), ite_eq_right (by decide), cim_mul,
      cim_star, cre_star]
    simp only [cre_mul, map_neg, cre_cI, cim_ofReal, neg_zero, zero_mul, mul_zero,
      sub_self, add_zero]
  · rw [z 0 (by decide), zero_mul, sub_zero]
  · rw [z 1 (by decide), zero_mul, add_zero]

theorem jet (hx : x ∈ bore) :
    JetBound {w | ‖w‖ ≤ ‖kd‖⁻¹} v x (‖Ad‖ * ‖kd‖ ^ 5) := by
  refine JetBound.pi (by positivity) fun i => ?_
  have w := (FT.cjet_wave kd _).comp_linear (x := x)
    (P := {w | ‖w‖ ≤ ‖kd‖⁻¹}) (.proj 2) (by
      intro v hv
      change ‖v 2‖ * ‖kd‖ ≤ 1
      trop [norm_le_pi_norm v 2, show ‖v‖ ≤ ‖kd‖⁻¹ from hv])
  refine ((((JetBound.const c).ofReal.mul w).mul (B := 1) ?_)).mono (by trop [norm_c_sq])
  have ha := area_bore hx
  have j := jetMap_area (r := ‖kd‖⁻¹) hx (by trop) (by trop)
  unfold polarization
  split
  · exact (((jet_Z ha).comp j).ofReal).mono (norm_Z ha)
  · rename_i hi
    have jx := (jet_coord hx hi).mono_set (P' := {w | ‖w‖ ≤ ‖kd‖⁻¹}) fun _ h =>
      le_trans h (inv_le_one_of_one_le₀ large.le)
    refine ((JetBound.const (-cI)).mul
      ((((JetBound.const kd).mul ((jet_G ha).comp j)).mul jx).ofReal)).mono ?_
    trop [norm_G ha, norm_Z ha]

theorem match_of_div (hd : ∀ x ∈ bore, cdiv univ v x = 0) : slip.Match v := by
  intro x hx
  let f : Profile := fun q => F q.1
  have hf : RegularAt F (rz x).1 := slip.reg_F.regAt (op_strip.mem_nhds hx)
  have hf' : RegularAt f (rz x) := hf.comp RegularAt.id.fst
  rw [drift_vel (jet hx).reg (hd x hx) hf' (RegularAt.const _) (RegularAt.const _)
    (Filter.Eventually.of_forall skew_form)]
  have d (w) : dirDerivWithin univ w f (rz x) = dirDerivWithin univ w.1 F (rz x).1 :=
    ((hf.cdat _).comp HasRegularDerivAlongAt.id.fst).2
  have ax : axial f (rz x) = slip.S (area x) := by
    rw [axial, da, d]
    exact (stream hx).symm
  rw [vel, ax, da, dz, dirDerivWithin_const, dirDerivWithin_const,
    sub_zero, dz, d, dirDerivWithin_zero_dir, neg_zero, zero_div]
  funext i
  fin_cases i <;> simp [polarVec, asymptoticUnitVec]

variable [ExRad]

private def profile (u : 𝓒) := PhysicalExtension.shapeH 0 (fun z => (-(u * c * δ)) * wave (kd * z))

private theorem profile_deriv (u : 𝓒) (z a : 𝓡) (ha : a ∈ strip) :
    let p := 2 * u * (c * wave (kd * z))
    profile u (z, a) = p * G a ∧
    dirDerivWithin univ (1, 0) (profile u) (z, a) = p * cI * kd * G a ∧
    dirDerivWithin univ (0, 1) (profile u) (z, a) = p * diff G a := by
  let g (q : 𝓡 × 𝓡) := (2 * u * c) * wave (kd * q.1) * G q.2
  open Filter Topology in
    have e : profile u =ᶠ[𝓝 (z, a)] g := by
      filter_upwards [continuous_snd.continuousAt.eventually (op_strip.mem_nhds ha)]
        with q hq
      change response 0 _ q.swap = _
      rw [response_tone (p := q.swap) 0 pass _ ⟨hq, trivial⟩, Flat.Bessel.inside,
        Flat.index, ite_eq_left rfl, ite_eq_left rfl]
      simp only [g, G, Prod.swap, map_mul, map_neg, map_ofNat]
      ring
  have D := reg_G.regAt (op_strip.mem_nhds ha)
  have d (w : 𝓡 × 𝓡) :=
    (cds_congr_nhds (S := univ) e [w]).trans
      (((HasRegularDerivAlongAt.const (2 * u * c)).mul
        ((HasRegularDerivAlongAt.const kd).mul
          (HasRegularDerivAlongAt.id (x := (z, a)) (v := w)).fst).wave).mul
        (((D.cdat w.2).comp HasRegularDerivAlongAt.id.snd).ofReal)).2
  dsimp only
  simp only [cds_singleton] at d
  rw [e.self_of_nhds, d, d]
  simp only [g, dirDerivWithin_zero_dir, diff, zero_mul,
    mul_zero, mul_one, zero_add, add_zero, map_zero]
  constructor
  · ring
  constructor <;> ring

theorem shape (u : 𝓒) (hx : x ∈ bore) :
    PhysicalExtension.shapeVel 0 (PhysicalExtension.shapeH 0
      (fun z => (-(u * c * δ)) * wave (kd * z))) x = u • v x := by
  obtain ⟨e, dz, da⟩ := profile_deriv u (x 2) (area x) hx
  change PhysicalExtension.shapeVel 0 (profile u) x = _
  rw [PhysicalExtension.shapeVel, ite_eq_left rfl]
  dsimp only
  rw [e, dz, da]
  funext i
  fin_cases i <;> simp [v, polarization, Z_eq hx, map_ofNat] <;> ring

end HarmonicTransfer.Cap.Plate

namespace HarmonicTransfer.Cap
open Analysis.AsymptoticField Set Bore PhysicalExtension
open scoped FastPack

section
wvariable PhysicalExtension.Laws
omit [Params]

/-- Divergence vanishes from matching a mode's response. -/
public theorem cdiv_speed (m : ℤ) (f : TrigonometricField slab) {t} (ht : t ∈ timeTile.dom)
    (u : AsymptoticVector3 → CV) (e : ∀ x ∈ bore, ∀ j, u x j = bulkSpeed m j f (t, x))
    {x} (hx : x ∈ bore) :
    cdiv univ u x = 0 := by
  let g := fun j => bulkSpeed m j f
  have hp : (t, x) ∈ (board timeTile).dom := ⟨ht, hx⟩
  open Filter Topology in
    have ee : u =ᶠ[𝓝 x] (fun y j => g j (t, y)) := by
      filter_upwards [op_bore.mem_nhds hx] with y hy
      exact funext (e y hy)
  have d (v) : dirDerivWithin univ v u x = fun j => TrigonometricField.pd (0, v) (g j) (t, x) := by
    refine (cds_congr_nhds ee [v]).trans (HasRegularDerivAlongAt.pi (x := x) (v := v)
      (f := fun j y => g j (t, y)) ?_).2
    intro j
    rw [TrigonometricField.pd_apply _ _ hp]
    have h := (g j).reg.regAt ((board timeTile).isOpen.mem_nhds hp)
    exact (h.cdat (0, v)).comp (f := fun y => (t, y))
      ((HasRegularDerivAlongAt.const t).prod HasRegularDerivAlongAt.id)
  simp only [cdiv, d]
  simp only [g]
  rw [← TrigonometricField.sum_apply, speed_div, TrigonometricField.zero_apply]

end

namespace Plate

private theorem input [Scale] {t} (ht : t ∈ timeTile.dom) (z : 𝓡) :
    Packet.relax plateCarrier Label.plate (t, z) =
      -(wave (-(2 * kd) * t) * c * δ) * wave (kd * z) := by
  have hc : Label.cr Label.plate = (kd : 𝓒) := by
    simp [Label.cr, Label.isD_plate.not_isK]
  rw [Packet.relax_apply, hc, plateCarrier, Pack.smul_apply,
    TrigonometricField.smul_apply, TrigonometricField.smul_apply,
      Rectification.tone_apply _ _ (show (t, z) ∈ slab.dom from ⟨ht, trivial⟩),
    Label.ω_plate, Label.k_plate, TrigonometricField.one_apply, mul_one, wave_add, smul_eq_mul,
    mul_assoc _ _ (δ : 𝓒), ← map_mul _ c, c, div_mul_cancel₀ _ δpos.ne']
  simp only [Algebra.smul_def, map_mul, map_ofNat, map_neg]
  have hn : (kd : 𝓒) ≠ 0 := by simpa using (cpowN_pos Ex.kd).ne'
  field_simp

section
wvariable PhysicalExtension.Laws
omit [Params]

private theorem speed {t} (ht : t ∈ timeTile.dom) {x} (hx : x ∈ bore) (j) :
    bulkSpeed 0 j (Packet.relax plateCarrier Label.plate) (t, x) =
      (wave (-(2 * kd) * t) • v x) j := by
  rw [speed_shape _ _ _ ht hx, funext (input ht), shape _ hx]

private theorem div (x) (hx : x ∈ bore) : cdiv univ v x = 0 := by
  refine cdiv_speed 0 (Packet.relax plateCarrier Label.plate) Time.zero_mem v ?_ hx
  intro y hy j
  rw [speed Time.zero_mem hy, mul_zero, wave_zero, one_smul]

end

public theorem step :
    WStep (PhysicalExtension.Laws Bore.PlatformLaw) (PlateMode : PlateMatch) := by
  filter_upwards with p
  intros
  let mode : PlateMode := ⟨slip, v⟩
  refine ⟨mode, match_of_div div, (fun _ hx => jet hx), ?_⟩
  intro t ht x hx
  rw [PlatformLaw.strand_vel, Label.m_plate]
  exact funext (speed ht hx)

end Plate

end HarmonicTransfer.Cap

end

end OAI.MathematicalPhysics.NavierStokes
