module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cap.Flush
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cap.Rotor

/-! # Harmonic extension for the cap profiles

The steady meridian profile is the response to the prescribed axial
flux. For growth and estimates we may essentially freeze to constant
input. In the center it agrees with our mode expansion.

Also the rotary response (pure helix in the center).
-/

open OAI.Analysis.AsymptoticField.FourierTransform OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Cap.Kiln
open Analysis.AsymptoticField Set Mix Filter Topology
open scoped FastPack

attribute [local instance] anyRadius

variable [Scale] {z y k : 𝓡} {q : Chart}

/-- Stream/area response to a real flux. -/
def flow (f : 𝓡 → 𝓡) (q : Chart) := cre (response 0 (fun y => f y) q)

def deep (r : ℕ) := flow (flush r)

section
variable {f g : 𝓡 → 𝓡}

theorem regular_flow (hf : Regular f) : RegularOn (flow f) page :=
  (regular_response _ hf.ofReal).cre

theorem flow_add (hf : Regular f) (hg : Regular g) (hq : q ∈ page) :
    flow (fun y => f y + g y) q = flow f q + flow g q := by
  unfold flow
  push_cast
  rw [response_add _ hf.ofReal hg.ofReal hq, map_add]

theorem flow_local (hq : q ∈ page)
    (e : ∀ y, ‖y - q.2‖ ≤ 1 → f y = g y) :
    flow f q = flow g q :=
  congrArg cre (response_local _ hq fun y hy => by rw [e y hy])

theorem flow_const (c : 𝓡) (hq : q ∈ page) : flow (fun _ => c) q = -2 * c := by
  rw [flow, response_const _ hq, ← cre_ofReal (-2 * c)]
  simp [map_ofNat]

private theorem flow_cre {F : 𝓡 → 𝓒} (h : Regular F) (hq : q ∈ page) :
    flow (fun y => cre (F y)) q = cre (response 0 F q) := by
  have a := flow_add h.cre h.cre hq
  unfold flow at *
  have e : (fun y => ((cre (F y) + cre (F y) : 𝓡) : 𝓒)) =
      (fun y => F y + star (F y)) := by funext y; apply cext <;> simp
  have b := response_star 0 h hq
  rw [neg_zero] at b
  rw [e, response_add _ h h.star hq, b, map_add, cre_star] at a
  linear_combination -a / 2

private theorem flow_cos (hk : Pass k) (c : 𝓡) (hq : q ∈ page) :
    flow (fun y => c * ccos (k * y)) q =
      (-2 * c) * radial 1 k q.1 * ccos (k * q.2) := by
  rw [show (fun y => c * ccos (k * y)) = (fun y => cre (c * wave (k * y))) by
    funext y; simp [cre_mul, ccos]]
  rw [flow_cre ((RegularOn.const _).mul (((RegularOn.const _).mul RegularOn.id).wave)) hq,
    response_tone _ hk _ hq]
  simp [cre_mul, ccos, Flat.index, Flat.Bessel.inside]
  ring

private theorem flow_sum {ι : Type} (s : Finset ι) (f : ι → 𝓡 → 𝓡)
    (hf : ∀ i, Regular (f i)) (hq : q ∈ page) :
    flow (fun y => ∑ i ∈ s, f i y) q = ∑ i ∈ s, flow (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [flow_const _ hq]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [flow_add (hf i) (RegularOn.sum fun j _ => hf j) hq, ih]

end

theorem response_zero {f : 𝓡 → 𝓡} (hf : Regular f) (hq : q ∈ page) :
    response 0 (fun t => f t) q = flow f q := by
  refine cext (cre_ofReal _).symm ((star_eq_iff.mp ?_).trans (cim_ofReal _).symm)
  simpa using (response_star 0 hf.ofReal hq).symm

local notation "box" => Set.ofPred (fun v => ‖v‖ ≤ 1)

theorem from_box {f : 𝓡 → 𝓒} {B : ℝ} (hf : Regular f) (hj : ∀ y, JetBound box f y B) :
    ∃ x : TrigonometricField zTile, ⇑x = f := by
  refine ⟨.of f ⟨hf, B, fun y _ => (hj y).mono_set ?_⟩,
    funext fun _ => TrigonometricField.of_apply _ _ trivial⟩
  rw [zTile_cap]
  have : ‖K‖⁻¹ ≤ 1 := by trop
  exact fun _ h => le_trans h this

/-! ## Meridional equation and wall value -/

section
open PhysicalExtension

private theorem flip (h : q ∈ page) : q.swap ∈ (ringTile .inner).dom :=
  ⟨h.2, h.1⟩

private structure Shadow (f : Profile) (x : TrigonometricField (ringTile .inner)) : Prop where
  reg : RegularOn f page
  eq : ∀ q ∈ page, x q.swap = f q

private theorem Shadow.d {f x} (h : Shadow f x) (v : Chart) :
    Shadow (dirDerivWithin univ v f) (TrigonometricField.pd v.swap x) where
  reg := h.reg.cds_univ op_page [v]
  eq q hq := by
    rw [TrigonometricField.pd_apply _ _ (flip hq)]
    have hd := (x.reg.regAt ((ringTile .inner).isOpen.mem_nhds (flip hq))).cdat v.swap
    have h₁ := hd.comp
      ((HasRegularDerivAlongAt.id (x := q) (v := v)).snd.prod HasRegularDerivAlongAt.id.fst)
    have s := op_page.mem_nhds hq
    exact h₁.2.symm.trans ((cds_congr_nhds (eventuallyEq_of_mem s (fun _ hp => h.eq _ hp))
      [v]).trans ((h.reg.regAt s).cdr.dirDerivWithin_ofReal v))

private theorem equation {f : 𝓡 → 𝓡} {B : ℝ}
    (hf : Regular f) (hj : ∀ y, JetBound box f y B) :
    Harmonic 1 (flow f) ∧ ∀ z, flow f (1 / 2, z) = -2 * f z := by
  obtain ⟨x, e⟩ := from_box hf.ofReal fun y => (hj y).ofReal
  have h : Shadow (flow f) (amp .inner 0 x) := by
    refine ⟨regular_flow hf, fun q hq => ?_⟩
    rw [Prod.swap, amp_apply _ _ hq.1, e]
    exact response_zero hf hq
  constructor
  · intro q hq
    have eq := congrArg (fun w : TrigonometricField (ringTile .inner) => w q.swap) (amp_pde_inner 0 x)
    simp only [TrigonometricField.add_apply, TrigonometricField.mul_apply,
      TrigonometricField.ofNat_apply, TrigonometricField.natCast_apply,
      TrigonometricField.one_apply, TrigonometricField.zero_apply, rho_apply (flip hq)] at eq
    apply (algebraMap 𝓡 𝓒).injective
    simp only [map_add, map_mul, map_ofNat, map_natCast, map_one, map_zero]
    unfold da dz
    rw [← ((h.d (1, 0)).d (1, 0)).eq q hq, ← (h.d (1, 0)).eq q hq,
      ← ((h.d (0, 1)).d (0, 1)).eq q hq]
    exact eq
  · intro z
    apply (algebraMap 𝓡 𝓒).injective
    rw [← h.eq _ ⟨wall_areas.1, trivial⟩, Prod.swap_prod_mk, amp_normal_stream, e,
      map_mul, map_neg, map_ofNat]

end

private theorem flow_dz {f : 𝓡 → 𝓡} (hf : Regular f) :
    EqOn (dz (flow f)) (flow (diff f)) page := by
  rintro ⟨a, z⟩ h
  have hr := (regular_response 0 hf.ofReal).regAt (op_page.mem_nhds h)
  unfold dz flow
  rw [hr.cdr.dirDerivWithin_clm cre, ← hr.dirDerivWithin_right]
  have e : dirDerivWithin univ 1 (fun y => (f y : 𝓒)) = (fun y => (diff f y : 𝓒)) :=
    funext fun y => (hf.regAt univ_mem).cdr.dirDerivWithin_ofReal 1
  unfold response
  dsimp only
  rw [dirDerivWithin_cmul (PhysicalExtension.amp_test 0 h.1) hf.ofReal, e]

/-! ## Central calculation

First the quadratic response. Given constant axial second derivative,
the meridional equation determines the radial derivative. -/

private theorem radial_move {f : Profile} (h : RegularOn f page) {c a b : 𝓡}
    (hd : ∀ x ∈ strip, da f (x, z) = c) (ha : a ∈ strip) (hb : b ∈ strip) :
    f (b, z) - f (a, z) = c * (b - a) := by
  obtain ⟨x, hx, e⟩ := area_mvt h z ha hb
  rwa [hd x (ord_strip.uIcc_subset ha hb hx)] at e

private theorem radial_slope {f : Profile} (h : RegularOn f page) (lap : Harmonic 1 f)
    (c : 𝓡) (ax : ∀ x ∈ strip, dz (dz f) (x, z) = -4 * c)
    (a) (ha : a ∈ strip) :
    da f (a, z) = c := by
  have eq x (hx : x ∈ strip) := lap (x, z) ⟨hx, trivial⟩
  simp only [Nat.cast_one] at eq
  by_cases hn : a = 0
  · subst a
    linarith only [eq 0 ha, ax 0 ha]
  let g (p : Chart) := p.1 ^ 2 * (da f p - c)
  have rd : RegularOn (da f) page := h.cds_univ op_page [(1, 0)]
  have rg : RegularOn g page := (RegularOn.id.fst.pow 2).mul (rd.sub (.const _))
  have hd (x) (hx : x ∈ strip) : da g (x, z) = 0 := by
    have d := (rd.regAt (x := (x, z)) (op_page.mem_nhds ⟨hx, trivial⟩)).cdat (1, 0)
    refine ((HasRegularDerivAlongAt.id.fst.pow 2).mul (d.sub (.const _))).2.trans ?_
    linear_combination x / 2 * (eq x hx - ax x hx)
  have e := radial_move rg hd (a := 0) zero_core.1.1 ha
  simpa [g, hn, sub_eq_zero] using e

private theorem lake_center (r) (h : ‖z‖ ≤ 1) :
    lake r z = (mass r - haul r) - (4 * mass r) * z ^ 2 := by
  rw [lake, pit, cut_core h, mul_one]

private theorem local_diff {f g g' : 𝓡 → 𝓡}
    (hd : ∀ z, HasRegularDerivAlongAt z 1 g (g' z)) (e : ∀ {z}, ‖z‖ ≤ 1 → f z = g z)
    (h : ‖z‖ ≤ 1) : diff f z = g' z :=
  let s := (um_box_isOpen zero_lt_one).mem_nhds (show z ∈ box from h)
  (cds_congr_nhds (eventuallyEq_of_mem s (fun _ hy => e hy)) [1]).trans (hd z).2

private theorem diff_lake (r) (h : ‖z‖ ≤ 1) :
    diff (diff (lake r)) z = -8 * mass r := by
  let p (z : 𝓡) := (-8 * mass r) * z
  refine local_diff (g := p) (g' := fun _ => _) ?_
    (local_diff (g' := p) ?_ (lake_center r)) h
  · exact fun _ => (HasRegularDerivAlongAt.id.const_mul _).of_eq (mul_one _)
  · exact fun _ => (.of_eq (.sub (.const _) (.const_mul (.pow .id _) _)) (by unfold p; ring))

private theorem flow_lake (r) (hq : q ∈ center) :
    flow (lake r) q = 8 * mass r * q.2 ^ 2 - 4 * mass r * q.1 + 2 * haul r := by
  obtain ⟨lap, wall⟩ := equation (regular_lake r)
    (fun z => (lake_jet r z).mono_set fun _ hv => le_trans hv width.le)
  have hr := regular_flow (regular_lake r)
  have ax (x) (hx : x ∈ strip) :
      dz (dz (flow (lake r))) (x, q.2) = -4 * (-4 * mass r) := by
    have h : (x, q.2) ∈ page := ⟨hx, trivial⟩
    have e := (flow_dz (regular_lake r)).eventuallyEq_of_mem (op_page.mem_nhds h)
    refine (cds_congr_nhds e [(0, 1)]).trans
      ((flow_dz ((regular_lake r).cd uniqueDiffOn_univ _) h).trans ?_)
    rw [flow_local (g := fun _ => -8 * mass r) h (fun _ hy => diff_lake _ (um_pass hy hq.2)),
      flow_const _ h]
    ring
  have e := radial_move hr (radial_slope hr lap _ ax) wall_areas.1 hq.1.1
  rw [wall, lake_center _ hq.2] at e
  linear_combination e

private def echo (r) (q : Chart) :=
  (∑ j : Fin r, (2 * amount j +
    (-2 * note j) * radial 1 (freq j) q.1 * ccos (freq j * q.2))) -
    4 * mass r * q.1

theorem reg_deep (r) : RegularOn (deep r) page :=
  regular_flow (regular_flush r)

private theorem deep_center (r) :
    EqOn (deep r) (fun q => 8 * mass r * q.2 ^ 2 + echo r q) center := by
  intro q hq
  refine (flow_local (g := fun y => lake r y + riff r y) hq.1 ?_).trans ?_
  · intro y hy
    rw [flush, cut_core (um_pass hy hq.2)]
    ring
  rw [flow_add (regular_lake r) (regular_riff r) hq.1, flow_lake _ hq]
  unfold echo riff
  rw [flow_sum _ _ _ hq.1]
  · simp only [flow_cos (pass (freq_lim _)) _ hq.1, haul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  · exact fun _ => (RegularOn.const _).mul (((RegularOn.const _).mul RegularOn.id).ccos)

theorem deep_axis (r) (h : ‖z‖ ≤ 1) :
    deep r (0, z) = axis r z := by
  rw [deep_center r ⟨axis_page z, h⟩, axis]
  unfold echo
  simp only [mul_zero, sub_zero]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [mul_assoc (-2), note_eq]
  ring

/-! ## Vanishing order -/

private def trig (s : Bool) (k : 𝓡) (q : Chart) :=
  if s then ccos (k * q.2) else csin (k * q.2)

private theorem weight_trig (hk : k ≼ₐ 1) {S : Window} (s) :
    Weight S 0 (trig s k) := by
  refine Weight.family (fun t => trig t k) ?_ ?_ ?_ s
  · intro t
    have h : RegularOn (fun q : Chart => k * q.2) page := (RegularOn.const _).mul RegularOn.id.snd
    cases t
    · exact h.csin
    · exact h.ccos
  · intro t
    refine ⟨1, zero_le_one, Arch.refl _, fun q _ => ?_⟩
    cases t
    · exact abs_csin_le_one _
    · exact abs_ccos_le_one _
  · intro t v
    have h : k * v.vec.2 ≼ₐ 1 := by cases v <;> simp [Axis.vec, hk, Arch.zero]
    cases t
    · refine ⟨_, h, true, fun q _ =>
        ((((HasRegularDerivAlongAt.id (x := q) (v := v.vec)).snd.const_mul k).csin).2).trans
          (mul_comm ..)⟩
    · refine ⟨_, Arch.neg h, false, fun q _ =>
        ((((HasRegularDerivAlongAt.id (x := q) (v := v.vec)).snd.const_mul k).ccos).2).trans ?_⟩
      simp only [trig, Bool.false_eq_true, ↓reduceIte]
      ring

private theorem four : (4 : 𝓡) ≼ₐ 1 := by simpa using Arch.natCast 4
private theorem eight : (8 : 𝓡) ≼ₐ 1 := by simpa using Arch.natCast 8

private theorem weight_echo {S : Window} (r) :
    Weight S 0 (echo r) := by
  refine .sub (.sum _ fun j => ?_)
    ((Weight.const (Arch.mul_unit four (mass_lim r))).mul₀ (Weight.fst.mono (by decide)))
  exact .add (.const (Arch.mul_unit Arch.two (amount_lim j)))
    (((Weight.const (Arch.mul_unit (Arch.neg Arch.two) (note_lim j))).mul₀
      (radial_weight (freq_lim j) 1)).mul₀ (weight_trig (freq_lim j) true))

theorem deep_weight (r) : Weight .core (2 * (r + 1)) (deep r) := by
  have w := (Weight.const (Arch.mul_unit eight (mass_lim r))).mul₀ (Weight.snd.pow 2)
  have low := ((w.mono (Nat.zero_le _)).add (weight_echo r)).congr_center
    (reg_deep r) (deep_center r)
  refine low.of_axis (equation (regular_flush r) (flush_jet r)).1 ?_
  intro j l
  have e : (fun z => deep r (0, z)) =ᶠ[𝓝 0] axis r :=
    eventuallyEq_of_mem (um_box_mem_nhds zero_lt_one) (fun _ hz => deep_axis _ hz)
  have d := ((reg_deep r).regAt (op_page.mem_nhds (axis_page 0))).cds_right (List.replicate j 1)
  rw [cds_congr_nhds e, axis_vanish r j l, List.map_replicate] at d
  unfold dz
  rw [cds_iterate]
  exact d.symm

/-- Area derivative uniformly bounded in the center, including axial heights larger than one. -/
theorem deep_da (r) :
    ∃ C : 𝓡, 0 ≤ C ∧ C ≼ₐ 1 ∧
      ∀ q ∈ face, ‖q.2‖ ≤ 1 → |da (deep r) q| ≤ C := by
  have w := weight_echo (S := .full) r
  obtain ⟨C, p, h, b⟩ := (w.der .a).meets.finite
  refine ⟨C, p, h, fun q hq h1 => ?_⟩
  have s := op_center.mem_nhds (x := q) ⟨face_page hq, h1⟩
  have d : da (deep r) q = da (echo r) q := by
    refine (cds_congr_nhds ((deep_center r).eventuallyEq_of_mem s) [(1, 0)]).trans
      ((((HasRegularDerivAlongAt.id.snd.pow 2).const_mul _).add
        ((w.at_page (face_page hq)).cdat _)).2.trans ?_)
    simp [da]
  rw [d]
  exact b q hq

/-! ## Global conclusions -/

theorem deep_exterior (r) (hq : q ∈ page) (l : ‖W‖ < ‖q.2‖) :
    deep r q = 2 * roof := by
  refine (flow_local (g := fun _ => -roof) hq ?_).trans ?_
  · intro y hy
    rw [flush, cut_exterior (by rwa [um_eq rfl (hy.trans_lt (width.trans l))])]
    ring
  · rw [flow_const _ hq]
    ring

theorem deep_freeze (r) (hq : q ∈ page) :
    JetBound box (fun p => deep r p - 2 * lead r q.2) q (slack q.2) := by
  have h := ((regular_flush r).add (RegularOn.const (lead r q.2))).ofReal
  refine (jet_response 0 hq h ?_ (fun _ hy => (freeze r hy).ofReal)).cre.congr ?_
  · refine ⟨max ‖roof‖ ‖lead r q.2‖, fun y => ?_⟩
    simpa using ((flush_jet r y).add (JetBound.const (lead r q.2))).ofReal
  · filter_upwards [op_page.mem_nhds hq] with p hp
    change _ = flow _ p
    rw [flow_add (regular_flush r) (RegularOn.const _) hp, flow_const _ hp, deep]
    ring

/-! ## Rotary response -/

open Flat.Bessel

def pulseCoeff (n : ℕ) (k : 𝓡) := Flat.imp (Rotor.mode n) k * (cI * k)⁻¹

/-- Angular flux amplitude. -/
def pulse (n : ℕ) (k : 𝓡) (y : 𝓡) := pulseCoeff n k * wave (k * y) * cut y

/-- Potential profile for the tapered helix, with horizontal monomial removed. -/
def tapered (n : ℕ) (k : 𝓡) :=
  response (Rotor.mode n) (dirDerivWithin univ 1 (pulse n k))

variable (n : ℕ)

theorem pulse_regular (k : 𝓡) : Regular (pulse n k) :=
  ((RegularOn.const _).mul (((RegularOn.const _).mul RegularOn.id).wave)).mul regular_cut.ofReal

omit [Scale] in
theorem mode_pos : 0 < Rotor.mode n := by unfold Rotor.mode; omega

theorem pulseCoeff_norm (hk : ‖k‖ = 1) : ‖pulseCoeff n k‖ = 1 := by
  simp [pulseCoeff, norm_imp_eq (mode_pos n).ne', hk]

theorem pulse_jet (hk : ‖k‖ = 1) (y : 𝓡) : JetBound box (pulse n k) y 1 := by
  have h : JetBound box (fun y => wave (k * y)) y 1 := by
    refine (cjet_wave _).comp_linear (x := y) (k • ContinuousLinearMap.id 𝓡 𝓡) ?_
    intro w hw
    change ‖k * w‖ ≤ 1
    rwa [norm_mul, hk, one_mul]
  exact (((JetBound.const _).mul h).mul (((cut_jet y).mono_set
    (fun _ hw => le_trans hw width.le)).ofReal)).mono (by rw [pulseCoeff_norm _ hk]; simp)

private theorem pulse_center (hk : ‖k‖ = 1) (hy : ‖y‖ ≤ 1) :
    dirDerivWithin univ 1 (pulse n k) y = Flat.imp (Rotor.mode n) k * wave (k * y) := by
  have e : pulse n k =ᶠ[𝓝 y] fun z => pulseCoeff n k * wave (k * z) := by
    filter_upwards [(um_box_isOpen zero_lt_one).mem_nhds (show y ∈ box from hy)] with z hz
    simp [pulse, cut_core hz]
  refine (cds_congr_nhds e [1]).trans
    (((HasRegularDerivAlongAt.id.const_mul k).wave.const_mul _).2.trans ?_)
  have h : cI * k ≠ 0 := norm_ne_zero_iff.mp (by simp [hk])
  rw [mul_one, pulseCoeff, mul_assoc, inv_mul_cancel_left₀ h]

theorem reg_tapered (k : 𝓡) : RegularOn (tapered n k) page :=
  regular_response _ ((pulse_regular n k).cd uniqueDiffOn_univ 1)

theorem tapered_exterior (k : 𝓡) (hq : q ∈ page) (l : ‖W‖ < ‖q.2‖) :
    tapered n k q = 0 := by
  refine (response_local _ (g := 0) hq ?_).trans (congrFun (cmul_zero _) _)
  intro y hy
  have hz : ‖W‖ < ‖y‖ := by rwa [um_eq rfl (hy.trans_lt (width.trans l))]
  have e : pulse n k =ᶠ[𝓝 y] (fun _ => 0) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with z h
    simp [pulse, cut_exterior h]
  exact (cds_congr_nhds e [1]).trans (HasRegularDerivAlongAt.const 0).2

theorem jet_tapered (hk : ‖k‖ = 1) (hq : q ∈ page) : JetBound box (tapered n k) q 1 := by
  have h (y : 𝓡) : JetBound box (dirDerivWithin univ 1 (pulse n k)) y 1 :=
    (pulse_jet n hk y).cd (by simp)
  exact jet_response _ hq ((pulse_regular n k).cd uniqueDiffOn_univ 1)
    ⟨1, fun y => by simpa using h y⟩ (fun y _ => h y)

theorem tapered_center (hk : ‖k‖ = 1) : EqOn (tapered n k) (Rotor.helix n k) center := by
  intro q hq
  refine (response_local _ hq.1 (fun _ hy => pulse_center n hk (um_pass hy hq.2))).trans ?_
  have ne := (mode_pos n).ne'
  have ni := (map_ne_zero (algebraMap 𝓡 𝓒)).mpr (imp_ne ne k)
  rw [response_tone _ (hk.trans_lt ExteriorPotential.good.largeΛ) _ hq.1,
    inside, ite_eq_right ne, map_inv₀, mul_right_comm _ (wave _), mul_inv_cancel₀ ni, one_mul,
    Flat.index, ite_eq_right ne, show (Rotor.mode n).natAbs = n + 1 by unfold Rotor.mode; omega]
  rfl

end HarmonicTransfer.Cap.Kiln

end

end OAI.MathematicalPhysics.NavierStokes
