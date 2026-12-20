module

public import OAI.NumberTheory.BSD.C07.Cross.Spec
public import OAI.NumberTheory.BSD.C07.Profile.API
public import OAI.NumberTheory.BSD.C08.Induce.Stable
public import OAI.NumberTheory.BSD.C04.Slot.API

import OAI.NumberTheory.BSD.C07.Cross.EvalLoss
import OAI.NumberTheory.BSD.C08.Core.Measure
import OAI.NumberTheory.BSD.C07.Cross.Cheap
import OAI.NumberTheory.BSD.C03.Sat
import OAI.NumberTheory.BSD.Cat.Slice

/-!
# Crossings on germs

We first bound specialization error by cokernel loss in a whole box. Then
`cross_bound` reduces to the actual crossing, leaving two such losses (from
early moving and late fixed boxes) and two translation errors. Passing to a
germ they all disappear (`tends_cross`). This fills `MasksKernel`, giving
the input to the Kernel theorem under the masks hypotheses.
-/

set_option autoImplicit false

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR MeasureTheory Filter Topology

namespace OAI.NumberTheory.BSD.Cross

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
  {x : RDiag A pr} {G : PhaseGroup} {R : Rot V G} {M : Masks x G}

/-! ## Cokernel loss, fixed and moving boxes -/

section
variable (x) (w c : ℝ)

/-- Loss at suffix duration c for the slot of box B. Normalized length on sample. -/
def err (B : Box) (s : V.Sample) : ℝ :=
  (V.place s.p).evalLoss s.e (c * s.delta) (x.eval B w) ⊤ ⊥ / s.delta

theorem err_nonneg (B : Box) (s : V.Sample) : 0 ≤ err x w c B s :=
  div_nonneg ((V.place _).evalLoss_nonneg ..) s.delta_pos.le

variable (V)

theorem share_err (B : ℝ → Box) (n : ℝ) (p : pr) :
    V.share (fun s => err x w c (B s.n) s) n p =
      ∫ e, (V.place p).evalLoss e (c * primeMass p) (x.eval (B n) w) ⊤ ⊥ ∂(V.place p).prob := by
  simp only [PlaceEnv.share, err, PlaceEnv.Sample.delta, integral_div]
  exact mul_div_cancel₀ _ (primeMass_pos _).ne'

theorem tame_err (B : ℝ → Box) (n : ℝ) :
    V.Tame (fun s => err x w c (B s.n) s) n := by
  refine ⟨fun p => ((V.place p).integrable_evalLoss
    (c * primeMass p) (x.eval (B n) w) ⊤ ⊥).div_const (primeMass p), ?_⟩
  rw [funext (share_err V x w c B n)]
  exact V.summable_evalLoss _ _ (x.tape w).good_top (x.slot _ w).good_bot

theorem tends_err_fixed {R : Rot V G} (g : R.Germ) (B : Box) :
    Tendsto (err (V := V) x w c B) g.u (𝓝 0) :=
  g.good_fixed (fun p e => err x w c B ⟨0, p, e⟩) (fun _ _ => err_nonneg ..)
    (tame_err V x w c (fun _ => B) 0)

variable [SlotAPI] {V x w} (hx : x.Pre V)
include hx

theorem total_err_le (B : ℝ → Box) (n : ℝ) (hw : (B n).m ≤ w) :
    V.total (fun s => err x w c (B s.n) s) n ≤ (x.slot (B n) w).mass := by
  simp_rw [PlaceEnv.total, share_err]
  apply (V.tsum_evalLoss_le _ _ (x.tape w).good_top (x.slot _ w).good_bot).trans
  rw [bot_sup_eq, Hom.map_top, Hom.range_eq_top.mpr (hx.eval_fiber_surjective hw),
    top_inf_eq, Hom.comap_bot, AC.Bundle.price_top, AC.Bundle.price_top, AC.Bundle.price_bot,
    (hx.tape_neutral w).1, zero_mul, sub_zero, sub_zero]
  have h := (hx.tape_neutral w).2 (x.eval (B n) w).fiber.ker
  rw [(x.tape w).deg_eq (x.eval (B n) w).good_ker, WithBot.coe_le_coe, zero_mul] at h
  exact add_le_of_nonpos_right h

theorem tends_err_shift (g : R.Germ) (B : Box) (hw : B.m ≤ w) :
    Tendsto (fun s : V.Sample => err x w c (B.shift (-s.n)) s) g.u (𝓝 0) := by
  let C (n : ℝ) := B.shift (-n)
  refine g.good _ (fun s => err_nonneg ..) (.of_forall (tame_err V x w c C)) ?_
  obtain ⟨r, hr⟩ := hx.degree_bound
  have tends : Tendsto (fun n => x.rho * B.budget r w * Real.exp (-n)) Rot.up (𝓝 0) := by
    simpa only [mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.mono_left Rot.up_le).const_mul (x.rho * B.budget r w)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tends
    (fun n => tsum_nonneg (fun p => mul_nonneg (primeMass_pos _).le
      (integral_nonneg fun _ => err_nonneg ..))) ?_
  intro n
  have hw' : (C n).m ≤ w := by simpa [C]
  apply (total_err_le c hx C n hw').trans
  refine (hr (C n) w).trans_eq ?_
  simp only [C, Box.budget, Box.shift_M, Box.shift_band, Box.shift_h, Band.shift_ell]
  ac_rfl

end

/-! ## Crossing with translation and specialization errors -/

private theorem perturb {C : Stage} (s : Slice C) [s.Law] {X Y : C.Obj}
    (hx : s.ok X) (hy : s.ok Y) (π : X ⟶ₒ Y)
    {U V U' V' : X.Cut} {P Q P' Q' : Y.Cut} {u v w : ℝ}
    (hu : U ≤ U') (hv : s.gap V V' ≤ u)
    (hp : s.gap P' P ≤ v) (hq : s.gap Q' Q ≤ w)
    (h : s.gap (π.map (U' ⊓ V')) (P' ⊓ Q') = 0) :
    s.gap (π.map (U ⊓ V)) (P ⊓ Q) ≤ u + (v + w) := by
  refine (s.gap_triangle hy _ (π.map (U' ⊓ V')) _).trans (add_le_add ?_ ?_)
  · refine (s.gap_map_le hx ..).trans ((s.gap_inf_le hx ..).trans ?_)
    rwa [s.gap_of_le hu, zero_add]
  · refine (s.gap_triangle hy _ (P' ⊓ Q') _).trans ?_
    rw [h, zero_add]
    exact (s.gap_inf_le hy ..).trans (add_le_add hp hq)

open Masks

section

variable (s : V.Sample)

abbrev target (x : RDiag A pr) (w c : ℝ) :=
  (V.place s.p).R (c * s.delta) (x.tape w)

theorem ok (x : RDiag A pr) (w c : ℝ) : s.e.slice.ok (target s x w c) :=
  (V.place s.p).isLocal_R ..

abbrev generic (M : Masks x G) (w c : ℝ) (P : Profile G) : (target s x w c).Cut :=
  s.red _ c (M.tapeKer w P)

abbrev act (M : Masks x G) (w c : ℝ) (P : Profile G) : (target s x w c).Cut :=
  M.actualKer (V.place s.p) (c * s.delta) w P

variable [A.Ambient] [ActualAPI]
variable (h : M.Good R)
include h

theorem gap_act_generic [SlotAPI] [GenericAPI] {B : Box} {w : ℝ} (hw : B.m ≤ w)
    (c : ℝ) {P : Profile G} (hp : P ≤ B.profile G) :
    s.e.slice.gap (act s M w c P) (generic s M w c P) ≤ s.delta * err x w c B s := by
  rw [act, generic, h.tape.tapeKer_one_box w hp,
    (h.actual s.p).actualKer_one_box _ _ hp, err, mul_div_cancel₀ _ s.delta_pos.ne']
  exact (V.place s.p).gap_preimage_le_evalLoss s.e _ _ (h.pre.eval_fiber_surjective hw) _

theorem generic_le (w c : ℝ) (P : Profile G) :
    generic s M w c P ≤ act s M w c P :=
  (h.actual s.p).spec_le_actualKer ..

variable [InterpolationAPI]

theorem gap_act (w : ℝ) {c : ℝ} (hc : 0 < c) (P Q : Profile G) :
    s.e.slice.gap (act s M w c P) (act s M w c Q) ≤ s.delta * (c * x.rho * dist P Q) := by
  refine (s.e.slice.gap_le_d1 (ok s x w c) ..).trans
    ((h.d1_actualKer_le s.p s.e _ _ P Q).trans_eq ?_)
  rw [max_eq_left (mul_pos hc s.delta_pos).le]
  ac_rfl

variable [SlotAPI] [GenericAPI] [ActualCrossing]

/-- Bound at one sample, with translation z not necessarily inverse actual step. -/
theorem cross_bound {B : Box} {w : ℝ} (hw : B.m ≤ w)
    {b c : ℝ} (hc : 0 < c) (hcb : c ≤ b) (P Q S : Profile G)
    (hp : ∀ z, 0 < S z →
      z.freq * (P z + Q z) ≤ b ∧ c ≤ z.freq * (P z + Q z - S z))
    (hS : S ≤ B.profile G) (z : Z G) :
    M.kernel.crossGap w hcb P Q S s z ≤
      b * x.rho * dist (Q.tr z) (Q.tr (R.α s.p s.e)⁻¹) +
        (err x w c B s +
          (c * x.rho * dist (S.tr z) (S.tr (R.α s.p s.e)⁻¹) +
            err x w c (B.shift z.t) s)) := by
  rw [Kernel.crossGap, PlaceEnv.Sample.gap, div_le_iff₀' s.delta_pos,
    mul_add, mul_add, mul_add]
  let z' := (R.α s.p s.e)⁻¹
  have hd := s.delta_pos.le
  have hcd := mul_le_mul_of_nonneg_right hcb hd
  have hb := hc.trans_le hcb
  have okb := ok s x w b
  have okc := ok s x w c
  refine perturb s.e.slice okb okc ((V.place s.p).shorter hcd _)
    (V' := act s M w b (Q.tr z')) (Q' := act s M w c (S.tr z'))
    (generic_le s h w b P) ?_
    (gap_act_generic s h hw c hS) ?_
    (h.actual_cross s.p s.e w P Q S (mul_nonneg hc.le hd) hcd ?_)
  · exact (s.e.slice.gap_mono_left okb (generic_le s h w b (Q.tr z)) _).trans
      (gap_act s h w hb ..)
  · refine (s.e.slice.gap_triangle okc _ (act s M w c (S.tr z)) _).trans (add_le_add ?_ ?_)
    · rw [dist_comm]
      exact gap_act s h w hc ..
    · exact gap_act_generic s h (by rwa [Box.shift_m]) c
        ((Profile.tr_mono z hS).trans_eq (B.tr_profile z))
  · intro u hu
    rw [mul_assoc, mul_assoc, mul_comm b, mul_comm c]
    exact ⟨mul_le_mul_of_nonneg_left (hp u hu).1 hd, mul_le_mul_of_nonneg_left (hp u hu).2 hd⟩

end

/-! ## Passage to germs -/

theorem tends_dist (g : R.Germ) (P : Profile G) :
    Tendsto (fun s : V.Sample =>
      dist (P.tr (g.θ⁻¹ * Rot.τ s.n)) (P.tr (R.α s.p s.e)⁻¹)) g.u (𝓝 0) := by
  have cont : Continuous (fun z => dist (P.tr g.θ⁻¹) (P.tr z⁻¹)) :=
    continuous_const.dist (Profile.continuous_tr continuous_const continuous_inv)
  rw [← dist_self (P.tr g.θ⁻¹)]
  refine ((cont.tendsto g.θ).comp g.tends).congr fun s => ?_
  have eq : (R.θ s.n s.p s.e)⁻¹ * Rot.τ s.n = (R.α s.p s.e)⁻¹ := by
    rw [R.θ_eq, Rot.τ, mul_inv_rev, inv_mul_cancel_right]
  rw [Function.comp_apply, ← Profile.dist_tr _ _ (Rot.τ s.n),
    Profile.tr_tr, Profile.tr_tr, eq]

variable [SlotAPI] [GenericAPI] [ActualAPI] [InterpolationAPI] [ActualCrossing]

section
variable [A.Ambient] (h : M.Good R) (g : R.Germ)
include h

theorem tends_cross {B : Box} {w : ℝ} (hw : B.m ≤ w)
    {b c : ℝ} (hc : 0 < c) (hcb : c ≤ b) (P Q S : Profile G)
    (hp : ∀ z, 0 < S z →
      z.freq * (P z + Q z) ≤ b ∧ c ≤ z.freq * (P z + Q z - S z))
    (hS : S ≤ B.profile G) :
    Tendsto (fun s : V.Sample =>
      M.kernel.crossGap w hcb P Q S s (g.θ⁻¹ * Rot.τ s.n)) g.u (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ ?_
    (fun s => cross_bound s h hw hc hcb P Q S hp hS _)
  · have hmove := tends_err_shift (w := w) c h.pre g (B.shift g.θ⁻¹.t) (by rwa [Box.shift_m])
    simpa only [Z.t_mul, Rot.t_τ, Box.shift_shift, mul_zero, add_zero] using
      (((tends_dist g Q).const_mul (b * x.rho)).add ((tends_err_fixed V x w c g B).add
        (((tends_dist g S).const_mul (c * x.rho)).add hmove)))
  · intro s
    exact div_nonneg (s.e.slice.gap_nonneg (ok s x w c) ..) s.delta_pos.le

end

variable [StableAPI]

theorem good [A.Ambient] (h : M.Good R) (hr : 0 < x.rho) : M.kernel.Good R := by
  obtain ⟨base, cheap⟩ := base_cheap h hr
  refine ⟨base, h.eqDist, cheap, ?_⟩
  intro g w _ b c hc hcb l r a t u ha ht hu hlr hs hfit hb hc' U hm hbd hband
  have hd : 0 < a + t - u :=
    pos_of_mul_pos_right (hc.trans hc') (Real.exp_pos l).le
  let B : Box := ⟨⟨l, r, hlr, hs.le⟩, u, hu⟩
  have hw : B.m ≤ w :=
    (mul_lt_mul_of_pos_right (sub_pos.mp hd) (sub_pos.mpr hlr)).le.trans hfit.le
  refine tends_cross h g hw hc hcb _ _ _ ?_
    ((B.cut_profile_of_subset hm (fun z hz => hband z hz)).ge.trans (Profile.cut_le _ _))
  intro z
  rw [Profile.box_apply _ _ hm hbd]
  by_cases hz : z ∈ U
  · intro _
    rw [Profile.box_apply _ _ hm hbd, Profile.box_apply _ _ hm hbd,
      Set.indicator_of_mem hz, Set.indicator_of_mem hz, Set.indicator_of_mem hz,
      max_eq_left ha, max_eq_left ht, max_eq_left hu.le]
    exact ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hband z hz).2.le)
        (add_nonneg ha ht)).trans hb.le,
      hc'.le.trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (hband z hz).1.le) hd.le)⟩
  · rw [Set.indicator_of_notMem hz]
    exact fun he => (lt_irrefl _ he).elim

public theorem masksKernel : MasksKernel where
  kernel := good

end OAI.NumberTheory.BSD.Cross
