module
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.SectionTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.PriceTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.AlgebraTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Theory
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.Task
public import OAI.NumberTheory.BSD.RADCOM.Pressure.TensorTask
import OAI.NumberTheory.BSD.RADCOM.Pressure.TensorRect
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Exhaust
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionBundle
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Kernel
import OAI.NumberTheory.BSD.RADCOM.C09.Volume.TensorLoss
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
import OAI.NumberTheory.BSD.RADCOM.Pressure.Cap

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08
open Sheet Ob Arr Profile OAI.NumberTheory.HeckeWeil.AR Filter Topology

section
set_option linter.unusedSectionVars false

variable [TensorPressureTheory] [CoreTheory] [SectionTheory] [PriceTheory] [AlgebraTheory]
  {W : Coh} [W.Core] [W.Scaled] {G : QGroup}
  {T S : Kernel W G} {R : Rotor W G} [R.Law] [R.HasTapes]
  {P : Profile G} {A : W.C.Ob} {X : W.G.Cut}


private lemma identify (hT : T.Input R) (hS : S.Input R) (hp : P.Lsc) :
    T.Γ R S.obj (S.ker P) = T.diag S P := by
  have eq := (hT.len_diag hS hp).trans (hT.len_Γ (hS.core P)).symm
  refine (eq_of_len_eq ?_ eq).symm
  rw [hT.le_Γ_iff (hS.core P)]
  refine ⟨(hT.diag hS.toBasic).diag_le P, fun ε hε => ?_⟩
  obtain ⟨q, hq⟩ := hp.exhaust
  have k : Tendsto (fun n => gap (S.ker (q n)) (S.ker P)) atTop (𝓝 0) := by
    simpa using ((hS.continuous_ker.tendsto P).comp hq.tendsto).gap
      (tendsto_const_nhds (x := S.ker P))
  obtain ⟨n, hn⟩ := (k.eventually (gt_mem_nhds hε)).exists
  obtain ⟨δ, hd, ht⟩ := (hq.below n).thin_rect hp
  refine ⟨δ, hd, fun F y hy => ?_⟩
  refine (gap_mono_left (T.diag_le_rect S (ht hy)) _).trans ?_
  rw [hS.tr_ker]
  let C := T.rect S F (P.rt y)
  change gap (_ ⊔ _) C ≤ _
  rw [show C = C ⊔ C by simp]
  refine (gap_sup_le ..).trans ?_
  rw [gap_of_le (show _ ≤ C from le_sup_left), zero_add]
  refine (C09.gap_mul_cross le_rfl (hT.ker_le F) (hS.ker_le _) (hS.ker_le _)).trans_le ?_
  rw [← hS.tr_ker, ← hS.tr_ker, (hS.core _).gap_tr (hS.core _)]
  exact mul_le_mul_of_nonneg (hT.gap_full_ker_le _) hn.le (gap_nonneg ..) hε.le

private lemma Γ_full_mul (hT : T.Input R) (hX : R.action.Core A X) {B} (hB : W.Neutral B) :
    (((W.η.ob B).swap (W.η.ob T.obj)) * (W.η.ob A).id).map
        ((W.η.ob B).full * T.Γ R A X) =
      T.Γ R (B*A) ((W.η.ob B).full * X) := by
  have hb := hB.core_full R.action
  have i := ((iso_swap (W.η.ob B) (W.η.ob T.obj)).mul (iso_id (W.η.ob A))).epi
  rw [← i.map_comap (U := T.Γ R (B*A) ((W.η.ob B).full * X)) (by
    rw [tgt_mul, tgt_swap, tgt_id, mul_assoc, ← W.η.ob_mulT, ← W.η.ob_mulT]
    exact hT.Γ_le (hb.mul hX))]
  congr 1
  have f := W.integral (hb.mul hX).neutral.bundle (hX.mul hb).neutral.bundle
    (by wt) (W.η.arr_swapT B A)
  rw [← comap_swap_mul le_rfl hX.le,
      hT.Γ_comap (hb.mul hX).neutral (hX.mul hb) f,
      hT.Γ_mul_full hX hB,
      ← comap_comp (by wt), ← swap_mul_right, comap_swap_mul le_rfl]
  rw [← W.η.ob_mulT]
  exact hT.Γ_le hX

private lemma masked_cap (hT : T.Input R) (hS : S.Input R)
    (hX : R.action.Core A X) (hp : P.Lsc) :
    S.ρ * W.cap (T.obj * A) (T.masked R A X P) S.width =
      T.ρ * W.cap (S.obj * A) (S.ker P.rev * X) T.width := by
  have l := (hT.clear_Γ hX).core R.action
  have a := hX.neutral.core_full R.action
  have k := (hT.core P).mul a
  have r := (hS.neutral.core_full R.action).mul hX
  have j := (hS.core P.rev).mul a
  have e : S.ker P.rev * X =
      (W.η.ob S.obj).full * X ⊓ S.ker P.rev * (W.η.ob A).full := by
    rw [Cut.mul_inf_mul_cut le_rfl (hS.ker_le _) hX.le le_rfl,
        inf_of_le_right (hS.ker_le _), inf_of_le_left hX.le]
  have m := ((iso_swap (W.η.ob S.obj) (W.η.ob T.obj)).mul (iso_id (W.η.ob A))).mono
  have d := hS.diag hT.toBasic
  rw [Kernel.masked, e, ← hS.len_Γ (l.inf k), ← hT.len_Γ (r.inf j)]
  rw [← m.len_map]
  · rw [hS.Γ_inf l k, hT.Γ_inf r j, m.map_inf,
        hS.Γ_mul_full (hT.core _) hX.neutral, hT.Γ_mul_full (hS.core _) hX.neutral,
        hS.Γ_clear (hT.clear_Γ hX), Γ_full_mul hT hX hS.neutral,
        identify hS hT hp, identify hT hS hp.rev, map_mul_id _ le_rfl, d.swap]
    · rw [src_swap, ← W.η.ob_mulT]; exact d.diag_le _
  · rw [src_mul, src_swap, src_id, mul_assoc, ← W.η.ob_mulT, ← W.η.ob_mulT]
    exact hS.Γ_le (l.inf k)

private lemma opposite_strike (hp : R.price.Regular P)
    {β : ℝ} (hβ : ∀ ε : ℝ, 0 < ε → ∀ᶠ w in atTop,
      ↑(w * P.comass + β - ε : ℝ) ≤ R.price.cost w P)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ (x : ℝ) (S : Kernel W G), S.Normal R ∧ P.comass ≤ S.width ∧
      W.cap S.obj (S.ker P.rev) x ≤
        S.width * (x - P.mass) - x * P.comass - β + δ := by
  obtain ⟨x, hc, hx⟩ := ((hβ (δ/2) (by positivity)).and (eventually_ge_atTop P.mass)).exists
  have h := R.tape_normal x
  have ex := R.tape_width_of_nonneg (P.mass_nonneg.trans hx)
  have hr := h.toInput.reg hp
  change _ ≤ (R.tape x).cost P at hc
  rw [Kernel.cost_of_reg _ hr, EReal.coe_le_coe_iff, R.tape_ρ, div_one] at hc
  have k : W.deg (R.tape x).obj ((R.tape x).ker P) < -(x * P.comass + β - δ) := by
    linarith only [hc, hd]
  obtain ⟨v, hv, hv'⟩ := ((eventually_ge_atTop P.comass).and
    ((hr.bundle.tendsto_cap_sub hr).eventually (gt_mem_nhds k))).exists
  have h' := R.tape_normal v
  have ev := R.tape_width_of_nonneg (P.comass_nonneg.trans hv)
  refine ⟨x, R.tape v, h', hv.trans ev.ge, ?_⟩
  have d := h'.diag h.toBasic
  have e := congrArg len (d.swap P)
  rw [(mono_swap ..).len_map (by rw [src_swap, ← W.η.ob_mulT]; exact d.diag_le P),
      h'.len_diag h.toInput hp.lsc, h.len_diag h'.toInput hp.lsc.rev,
      h.unit, h'.unit, ex, ev, one_mul, one_mul] at e
  rw [← e, ev]
  simp only [h.len_eq, ex, max_eq_left (sub_nonneg.mpr hx)] at hv'
  linarith only [hv']

private lemma bound (hT : T.Input R) (hS : S.Normal R)
    (hX : R.action.Code A X) (hp : R.price.Regular P) (hv : P.comass ≤ S.width) (x : ℝ) :
    T.ρ * (S.width * W.cap A X (T.width - P.mass) -
      (len X * W.cap S.obj (S.ker P.rev) x +
        (S.width - P.comass) * W.cap A X (T.width - x))) ≤
      -W.deg (T.obj * A) (T.masked R A X P) := by
  have hr : W.Reg (T.obj * A) (T.masked R A X P) :=
    (hT.clear_Γ hX.core).reg.inf ((hT.reg hp).mul hX.reg.bundle.reg_full)
  have k := hX.reg.cap_mul_le_right (hS.core P.rev).visible.toHost x (T.width-x)
  rw [hS.len_eq, mass_rev, max_eq_left (sub_nonneg.mpr hv), add_sub_cancel ..] at k
  have e := masked_cap hT hS.toInput hX.core hp.lsc
  rw [hS.unit, one_mul] at e
  have d := hr.le_cap le_rfl S.width
  rw [hT.len_masked hX.core, e, mul_left_comm S.width] at d
  rw [mul_sub]
  rw [le_neg_iff_add_nonpos_left, ← add_sub_assoc, sub_nonpos]
  exact d.trans (mul_le_mul_of_nonneg_left k hT.ρ_pos.le)

private lemma arith {ε δ μ ν β w v x r d C H J : ℝ} (hv : 0 ≤ v) (hr : 0 ≤ r)
    (he : δ * r ≤ ε/2)
    (hc : C ≤ v * (x-μ) - x*ν - β + δ)
    (hh : d + (w-μ)*r ≤ H)
    (hj : (v-ν) * (J - (w-x)*r) ≤ (v-ν)*d + ε/2) :
    (w*ν + β)*r + ν*d - ε ≤ v*H - (r*C + (v-ν)*J) := by
  linear_combination he + r*hc + v*hh + hj

private lemma sectionDiag : R.SectionDiag where
  Γ_ker hT hS := identify hT hS
  cap_masked hT hS _ _ hX := masked_cap hT hS hX
  lower {A X} hX P hp _ hβ ε hε := by
    have hr : 0 ≤ len X := X.len_nonneg
    obtain ⟨δ, hd, he⟩ : ∃ δ, 0 < δ ∧ δ * len X ≤ ε/2 :=
      ⟨(ε/2) / (len X + 1), by positivity,
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
          (by positivity)).trans (div_mul_cancel₀ _ (by positivity)).le⟩
    obtain ⟨x, S, hS, hv, hc⟩ := opposite_strike hp hβ hd
    have ht := hX.reg.bundle.tendsto_cap_sub hX.reg
    obtain ⟨w, hw⟩ := eventually_atTop.1
      ((ht.const_mul (S.width - P.comass)).eventually
        (ge_mem_nhds (lt_add_of_pos_right _ (show 0 < ε/2 by positivity))))
    refine ⟨w + x, fun T hT h => le_trans ?_ (bound hT hS hX hp hv x)⟩
    apply mul_le_mul_of_nonneg_left _ hT.ρ_pos.le
    exact arith hS.width_nonneg hr he hc (hX.reg.le_cap le_rfl _)
      (hw _ (le_sub_iff_add_le.mpr h))

end

public theorem sectionDiagTheory [TensorPressureTheory]
    [CoreTheory] [SectionTheory] [PriceTheory] [AlgebraTheory] : SectionDiagTheory where
  section_diag _ := sectionDiag

end OAI.NumberTheory.BSD.RADCOM.C08
