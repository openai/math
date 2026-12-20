module
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.GammaDefs
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Theory
public import OAI.NumberTheory.BSD.RADCOM.Pressure.TensorTask
import OAI.NumberTheory.BSD.RADCOM.C08.Section.Focus
import OAI.NumberTheory.BSD.RADCOM.C08.Section.Paid
import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionBundle
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Kernel
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass
import OAI.NumberTheory.BSD.RADCOM.Pressure.Cap
import OAI.NumberTheory.BSD.RADCOM.Pressure.Hard
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductTopology

public section
namespace OAI.NumberTheory.BSD.RADCOM.Kernel
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {W : Coh} {G : QGroup}
  {R : Rotor W G} {T : Kernel W G} {A : W.C.Ob} {X U V : W.G.Cut}

local notation "e[" A "]" => Ob.full (W.η.ob A)
local notation "move" => R.action.tr

namespace Pass

lemma bot (hT : T.Input R) : T.Pass R A X ⊥ where
  le := bot_le
  leak _ hε := ⟨1,one_pos,fun P _ _ => by
    rw [gap_of_le bot_le]
    exact mul_nonneg (mul_nonneg hT.ρ_pos.le P.mass_nonneg) hε.le⟩

lemma of_le (h : T.Pass R A X U) (l : V ≤ U) : T.Pass R A X V where
  le := l.trans h.le
  leak ε hε := by
    obtain ⟨δ,d,k⟩ := h.leak ε hε
    exact ⟨δ,d,fun _ _ t => (gap_mono_left l _).trans (k t)⟩

lemma amplify [W.Strict] (h : T.Pass R A X U) (B : W.C.Ob) :
    (T.amplify B).Pass R A X (e[B] * U) where
  le := by rw [amplify_top]; exact mul_le_mul_right h.le _
  leak ε hε := by
    obtain ⟨δ,d,k⟩ := h.leak ε hε
    refine ⟨δ,d,fun P y t => ?_⟩
    rw [amplify_test, amplify_ρ, mul_assoc (W.r B), mul_assoc (W.r B)]
    exact (Cut.gap_mul_left_le ..).trans (mul_le_mul_of_nonneg_left (k t) (W.r_nonneg B))

section
variable [W.Strict] [R.KernelRules] [R.action.Basic]
  (h : T.Pass R A X U) (hT : T.Input R)
  (hX : R.action.Core A X) (hU : R.action.Core (T.obj * A) U)
include h hT hX hU

lemma leak_tr (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (z : Z G) ⦃P : Profile G⦄ ⦃y : Z G⦄, P.ThinAt y δ →
      gap (move (T.obj * A) U z) (W.cyl T.obj A (T.ker P) (move A X y)) ≤
        T.ρ * P.mass * ε := by
  obtain ⟨δ,d,k⟩ := h.leak ε hε
  refine ⟨δ,d,fun z P y t => ?_⟩
  rw [← (hU.tr z).gap_tr ((hT.core P).cyl (hX.tr y)) z⁻¹, hU.tr_tr_inv,
    (hT.core P).tr_cyl (hX.tr y), hT.tr_ker, hX.tr_tr, ← Profile.mass_rt P z⁻¹]
  exact k (t.rt z⁻¹)

lemma tr (z : Z G) : T.Pass R A X (move (T.obj * A) U z) where
  le := (hU.tr z).le
  leak ε hε := by
    obtain ⟨δ,d,k⟩ := h.leak_tr hT hX hU ε hε
    exact ⟨δ,d,k z⟩

end

variable [TensorPressureTheory] [W.Core] [R.GainRules]
  {z : Z G} {F : Profile G} {M : W.G.Cut} {ε N η : ℝ}

private lemma point (f : T.GoodFocus F z M ε) (hT : T.Normal R)
    (hA : W.Neutral A) (hB : W.Neutral (T.obj * A)) (hx : X ≤ e[A])
    (l : U ≤ M * e[A]) (hN : 0 ≤ N)
    (leak : gap U (W.cyl T.obj A (T.ker F) X) ≤ F.mass * η) :
    F.mass * (z.R * len U) ≤
      F.mass * ((W.D A).P (.single N X) (z.R * len M) + N * η +
        ε * z.R * (len U + 3 * W.r A)) +
      (1 + F.comass + N) * (2 * W.chargeDist (T.obj * A) U) := by
  obtain ⟨Y,hY,cost⟩ := hB.exists_dist_sub_deg_le U
  have m := f.mask.mul hA.bundle.reg_full
  have d := hB.le_deg_inf hY m
  rw [f.mask.deg_mul_full hA.bundle, hA.eq] at d
  have e : len U ≤ len (Y ⊓ (M * e[A])) + dist U Y := by
    have : len (U ⊓ Y) ≤ len (Y ⊓ (M * e[A])) :=
      len_mono (le_inf inf_le_right (inf_le_left.trans l))
    have k : len U - len (U ⊓ Y) ≤ dist U Y := gap_le_d1 U Y
    linear_combination this + k
  have g : gap (Y ⊓ (M * e[A])) (W.cyl T.obj A (T.ker F) X) ≤ dist U Y + F.mass * η := by
    rw [dist_comm]
    exact (gap_mono_left inf_le_left _).trans <|
      (gap_triangle _ U _).trans (add_le_add (gap_le_d1 Y U) leak)
  have c := f.comass_pos
  have lu := U.len_nonneg
  have r := W.r_nonneg A
  linear_combination
    f.upper_zero hT hA hx hN (hY.inf m) inf_le_right +
    d + F.comass * e + N * g + W.r A * f.cost +
    len U * (abs_le.mp f.comass_close).1 +
    (1 + F.comass + N) * cost +
    dist_nonneg (x := U) (y := Y) +
    (F.comass + N) * hB.le hY

omit [TensorPressureTheory] in
private lemma trim {x y : ℝ} (c : ℝ) (h : ∀ᶠ ε in 𝓝[>] 0, x ≤ y + c * ε) : x ≤ y := by
  have t : Tendsto (fun ε => y + c * ε) (𝓝[>] 0) (𝓝 y) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (a := (0:ℝ))
      ((tendsto_id.const_mul c).const_add y))
  exact ge_of_tendsto t h

variable [R.KernelRules] [R.action.Basic]

local notation "early[" n "]" => Z.tau (-n)

private lemma bound (h : T.Pass R A X U) (hT : T.Normal R)
    (hX : R.action.Core A X) (hU : R.action.Core (T.obj * A) U)
    (hM : R.action.Core T.obj M) (l : U ≤ M * e[A])
    (focus : ∀ ε : ℝ, 0 < ε →
      ∃ F, ∀ᶠ n : ℝ in atTop, T.GoodFocus F z (move T.obj M early[n]) ε) :
    len U ≤ W.cap A (move A X z) (z.R * len M) / z.R := by
  refine (le_div_iff₀' z.R_pos).mpr <|
    ge_of_tendsto (hX.bundle.good.tendsto_P_single _ _) ?_
  filter_upwards [eventually_ge_atTop 0] with N hN
  apply trim N
  filter_upwards [self_mem_nhdsWithin] with η hη
  obtain ⟨δ,hδ,k⟩ := h.leak_tr hT.toInput hX hU η hη
  apply trim ((len U + 3 * W.r A) * z.R)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hδ)]
    with ε hε hεδ
  obtain ⟨F,f⟩ := focus ε hε
  rw [mul_right_comm (len U + _) z.R, mul_assoc, mul_comm (len U + _)]
  have m : 0 < F.mass := by obtain ⟨_,hf⟩ := f.exists; exact hf.mass_pos
  apply le_of_mul_le_mul_left _ m
  have lim := ((hU.cheap.comp Z.tendsto_tau_neg_early).tendsto.const_mul 2).const_mul
    (1 + F.comass + N)
  rw [mul_zero, mul_zero] at lim
  refine sub_nonpos.mp <| ge_of_tendsto lim ?_
  filter_upwards [f] with n hf
  rw [sub_le_iff_le_add']
  have e := hX.neutral.core_full R.action
  have ll := (hU.tr_le_tr (hM.mul e) early[n]).mpr l
  rw [hM.tr_mul e, hX.neutral.tr_full R.action] at ll
  have leak := k early[n] (hf.thin.mono hεδ)
  rw [hT.unit, one_mul] at leak
  have b := point hf hT hX.neutral hU.neutral (hX.tr z).le ll hN leak
  rw [hU.len_tr, hM.len_tr] at b
  exact b

section
variable (h : T.Pass R A X U) (hT : T.Normal R)
  (hX : R.action.Core A X) (hU : R.action.Core (T.obj * A) U)
include h hT hX hU

private lemma bound' (hM : R.action.Core T.obj M) (l : U ≤ M * e[A])
    {w : ℝ} (lenM : len M = max w 0)
    (focus : 0 < w → ∀ ε : ℝ, 0 < ε →
      ∃ F, ∀ᶠ n : ℝ in atTop, T.GoodFocus F z (move T.obj M early[n]) ε) :
    len U ≤ W.cap A (move A X z) (z.R * w) / z.R := by
  rcases le_or_gt w 0 with w0|w0
  · apply (len_mono l).trans
    rw [Cut.len_mul hM.le le_rfl, lenM, max_eq_right w0, zero_mul]
    exact div_nonneg (hX.bundle.cap_nonneg _ _) z.R_pos.le
  have k := h.bound hT hX hU hM l (focus w0)
  rwa [lenM, max_eq_left w0.le] at k

variable [R.FocusRules]

private lemma upper_normal (z : Z G) :
    len U ≤ W.cap A (move A X z) (z.R * T.width) / z.R := by
  have l := hU.le
  rw [W.η.ob_mulT, Ob.full_mul] at l
  apply h.bound' hT hX hU (hT.neutral.core_full _) l
  · rw [max_eq_left hT.width_nonneg]; exact hT.rank_eq
  intro w ε hε
  obtain ⟨F,f⟩ := hT.exists_focus w z ε hε
  exact ⟨F, Eventually.of_forall fun n => by rwa [hT.neutral.tr_full R.action]⟩

private lemma upper_mask_normal [R.action.Scaling] (Q : Profile G) (z : Z G) :
    len (U ⊓ T.ker Q * e[A]) ≤
      W.cap A (move A X z) (z.R * (T.width - Q.mass)) / z.R := by
  have closed : IsClosed {P : Profile G | len (U ⊓ T.ker P * e[A]) ≤
      W.cap A (move A X z) (z.R * (T.width - P.mass)) / z.R} :=
    isClosed_le (continuous_const.inf (hT.continuous_ker.mul continuous_const)).len
      (((hX.bundle.continuous_cap _).comp
        (continuous_const.mul (continuous_const.sub Profile.continuous_mass))).div_const _)
  refine closure_minimal ?_ closed (hT.dense Q)
  rintro P ⟨p,r⟩
  have hK := hT.core P
  have c := hU.inf (hK.mul (hX.neutral.core_full _))
  refine (h.of_le inf_le_left).bound' hT hX c hK inf_le_right (hT.len_eq P) ?_
  intro w ε hε
  simpa only [hT.tr_ker] using
    (hT.exists_focus_mask (sub_pos.mp w) p r z ε hε).imp (fun _ => And.right)
end

variable [W.Scaled] [R.FocusRules]
  (h : T.Pass R A X U) (hT : T.Input R)
  (hX : R.action.Core A X) (hU : R.action.Core (T.obj * A) U)
include h hT hX hU

lemma upper (z : Z G) :
    len U ≤ T.ρ * (W.cap A (move A X z) (z.R * T.width) / z.R) := by
  obtain ⟨B,b,r,hS⟩ := hT.exists_normal
  have c : R.action.Core ((T.amplify B).obj * A) (e[B] * U) := by
    rw [amplify_obj, mul_assoc]
    exact (b.core_full _).mul hU
  have u := (h.amplify B).upper_normal hS hX c z
  rw [Cut.len_mul le_rfl hU.le] at u
  apply le_of_mul_le_mul_left _ r
  rw [← mul_assoc, ← amplify_ρ, hS.unit, one_mul]
  exact u

lemma upper_mask [R.action.Scaling] (P : Profile G) (z : Z G) :
    len (U ⊓ T.ker P * e[A]) ≤
      T.ρ * (W.cap A (move A X z) (z.R * (T.width - P.mass)) / z.R) := by
  obtain ⟨B,b,r,hS⟩ := hT.exists_normal
  have c : R.action.Core ((T.amplify B).obj * A) (e[B] * U) := by
    rw [amplify_obj, mul_assoc]
    exact (b.core_full _).mul hU
  have u := (h.amplify B).upper_mask_normal hS hX c P z
  rw [hT.amplify_mask B P hU.le, Cut.len_mul le_rfl (inf_le_left.trans hU.le)] at u
  apply le_of_mul_le_mul_left _ r
  rw [← mul_assoc, ← amplify_ρ, hS.unit, one_mul]
  exact u

end Pass
end OAI.NumberTheory.BSD.RADCOM.Kernel
