module
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.StarTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.RectTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.Estimates
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Theory
import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.Net
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Kernel
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Below
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
import OAI.NumberTheory.BSD.RADCOM.Pressure.Cap

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Cut C08 OAI.NumberTheory.HeckeWeil.AR Filter Profile Topology

variable {W : Coh} {G : QGroup} {ι : Type*} [Fintype ι]



public section
namespace KNet

@[expose] def sideFee (N : KNet W G ι) : ℝ :=
  ∑ i, W.r (N.tape i).obj * W.kFee (N.side i) (W.η.ob (N.side i)).full

@[expose] def kFee (N : KNet W G ι) : ℝ :=
  W.kFee N.obj N.mask + N.sideFee

variable [W.Core] {N : KNet W G ι}

theorem kFee_of_neutral (h : W.Neutral N.obj) (hs : ∀ i, W.Neutral (N.side i)) :
    N.kFee = - W.deg N.obj N.mask := by
  simp [kFee, sideFee, h.kFee, (hs _).kFee_full]

theorem Basic.sideFee_nonneg (h : N.Basic) : 0 ≤ N.sideFee :=
  Finset.sum_nonneg fun i _ => mul_nonneg (W.r_nonneg _) (h.side i).reg_full.kFee_nonneg

theorem Basic.sideFee_le (h : N.Basic) : N.sideFee ≤ N.kFee :=
  le_add_of_nonneg_left h.mask.kFee_nonneg

theorem Basic.maskFee_le (h : N.Basic) : W.kFee N.obj N.mask ≤ N.kFee :=
  le_add_of_nonneg_right h.sideFee_nonneg

theorem Basic.kFee_nonneg (h : N.Basic) : 0 ≤ N.kFee :=
  h.sideFee_nonneg.trans h.sideFee_le

end KNet

/-- Availability of a focus of fixed mass while varying z. -/
@[expose] def Kernel.Focuses (T : Kernel W G) (L : W.G.Cut) (l : Filter (Z G)) : Prop :=
  0 < len L → ∀ ε : ℝ, 0 < ε →
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ z in l, ∃ F, T.GoodFocus F z L ε ∧ F.mass = m

end

set_option linter.unusedSectionVars false

variable [CoreTheory] [RectangleTheory] [W.Core] [W.Scaled] [W.StarEst]
variable {T : Kernel W G} {R : Rotor W G} [R.Law] [R.HasTapes] (ht : T.Normal R)
variable {L : W.G.Cut} {P Q : ι → Profile G}

/-- The two-way rectangle comparisons at an admissible thin test. -/
private structure Ready (R : Rotor W G) (T : Kernel W G) (p q : Profile G) (δ : ℝ) : Prop where
  le {F z} (hh : Profile.ThinAt F z δ) (S) :
    T.diag S p ≤ T.rect S F (q.rt z)
  cut {F z} (hh : Profile.ThinAt F z δ) (hl : F.Lsc) {S : Kernel W G} (hs : S.Input R) :
    let U := T.rect S F (p.rt z)
    W.cap (T.obj*S.obj) (U ⊓ T.diag S q) F.comass =
      W.cap (T.obj*S.obj) U F.comass

include ht

private lemma eventually_ready {p q : Profile G} (hp : p.Lsc) (hq : q.Lsc) (h : q ≪ₚ p) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), Ready R T p q δ := by
  obtain ⟨a, ha, ha'⟩ := h.thin_rect hp
  obtain ⟨b, hb, hb'⟩ := R.rectangle_spec.cutter hp hq h
  filter_upwards [Ioc_mem_nhdsGT ha, Ioc_mem_nhdsGT hb] with δ hd hd'
  refine ⟨fun hh S => T.diag_le_rect S (ha' (hh.mono hd.2)), ?_⟩
  intro F z hh hl S hs
  have hh' : (F.rt z⁻¹).ThinAt 1 b := by simpa using (hh.mono hd'.2).rt z⁻¹
  have k := congrArg (z.R * ·) (hb' ht hs (hl.rt _) hh' z)
  dsimp only at k ⊢
  rw [W.mul_capAt z.R_pos.ne', W.mul_capAt z.R_pos.ne', ← comass_rt, rt_rt,
      inv_mul_cancel, rt_one] at k
  exact k

namespace KNet.Input
variable {N : KNet W G ι} (h : N.Input R)
variable {z : Z G} {δ : ℝ} {F : Profile G} (hf : T.GoodFocus F z L δ)

include h

include hf in
private lemma cap_win (P : ι → Profile G) :
    |W.cap (T.obj*N.obj) (N.win T L F P z) F.comass -
      F.mass * W.cap N.obj (N.kernel P z) (z.R * len L)| ≤
      2 * (δ * z.R * F.mass) * len N.mask + W.r T.obj * N.kFee := by
  rw [h.win_eq _ _ _ _ ht.toBasic hf.mask.le]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h.maskFee_le (W.r_nonneg _)))
  refine (hf.mask.inf hf.reg).cap_flag hf.mask inf_le_left h.mask (N.kernel_le ..)
    (by rw [hf.rank, sub_sub_cancel]) hf.comass_pos.le ?_ hf.objective hf.dev
    (mul_le_mul_of_nonneg_right hf.comass_le hf.mass_pos.le)
  exact le_antisymm (hf.mask.bundle.cap_le_iff.mpr fun _ hy l =>
    ht.nonpos hf.lsc hy (l.trans inf_le_right)) (hf.mask.bundle.cap_nonneg ..)

private lemma cap_diag_raw (P : ι → Profile G) (hl : W.Reg T.obj L)
    {e t : ℝ} (he : 0 ≤ e) (hc : - W.deg T.obj L ≤ e) (ht' : 0 ≤ t) :
    |W.cap (T.obj*N.obj) (N.diag T L P) t - t * len (N.diag T L P)| ≤
      e * len N.mask + W.r T.obj * N.kFee := by
  have l : len L ≤ W.r T.obj := len_mono hl.le
  have b := (hl.mul h.mask).bundle
  rw [abs_sub_le_iff]
  constructor
  · have ub := Coh.StarEst.left hl h.mask.toHost 0 0
    rw [add_zero, ht.neutral.cap_zero, mul_zero, zero_add] at ub
    have k := b.antitone_sub_cap (N.diag T L P) ht'
    simp only [zero_mul, sub_zero] at k
    refine k.trans ((b.cap_mono (N.diag_le ..) _).trans (ub.trans ?_))
    refine le_add_of_nonneg_of_le (mul_nonneg he N.mask.len_nonneg) ?_
    exact mul_le_mul_of_nonneg l (h.mask.cap_le_kFee.trans h.maskFee_le)
      L.len_nonneg h.kFee_nonneg
  · have cl (i : ι) := ht.clear_diag (h.input i) (P i)
    obtain ⟨reg, d⟩ := (hl.mul h.mask).deg_meets_loss (h.ar hl.bundle)
      (fun i => (cl i).reg.mul (h.side i).reg_full)
    rw [← N.diag_eq] at reg d
    replace d : _ ≤ W.r T.obj * N.sideFee := d.trans (by
      rw [sideFee, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_assoc, ← W.r_mul]
      exact (cl i).loss_mul (h.side i))
    rw [hl.deg_mul h.mask] at d
    rw [kFee]
    linear_combination d + reg.le_cap le_rfl t + mul_le_mul_of_nonneg_right hc N.mask.len_nonneg +
      mul_le_mul_of_nonneg l h.mask.neg_le_kFee L.len_nonneg h.mask.kFee_nonneg

include hf

private lemma cap_diag (P : ι → Profile G) :
    |W.cap (T.obj*N.obj) (N.diag T L P) F.comass -
      z.R * F.mass * len (N.diag T L P)| ≤
      (1+W.r T.obj) * (δ * z.R * F.mass) * len N.mask + W.r T.obj * N.kFee := by
  have he := mul_nonneg (mul_nonneg hf.thin.nonneg z.R_pos.le) hf.mass_pos.le
  have l := len_mono (N.diag_le T L P)
  rw [Cut.len_mul hf.mask.le h.mask.le] at l
  replace l : _ ≤ W.r T.obj * len N.mask :=
    l.trans (mul_le_mul_of_nonneg_right (len_mono hf.mask.le) N.mask.len_nonneg)
  refine (abs_sub_le _ (F.comass * len (N.diag T L P)) _).trans ?_
  rw [← sub_mul, abs_mul, abs_of_nonneg (N.diag T L P).len_nonneg]
  refine (add_le_add (h.cap_diag_raw ht P hf.mask he hf.cost hf.comass_pos.le)
    (mul_le_mul hf.comass_close l (N.diag T L P).len_nonneg he)).trans ?_
  exact le_of_eq (by ring)

private lemma win_le_diag (hr : ∀ i, Ready R T (P i) (Q i) δ) :
    W.cap (T.obj*N.obj) (N.win T L F P z) F.comass -
      W.cap (T.obj*N.obj) (N.diag T L Q) F.comass ≤ W.r T.obj * N.kFee := by
  let U i := T.rect (N.tape i) F ((P i).rt z)
  let D i := T.diag (N.tape i) (Q i)
  let s i := (W.η.ob (N.side i)).full
  let C i := (N.ar T i).comap ((U i ⊓ D i) * s i)
  have hv (i) : N.win T L F P z ≤ (N.ar T i).comap (U i * s i) := meets_le _ _ i
  have hu (i) : (U i ⊓ D i) * s i ≤ U i * s i := mul_le_mul_left inf_le_left _
  have le : meets (N.win T L F P z) C ≤ N.diag T L Q := by
    refine meets_mono (N.win_le ..) fun i => ?_
    exact Sheet.Arr.comap_mono _ (mul_le_mul_left inf_le_right _)
  have b := hf.mask.bundle
  refine (sub_le_sub_left ((b.mul h.mask.bundle).cap_mono le _) _).trans
    ((Coh.cap_meets_loss (h.ar b) hu hv _).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.sideFee_le (W.r_nonneg _))
  rw [sideFee, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have host : W.Host (T.obj*(N.tape i).obj) (U i) := by
    refine ⟨b.mul (h.tape i).neutral.bundle, ?_⟩
    rw [W.η.ob_mulT]
    exact sup_le (mul_le_full hf.reg.le le_rfl) (mul_le_full le_rfl ((h.tape i).ker_le _))
  refine (host.cap_mul_loss inf_le_left (h.side i).reg_full _).trans ?_
  have e : W.cap _ (U i ⊓ D i) _ = W.cap _ (U i) _ :=
    (hr i).cut hf.thin hf.lsc (h.input i)
  rw [e, sub_self, mul_zero, zero_add, W.r_mul, mul_assoc]

private lemma compare (hr : ∀ i, Ready R T (P i) (Q i) δ) {ε : ℝ}
    (he : (3 + W.r T.obj) * δ ≤ ε) :
    let E := ε * len N.mask + (3 * W.r T.obj / F.mass) * (N.kFee / z.R)
    W.capAt z.R N.obj (N.kernel P z) (len L) ≤ len (N.diag T L Q) + E ∧
    len (N.diag T L P) ≤ W.capAt z.R N.obj (N.kernel Q z) (len L) + E := by
  have pos := mul_pos hf.mass_pos z.R_pos
  have err := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right he N.mask.len_nonneg) pos.le
  have eq : (F.mass * z.R) * ((3 * W.r T.obj / F.mass) * (N.kFee / z.R)) =
      3 * W.r T.obj * N.kFee := by
    rw [div_mul_div_comm, mul_div_cancel₀ _ pos.ne']
  dsimp only
  constructor
  · apply le_of_mul_le_mul_left _ pos
    rw [mul_add, mul_add, eq, mul_assoc F.mass, W.mul_capAt z.R_pos.ne']
    linear_combination (abs_sub_le_iff.mp (h.cap_win ht hf P)).2 +
      h.win_le_diag ht hf hr + (abs_sub_le_iff.mp (h.cap_diag ht hf Q)).1 + err
  · apply le_of_mul_le_mul_left _ pos
    rw [mul_add, mul_add, eq, mul_assoc F.mass _ (W.capAt ..), W.mul_capAt z.R_pos.ne']
    have l := N.diag_le_win T L F P z fun i => (hr i).le hf.thin _
    linear_combination (abs_sub_le_iff.mp (h.cap_diag ht hf P)).2 +
      (hf.mask.bundle.mul h.mask.bundle).cap_mono l F.comass +
      (abs_sub_le_iff.mp (h.cap_win ht hf Q)).1 + err +
      mul_nonneg (W.r_nonneg T.obj) h.kFee_nonneg

end KNet.Input

public theorem Kernel.Normal.compare {l : Filter (Z G)}
    (hf : T.Focuses L l)
    (hP : ∀ i, (P i).Lsc) (hQ : ∀ i, (Q i).Lsc) (hpq : ∀ i, Q i ≪ₚ P i)
    {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ z in l, ∀ {N : KNet W G ι}, N.Input R →
      let E := ε * len N.mask + A * (N.kFee / z.R)
      W.capAt z.R N.obj (N.kernel P z) (len L) ≤ len (N.diag T L Q) + E ∧
      len (N.diag T L P) ≤ W.capAt z.R N.obj (N.kernel Q z) (len L) + E := by
  rcases L.len_nonneg.eq_or_lt with e | e
  · refine ⟨1, zero_le_one, Eventually.of_forall fun z N h => ?_⟩
    have eq (P) : len (N.diag T L P) = 0 := by
      rw [Cut.len_eq_zero, ← le_bot_iff]
      refine (N.diag_le ..).trans ?_
      rw [Cut.len_eq_zero.mp e.symm, bot_mul_cut]
    simp only [eq, zero_add, one_mul, ← e, Coh.capAt, mul_zero]
    have b := h.mask.bundle
    have nn := mul_nonneg he.le N.mask.len_nonneg
    exact ⟨le_add_of_nonneg_of_le nn (div_le_div_of_nonneg_right
        ((b.cap_mono (N.kernel_le ..) _).trans (h.mask.cap_le_kFee.trans h.maskFee_le))
        z.R_pos.le),
      add_nonneg (div_nonneg (b.cap_nonneg ..) z.R_pos.le)
        (add_nonneg nn (div_nonneg h.kFee_nonneg z.R_pos.le))⟩
  · have hr : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, Ready R T (P i) (Q i) δ :=
      eventually_all.mpr fun i => eventually_ready ht (hP i) (hQ i) (hpq i)
    have nw := W.r_nonneg T.obj
    have nw' : 0 < 3 + W.r T.obj := by positivity
    obtain ⟨δ, hr, hd, he'⟩ := (hr.and (Ioc_mem_nhdsGT (div_pos he nw'))).exists
    obtain ⟨m, hm, h⟩ := hf e δ hd
    refine ⟨3 * W.r T.obj / m, by positivity, ?_⟩
    filter_upwards [h] with z hz N hN
    obtain ⟨F, hF, rfl⟩ := hz
    exact hN.compare ht hF hr ((le_div_iff₀' nw').mp he')

end OAI.NumberTheory.BSD.RADCOM
