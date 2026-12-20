module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Shadow

/-!
# Perturbation of scalar energies and optimizers

Includes discrete charges, and scalar shifts (`d.shift`).
Positive charges preserve finiteness or infinitude of energy. Charging
moves the shadow optimizer by at most the size of the perturbation;
in fact comparing two charge lists similarly uses distance. In particular
the prox `fun x => (d.charge x 1).opt` is Lipschitz (even without closedness).
There is also a one-sided finite-difference bound, or more precisely
a score gap after charging, obtained by approaching energy on one side.
We give two-sided energy estimates for a single charge; see
`EFin.s_charge_lower`, `EFin.s_charge_upper`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

variable {L : Type*} [RankLat L] {d e : Deg L ℝ}

lemma EFin.compare_opt (h : d.EFin) (k : e.EFin)
    (hr : ∀ ⦃x⦄, d.FinReg x → e.FinReg x)
    {g : F L → ℝ} (hg : Continuous g)
    (hle : ∀ x, d.FinReg x → d.fd x + g x ≤ e.fd x) :
    d.s + g d.opt + dist e.opt d.opt ^ 2 / 2 ≤ e.s := by
  obtain ⟨x,hx,ht⟩ := h.exists_seq
  have hm := h.tendsto_opt (.of_forall fun n => h.adm (hx n)) ht
  refine le_of_tendsto ((ht.add ((hg.tendsto _).comp hm)).add
    (((tendsto_const_nhds.dist hm).pow 2).div_const 2)) (.of_forall fun n => ?_)
  have hh := k.gap (k.adm (hr (hx n)))
  change d.obj (x n) + g (x n) + _ ≤ _
  rw [obj] at hh ⊢
  linarith only [hh, hle _ (hx n)]

lemma EFin.dist_opt_le_of_slope (h : d.EFin) (k : e.EFin)
    (hr : ∀ x, d.FinReg x ↔ e.FinReg x)
    {C : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ x y, d.FinReg x → e.FinReg y →
      d.fd x + e.fd y - e.fd x - d.fd y ≤ C * dist x y) :
    dist d.opt e.opt ≤ C := by
  obtain ⟨x,hx,ht⟩ := h.exists_seq
  obtain ⟨y,hy,ht'⟩ := k.exists_seq
  have hm := h.tendsto_opt (.of_forall fun n => h.adm (hx n)) ht
  have hm' := k.tendsto_opt (.of_forall fun n => k.adm (hy n)) ht'
  have ha :
      d.s + e.s + dist d.opt e.opt ^ 2 / 2 + dist e.opt d.opt ^ 2 / 2 ≤
      C * dist d.opt e.opt + (d.s + e.s) := by
    refine le_of_tendsto_of_tendsto'
      (((ht.add ht').add (((tendsto_const_nhds.dist hm').pow 2).div_const 2)).add
        (((tendsto_const_nhds.dist hm).pow 2).div_const 2))
      (((hm.dist hm').const_mul C).add_const _) (fun n => ?_)
    have hh := k.gap (k.adm ((hr _).mp (hx n)))
    have hh' := h.gap (h.adm ((hr _).mpr (hy n)))
    simp only [obj] at hh hh' ⊢
    linarith only [hh, hh', hlip _ _ (hx n) (hy n)]
  rw [dist_comm e.opt] at ha
  by_contra! hne
  linarith only [ha, mul_lt_mul_of_pos_right hne (lt_of_le_of_lt hC hne)]

lemma EFin.sigma_compare (h : d.EFin) (k : e.EFin)
    (hr : ∀ ⦃x⦄, d.FinReg x → e.FinReg x)
    {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ x, d.FinReg x → d.fd x ≤ e.fd x + C * size x) :
    d.sigma ≤ e.sigma + C := by
  refine (h.sigma_le_iff (add_nonneg e.sigma_nonneg hC)).mpr (fun x hx => ?_)
  rw [add_mul]
  exact (hle _ hx).trans (add_le_add (k.fd_le (k.adm (hr hx))) le_rfl)

section Charges

variable {ι : Type*} [Fintype ι]

lemma EBase.growth_charges_iff (h : d.EBase) (f : ι → F L) (a : ι → ℝ) :
    (d.charges f a).Growth ↔ d.Growth := by
  let c := ∑ i, ‖a i‖ * size (f i)
  have err (x) (hx : d.FinReg x) :
      |(d.charges f a).fd x - d.fd x| ≤ c * size x := by
    rw [← Real.dist_eq]
    exact (h.adm hx).dist_fd_charge_sum_le ..
  rw [real_growth_iff, real_growth_iff]
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b + c, fun x hx => ?_⟩
    linarith only [hb x hx, (abs_le.mp (err x hx)).1]
  · rintro ⟨b,hb⟩
    refine ⟨b + c, fun x hx => ?_⟩
    linarith only [hb x hx, (abs_le.mp (err x hx)).2]

variable {a b : ι → ℝ}

lemma EBase.small_charges_iff (h : d.EBase) (f : ι → F L) (ha : ∀ i, 0 ≤ a i) :
    (d.charges f a).Small ↔ d.Small := by
  rw [(h.charges _ ha).small_iff, h.small_iff, h.growth_charges_iff]

lemma EBase.small_charge_iff (h : d.EBase) (x : F L) {r : ℝ} (hr : 0 ≤ r) :
    (d.charge x r).Small ↔ d.Small := by
  rw [charge_eq_charges, h.small_charges_iff _ (fun _ => hr)]

lemma EFin.charges (h : d.EFin) (f : ι → F L) (ha : ∀ i, 0 ≤ a i) :
    (d.charges f a).EFin :=
  ⟨h.toEBase.charges _ ha, (h.small_charges_iff f ha).mpr h.small⟩

lemma EFin.charge (h : d.EFin) (x : F L) {r : ℝ} (hr : 0 ≤ r) : (d.charge x r).EFin :=
  ⟨h.toEBase.charge x hr, (h.small_charge_iff x hr).mpr h.small⟩

lemma EGood.charges (h : d.EGood) (f : ι → F L) (ha : ∀ i, 0 ≤ a i) :
    (d.charges f a).EGood :=
  ⟨h.toEFin.charges _ ha, h.closed.charges ..⟩

lemma EGood.charge (h : d.EGood) (x : F L) {r : ℝ} (hr : 0 ≤ r) :
    (d.charge x r).EGood :=
  ⟨h.toEFin.charge x hr, h.closed.charge ..⟩

namespace EFin

variable (h : d.EFin)
include h

lemma dist_opt_charges_le (f g : ι → F L) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    dist (d.charges f a).opt (d.charges g b).opt
      ≤ ∑ i, dist (dil (a i) (f i)) (dil (b i) (g i)) := by
  refine (h.charges f ha).dist_opt_le_of_slope (h.charges g hb) (fun _ => .rfl)
    (Finset.sum_nonneg (fun _ _ => dist_nonneg)) (fun x y hx hy => ?_)
  have hx' := h.adm hx
  have hy' := h.adm hy
  simp only [hx'.fd_charges, hy'.fd_charges, smul_eq_mul, Finset.sum_mul]
  have hs :
      ∑ i, (pair (f i) x * a i + pair (g i) y * b i -
        pair (g i) x * b i - pair (f i) y * a i)
        ≤ ∑ i, dist (dil (a i) (f i)) (dil (b i) (g i)) * dist x y := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    exact le_trans (le_of_eq (by
      rw [pair_dil_left (ha i), pair_dil_left (hb i), pair_dil_left (hb i),
        pair_dil_left (ha i)]
      ring)) (four_point (dil (a i) (f i)) (dil (b i) (g i)) x y)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hs
  linarith only [hs]

lemma dist_opt_charge_le (x y : F L) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    dist (d.charge x r).opt (d.charge y t).opt ≤ dist (dil r x) (dil t y) := by
  simp only [charge_eq_charges]
  simpa using (h.dist_opt_charges_le (fun _ : Unit => x) (fun _ => y)
    (fun _ => hr) (fun _ => ht))

lemma dist_prox_le (x y : F L) :
    dist (d.charge x 1).opt (d.charge y 1).opt ≤ dist x y := by
  simpa using h.dist_opt_charge_le x y zero_le_one zero_le_one

lemma sigma_charges_le (f : ι → F L) (ha : ∀ i, 0 ≤ a i) :
    (d.charges f a).sigma ≤ d.sigma + ∑ i, a i * size (f i) := by
  refine (h.charges f ha).sigma_compare h (fun _ => id)
    (Finset.sum_nonneg (fun i _ => mul_nonneg (ha i) (size_nonneg _))) (fun x hx => ?_)
  rw [(h.adm hx).fd_charges, Finset.sum_mul]
  refine add_le_add le_rfl (Finset.sum_le_sum (fun i _ => ?_))
  rw [smul_eq_mul, mul_comm _ (a i), mul_assoc]
  exact mul_le_mul_of_nonneg_left (pair_le ..) (ha i)

lemma sigma_charge_le (x : F L) {r : ℝ} (hr : 0 ≤ r) :
    (d.charge x r).sigma ≤ d.sigma + r * size x := by
  rw [charge_eq_charges]
  simpa using h.sigma_charges_le (fun _ : Unit => x) (fun _ => hr)

lemma s_eq_size : d.s = size d.opt ^ 2 / 2 := by
  rw [h.size_sq_opt]
  ring

variable {J : Type*} {l : Filter J} {f : ι → F L} {g : J → ι → F L} {b : J → ι → ℝ}

lemma tendsto_opt_charges
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ᶠ j in l, ∀ i, 0 ≤ b j i)
    (hg : ∀ i, Tendsto (fun j => g j i) l (𝓝 (f i)))
    (ht : ∀ i, Tendsto (fun j => b j i) l (𝓝 (a i))) :
    Tendsto (fun j => (d.charges (g j) (b j)).opt) l (𝓝 (d.charges f a).opt) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (hb.mono (fun j hj => h.dist_opt_charges_le (g j) f hj ha)) ?_
  have hlim := tendsto_finsetSum Finset.univ (fun i _ =>
    (((ht i).dil (hg i)).dist (tendsto_const_nhds (x := dil (a i) (f i)))))
  simpa using hlim

lemma tendsto_s_charges
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ᶠ j in l, ∀ i, 0 ≤ b j i)
    (hg : ∀ i, Tendsto (fun j => g j i) l (𝓝 (f i)))
    (ht : ∀ i, Tendsto (fun j => b j i) l (𝓝 (a i))) :
    Tendsto (fun j => (d.charges (g j) (b j)).s) l (𝓝 (d.charges f a).s) := by
  rw [(h.charges f ha).s_eq_size]
  exact (((h.tendsto_opt_charges ha hb hg ht).size.pow 2).div_const 2).congr'
    (hb.mono (fun j hj => (h.charges _ hj).s_eq_size.symm))

lemma s_charges_gap (f : ι → F L) (ha : ∀ i, 0 ≤ a i) :
    d.s + (∑ i, pair (f i) d.opt * a i) + dist (d.charges f a).opt d.opt ^ 2 / 2
      ≤ (d.charges f a).s :=
  h.compare_opt (h.charges f ha) (fun _ => id)
    (g := fun x => ∑ i, pair (f i) x * a i)
    (by fun_prop) (fun _ hx => (h.adm hx).fd_charges f a |>.ge)

/-- Upper bound by the affine prediction at `opt` plus a quadratic term. -/
lemma s_charge_upper (u : F L) {r : ℝ} (hr : 0 ≤ r) :
    (d.charge u r).s ≤ d.s + r * pair d.opt u + (r * size u)^2 / 2 := by
  let w := cadd d.opt (dil r u)
  have hw (x) (hx : (d.charge u r).FinReg x) :
      (d.charge u r).fd x ≤ size w * size x := by
    rw [(h.adm hx).fd_charge, smul_eq_mul, mul_comm, ← pair_dil_left hr]
    exact (add_le_add (h.support (h.adm hx)) le_rfl).trans
      ((pair_cadd ..).trans (pair_le ..))
  have ha := energy_le_of_growth hw
  rw [← (h.charge _ hr).coe_s, EReal.coe_le_coe_iff] at ha
  refine ha.trans_eq ?_
  dsimp [w]
  rw [size_sq_cadd, size_dil hr, pair_dil_right hr, h.size_sq_opt]
  ring

/-- Lower bound using the coefficient cost in place of the affine derivative. -/
lemma s_charge_lower {u : F L} (hu : d.FinReg u) {r : ℝ} (hr : 0 ≤ r) :
    d.s + r * d.fd u + (r * size u)^2 / 2 ≤ (d.charge u r).s := by
  rw [← le_sub_iff_add_le, ← le_sub_iff_add_le, h.s_le_iff]
  intro x hx
  have hy := h.finReg_cadd hx (hu.dil r)
  have ha := (h.charge u hr).obj_le_fin hy
  rw [obj, (h.adm hy).fd_charge, smul_eq_mul, mul_comm _ r, ← pair_dil_left hr,
    OAI.NumberTheory.HeckeWeil.AR.pair_comm (dil r u), pair_cadd_right, size_sq_cadd, size_dil hr] at ha
  have hf := h.le_fd_cadd hx (hu.dil r)
  rw [h.fd_dil hr, smul_eq_mul] at hf
  rw [obj]
  linarith only [ha, hf]

end EFin
end Charges

section Shift

lemma shift_eq_charge (d : Deg L ℝ) (t : ℝ) :
    d.shift t = d.charge (anchor t) 1 := by
  unfold Deg.shift Deg.charge
  simp only [pair_anchor_left, len_indic, smul_eq_mul, mul_one]

@[simp] lemma finReg_shift (t : ℝ) (x : F L) : (d.shift t).FinReg x ↔ d.FinReg x := .rfl

@[simp] lemma adm_shift (t : ℝ) (x : F L) : (d.shift t).Adm x ↔ d.Adm x := by
  rw [shift_eq_charge, adm_charge]

lemma Adm.shift_fd {x : F L} (hx : d.Adm x) (t : ℝ) :
    (d.shift t).fd x = d.fd x + t * len x := by
  rw [shift_eq_charge, hx.fd_charge, pair_anchor_left, smul_eq_mul, mul_one]

lemma EClosed.shift (h : d.EClosed) (t : ℝ) : (d.shift t).EClosed := by
  rw [shift_eq_charge]
  exact h.charge ..

lemma EBase.shift (h : d.EBase) (t : ℝ) : (d.shift t).EBase := by
  rw [shift_eq_charge]
  exact h.charge _ zero_le_one

lemma EFin.shift (h : d.EFin) (t : ℝ) : (d.shift t).EFin := by
  rw [shift_eq_charge]
  exact h.charge _ zero_le_one

lemma EGood.shift (h : d.EGood) (t : ℝ) : (d.shift t).EGood := by
  rw [shift_eq_charge]
  exact h.charge _ zero_le_one

lemma EBase.small_shift_iff (h : d.EBase) (t : ℝ) :
    (d.shift t).Small ↔ d.Small := by
  rw [shift_eq_charge, h.small_charge_iff _ zero_le_one]

lemma EBase.obj_shift (h : d.EBase) {x : F L} (hx : d.Adm x) (t : ℝ) :
    (d.shift t).obj (OAI.NumberTheory.HeckeWeil.AR.shift x t) =
      d.obj x + (t * d.deg ⊤ + total L * t ^ 2 / 2) := by
  rw [obj, obj, (h.adm_shift hx _).shift_fd, h.fd_shift hx, smul_eq_mul, len_shift,
    size_sq_shift, rate_F]
  ring

lemma EFin.s_shift (h : d.EFin) (t : ℝ) :
    (d.shift t).s = d.s + t * d.deg ⊤ + total L * t ^ 2 / 2 := by
  have hl := h.s_charge_lower (h.finReg_anchor t) zero_le_one
  have hu := h.s_charge_upper (anchor t) zero_le_one
  rw [h.fd_anchor, smul_eq_mul, one_mul, one_mul, size_sq_anchor, rate_F] at hl
  rw [pair_anchor, h.len_opt, one_mul, one_mul, size_sq_anchor, rate_F] at hu
  rw [shift_eq_charge]
  exact hu.antisymm hl

lemma EFin.opt_shift (h : d.EFin) (t : ℝ) :
    (d.shift t).opt = OAI.NumberTheory.HeckeWeil.AR.shift d.opt t := by
  refine (h.shift t).opt_eq_of_support ?_ ?_
  · refine le_of_sq_le_sq ?_ (sigma_nonneg _)
    rw [size_sq_shift, h.size_sq_opt, h.len_opt, rate_F, (h.shift t).sigma_sq, h.s_shift]
    exact le_of_eq (by ring)
  · intro x hx
    rw [(h.adm hx).shift_fd, pair_shift_left]
    exact add_le_add (h.support (h.adm hx)) le_rfl

lemma EBase.energy_shift (h : d.EBase) (t : ℝ) :
    (d.shift t).energy = d.energy + ((t * d.deg ⊤ + total L * t ^ 2 / 2 : ℝ) : EReal) := by
  by_cases hs : d.Small
  · have hf : d.EFin := ⟨h, hs⟩
    rw [← (hf.shift t).coe_s, ← hf.coe_s, ← EReal.coe_add, hf.s_shift, add_assoc]
  · have hs' := (h.small_shift_iff t).not.mpr hs
    rw [Small, not_ne_iff] at hs hs'
    rw [hs', hs, EReal.top_add_coe]

end Shift

end OAI.NumberTheory.BSD.RADCOM.Deg
