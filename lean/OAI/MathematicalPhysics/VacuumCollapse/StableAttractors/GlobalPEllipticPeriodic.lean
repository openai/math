module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Elliptic.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntFieldDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusRoll
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusBridge
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsFields
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Auer
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCutoff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Set MeasureTheory Filter
open scoped ContDiff Topology

section
namespace Global.Elliptic

/-!
# Periodic elliptic toolkit

Shared by `Local` (interior estimates) and the closed-background construction.
* `sh_gain`, `sh_exists`: shifted Laplacian on periodic fields.
* `dual_repr`: representing functionals bounded at negative order.
* Helpers for `WTest`: cutoff and periodicization.

## Inverting the shifted Laplacian

Use periodic smooth or high Sobolev fields for existence. The gain estimate
applies to any real index (given a C² solution to start with).
-/

open Torus

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m s r : ℝ}

/-- Shifted Laplacian. -/
@[expose]
def sh (m : ℝ) (u : X 3 → E) : X 3 → E :=
  fun x => m • u x - lap u x

private theorem sh_clm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) {u : X 3 → E} (hc : ContDiff ℝ 2 u) (m : ℝ) :
    (fun x => A (sh m u x)) = sh m (fun x => A (u x)) := by
  ext x
  rw [sh, sh, lap, lap, map_sub, map_smul, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (pds_clm A [i, i] hc.contDiffAt).symm

private theorem ct2 {u : X 3 → E} (hc : ContDiff ℝ 2 u) (i : Fin 3) :
    Continuous (pd i (pd i u)) :=
  continuous_iff_continuousAt.mpr fun _ =>
    (CAt.pds (k := 2) (l := 0) hc.contDiffAt [i, i] (by simp)).continuousAt

private def w (m : ℝ) (k : Z 3) : ℝ := (m - 1) + wt k ^ 2

private theorem mw (m : ℝ) (k : Z 3) : m ≤ w m k := by
  have h : 1 ≤ wt k ^ 2 := one_le_pow₀ (one_le_wt k)
  unfold w
  linarith

private theorem wp (hm : 1 ≤ m) (k : Z 3) : 0 < w m k :=
  one_pos.trans_le (hm.trans (mw m k))

private theorem fc_sh {u : X 3 → ℂ} (hp : Per u) (hc : ContDiff ℝ 2 u)
    (m : ℝ) (k : Z 3) :
    fc (sh m u) k = w m k * fc u k := by
  have hpd (i) : fc (pd i (pd i u)) k =
      -(↑(k i) * ↑(k i) * fc u k) := by
    change fc (pds [i, i] u) k = _
    rw [fc_pds hp [i, i] hc]
    change Complex.I * _ * (Complex.I * _ * fc u k) = _
    linear_combination (↑(k i) * ↑(k i) * fc u k) * Complex.I_mul_I
  have hi i := integrable_μ (ct2 hc i)
  unfold sh lap
  have hmu : Continuous (fun x => m • u x) := hc.continuous.const_smul m
  rw [fc_sub (integrable_μ hmu)
      (integrable_finsetSum _ fun i _ => hi i),
    fc_smul, fc_sum _ (fun i _ => hi i), Pi.sub_apply, Pi.smul_apply, Finset.sum_apply]
  have he : w m k = m + lat k ⬝ᵥ lat k := by
    have h : 0 ≤ lat k ⬝ᵥ lat k := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    rw [w, wt, br, brR, Real.sq_sqrt (add_nonneg (sq_nonneg _) h)]
    ring
  simp only [hpd, Finset.sum_neg_distrib, ← Finset.sum_mul, sub_neg_eq_add,
    Complex.real_smul, he, dotProduct, lat, Complex.ofReal_add, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_intCast, add_mul]

private theorem fcr_sh {u : X 3 → ℝ} (hp : Per u) (hc : ContDiff ℝ 2 u)
    (m : ℝ) (k : Z 3) :
    fcr (sh m u) k = w m k * fcr u k := by
  let L := Complex.ofRealCLM
  change fc (fun x => L (sh m u x)) k = _
  rw [sh_clm L hc]
  exact fc_sh (hp.comp L) (L.contDiff.comp hc) m k

private theorem gain {u f : D 3} (hm : 1 ≤ m)
    (hb : (tor 3).Bd s f r) (he : ∀ k, f k = w m k * u k) :
    (tor 3).Bd (s+2) u r ∧ (tor 3).Bd s u (m⁻¹ * r) := by
  have hp := one_pos.trans_le hm
  have hn k : ‖f k‖ = w m k * ‖u k‖ := by
    rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg (wp hm k).le]
  constructor
  · rw [← one_mul r]
    refine hb.tor_shift zero_le_one fun k => ?_
    have hw := one_pos.trans_le (one_le_wt k)
    rw [one_mul, sub_add_cancel_left, Real.rpow_neg hw.le, Real.rpow_two,
      le_inv_mul_iff₀ (sq_pos_of_pos hw), hn]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sub_nonneg.mpr hm)) (norm_nonneg _)
  · refine hb.tor_shift (inv_nonneg.mpr hp.le) fun k => ?_
    rw [sub_self, Real.rpow_zero, mul_one, le_inv_mul_iff₀ hp, hn]
    exact mul_le_mul_of_nonneg_right (mw m k) (norm_nonneg _)

variable {u : X 3 → E}

/-- Gain two derivatives, uniformly in shift `m ≥ 1`; or gain `m⁻¹` at no loss. -/
theorem sh_gain (hm : 1 ≤ m) (hp : Per u) (hc : ContDiff ℝ 2 u)
    (hb : Bd s (sh m u) r) :
    Bd (s+2) u r ∧ Bd s u (m⁻¹ * r) := by
  have h (L : E →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) :=
    gain hm (hb.proj_unit hL) (u := fcr (fun x => L (u x))) fun k => by
      rw [sh_clm L hc]; exact fcr_sh (hp.comp L) (L.contDiff.comp hc) m k
  exact ⟨bd_of_proj hp hc.continuous fun L hL => (h L hL).1,
    bd_of_proj hp hc.continuous fun L hL => (h L hL).2⟩

private theorem syn_has {v : D 3} (hs : 3 / 2 < s)
    (hv : (tor 3).Has s v) (hr : conjD v = v) :
    Has s (synr v) ∧ fcr (synr v) = v := by
  have h := hv.tor_summable (by simpa using hs)
  have he : fcr (synr v) = v := by
    unfold fcr
    simp only [ofReal_synr hr, fc_syn h]
  exact ⟨HScale.Has.torus_real (by rw [he]; exact hv) ((per_syn v).comp Complex.re)
    (Complex.continuous_re.comp (continuous_syn h)), he⟩

private theorem inj_fcr {f g : X 3 → ℝ}
    (pf : Per f) (cf : Continuous f) (pg : Per g) (cg : Continuous g)
    (h : fcr f = fcr g) : f = g :=
  funext fun x => Complex.ofReal_injective <| congrFun
    (eq_of_fc_eq (pf.comp Complex.ofReal) (Complex.continuous_ofReal.comp cf)
      (pg.comp Complex.ofReal) (Complex.continuous_ofReal.comp cg) h) x

private theorem ex_sc {f : X 3 → ℝ}
    (hm : 1 ≤ m) (hs : 3 / 2 < s) (hf : Has s f) :
    ∃ u, Has (s+2) u ∧ sh m u = f := by
  let v (k : Z 3) := fcr f k / w m k
  have he k : fcr f k = w m k * v k :=
    (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (wp hm k).ne')).symm
  have hr : conjD v = v := by
    ext k : 1
    unfold conjD v
    rw [map_div₀, Complex.conj_ofReal, w, wt_neg]
    exact congrArg (· / _) (congrFun (conjD_fcr f) k)
  obtain ⟨hv, hev⟩ := syn_has (by linarith only [hs])
    (gain hm hf.fcr.bd he).1.has hr
  have hc : ContDiff ℝ 2 (synr v) := hv.contDiff (k := 2) (by push_cast; linarith only [hs])
  refine ⟨_, hv, inj_fcr ?_ ?_ hf.per hf.cont ?_⟩
  · intro x k
    simp only [sh, lap, hv.per x k, fun i => ((hv.per.pd i).pd i) x k]
  · exact (hv.cont.const_smul m).sub (continuous_finsetSum _ fun i _ => ct2 hc i)
  · ext k : 1; rw [fcr_sh hv.per hc, hev, ← he]

variable [FiniteDimensional ℝ E]

/-- Solvability above the embedding threshold. -/
theorem sh_exists (hm : 1 ≤ m) (hs : 3 / 2 < s) {f : X 3 → E} (hf : Has s f) :
    ∃ v, Has (s+2) v ∧ sh m v = f := by
  choose u hu he using fun i => ex_sc hm hs (hf.clm (Auer.proj E i))
  have hv := has_sum fun i (_ : i ∈ Finset.univ) => (hu i).clm (Auer.incl E i)
  refine ⟨_, hv, funext fun x => Auer.ext fun i => ?_⟩
  have hc := hv.contDiff (k := 2) (by push_cast; linarith only [hs])
  refine (congrFun (sh_clm (Auer.proj E i) hc m) x).trans ?_
  simp only [Finset.sum_apply]
  simp_rw [show ∀ y, _ from fun y => Auer.proj_sum E i (fun j => u j y)]
  exact congrFun (he i) x

theorem sh_exists_smooth (hm : 1 ≤ m) {f : X 3 → E}
    (pf : Per f) (cf : ContDiff ℝ ∞ f) :
    ∃ v, Per v ∧ ContDiff ℝ ∞ v ∧ sh m v = f := by
  obtain ⟨v, hv, he⟩ := sh_exists hm (s := 2) (by norm_num) (has_of_smooth _ pf cf)
  refine ⟨_, hv.per, contDiff_infty.2 (fun k => ?_), he⟩
  have h : Has k (sh m v) := he.symm ▸ has_of_smooth k pf cf
  exact (sh_gain hm hv.per (hv.contDiff (k := 2) (by norm_num)) h.bd).1.has.contDiff
    (k := k) (by push_cast; linarith only)

/-! ## Regular representatives from duality -/

private theorem dual_sc (hs : 2 ≤ s) (hr : 0 ≤ r) (L : (X 3 → ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ f, Has s f → |L f| ≤ r * hnorm (-8) f) :
    ∃ v, Bd 8 v r ∧ ∀ f, Has s f → L f = ∫ x, f x * v x ∂μ 3 := by
  have hs' : 3/2 < s := by linarith only [hs]
  have h8 : -8 ≤ s := by linarith only [hs]
  have hsum {v} (hv : (tor 3).Has s v) := hv.tor_summable (by simpa using hs')
  obtain ⟨v, hv, hvr, he⟩ := dual_real (t := s) (s := -8) (fun u => L (synr u)) h8 hr
    (fun u v hu _ hv _ => by
      rw [← map_add]
      unfold synr
      rw [syn_add (hsum hu) (hsum hv)]
      rfl)
    (fun c u _ _ => by
      have hev : synr (c • u) = c • synr u := by
        ext x
        simp [synr, syn_smul]
      rw [hev, map_smul, smul_eq_mul])
    (fun u hu hr => by
      obtain ⟨hv, hev⟩ := syn_has hs' hu hr
      have q := h _ hv
      rw [(hv.lower h8).hnorm_real, hev] at q
      exact q)
  rw [neg_neg] at hv
  obtain ⟨hv', hev⟩ := syn_has (by norm_num) hv.has hvr
  refine ⟨synr v, HScale.Bd.torus_real (by rw [hev]; exact hv) hv'.per hv'.cont, ?_⟩

  intro f hf
  obtain ⟨hf', hef⟩ := syn_has hs' hf.fcr (conjD_fcr f)
  have q := he _ hf.fcr (conjD_fcr f)
  rw [inj_fcr hf'.per hf'.cont hf.per hf.cont hef] at q
  unfold fcr at q
  have hc : Continuous (fun x => (f x : ℂ)) := Complex.continuous_ofReal.comp hf.cont
  rw [pair_fc (integrable_μ hc)
    (hv.has.tor_summable (by norm_num))] at q
  simp only [← ofReal_synr hvr, ← Complex.ofReal_mul, integral_complex_ofReal,
    Complex.ofReal_re] at q
  exact q

/-- If an Hˢ functional satisfies an H⁻⁸ estimate, represent by an H⁸ density. -/
theorem dual_repr (hs : 2 ≤ s) (hr : 0 ≤ r) (L : (X 3 → E) →ₗ[ℝ] ℝ)
    (h : ∀ f, Has s f → |L f| ≤ r * hnorm (-8) f) :
    ∃ v : X 3 → E →L[ℝ] ℝ, Bd 8 v (Module.finrank ℝ E * r) ∧
      ∀ f, Has s f → L f = ∫ x, v x (f x) ∂μ 3 := by
  let T i := L.comp ((Auer.incl E i).toLinearMap.compLeft _)
  have hh i f (hf : Has s f) : |T i f| ≤ r * hnorm (-8) f := by
    refine (h _ (hf.clm (Auer.incl E i))).trans (mul_le_mul_of_nonneg_left ?_ hr)
    exact ((hf.lower (by linarith only [hs] : -8 ≤ s)).bd.clm (Auer.incl E i)).le.trans
      (mul_le_of_le_one_left (hnorm_nonneg ..) (Auer.incl_le ..))
  choose u hu he using fun i => dual_sc hs hr (T i) (hh i)
  have hb i : Bd 8 (fun x => u i x • Auer.proj E i) r := by
    refine ((hu i).clm (ContinuousLinearMap.toSpanSingleton ℝ (Auer.proj E i))).mono ?_
    rw [ContinuousLinearMap.norm_toSpanSingleton]
    exact mul_le_of_le_one_left hr (Auer.proj_le ..)

  refine ⟨_, (bd_sum (S := Finset.univ) fun i _ => hb i).mono (by simp), ?_⟩
  intro f hf
  have hi i := hf.clm (Auer.proj E i)
  simp only [Finset.sum_apply, sum_apply, smul_apply,
    smul_eq_mul, mul_comm (u _ _)]
  conv_lhs => rw [← Auer.sum_fun f, map_sum]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => he i _ (hi i)
  · exact fun i _ => integrable_μ ((hi i).cont.mul (hu i).has.cont)

end Global.Elliptic
end

/-! ## Cutoff and periodicization -/

section

open Torus Gauge

variable {d : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U V : Set (X d)} {χ : X d → ℝ} {n : ℕ} {r : ℋ ℝ}

namespace Global.Elliptic

lemma support_pd (f : X d → E) (i : Fin d) : tsupport (pd i f) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ _

lemma supp_compact {E : Type} [Zero E] {f : X d → E} (hb : Bornology.IsBounded V)
    (h : tsupport f ⊆ V) : HasCompactSupport f :=
  Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_tsupport _, hb.subset h⟩

omit [NormedSpace ℝ E] in
lemma roll_eq {f : X d → E} {c : X d} (hs : tsupport f ⊆ V)
    (hl : V ⊆ Metric.ball c 1) : EqOn (roll f) f V := by
  have hs' : V ⊆ Metric.ball c Real.pi :=
    hl.trans (Metric.ball_subset_ball (one_le_two.trans Real.two_le_pi))
  exact (roll_eqOn_ball ((subset_tsupport f).trans (hs.trans hs'))).mono hs'

end Global.Elliptic

namespace WTest

open Global.Elliptic

lemma exists_cutoff {K : Set (X d)} (hK : IsCompact K) (hs : K ⊆ interior V) :
    ∃ χ, WTest V χ ∧ ∀ x ∈ K, χ =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨χ, h, hc, ht, he, -⟩ := cutoff_compact hK isOpen_interior hs
  exact ⟨χ, ⟨h, hc, ht⟩, he⟩

lemma exists_cutoff_open {K : Set (X d)} (hK : IsCompact K) (hV : IsOpen V) (hs : K ⊆ V) :
    ∃ χ, WTest V χ ∧ ∀ x ∈ K, χ =ᶠ[𝓝 x] fun _ => 1 :=
  exists_cutoff hK (hs.trans hV.interior_eq.symm.subset)

lemma weaken (h : WTest U χ) (hs : U ⊆ V) : WTest V χ :=
  { h with supp := h.supp.trans (interior_mono hs) }

lemma support_sub (h : WTest V χ) : tsupport χ ⊆ V :=
  h.supp.trans interior_subset

lemma cd_nat (h : WTest V χ) (n : ℕ) : ContDiff ℝ n χ :=
  contDiff_infty.1 h.smooth n

lemma support_smul (h : WTest V χ) (f : X d → E) : tsupport (χ • f) ⊆ V :=
  (tsupport_smul_subset_left χ f).trans h.support_sub

/-- Read back a periodicization, where the cutoff equals one. -/
lemma readRoll {z x : X d} (hc : WTest V χ) (hs : V ⊆ Metric.ball z 1)
    (hx : χ x = 1) (f : X d → E) : roll (χ • f) x = f x := by
  have hx' := hc.support_sub (subset_tsupport χ (hx.trans_ne one_ne_zero))
  rw [roll_eq (hc.support_smul f) hs hx', Pi.smul_apply', hx, one_smul]

variable [FiniteDimensional ℝ E] {f : ℋ (X d → E)}

lemma hCut (hc : WTest V χ) (h : HDom n f V r) :
    HDom n (χ • f) univ r := by
  obtain ⟨C, -, hC⟩ := cutoff_bound E (hc.cd_nat n) hc.compact hc.supp
  apply h.hMap (C := C)
  evt []
  exact fun hf => hC hf

/-- Send to the torus. -/
lemma sendRoll (hc : WTest V χ) (h : HDom n f V r) :
    TDom n (roll (χ • f)) r := by
  obtain ⟨C, -, hC⟩ := roll_cutoff_bound E (hc.cd_nat n) hc.compact hc.supp
  apply h.map_const (C := C)
  evt []
  exact fun hf => ⟨(hC hf).has, (hC hf).le⟩

end WTest

end

namespace Global.Elliptic

/-! ## Periodic estimates with `TDom` -/

open Torus Gauge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Set (X 3)} {n : ℕ} {s : ℝ} {r : ℋ ℝ}
  [FiniteDimensional ℝ E] {f : ℋ (X 3 → E)}

lemma tRead (h : TDom n f r) (hb : Bornology.IsBounded V) :
    HDom n f V r := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  apply h.map_const
  evt []
  intro hf
  change Has _ _ at hf
  exact ⟨hf.hOn hb, hf.bd.hNorm_le hR⟩

section
omit [FiniteDimensional ℝ E]

lemma tPd (h : TDom s f r) (hc : Ev (ContDiff ℝ 1 f)) (i : Fin 3) :
    TDom (s-1) (pd i f) r := by
  apply h.tMap (C := 1)
  evt [hc]; intro hf
  rw [one_mul]
  exact hf.bd.pd_of_c1 hc i

lemma tGain {m : ℋ ℝ} (h : TDom s (sh m f) r) (hm : Ev (1 ≤ m))
    (hp : Ev (Per f)) (hc : Ev (ContDiff ℝ 2 f)) :
    TDom (s+2) f r := by
  apply h.tMap (C := 1)
  evt [hm, hp, hc]; intro hf
  rw [one_mul]
  exact (sh_gain hm hp hc hf.bd).1

end

/-- Periodic Sobolev product with a high-regularity factor. -/
lemma tBil {F G : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {g : ℋ (X 3 → F)} {r' : ℋ ℝ} {a : ℝ}
    (hf : TDom a f r) (hg : TDom s g r') (ha : 2 ≤ a) (hs : |s| ≤ a)
    (B : E →L[ℝ] F →L[ℝ] G) :
    TDom s (fun x => B (f x) (g x)) (r * r') := by
  obtain ⟨hl, hu⟩ := abs_le.mp hs
  obtain ⟨C, _, hC⟩ := bd_bilin (E := E) (F := F) (G := G) 3 a s s hu le_rfl
    (by linarith only [hl]) (by push_cast; linarith only [ha])
  refine (RDom.tOfBd ?_).trans ((hf.tNorm.const_mul (C * ‖B‖)).mul hg.tNorm)
  evt [hf.tHas, hg.tHas] with hf hg
  exact hC B hf.bd hg.bd

end Global.Elliptic

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
