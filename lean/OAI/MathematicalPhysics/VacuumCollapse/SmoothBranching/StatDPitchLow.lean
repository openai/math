module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Corr.CorrAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierLP
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltraSum
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Tilt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Low pass and dyad estimates

V.D11. Bernstein and high-pass tail estimates in the semiclassical
norms used to control the stacked patch symbol. Rough coefficient
algebra and tame estimates: in particular `Pitch.Play.mismatch`
bounds, with a gain, a discrepancy term that will arise dyad by
dyad when the symbol is opened on a metric output.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Ultra.Grow

open Stat.D.Corr Micro Ultra
open Filter Set
open scoped Topology ContDiff
open scoped FastInstances

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace Stat.D.Pitch
variable [FiniteDimensional ℝ E] {f : V 4 → E} {R : ℝ}

theorem per_pass (R : ℝ) (f : V 4 → E) : TPer (pass R f) :=
  Physical.tper_lift _ _

theorem sends_pass (hR : 0 < R) (f : V 4 → E) :
    Physical.Sends (lpLowC R) f (pass R f) := by
  apply Physical.sends_lift (flipConj_lpLowC R)
  rw [lpLowC_profOp]
  exact fun _ => (isProfile_low.fin hR _).summable

theorem smooth_pass (hR : 0 < R) (f : V 4 → E) :
    ContDiff ℝ ∞ (pass R f) := by
  rw [pass, lpLowC_profOp]
  exact isProfile_low.smooth_lift hR _

theorem pds_pass (hR : 0 < R) (pf : TPer f) {l : List (Fin 4)}
    (hf : ContDiff ℝ l.length f) :
    pds l (pass R f) = pass R (pds l f) := by
  rw [pass, lpLowC_profOp]
  exact isProfile_low.pds_comm hR pf hf

theorem pd_pass (hR : 0 < R) (pf : TPer f) (hf : ContDiff ℝ 1 f) (i : Fin 4) :
    pd i (pass R f) = pass R (pd i f) :=
  pds_pass (l := [i]) hR pf (by simpa)

theorem pass_pass (hR : 0 < R) (f : V 4 → E) :
    pass R (pass (R/2) f) = pass (R/2) f := by
  have hs := sends_pass (show 0 < R/2 by positivity) f
  apply ((sends_pass hR _).comp hs).unique
  rw [show lpLowC (n := 4) R ∘ₗ lpLowC (R/2) = lpLowC (R/2) by
    refine LinearMap.ext fun _ => funext fun i => ?_
    rw [LinearMap.comp_apply, lpLowC_apply, lpLowC_apply]
    rcases le_total (eucl (freq i)) R with h | h
    · rw [lpLowSym_eq_one hR h, Complex.ofReal_one, one_mul]
    · rw [lpLowSym_eq_zero (p := R/2) (by positivity) (by linarith), Complex.ofReal_zero,
        zero_mul, mul_zero]]
  exact hs

theorem pass_const (hR : 0 < R) (a : E) : pass R (fun _ => a) = fun _ => a := by
  rw [pass, lpLowC_profOp]
  funext x
  have := isProfile_low.lift_sub (TPer.const a) continuous_const hR x
  simpa [lowProfile_zero, sub_eq_zero] using this

theorem error_pass (hR : 0 < R) (pf : TPer f) (hf : ContDiff ℝ 1 f)
    {C : ℝ} (hc : ∀ y, ‖fderiv ℝ f y‖ ≤ C) (x : V 4) :
    ‖pass R f x - f x‖ ≤ profileMass (n := 4) lowProfile 1 * (C / R) := by
  let a : V 4 → E := fun _ => f x
  have he : pass R (f - a) x = pass R f x - f x := by rw [map_sub, pass_const hR]; rfl
  rw [← he, pass, lpLowC_profOp]
  refine isProfile_low.norm_lift (pf.sub (TPer.const _))
    (hf.continuous.sub continuous_const) hR fun y => ?_
  rw [pow_one]
  refine (convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun _ _ => hf.differentiable (by simp) _) (fun _ _ => hc _)
    (mem_univ x) (mem_univ (x-y))).trans ?_
  rw [sub_right_comm, sub_self, zero_sub, norm_neg, ← mul_div_assoc, le_div_iff₀ hR,
    mul_comm _ C, mul_assoc, mul_comm ‖y‖]
  apply mul_le_mul_of_nonneg_left _ ((norm_nonneg _).trans (hc x))
  simpa [norm_smul, abs_of_pos hR] using norm_le_brk (R • y)

end Stat.D.Pitch
open Stat.D.Pitch

/-! ## Semiclassical sup estimates -/

variable {b : Budget} {p R A B : Hy ℝ} {k : ℕ} {f f' : Hy (V 4 → E)}

namespace Micro.TorC

theorem tjet (hf : TorC b p k A f) (hp : Ev (1 ≤ p)) (x : Hy (V 4)) :
    JetAt b k (p ^ k * A) f x := by
  simpa using (JetAt.zoom_iff hp).mp (hf.jet x) k le_rfl

theorem tcd (hf : TorC b p k A f) (hp : Ev (1 ≤ p)) :
    Ev (ContDiff ℝ k f) :=
  (ev_forall.mpr fun x => (hf.tjet hp x).cd).mono fun h =>
    contDiff_iff_contDiffAt.mpr h

theorem tmono (hf : TorC b p k A f) (h : A ≲[b] B) :
    TorC b p k B f :=
  ⟨hf.per, fun x => (hf.jet x).mono h⟩

theorem tcongr (hf : TorC b p k A f) (h : Ev (f = f')) :
    TorC b p k A f' :=
  ⟨(hf.per.and h).mono (by rintro _ ⟨u,e⟩; exact e ▸ u),
    fun x => (hf.jet x).congr (h.mono fun e => by rw [e])⟩

theorem tsub (hf : TorC b p k A f) (hg : TorC b p k A f') :
    TorC b p k A (f - f') :=
  ⟨(hf.per.and hg.per).mono fun h => h.1.sub h.2, fun x => (hf.jet x).sub (hg.jet x)⟩

theorem tneg (hf : TorC b p k A f) : TorC b p k A (-f) :=
  ⟨hf.per.mono fun h => h.neg, fun x => (hf.jet x).neg⟩

theorem tadd (hf : TorC b p k A f) (hg : TorC b p k A f') :
    TorC b p k A (f + f') :=
  ⟨(hf.per.and hg.per).mono fun h => h.1.add h.2, fun x => (hf.jet x).add (hg.jet x)⟩

theorem tpds (hf : TorC b p k A f) (hp : Ev (1 ≤ p)) (l : List (Fin 4))
    {i : ℕ} (hl : i + l.length ≤ k) :
    TorC b p i (p ^ l.length * A) (pds l f) := by
  refine ⟨hf.per.mono fun h => h.pds _, fun x => (JetAt.zoom_iff hp).mpr fun j hj => ?_⟩
  simp only [Real.rpow_natCast, ← mul_assoc, ← pow_add]
  exact ((hf.of_le ((Nat.add_le_add_right hj _).trans hl)).tjet hp x).pds l

theorem tpd (hf : TorC b p (k+1) A f) (hp : Ev (1 ≤ p)) (i : Fin 4) :
    TorC b p k (p * A) (pd i f) := by
  simpa only [List.length_singleton, pow_one, pds_cons, pds_nil] using hf.tpds hp [i] le_rfl

theorem of_tpds (hp : Ev (1 ≤ p)) (pf : Ev (TPer f)) (cd : Ev (ContDiff ℝ k f))
    (h : ∀ l : List (Fin 4), l.length ≤ k → ∀ x : Hy (V 4),
      ‖pds l f x‖ ≲[b] p ^ l.length * A) :
    TorC b p k A f := by
  refine ⟨pf, fun x => (JetAt.zoom_iff hp).mpr fun i hi => .of_std_pds
    (cd.mono fun h => (h.of_le (by exact_mod_cast hi)).contDiffAt)
    (fun l hl => (h l (hl.trans hi) x).trans ?_)⟩
  simp only [Real.rpow_natCast]
  have : Ev (p ^ l.length ≤ p ^ i) := hp.mono fun h => pow_le_pow_right₀ h hl
  exact .mul (.of_le (hp.mono fun h => by positivity) this) (.refl _)

omit [NormedSpace ℝ E] in
private theorem unif (h : ∀ x : Hy (V 4), ‖f x‖ ≲[b] A) :
    ∃ C : Hy ℝ, C ≲[b] A ∧ Ev (∀ x, ‖f x‖ ≤ C) := by
  obtain ⟨D,hd,_,h⟩ := b.uniform (fun _ => True) (fun x => ‖f x‖) (fun _ => A)
    (fun x _ => h x)
  exact ⟨D * |A|, by ugrow [b.bound_one.mpr hd],
    h.mono fun h x => (le_abs_self _).trans (h _ trivial)⟩

variable [FiniteDimensional ℝ E]

theorem pass_smooth (hf : TorC b p k A f) (hp : Ev (1 ≤ p)) (hR : Ev (1 ≤ R))
    (i : ℕ) :
    TorC b R i A (pass R f) := by
  have hr := hR.mono (fun h => zero_lt_one.trans_le h)
  refine of_tpds hR (Ev.of_forall (per_pass _ _)) (hr.mono fun h =>
    (smooth_pass h _).of_le (by exact_mod_cast le_top (α := ℕ∞))) fun l _ x => ?_
  obtain ⟨C,hc,h⟩ := unif hf.val
  have hle : Ev (‖pds l (pass R f) x‖ ≤
      R ^ l.length * (profileMass (diffWord l * lowProfile) 0 * C)) := by
    filter_upwards [hr,hf.per,hf.tcd hp,h] with _ hr pf hf h
    rw [pass, lpLowC_profOp]
    exact isProfile_low.norm_pds pf hf.continuous hr (fun y => by simpa using h (x-y)) l
  ugrow [hle,hc]

private theorem pass_point (hf : TorC b p k A f) (hp : Ev (1 ≤ p))
    (hR : Ev (0 < R)) (x : Hy (V 4)) :
    ‖pass R f x‖ ≲[b] A := by
  obtain ⟨C,hc,h⟩ := unif hf.val
  have hle : Ev (‖pass R f x‖ ≤ profileMass (n := 4) lowProfile 0 * C) := by
    filter_upwards [hR,hf.per,hf.tcd hp,h] with _ hr pf hf h
    exact norm_lift_lpLow pf hf.continuous hr h x
  ugrow [hle,hc]

theorem pass_bounded (hf : TorC b p k A f) (hp : Ev (1 ≤ p)) (hR : Ev (0 < R)) :
    TorC b p k A (pass R f) := by
  refine of_tpds hp (Ev.of_forall (per_pass _ _)) (hR.mono fun h =>
    (smooth_pass h _).of_le (by exact_mod_cast le_top (α := ℕ∞))) fun l hl x => ?_
  refine .trans (.of_ev_eq ?_) ((hf.tpds hp l (i := 0) (by omega)).pass_point hp hR x)
  filter_upwards [hR,hf.per,(hf.of_le hl).tcd hp] with _ hr pf hf
  rw [pds_pass hr pf hf]

private theorem gain_point (hf : TorC b p 1 A f) (hp : Ev (1 ≤ p))
    (hR : Ev (0 < R)) (x : Hy (V 4)) :
    ‖pass R f x - f x‖ ≲[b] p/R * A := by
  obtain ⟨C,hc,h⟩ := unif (fun y => (hf.tjet hp y).fderiv (k := 0) |>.val)
  have hle : Ev (‖pass R f x - f x‖ ≤ profileMass (n := 4) lowProfile 1 * (C/R)) := by
    filter_upwards [hR,hf.per,hf.tcd hp,h] with _ hr pf hf h
    exact error_pass hr pf (by simpa) h x
  ugrow [hle,hc]

private theorem gain (hf : TorC b p (k+1) A f) (hp : Ev (1 ≤ p))
    (hR : Ev (0 < R)) :
    TorC b p k (p/R * A) (pass R f - f) := by
  have hu := hf.pass_bounded hp hR
  have h := (hu.tsub hf).of_le (Nat.le_succ k)
  refine of_tpds hp h.per (h.tcd hp) fun l hl x => ?_
  refine .trans (.of_ev_eq ?_) (.trans ((hf.tpds hp l (by omega)).gain_point hp hR x)
    (by ugrow []))
  filter_upwards [hR,hf.per,(hf.of_le (hl.trans (Nat.le_succ _))).tcd hp,
    (hu.of_le (hl.trans (Nat.le_succ _))).tcd hp] with _ hr pf hf hu
  rw [pds_sub hu.contDiffAt hf.contDiffAt, pds_pass hr pf hf]

theorem pass_tail (hf : TorC b p k A f) (hp : Ev (1 ≤ p))
    (hR : Ev (0 < R)) (i j : ℕ) (h : i+j ≤ k) :
    TorC b p i ((p/R)^j * A) (pass R f - f) := by
  induction j generalizing i R with
  | zero =>
    simp only [pow_zero, one_mul]
    exact ((hf.pass_bounded hp hR).tsub hf).of_le h
  | succ j ih =>
    have g := ih (R := R/2) (hR.mono fun h => by positivity) (i+1) (by omega)
    refine (((g.gain hp hR).tmono ?_).tneg).tcongr (hR.mono fun hr => ?_)
    · simp only [pow_succ, div_div_eq_mul_div, mul_div_right_comm _ (2 : ℝ),
        mul_pow]
      ugrow []
    · rw [map_sub, pass_pass hr]
      abel

end Micro.TorC

namespace Stat.D.Pitch

theorem makeLowAPI : LowAPI where
  pd_pass := pd_pass
  bernstein hp hR hf := hf.pass_smooth hp hR
  tail hp hR hf := hf.pass_tail hp (hR.mono fun h => zero_lt_one.trans_le h)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.D.Pitch.makeLowAPI

/-! ## One-sided Sobolev shifts -/

section

variable {s t : ℝ}

private theorem range_bd {m : V 4 → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hm : ∀ ξ, |m ξ| ≤ 1)
    (hh : ∀ ξ, m ξ ≠ 0 → brk ξ ^ (t-s) ≤ c) :
    Bd (sob s) (sob t) (diagOp (fun k => ↑(m (freq k)))) c := by
  refine bd_diagOp hc fun k => ?_
  rw [sob_apply, sob_apply, Complex.norm_real, Real.norm_eq_abs]
  have hp := brk_pos (freq k)
  by_cases h : m (freq k) = 0
  · rw [h, abs_zero, mul_zero]
    positivity
  refine (mul_le_of_le_one_right (by positivity) (hm _)).trans ?_
  rw [← div_le_iff₀ (by positivity), ← Real.rpow_sub hp]
  exact hh _ h

theorem lift_bd (h : s ≤ t) {r : ℝ} (hr : 1 ≤ r) :
    Bd (sob s) (sob t) (lpLowC (n := 4) r) ((3*r) ^ (t-s)) := by
  unfold lpLowC
  refine range_bd (by positivity) (fun ξ => by
    rw [abs_of_nonneg (lpLowSym_nonneg _ _)]; exact lpLowSym_le_one ..) fun ξ hm => ?_
  apply Real.rpow_le_rpow (brk_nonneg _) _ (sub_nonneg.mpr h)
  refine (brk_le_one_add_eucl _).trans ?_
  linarith only [lpLowSym_support (by positivity) hm, hr]

theorem drop_bd (h : t ≤ s) {r : ℝ} (hr : 0 < r) :
    Bd (sob s) (sob t) (LinearMap.id - lpLowC (n := 4) r) (r ^ (t-s)) := by
  let m (ξ : V 4) := 1 - lpLowSym r ξ
  rw [show LinearMap.id - lpLowC (n := 4) r = diagOp (fun k => ↑(m (freq k))) by
    refine LinearMap.ext fun _ => funext fun _ => ?_
    rw [LinearMap.sub_apply, LinearMap.id_apply, Pi.sub_apply, lpLowC_apply, diagOp_apply]
    unfold m
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]]
  refine range_bd (by positivity) (fun ξ => ?_) fun ξ hm => ?_
  · unfold m
    rw [abs_of_nonneg (sub_nonneg.mpr (lpLowSym_le_one ..))]
    exact sub_le_self _ (lpLowSym_nonneg ..)
  · apply Real.rpow_le_rpow_of_nonpos hr _ (sub_nonpos.mpr h)
    by_contra! he
    exact hm (sub_eq_zero.mpr (lpLowSym_eq_one hr ((eucl_le_brk _).trans he.le)).symm)

end

end Stat.D.Pitch

local notation "H[" s "]" => torGauge (sob s)

namespace Ultra.GBound

variable {s t : ℝ}

theorem tor_pass [FiniteDimensional ℝ E] (hf : f ≲g[b, H[s]] A) (hR : Ev (0 < R)) :
    pass R f ≲g[b, H[s]] A :=
  hf.map (hR.mono fun hr r (h : TorBall _ _ _) =>
    one_mul r ▸ (sends_pass hr f).torBall h (lpLowC_bd ..))

variable [FiniteDimensional ℝ E]

theorem pass_lift (hf : f ≲g[b, H[s]] A) (hR : Ev (1 ≤ R)) (h : s ≤ t) :
    pass R f ≲g[b, H[t]] R ^ (t-s) * A := by
  obtain ⟨r,hr,ha⟩ := hf
  have he : Ev ((3*R)^(t-s) = (3 : ℝ)^(t-s) * R^(t-s)) :=
    hR.mono fun hp => Real.mul_rpow (by positivity) (by positivity)
  refine ⟨(3*R)^(t-s) * r, ?_, by ugrow [ha,he]⟩
  filter_upwards [hR,hr] with _ hp hf
  exact (sends_pass (zero_lt_one.trans_le hp) _).torBall hf (lift_bd h hp)

theorem pass_drop (hf : f ≲g[b, H[s]] A) (hR : Ev (0 < R)) (h : t ≤ s) :
    f - pass R f ≲g[b, H[t]] R ^ (t-s) * A := by
  obtain ⟨r,hr,ha⟩ := hf
  refine ⟨R^(t-s) * r, ?_, by ugrow [ha]⟩
  filter_upwards [hR,hr] with _ hp (hf : TorBall _ _ _)
  have hi : Physical.Sends LinearMap.id f f := ⟨hf.per,hf.continuous,fun _ => rfl⟩
  exact (hi.sub (sends_pass hp _)).torBall hf (drop_bd h hp)

end Ultra.GBound

namespace Stat.D.Pitch

/-- Dyad field for the input metric on a patch. -/
def band [FiniteDimensional ℝ E] (r : ℝ) : (V 4 → E) →ₗ[ℝ] (V 4 → E) :=
  pass r - pass (r/2)

theorem band_eq [FiniteDimensional ℝ E] (r : ℝ) (f : V 4 → E) :
    band r f = pass r f - pass (r/2) f := rfl

end Stat.D.Pitch

namespace Ultra.GBound

theorem tor_band [FiniteDimensional ℝ E] {s : ℝ} (hf : f ≲g[b, H[s]] A)
    (hR : Ev (2 ≤ R)) (t : ℝ) :
    band R f ≲g[b, H[t]] R ^ (t-s) * A := by
  have hp : Ev (1 ≤ R) := hR.mono fun h => by linarith
  have hh : Ev (1 ≤ R/2) := hR.mono fun h => by linarith
  have he : Ev ((R/2)^(t-s) = R^(t-s) / (2 : ℝ)^(t-s)) :=
    hp.mono fun hp => Real.div_rpow (by positivity) (by positivity) _
  rcases le_total s t with h|h
  · exact (torGauge_evValid _).sub (hf.pass_lift hp h)
      ((hf.pass_lift hh h).trans (by ugrow [he]))
  · have := (torGauge_evValid _).sub
      ((hf.pass_drop (hh.mono fun h => zero_lt_one.trans_le h) h).trans (by ugrow [he]))
      (hf.pass_drop (hp.mono fun h => zero_lt_one.trans_le h) h)
    refine this.congr (Ev.of_forall ?_)
    intro; rw [band_eq]; abel

end Ultra.GBound

/-! ## Algebra of the coefficient bounds -/

variable {g : Hy (V 4 → F)}

namespace Micro.TorC

theorem tprod (hf : TorC b p k A f) (hg : TorC b p k A g) :
    TorC b p k A (fun x => (f x, g x)) :=
  ⟨(hf.per.and hg.per).mono fun h => h.1.map₂ h.2 Prod.mk,
   fun x => (hf.jet x).prodMk (hg.jet x)⟩

theorem tmul (L : E →L[ℝ] F →L[ℝ] G) (hf : TorC b p k A f) (hg : TorC b p k B g) :
    TorC b p k (A*B) (fun x => L (f x) (g x)) :=
  ⟨(hf.per.and hg.per).mono fun h => h.1.map₂ h.2 (fun e y => L e y),
    fun x => (hf.jet x).bilinear L (hg.jet x) (.const _)⟩

theorem tpost {Φ : Hy (E → F)} (hf : TorC b p k 1 f)
    (h : ∀ x : Hy (V 4), AllJetAt b A Φ (f x)) :
    TorC b p k A (fun x => Φ (f x)) :=
  ⟨hf.per.mono fun h => h.map Φ, fun x => (hf.jet x).comp_left (h _ _) (.const _)⟩

theorem tmap (hf : TorC b p k A f) (L : E →L[ℝ] F) :
    TorC b p k A (fun x => L (f x)) :=
  ⟨hf.per.mono fun h => h.map L, fun x => (hf.jet x).map L⟩

end Micro.TorC

namespace Micro.TorH

theorem tprod (hf : TorH b p k A f) (hg : TorH b p k A g) :
    TorH b p k A (fun x => (f x, g x)) :=
  ⟨hf.low.tor_prod hg.low, hf.high.tor_prod hg.high⟩

theorem tsub (hf : TorH b p k A f) (hg : TorH b p k A f') :
    TorH b p k A (f-f') :=
  ⟨(torGauge_evValid _).sub hf.low hg.low, (torGauge_evValid _).sub hf.high hg.high⟩

theorem tneg (hf : TorH b p k A f) : TorH b p k A (-f) :=
  ⟨(torGauge_evValid _).neg hf.low, (torGauge_evValid _).neg hf.high⟩

theorem tmap (hf : TorH b p k A f) (L : E →L[ℝ] F) :
    TorH b p k A (fun x => L (f x)) :=
  ⟨hf.low.tor_clm L, hf.high.tor_clm L⟩

theorem tzero : TorH b p k A (fun _ : V 4 => (0 : E)) :=
  ⟨(torGauge_evValid _).zero, (torGauge_evValid _).zero⟩

theorem tpass [FiniteDimensional ℝ E] (hf : TorH b p k A f)
    (hr : Ev (0 < R)) : TorH b p k A (pass R f) :=
  ⟨hf.low.tor_pass hr, hf.high.tor_pass hr⟩

variable [TorBoxAPI] [FiniteDimensional ℝ E]

theorem tpd (hf : TorH b p (k+1) A f) (hp : Ev (0 < p)) (cd : Ev (ContDiff ℝ 1 f)) (i : Fin 4) :
    TorH b p k (p*A) (pd i f) := by
  have h : f ≲g[b, H[1]] p * A := by
    simpa only [Real.rpow_one] using hf.level hp zero_le_one (by simp)
  have he : Ev (p ^ ((k+1 : ℕ) : ℝ) * A = p^(k:ℝ) * (p*A)) :=
    Ev.of_forall (by intro; rw [Real.rpow_natCast, Real.rpow_natCast, pow_succ, mul_assoc])
  constructor
  · simpa only [sub_self] using h.tor_pd cd i
  · simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
      (hf.high.tor_pd cd i).trans (.of_ev_eq he)

theorem of_tpd (hf : TorH b p k A f) (hp : Ev (1 ≤ p)) (cd : Ev (ContDiff ℝ 1 f))
    (h : ∀ i : Fin 4, TorH b p k (p*A) (pd i f)) :
    TorH b p (k+1) A f := by
  constructor
  · exact hf.low
  · rw [Nat.cast_add, Nat.cast_one]
    refine GBound.tor_of_pd ?_ cd ?_ <;>
      simp only [add_sub_cancel_right]
    · exact hf.high.trans (by ugrow [hp])
    · exact fun i => (h i).high.trans (by ugrow [hp])

end Micro.TorH

namespace Stat.D.Pitch
variable [Freq]
local notation "N" => Freq.N

def shoulder (k : ℕ) := k/2 + 20

/-- A rough texture has particularly small Sobolev norm in
addition to its sup estimates. -/
structure Grain (k : ℕ) (A : Hy ℝ) (f : Hy (V 4 → E)) : Prop where
  sup : TorC subpow N (shoulder k) A f
  sob : TorH subpow N k (N^(-1 - sExp)*A) f

/-- Coefficient bound: a very regular part plus a rough texture. -/
def Paint (k : ℕ) (A : Hy ℝ) (f : Hy (V 4 → E)) : Prop :=
  ∃ m : Hy (V 4 → E), TorC subpow N (k+20) A m ∧ Grain k A (f-m)

omit [Freq] in
theorem shoulder_le (k : ℕ) : shoulder k ≤ k+20 := by
  unfold shoulder; omega

omit [Freq] in
theorem shoulder_add (k : ℕ) : k ≤ shoulder k + shoulder k := by
  unfold shoulder; omega

theorem n1 : Ev (1 ≤ N) := Freq.huge.one_lt.mono fun h => h.le

namespace Grain

theorem add (hf : Grain k A f) (hg : Grain k A f') : Grain k A (f+f') :=
  ⟨hf.sup.tadd hg.sup, hf.sob.add hg.sob⟩

theorem neg (hf : Grain k A f) : Grain k A (-f) :=
  ⟨hf.sup.tneg, hf.sob.tneg⟩

theorem mono (hf : Grain k A f) (h : A ≲ₛ B) : Grain k B f :=
  ⟨hf.sup.tmono h, hf.sob.trans (.mul (.refl _) h)⟩

theorem congr (hf : Grain k A f) (h : Ev (f=f')) : Grain k A f' :=
  ⟨hf.sup.tcongr h, hf.sob.congr h⟩

theorem zero : Grain k A (fun _ => (0 : E)) :=
  ⟨⟨Ev.of_forall (TPer.const _), fun _ => JetAt.zero⟩, TorH.tzero⟩

theorem prod (hf : Grain k A f) (hg : Grain k A g) :
    Grain k A (fun x => (f x, g x)) :=
  ⟨hf.sup.tprod hg.sup, hf.sob.tprod hg.sob⟩

theorem map (hf : Grain k A f) (L : E →L[ℝ] F) : Grain k A (fun x => L (f x)) :=
  ⟨hf.sup.tmap L, hf.sob.tmap L⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem mul (L : E →L[ℝ] F →L[ℝ] G) (hf : Grain k A f) (hg : Grain k B g) :
    Grain k (A*B) (fun x => L (f x) (g x)) :=
  ⟨hf.sup.tmul L hg.sup,
    hf.sob.tame L hg.sob hf.sup hg.sup n1 (shoulder_add k) (by ugrow []) (by ugrow [])⟩

theorem mul_sup (L : E →L[ℝ] F →L[ℝ] G) (hf : Grain k A f)
    (hg : TorC subpow N (k+20) B g) :
    Grain k (A*B) (fun x => L (f x) (g x)) :=
  ⟨hf.sup.tmul L (hg.of_le (shoulder_le k)),
    (hf.sob.mulC L (hg.of_le (by omega)) n1).trans (by ugrow [])⟩

theorem mul_paint (L : E →L[ℝ] F →L[ℝ] G) (hf : Grain k A f)
    (hg : Paint k B g) :
    Grain k (A*B) (fun x => L (f x) (g x)) := by
  obtain ⟨m,hm,h⟩ := hg
  refine ((hf.mul L h).add (hf.mul_sup L hm)).congr
    (.of_forall (funext fun x => by
      rw [Pi.add_apply, Pi.sub_apply, ← map_add, sub_add_cancel]))

end Grain

namespace Paint

theorem sup (hf : Paint k A f) : TorC subpow N (shoulder k) A f := by
  obtain ⟨_,hm,h⟩ := hf
  exact (h.sup.tadd (hm.of_le (shoulder_le k))).tcongr (.of_forall (sub_add_cancel ..))

theorem of_sup (hf : TorC subpow N (k+20) A f) : Paint k A f :=
  ⟨_,hf, Grain.zero.congr (.of_forall (sub_self _).symm)⟩

theorem mono (hf : Paint k A f) (h : A ≲ₛ B) : Paint k B f := by
  obtain ⟨_,hm,g⟩ := hf
  exact ⟨_,hm.tmono h,g.mono h⟩

theorem congr (hf : Paint k A f) (h : Ev (f=f')) : Paint k A f' := by
  obtain ⟨_,hm,g⟩ := hf
  exact ⟨_,hm,g.congr (h.mono fun e => congrArg (· - _) e)⟩

theorem add (hf : Paint k A f) (hg : Paint k A f') : Paint k A (f+f') := by
  obtain ⟨_,hm,h⟩ := hf
  obtain ⟨_,hm',h'⟩ := hg
  exact ⟨_,hm.tadd hm',(h.add h').congr (.of_forall (sub_add_sub_comm ..))⟩

theorem neg (hf : Paint k A f) : Paint k A (-f) := by
  obtain ⟨_,hm,h⟩ := hf
  exact ⟨_,hm.tneg,h.neg.congr (.of_forall (neg_sub' ..))⟩

theorem sub (hf : Paint k A f) (hg : Paint k A f') : Paint k A (f-f') :=
  (hf.add hg.neg).congr (.of_forall (sub_eq_add_neg ..).symm)

theorem map (hf : Paint k A f) (L : E →L[ℝ] F) : Paint k A (fun x => L (f x)) := by
  obtain ⟨_,hm,h⟩ := hf
  exact ⟨_,hm.tmap L,(h.map L).congr (.of_forall (funext fun _ => map_sub ..))⟩

theorem prod (hf : Paint k A f) (hg : Paint k A g) :
    Paint k A (fun x => (f x, g x)) := by
  obtain ⟨_,hm,h⟩ := hf
  obtain ⟨_,hm',h'⟩ := hg
  exact ⟨_,hm.tprod hm',h.prod h'⟩

theorem mul [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (L : E →L[ℝ] F →L[ℝ] G) (hf : Paint k A f) (hg : Paint k B g) :
    Paint k (A*B) (fun x => L (f x) (g x)) := by
  obtain ⟨_,hm,h⟩ := hf
  have u := h.mul_paint L hg
  obtain ⟨_,hm',h'⟩ := hg
  refine ⟨_,hm.tmul L hm',
    (u.add ((h'.mul_sup L.flip hm).mono (by ugrow []))).congr (.of_forall ?_)⟩
  intro
  ext x
  simp only [Pi.add_apply, Pi.sub_apply, ContinuousLinearMap.flip_apply, map_sub,
    sub_apply]
  abel

/-! ## Nonlinear functions of the rough coefficients -/

variable {m : Hy (V 4 → E)} {Φ : Hy (E → F)}

/-- Cost-bounded jets all along an interpolation between coefficients. -/
private def OnLine (A : Hy ℝ) (Φ : Hy (E → F)) (f m : Hy (V 4 → E)) : Prop :=
  ∀ x : Hy (V 4), ∀ z : Hy E, Ev (z ∈ segment ℝ (f x) (m x)) →
    AllJetAt subpow A Φ z

private theorem OnLine.left (h : OnLine A Φ f m) (x : Hy (V 4)) :
    AllJetAt subpow A Φ (f x) :=
  h x _ (.of_forall (left_mem_segment ..))

private theorem OnLine.right (h : OnLine A Φ f m) (x : Hy (V 4)) :
    AllJetAt subpow A Φ (m x) :=
  h x _ (.of_forall (right_mem_segment ..))

private theorem OnLine.cd (h : OnLine A Φ f m) :
    Ev (∀ x, ∀ z ∈ segment ℝ (f x) (m x), ContDiffAt ℝ 1 Φ z) :=
  ev_forall.mpr fun x => ev_forall.mpr fun z => ev_imp.mpr fun hz => by
    simpa only [Nat.cast_one] using (h x z hz 1).cd

private theorem cd_one (hf : TorC subpow N (shoulder k) A f) :
    Ev (ContDiff ℝ 1 f) := by
  simpa only [Nat.cast_one] using (hf.of_le (j := 1) (by unfold shoulder; omega)).tcd n1

theorem seg {x y z t : Hy E} (hx : ‖x-t‖ ≺ₛ 1) (hy : ‖y-t‖ ≺ₛ 1)
    (hz : Ev (z ∈ segment ℝ x y)) : ‖z-t‖ ≺ₛ 1 := by
  have : Ev (‖z-t‖ ≤ max ‖x-t‖ ‖y-t‖) :=
    hz.mono fun h => by
      rw [← dist_eq_norm, ← dist_eq_norm x, ← dist_eq_norm y, ← Metric.mem_closedBall]
      exact (convex_closedBall ..).segment_subset
        (Metric.mem_closedBall.mpr (le_max_left ..)) (Metric.mem_closedBall.mpr (le_max_right ..)) h
  have hz' : Ev (‖z-t‖ ≤ ‖x-t‖ + ‖y-t‖) := this.mono fun h => h.trans <|
    max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  ugrow [hx,hy,hz']

variable [TorBoxAPI] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

private theorem rough_comp
    (hm : TorC subpow N (k+20) 1 m) (hr : Grain k 1 (f-m))
    (h : OnLine A Φ f m) (j : ℕ) (hj : j ≤ k) :
    TorH subpow N j (N ^ (-1 - sExp)*A) (fun x => Φ (f x) - Φ (m x)) := by
  have hc := hm.of_le (shoulder_le k)
  have hf : TorC subpow N (shoulder k) 1 f := Paint.sup ⟨_,hm,hr⟩
  induction j generalizing F with
  | zero =>
    have hb := ((hf.tprod hc).tpost (Φ := chord Φ) (A := A)
      (fun x => .chord (h x))).of_le (Nat.zero_le _)
    have ha := (hr.sob.of_le Freq.huge.pos (Nat.zero_le _)).mulC
      (ContinuousLinearMap.apply ℝ F) hb n1
    exact (ha.trans (by ugrow [])).congr (h.cd.mono fun h =>
      funext fun x => chord_apply_sub (h x))
  | succ j ih =>
    have hj' := (Nat.le_succ j).trans hj
    have cd := cd_one ((hf.tpost h.left).tsub (hc.tpost h.right))
    refine (ih h hj').of_tpd n1 cd fun i => ?_
    -- Differentiate the interpolation endpoints.
    let L := ContinuousLinearMap.apply ℝ (E := E) F
    have hd : OnLine A (fderiv ℝ Φ) f m := fun x z hz => (h x z hz).fderiv
    have σ := ih hd hj'
    have σ' := (hf.tpost hd.left).tsub (hc.tpost hd.right)
    have τ := (hr.sob.of_le Freq.huge.pos hj).tpd Freq.huge.pos (cd_one hr.sup) i
    let ℓ := k/2 + 19
    have τ' := hr.sup.tpd (k := ℓ) n1 i
    have cross := τ.tame L σ τ' σ' n1 (by unfold shoulder ℓ; omega)
      (R := N * (N^(-1 - sExp)*A)) (by ugrow []) (by ugrow [])
    have rough := τ.mulC L ((hm.tpost hd.right).of_le (by omega)) n1
    have coarse := σ.mulC L.flip ((hm.of_le (by omega)).tpd n1 i) n1
    refine ((cross.add (rough.trans (by ugrow []))).add (coarse.trans (by ugrow []))).congr ?_
    filter_upwards [h.cd,cd_one hf,cd_one hc] with _ p hf hm
    funext x
    have df := hf.differentiable (by simp) x
    have dm := hm.differentiable (by simp) x
    have ef := (p x _ (left_mem_segment ..)).differentiableAt (by simp)
    have em := (p x _ (right_mem_segment ..)).differentiableAt (by simp)
    change _ = pd i (fun y => (Φ ∘ f) y - (Φ ∘ m) y) x
    rw [Pi.add_apply, Pi.add_apply, pd_sub df dm, pd_fun_sub (ef.comp x df) (em.comp x dm),
      pd_comp ef df, pd_comp em dm]
    simp only [L, ContinuousLinearMap.flip_apply, ContinuousLinearMap.apply_apply,
      sub_apply, map_sub]
    abel

/-- Perturb a regular coefficient within its power-small neighborhood. -/
theorem post (hm : TorC subpow N (k+20) 1 m)
    (hf : Paint k B (f-m)) (hb : B ≺ₛ 1)
    (h : ∀ (x : Hy (V 4)) (z : Hy E), ‖z-m x‖ ≺ₛ 1 → AllJetAt subpow A Φ z) :
    Paint k A (fun x => Φ (f x)) := by
  have hs := hf.sup
  obtain ⟨l,hl,hr⟩ := hf
  have hm' := hm.tadd (hl.tmono hb.bound)
  have hr' : Grain k 1 (f-(m+l)) :=
    (hr.mono hb.bound).congr (.of_forall (sub_add_eq_sub_sub ..).symm)
  have hf' := Paint.sup (f := f) ⟨_,hm',hr'⟩
  have q : OnLine A Φ f (m+l) := by
    intro x z hz
    refine h x z (seg ?_ ?_ hz)
    · exact fun h => hb (h.trans (hs.val x))
    · simp only [Pi.add_apply, add_sub_cancel_left]
      exact fun h => hb (h.trans (hl.val x))
  exact ⟨_,hm'.tpost q.right, (hf'.tpost q.left).tsub
    ((hm'.of_le (shoulder_le k)).tpost q.right), rough_comp hm' hr' q k le_rfl⟩

theorem post_sub (hm : TorC subpow N (k+20) 1 m)
    (hf : Paint k B (f-m)) (hg : Paint k B (f'-m)) (hb : B ≺ₛ 1)
    (hfg : Paint k A (f-f'))
    (h : ∀ (x : Hy (V 4)) (z : Hy E), ‖z-m x‖ ≺ₛ 1 → AllJetAt subpow 1 Φ z) :
    Paint k A (fun x => Φ (f x) - Φ (f' x)) := by
  have hl : OnLine 1 Φ f f' := by
    intro x z hz
    refine h x z (seg ?_ ?_ hz)
    · exact fun h => hb (h.trans (hf.sup.val x))
    · exact fun h => hb (h.trans (hg.sup.val x))
  have hc : Paint k 1 (fun x => chord Φ (f x, f' x)) := by
    refine post (hm.tprod hm) (f := fun x => (f x, f' x)) (hf.prod hg) hb ?_
    intro x y hy
    refine .chord fun z hz => h x z (seg ?_ ?_ hz)
    · exact fun h => hy (h.trans (.of_le (.of_forall (norm_nonneg _))
        (.of_forall (by intro; rw [Prod.norm_def]; exact le_max_left ..))))
    · exact fun h => hy (h.trans (.of_le (.of_forall (norm_nonneg _))
        (.of_forall (by intro; rw [Prod.norm_def]; exact le_max_right ..))))
  exact ((hfg.mul (ContinuousLinearMap.apply ℝ F) hc).mono (by ugrow [])).congr
    (hl.cd.mono fun h => funext fun x => chord_apply_sub (h x))

end Paint

/-! ## Estimates on ultra mismatch -/

/-- Bounds on the patch metric used for the mismatch estimate. -/
structure Play (k : ℕ) (A : Hy ℝ) (f : Hy (V 4 → E)) : Prop where
  sup : TorC subpow N (shoulder k+3) A f
  high : f ≲g[subpow, H[k+1]] N ^ (k - sExp) * A

namespace Play
variable [FiniteDimensional ℝ E]

theorem pass_lp (hf : Play k A f) (hp : Ev (0 < p)) :
    Play k A (pass p f) :=
  ⟨hf.sup.pass_bounded n1 hp,hf.high.tor_pass hp⟩

variable {q : Hy ℝ} (hf : Play k A f) (hq : Ev (N ≤ q))

private theorem qpos (h : Ev (N ≤ q)) : Ev (0 < q) :=
  (Freq.huge.pos.and h).mono fun h => h.1.trans_le h.2

private theorem qtwo (h : Ev (N ≤ q)) : Ev (2 ≤ q) :=
  ((Freq.huge.const_lt 2).and h).mono fun h => (h.1.trans_le h.2).le

private theorem qpow (h : Ev (N ≤ q)) (j : ℕ) : Ev (N ^ (j:ℝ) ≤ q ^ (j:ℝ)) :=
  (Freq.huge.pos.and h).mono fun h => Real.rpow_le_rpow h.1.le h.2 (by positivity)

include hf hq

theorem away : Grain k (N/q*A) (f - pass q f) := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · have := hf.sup.pass_tail n1 (qpos hq) (shoulder k) 1 (by omega)
    simpa only [pow_one, neg_sub] using this.tneg
  · exact (hf.high.pass_drop (qpos hq) (by positivity)).trans (by dgrow [hq,n1,qpow hq k])
  · exact (hf.high.pass_drop (qpos hq) (by linarith)).trans (by dgrow [hq,n1])

theorem away_high :
    TorH subpow N (k+1) (N^(-1-sExp)*A) (f - pass q f) := by
  refine ⟨(hf.away hq).sob.low.trans (by dgrow [hq,n1]),?_⟩
  rw [Nat.cast_add, Nat.cast_one]
  exact (hf.high.pass_drop (qpos hq) le_rfl).trans (by dgrow [hq,n1])

theorem away_pd [TorBoxAPI] (i : Fin 4) : Grain k (N*A) (pd i (f-pass q f)) := by
  have h := hf.sup.tsub (hf.pass_lp (qpos hq)).sup
  refine ⟨(h.of_le (by omega)).tpd n1 _,?_⟩
  have cd : Ev (ContDiff ℝ 1 (f-pass q f)) := by
    simpa only [Nat.cast_one] using (h.of_le (j := 1) (by omega)).tcd n1
  exact ((hf.away_high hq).tpd Freq.huge.pos cd _).trans (by ugrow [])

private theorem band_sup : TorC subpow N (shoulder k+2) (N/q*A) (band q f) := by
  have h (r : Hy ℝ) (hr : Ev (0 < r)) :
      TorC subpow N (shoulder k+2) (N/r*A) (pass r f - f) := by
    simpa only [pow_one] using hf.sup.pass_tail n1 hr (shoulder k+2) 1 le_rfl
  exact ((h q (qpos hq)).tsub ((h (q/2) ((qpos hq).mono half_pos)).tmono
    (by ugrow []))).tcongr (.of_forall (sub_sub_sub_cancel_right ..))

private theorem band_h :
    TorH subpow N (k+2) (N^(-2-sExp)*q*A) (band q f) := by
  refine ⟨(hf.high.tor_band (qtwo hq) _).trans (by dgrow [hq,n1,qpow hq k]),?_⟩
  rw [Nat.cast_add, Nat.cast_ofNat]
  exact (hf.high.tor_band (qtwo hq) _).trans (by dgrow [hq,n1])

private theorem band_pd2_h [TorBoxAPI] (i j : Fin 4) :
    TorH subpow N k (N^(-sExp)*q*A) (pd i (pd j (band q f))) := by
  have h := hf.band_sup hq
  have cd : Ev (ContDiff ℝ 1 (band q f)) := by
    simpa using (h.of_le (j := 1) (by omega)).tcd n1
  have cd' : Ev (ContDiff ℝ 1 (pd j (band q f))) := by
    simpa using ((h.tpd n1 j).of_le (j := 1) (by omega)).tcd n1
  exact (((hf.band_h hq).tpd Freq.huge.pos cd j).tpd Freq.huge.pos cd' i).trans (by dgrow [n1])

variable [FiniteDimensional ℝ F]

/-- Dyadic gain for V.D11. The discrepancy between the principal
coefficient and its dyad version is harmless on dyadic pieces of
a metric tile because:

* The very regular part has a high-pass tail from its extra jets.
* For the rough part, high derivatives landing on the metric are
  offset by the same tail in lower sup norms of the coefficient. For
  high derivatives landing on the coefficient, use instead the tail
  of the tile in sup norms (and the particularly good Sobolev size
  of that rough part).
-/
theorem mismatch [TorBoxAPI] (hg : Paint k (N⁻¹*B) g) (i j : Fin 4)
    (L : F →L[ℝ] E →L[ℝ] G) :
    TorH subpow N k (N ^ (-sExp)*(N/q*A*B)) (fun x =>
      L (g x - pass (bandSize N q) g x) (pd i (pd j (band q f)) x)) := by
  obtain ⟨m,hm,h⟩ := hg
  have dh := hf.band_pd2_h hq i j
  have dc := ((hf.band_sup hq).tpd n1 j).tpd n1 i

  have hp : Ev (0 < bandSize N q) :=
    (Freq.huge.pos.and (qpos hq)).mono (by rintro _ ⟨a,b⟩; unfold bandSize; positivity)
  have hs : Ev ((N / bandSize N q)^10 = (N/q)^2) := by
    filter_upwards [Freq.huge.pos,qpos hq] with _ a b
    rw [bandSize, ← div_div, div_self a.ne', one_div, inv_pow,
      ← Real.rpow_mul_natCast (by positivity)]
    norm_num
    rw [← inv_pow, inv_div]
  have hm' := dh.mulC L.flip (hm.pass_tail n1 hp k 10 (by omega)) n1
  have hr := (h.sob.tpass hp).tsub h.sob
  have hr' := hr.tame L dh (h.sup.pass_tail n1 hp (k/2) 10 (by unfold shoulder; omega))
    dc n1 (by unfold shoulder; omega) (R := N ^ (-sExp)*(N/q*A*B))
    (by dgrow [n1,hq]) (by dgrow [n1,hq,hs])
  refine ((hr'.add (hm'.trans (by dgrow [n1,hq,hs]))).tneg).congr (.of_forall ?_)
  intro
  ext x
  simp only [Pi.neg_apply, Pi.add_apply, ContinuousLinearMap.flip_apply, map_sub,
    Pi.sub_apply, sub_apply]
  abel

end Play

end Stat.D.Pitch

/-! ## Summation -/

namespace Micro.TorH

theorem tsum' {ι : Type} [Fintype ι] {z : Hy (ι → V 4 → E)}
    (h : ∀ i : ι, TorH b p k A (z i)) : TorH b p k A (∑ i, z i) :=
  ⟨(torGauge_evValid _).sum fun i _ => (h i).low, (torGauge_evValid _).sum fun i _ => (h i).high⟩

variable {z : Hy (ℕ → V 4 → E)}

private theorem ggeom {s : Hy ℝ}
    (h : ∀ i : Hy ℕ, z i ≲g[b, H[s]] A / 2 ^ i)
    (m : Hy ℕ) : (∑ i ∈ Finset.range m, z i) ≲g[b, H[s]] A := by
  refine ((torGauge_evValid _).hsum (w := fun i => A / 2 ^ i) (fun i _ => h i)).trans ?_
  have : Ev (|∑ i ∈ Finset.range m, abs (A / 2 ^ i)| ≤ |A| * 2) := by
    refine Ev.of_forall ?_
    intro
    rw [abs_of_nonneg (Finset.sum_nonneg (by intros; positivity))]
    simp only [div_eq_mul_inv, ← inv_pow, abs_mul, abs_pow,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹), ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [geom_sum_eq (by norm_num), div_le_iff_of_neg (by norm_num)]
    linarith only [show 0 ≤ (2⁻¹ : ℝ)^m by positivity]
  ugrow [this]

theorem tgeom (h : ∀ i : Hy ℕ, TorH b p k (A / 2 ^ i) (z i)) (m : Hy ℕ) :
    TorH b p k A (∑ i ∈ Finset.range m, z i) :=
  ⟨ggeom (fun i => (h i).low) m,
    ggeom (fun i => (h i).high.trans (by ugrow [])) m⟩

theorem tfatou (hk : 2 < k) (h : ∀ i : Hy ℕ, TorH b p k A (z i))
    (ht : Ev (Tendsto z atTop (𝓝 f))) : TorH b p k A f := by
  obtain ⟨C,hc,_,hl⟩ := (torGauge_evValid _).uniform (fun _ => True)
    z (fun _ => A) (fun i _ => (h i).low)
  obtain ⟨D,hd,_,hh⟩ := (torGauge_evValid _).uniform (fun _ => True)
    z (fun _ => p ^ (k:ℝ) * A) (fun i _ => (h i).high)
  have hb : Ev (TorBall (sob k) f (D * |p ^ (k:ℝ) * A|) ∧ TorBall (sob 0) f (C * |A|)) := by
    filter_upwards [hl,hh,ht] with _ hl hh ht
    have fits := fits_one_sob (show (4 : ℕ) / (2:ℝ) < k by norm_num; exact_mod_cast hk)
    exact (isClosed_inter_torBall fits _ _ _).mem_of_tendsto ht
      (Eventually.of_forall fun i => ⟨hh i trivial,hl i trivial⟩)
  exact ⟨⟨_,hb.mono (·.2),by ugrow [hc]⟩,⟨_,hb.mono (·.1),by ugrow [hd]⟩⟩

end Micro.TorH

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
