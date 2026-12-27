module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Globe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Lines
import Mathlib.Analysis.Complex.PhragmenLindelof

/-!
# Completed Mellin transform
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment

open Filter
open scoped Topology Real Complex

open MeasureTheory
open scoped Classical ComplexConjugate

/-- Log √N/(2π). -/
def scale (N : ℕ+) := ht N / 2 - Real.log (2*π)

lemma scale_sq (N q : ℕ+) : scale (N*q^2) = scale N + ht q := by
  unfold scale; rw [ht_mul,ht_pow]; push_cast; ring

namespace Globe

variable (G : Globe)

/-- Point on imaginary axis. -/
def ordinate (x : ℝ) := rexp (x - ht G.N / 2)

def beacon (x : ℝ) :=
  cexp (x - scale G.N) * G.f (G.ordinate x)

lemma beacon_reflect (x : ℝ) :
    G.beacon (-x) = G.root * conj (G.beacon x) := by
  have e : G.ordinate (-x) = 1 / (G.N * G.ordinate x) := by
    nth_rw 1 [ordinate]
    rw [← exp_ht,ordinate, ← Real.exp_add, one_div,← Real.exp_neg]
    congr 1
    ring
  rw [beacon,beacon,e,G.fricke (y := G.ordinate x) (Real.exp_pos _),map_mul,← Complex.exp_conj]
  simp only [map_sub,Complex.conj_ofReal, Complex.ofReal_neg]
  unfold ordinate
  rw [← cexp_ht, Complex.ofReal_exp, sq]
  simp only [fuse]
  congr 1
  · ring
  · push_cast; ring

def ray (x : ℝ) (n : ℕ+) :=
  G.a n * cexp (-ht n/2) * g (ht n - scale G.N + x)


lemma beacon_sum (x : ℝ) : HasSum (G.ray x) (G.beacon x) := by
  refine ((G.qexp (y := G.ordinate x) (Real.exp_pos _)).mul_left _).congr_fun fun n => ?_
  have eq : rexp (ht n - scale G.N + x) = 2 * π * n * G.ordinate x := by
    rw [← exp_ht, ordinate,
      ← Real.exp_log (show 0 < 2*π by positivity), ← Real.exp_add, ← Real.exp_add]
    unfold scale; ring_nf
  rw [ray,g,eq]
  -- keep ordinate as opaque
  push_cast
  simp only [fuse]
  congr 1 <;> ring

/-- Summable majorant at offset u from the center. -/
structure Coast (u : ℝ) (c : ℕ+ → ℝ) : Prop where
  pos : 0 ≤ u
  pays : Pays c
  tab (n) : Tab (G.a n) (c n + (1/2 + u)*ht n)

variable {G} {c : ℕ+ → ℝ} {u : ℝ}

lemma coast_right (G : Globe) (hu : 1 < u) : ∃ c, G.Coast u c :=
  let ⟨C,h⟩ := G.growth
  ⟨_, by linarith, (pays_ht (-u) (by linarith)).const_add C,
    fun n => (h n).mono (by linarith)⟩

lemma coast_near (s : Setup) (hu : 1/2 < u) :
    ∃ c, ∀ G : Globe, G.Shadows s → G.Coast u c := by
  let e := (u-1/2)/2
  have pos : 0 < e := by unfold e; linarith
  obtain ⟨C,hc⟩ := uniform_growth (q := 1/2 + e) (by linarith)
  obtain ⟨D,hd⟩ := s.growth e pos
  let E := Equiv.ofBijective _ (soft_split s.M0)
  have pair := ((pays_soft_all s.M0 (p := -1/2-e) (by linarith)).const_add C).prod
    (((pays_ht (-1-e) (by linarith)).sub (fun n => n.Coprime s.M0)).const_add D)
  refine ⟨_, fun G sh => ⟨by linarith,pair.comp _ E.symm.injective,?_⟩⟩
  intro n
  obtain ⟨⟨i,j⟩,rfl⟩ := E.surjective n
  have t : Tab (G.a j) (D + e * ht j.1) := (sh j j.2).trans (hd j).le
  rw [E.symm_apply_apply, show E (i,j) = i.1 * j.1 from rfl,
    G.mult (i.2.cp j.2),ht_mul]
  exact ((hc G i).mul t).mono (by unfold e; linarith)


lemma Coast.ray_tab (h : G.Coast u c) {p : ℝ} (hp : u ≤ p) :
    ∃ C, ∀ x n, Tab (G.ray x n) (C - p*x + c n) := by
  refine ⟨(1+p)^2 + p * scale G.N,fun x n => ?_⟩
  refine (((h.tab n).mul (tab_exp _)).mul (g_tab p (by linarith [h.pos]) _)).mono ?_
  rw [Complex.div_ofNat_re,Complex.neg_re,Complex.ofReal_re]
  linarith [mul_le_mul_of_nonneg_right hp (ht_nonneg n)]

lemma ray_sum (G : Globe) : G.beacon = fun x => ∑' n, G.ray x n :=
  funext fun _ => (G.beacon_sum _).tsum_eq.symm

lemma beacon_cont (G : Globe) : Continuous G.beacon := by
  obtain ⟨c,h⟩ := coast_right G (u := 2) (by norm_num)
  obtain ⟨C,hC⟩ := h.ray_tab le_rfl
  rw [G.ray_sum, continuous_iff_continuousAt]
  intro x
  refine (h.pays.const_add (C-2*(x-1))).cont (f := fun n t => G.ray t n) ?_
  filter_upwards [lt_mem_nhds (show x-1 < x by linarith)] with y hy n
  exact ⟨by unfold ray; fun_prop,(hC y n).mono (by linarith)⟩

lemma beacon_bound (G : Globe) (p : ℝ) (hp : 1 < p) :
    ∃ C, ∀ x, Tab (G.beacon x) (C - p*|x|) := by
  obtain ⟨c,h⟩ := coast_right G hp
  obtain ⟨C,hC⟩ := h.ray_tab le_rfl
  refine ⟨fee c + C,fun x => ?_⟩
  have eq : ‖G.beacon |x|‖ = ‖G.beacon x‖ := by
    rcases abs_choice x with e|e
    · rw [e]
    · simp [e,G.beacon_reflect,G.root_norm]
  rw [Tab, ← eq,G.ray_sum,add_sub_assoc]
  exact h.pays.total _ (hC _)

def compL (G : Globe) (z : ℂ) :=
  ∫ x, G.beacon x * cexp (z*x)

lemma compL_reflect (G : Globe) (z : ℂ) :
    G.compL (-conj z) = G.root * conj (G.compL z) := by
  rw [compL,compL, ← integral_neg_eq_self (fun x => G.beacon x * cexp (-conj z*x)),
    ← integral_conj, ← integral_const_mul]
  congr 1
  ext1 x
  rw [G.beacon_reflect,map_mul, ← Complex.exp_conj,map_mul,
    Complex.conj_ofReal,Complex.ofReal_neg,neg_mul_neg,mul_assoc]

lemma basin (G : Globe) (p : ℝ) (hp : 0 < p) :
    ∃ C, ∀ z : ℂ, |z.re| ≤ p → ∀ x : ℝ, Tab (G.beacon x * cexp (z*x)) (C - 1*|x|) := by
  obtain ⟨C,h⟩ := G.beacon_bound (p+1) (by linarith)
  refine ⟨C,fun z hz x => ((h x).mul (tab_exp _)).mono ?_⟩
  rw [Complex.re_mul_ofReal]
  linarith [le_abs_self (z.re*x), abs_mul z.re x,
    mul_le_mul_of_nonneg_right hz (abs_nonneg x)]


lemma compL_bounded (G : Globe) (p : ℝ) (hp : 0 < p) :
    ∃ M : ℝ, ∀ z : ℂ, |z.re| ≤ p → ‖G.compL z‖ ≤ M :=
  let ⟨C,h⟩ := G.basin p hp
  ⟨_,fun z hz => (tab_integral one_pos C (h z hz)).le⟩

@[fun_prop] lemma diff_compL (G : Globe) : Differentiable ℂ G.compL := by
  intro z
  obtain ⟨C,h⟩ := G.basin (|z.re|+1) (by positivity)
  refine integral_diff (F := fun z x => G.beacon x * cexp (z*x)) one_pos C ?_
  filter_upwards [Complex.continuous_re.abs.continuousAt.eventually
    (gt_mem_nhds (show |z.re| < _+1 from lt_add_one _))] with w hw
  exact ⟨G.beacon_cont.mul (by fun_prop),fun x => ⟨by fun_prop,h w hw.le x⟩⟩

/-- Uncompleted series in centered coordinates. -/
def std (G : Globe) (z : ℂ) :=
  cexp (-z * scale G.N) * (Complex.Gamma (1+z))⁻¹ * G.compL z

@[fun_prop] lemma diff_std (G : Globe) : Differentiable ℂ G.std := by
  unfold std
  have : Differentiable ℂ (fun z => (Complex.Gamma (1+z))⁻¹) :=
    Complex.differentiable_one_div_Gamma.comp (differentiable_const _ |>.add differentiable_id)
  fun_prop


variable {z : ℂ}

lemma compL_eq (G : Globe) (hz : -1 < z.re) :
    G.compL z = cexp (z * scale G.N) * Complex.Gamma (1+z) * G.std z := by
  have ne := Complex.Gamma_ne_zero_of_re_pos (s := 1+z) (by simp; linarith)
  rw [std,neg_mul,Complex.exp_neg]
  field_simp

def term (G : Globe) (z : ℂ) (n : ℕ+) :=
  G.a n * cexp ((-1/2-z)*ht n)

lemma Coast.std_sum (h : G.Coast u c) (hz : u < z.re) :
    HasSum (G.term z) (G.std z) := by
  let p := z.re-u
  have pos : 0 < p := sub_pos.mpr hz
  have gh : -1 < z.re := by linarith [h.pos]
  obtain ⟨A,hA⟩ := h.ray_tab le_rfl
  obtain ⟨B,hB⟩ := h.ray_tab (show u ≤ z.re + p by linarith)
  have bill (n) (x : ℝ) :
      Tab (G.ray x n * cexp (z*x)) (max A B + c n - p*|x|) := by
    rcases le_total x 0 with hx|hx
    · refine ((hA x n).mul (tab_exp _)).mono ?_
      rw [Complex.re_mul_ofReal, abs_of_nonpos hx]; unfold p
      linarith [le_max_left A B]
    · refine ((hB x n).mul (tab_exp _)).mono ?_
      rw [Complex.re_mul_ofReal, abs_of_nonneg hx]
      linarith [le_max_right A B]
  have s := (h.pays.const_add (max A B)).integral pos
    (f := fun n x => G.ray x n * cexp (z*x)) (by intro; unfold ray; fun_prop) bill
  simp only [tsum_mul_right, (G.beacon_sum _).tsum_eq] at s
  rw [std,compL]
  refine (s.mul_left _).congr_fun fun n => ?_
  simp only [ray,mul_assoc]
  rw [integral_const_mul,integral_const_mul,g_shift gh,term]
  have ne := Complex.Gamma_ne_zero_of_re_pos (s := 1+z) (by simp; linarith)
  simp only [fuse]
  congr 1
  · field_simp
  · push_cast; ring

lemma std_sum (G : Globe) (hz : 1 < z.re) :
    HasSum (G.term z) (G.std z) :=
  let ⟨_,h1,h2⟩ := exists_between hz
  let ⟨_,hc⟩ := coast_right G h1
  hc.std_sum h2

lemma near_sum {s : Setup} (sh : G.Shadows s) (hz : 1/2 < z.re) :
    HasSum (G.term z) (G.std z) :=
  let ⟨_,h1,h2⟩ := exists_between hz
  let ⟨_,hc⟩ := coast_near s h1
  (hc G sh).std_sum h2

lemma Coast.right (h : G.Coast u c) (hz : u < z.re) :
    Tab (G.std z) (fee c) := by
  apply le_trans _ (le_fee _)
  refine (h.std_sum hz).norm_le_of_bounded h.pays.hasSum fun n =>
    (((h.tab n).mul (tab_exp _)).mono ?_).le
  simp; nlinarith [ht_nonneg n]


/-! ## Convexity -/

private def debit (b t : ℝ) :=
  (1/2+b)*wind t - π/2 * |t|

private lemma debit_shift {b : ℝ} (hb : 0 ≤ b) (t u : ℝ) :
    debit b t - (t-u)^2 ≤ debit b u + ((1/2+b+π/2)/2)^2 := by
  have w := wind_add u (t-u)
  rw [show u+(t-u) = t by ring] at w
  unfold debit
  linarith [mul_le_mul_of_nonneg_left
    (show wind t ≤ wind u + |t-u| by linarith [wind_le (t-u)])
    (show 0 ≤ 1/2+b by positivity),
    mul_le_mul_of_nonneg_left ((abs_sub_le_iff.mp (abs_abs_sub_abs_le_abs_sub t u)).2)
      Real.pi_pos.le, sq_nonneg (|t-u|-(1/2+b+π/2)/2), sq_abs (t-u)]

private lemma edge {u b : ℝ} (hu : 0 ≤ u) (hub : u < b) :
    ∃ D, ∀ {G : Globe} {c : ℕ+ → ℝ}, G.Coast u c → ∀ w : ℂ, |w.re| = b →
      Tab (G.compL w) (fee c + D + b * scale G.N + debit b w.im) := by
  have hb := hu.trans_lt hub
  obtain ⟨D,g⟩ := gamma_est (1+b) (1+b) (by positivity)
  refine ⟨D,fun {G c} h w hw => ?_⟩
  have right (z : ℂ) (hz : z.re = b) :
      Tab (G.compL z) (fee c + D + b * scale G.N + debit b z.im) := by
    have l : (1+z).re = 1+b := by simp [hz]
    rw [G.compL_eq (by linarith)]
    refine (((tab_exp _).mul (g _ l.ge l.le).1).mul (h.right (by linarith))).mono ?_
    rw [Complex.re_mul_ofReal,hz,l]
    simp [debit]; linarith
  rcases (abs_eq hb.le).mp hw with r|l
  · exact right w r
  · have q := right (-conj w) (by simp [l])
    simpa [Tab,G.compL_reflect,G.root_norm] using q


private lemma band {u b : ℝ} (hu : 0 ≤ u) (hub : u < b) :
    ∃ D, ∀ {G : Globe} {c : ℕ+ → ℝ}, G.Coast u c → ∀ z : ℂ, |z.re| ≤ b →
      Tab (G.compL z) (fee c + D + b * scale G.N + debit b z.im) := by
  have hb := hu.trans_lt hub
  obtain ⟨D,e⟩ := edge hu hub
  let D' := D + (2*b)^2 + ((1/2+b+π/2)/2)^2
  refine ⟨D',fun {G c} h z hz => ?_⟩
  let f (w : ℂ) := G.compL w * cexp ((w-z)^2)
  have diff : Differentiable ℂ f := by unfold f; fun_prop
  have cost (w : ℂ) (hw : |w.re| ≤ b) :
      Tab (cexp ((w-z)^2)) ((2*b)^2 - (w.im-z.im)^2) := by
    refine (tab_exp _).mono ?_
    rw [sq,Complex.mul_re, Complex.sub_re, Complex.sub_im, ← sq, ← sq]
    rw [← sq_abs (w.re-z.re)]
    gcongr
    linarith [abs_sub w.re z.re]
  have bd (w : ℂ) (hw : |w.re| = b) :
      Tab (f w) (fee c + D' + b * scale G.N + debit b z.im) := by
    refine ((e h w hw).mul (cost w hw.le)).mono ?_
    unfold D'
    linarith [debit_shift hb.le w.im z.im]
  rw [show G.compL z = f z by simp [f]]
  obtain ⟨zl,zr⟩ := abs_le.mp hz
  refine PhragmenLindelof.vertical_strip diff.diffContOnCl ?_
    (fun w l => bd w (by rw [l,abs_neg,abs_of_pos hb]))
    (fun w r => bd w (by rw [r,abs_of_pos hb])) zl zr
  obtain ⟨M,hm⟩ := G.compL_bounded b hb
  refine ⟨0, by rw [sub_neg_eq_add]; positivity, 0,
    Asymptotics.isBigO_iff.mpr ⟨rexp (M+(2*b)^2),?_⟩⟩
  refine Eventually.filter_mono inf_le_right (eventually_principal.mpr ?_)
  intro w hw
  have q := abs_lt.mpr hw
  simp only [zero_mul,Real.exp_zero,norm_one,mul_one]
  have t : Tab (G.compL w) M := (hm w q.le).trans (le_fee _)
  exact (t.mul (cost w q.le)).mono (by simp [sq_nonneg])


lemma compL_rapid (G : Globe) (p q : ℝ) :
    ∃ C, ∀ z : ℂ, |z.re| ≤ p → Tab (G.compL z) (C - q * wind z.im) := by
  let b := max 3 p
  have hb : 2 < b := (by norm_num : (2:ℝ)<3).trans_le (le_max_left _ _)
  obtain ⟨c,hc⟩ := coast_right G (show (1:ℝ)<2 by norm_num)
  obtain ⟨D,hD⟩ := band (by norm_num) hb
  let r := 1/2+b+q
  refine ⟨fee c + D + b * scale G.N + (|r|^2 + 1),fun z hz =>
    (hD hc z (hz.trans (le_max_right ..))).mono ?_⟩
  have h := (mul_le_mul_of_nonneg_right (le_abs_self r) (wind_nonneg z.im)).trans
    (wind_loss _ (abs_nonneg _) _)
  unfold r at *
  unfold debit
  linarith [mul_le_mul_of_nonneg_right Real.two_le_pi (abs_nonneg z.im)]

theorem convexity (s : Setup) {b : ℝ} (hb : 1/2 < b) (hb' : b < 1) :
    ∃ C, ∀ (G : Globe), G.Shadows s → ∀ z : ℂ, -b ≤ z.re →
      Tab (G.std z) (C + max 0 (b-z.re) * (ht G.N/2 + wind z.im)) := by
  obtain ⟨u,hu,ub⟩ := exists_between hb
  obtain ⟨c,hc⟩ := coast_near s hu
  obtain ⟨D,hD⟩ := band (by linarith) ub
  obtain ⟨C,g⟩ := gamma_est (1-b) (1+b) (by linarith)
  refine ⟨fee c + |D+C|,fun G sh z zl => ?_⟩
  rcases le_total b z.re with h|h
  · rw [max_eq_left (by linarith),zero_mul,add_zero]
    exact ((hc G sh).right (ub.trans_le h)).mono (le_add_of_nonneg_right (abs_nonneg _))
  · rw [max_eq_right (by linarith),std]
    refine (((tab_exp _).mul (g (1+z) (by simp; linarith) (by simpa)).2).mul
      (hD (hc G sh) z (abs_le.mpr ⟨zl,h⟩))).mono ?_
    rw [Complex.re_mul_ofReal,Complex.neg_re]
    simp only [scale,debit,Complex.add_re,Complex.one_re,Complex.add_im,Complex.one_im,zero_add]
    linarith [le_abs_self (D+C), mul_nonneg (sub_nonneg.mpr h)
      (Real.log_nonneg (show 1 ≤ 2*π by linarith [Real.two_le_pi]))]

end Globe

lemma Setup.compL_neg (s : Setup) (z : ℂ) :
    s.globe.compL (-z) = s.root * s.globe.compL z := by
  -- use reflected integral directly
  rw [Globe.compL,Globe.compL, ← integral_neg_eq_self
    (fun x => s.globe.beacon x * cexp (-z*x)), ← integral_const_mul]
  congr 1
  ext1 x
  have eq : conj (s.globe.beacon x) = s.globe.beacon x := by
    rw [Globe.beacon,map_mul,← Complex.exp_conj,map_sub,
      Complex.conj_ofReal,Complex.conj_ofReal]
    congr 1
    exact s.ray_real (y := s.globe.ordinate x) (Real.exp_pos _)
  rw [s.globe.beacon_reflect,eq,s.globe_root,Complex.ofReal_neg,neg_mul_neg,mul_assoc]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment
