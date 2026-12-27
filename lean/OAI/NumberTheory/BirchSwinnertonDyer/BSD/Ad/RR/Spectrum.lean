module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR.Obs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Standard

/-! # Constructing the obstruction spectrum

Choose a small web from uniform charts, so any small disk can present a
local pole with uniformly bounded error on all web patches after cutting.
Compute the simple-pole obstruction by a power series. Its coefficients
give the obstructions for higher poles.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
open Set Filter Topology Metric RS
open scoped Classical

variable {X : Type} [MetricSpace X] [Surface X]

open scoped NNReal ENNReal

structure Atlas (X : Type) [MetricSpace X] [Surface X] where
  k : ℝ≥0
  hk : 1 ≤ k
  c : X → Chart X
  center : ∀ x, c x 0 = x
  std : ∀ x, Standard (c x) 4 k

lemma atlas_exists (X : Type) [MetricSpace X] [Surface X] [GoodMetric X] [CompactSpace X] :
    Nonempty (Atlas X) := by
  obtain ⟨k,hk,h⟩ := compact_standard (isCompact_univ (X:=X)) (r:=4) (by norm_num)
  choose c h0 husing using (fun x => h x trivial)
  exact ⟨k,hk,c,h0,husing⟩

namespace Atlas

variable (a : Atlas X) {x y i : X}

def d : ℝ := 1 / a.k

def r : ℝ := a.d / a.k

lemma k_ge : (1:ℝ) ≤ a.k := by exact_mod_cast a.hk
lemma kp : 0 < (a.k : ℝ) := zero_lt_one.trans_le a.k_ge
lemma dp : 0 < a.d := div_pos one_pos a.kp
lemma rp : 0 < a.r := div_pos a.dp a.kp

lemma r_le : a.r ≤ 4 :=
  (div_le_self a.dp.le a.k_ge).trans ((div_le_self zero_le_one a.k_ge).trans (by norm_num))

def w : Web X where
  U i := ball i a.d
  isOpen _ := isOpen_ball
  cover _ := mem_ball_self a.dp

def core (x : X) := ball x (4*a.d)
def edge (x : X) := a.core x \ ball x (2*a.d)
def far (x i : X) := 3*a.d ≤ dist i x

def t (x : X) := ((a.c x).symm : X → ℂ)

lemma near_core (hi : ¬a.far x i) (hy : y ∈ a.w.U i) : y ∈ a.core x := by
  have : dist i x < 3*a.d := not_le.mp hi
  exact (dist_triangle y i x).trans_lt (by linarith [show dist y i < a.d from hy])

lemma far_out (hi : a.far x i) (hy : y ∈ a.w.U i) : y ∉ ball x (2*a.d) := by
  intro (h : dist y x < _)
  unfold far at hi
  linarith [dist_triangle i y x, dist_comm i y, show dist y i < a.d from hy]

lemma src0 (x : X) : 0 ∈ (a.c x).source :=
  (a.std x).domain (mem_closedBall_self (by norm_num))

lemma core_im (hy : y ∈ a.core x) : y ∈ a.c x '' closedBall 0 4 := by
  apply (a.std x).inner_closed (by exact_mod_cast a.kp) le_rfl
  rw [a.center, show 4 / (a.k : ℝ) = 4 * a.d by unfold d; ring]
  exact ball_subset_closedBall hy

lemma target (hy : y ∈ a.core x) : y ∈ (a.c x).target := by
  obtain ⟨_,hz,rfl⟩ := a.core_im hy
  exact (a.c x).map_source ((a.std x).domain hz)

lemma near {z : ℂ} (x : X) (hz : ‖z‖ < a.r) :
    z ∈ (a.c x).source ∧ a.c x z ∈ ball x (2*a.d) := by
  have h : z ∈ closedBall 0 a.r := mem_closedBall_zero_iff.mpr hz.le
  refine ⟨(a.std x).domain (closedBall_subset_closedBall a.r_le h), ?_⟩
  have := (a.std x).outer a.r_le (mem_image_of_mem _ h)
  rw [a.center, r, mul_div_cancel₀ _ a.kp.ne'] at this
  exact closedBall_subset_ball (by linarith [a.dp]) this

lemma edge_norm (hy : y ∈ a.edge x) : a.r ≤ ‖a.t x y‖ := by
  by_contra! he
  obtain ⟨_,h⟩ := a.near x he
  exact hy.2 ((a.c x).right_inv (a.target hy.1) ▸ h)

def entry (x : X) (p : X → ℂ) (j : X × X) : ℂ :=
  if a.far x j.1 ∧ j.2 ∈ a.edge x then -p j.2 else 0

/-- Cutting lemma: any single pole model meromorphic on the core,
holomorphic away from one point in the inner half-core. If b is the
correction on far patches then its projection is the obstruction. -/
lemma cut {p : X → ℂ} {b : Web.B X} (hy : y ∈ ball x (2*a.d))
    (hp : ∀ z ∈ a.core x, z ≠ y → HolAt p z)
    (hb : ∀ j, b j = a.entry x p j) :
    a.w.Block y p (a.w.proj b) := by
  let f := (a.core x).indicator (fill p)
  refine ⟨b,f,?_,rfl⟩
  intro i z hz
  change HolAt (_ - fill (one y p z)) z
  by_cases hi : a.far x i
  · have h : ∀ w ∈ a.w.U i, Web.row b i w + f w = 0 := by
      intro w hw
      unfold Web.row
      rw [hb,entry]
      have hout := a.far_out hi hw
      by_cases hw' : w ∈ a.core x
      · rw [_root_.ite_eq_left ⟨hi,hw',hout⟩]
        have hne : w ≠ y := by rintro rfl; contradiction
        simp [f, hw', (hp w hw' hne).fill_eq]
      · rw [_root_.ite_eq_right (fun h => hw' h.2.1)]
        simp [f,hw']
    have hne : z ≠ y := by rintro rfl; exact a.far_out hi hz hy
    rw [one, _root_.ite_eq_right hne, map_zero, sub_zero]
    exact (holAt_const (y:=(0:ℂ))).congr
      (EventuallyEq.symm (Eventually.mono ((a.w.isOpen i).mem_nhds hz) h))
  · have he : Web.row b i + f =ᶠ[𝓝 z] fill p := by
      filter_upwards [(a.w.isOpen i).mem_nhds hz] with w hw
      simp [Web.row, hb, entry, hi, f, a.near_core hi hw]
    by_cases hne : z=y
    · rw [one, _root_.ite_eq_left hne]
      refine (holAt_const (y:=(0:ℂ))).congr ?_
      filter_upwards [he] with w hw using (sub_eq_zero.mpr hw).symm
    · rw [one, _root_.ite_eq_right hne,map_zero,sub_zero]
      exact (hp z (a.near_core hi hz) hne).depth.fill_hol.congr he.symm

def pole (x : X) (n : ℕ) (y : X) : ℂ := ((a.t x y)⁻¹)^(n+1)

lemma norm_entry (x : X) (n : ℕ) (j) : ‖a.entry x (a.pole x n) j‖ ≤ (a.r⁻¹) ^ (n+1) := by
  rw [entry]
  split
  · rename_i h
    rw [norm_neg,pole,norm_pow,norm_inv]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ a.rp (a.edge_norm h.2)) _
  · rw [norm_zero]; have := a.rp; positivity

def col (x : X) (n : ℕ) : Web.B X :=
  ⟨a.entry x (a.pole x n), memℓp_infty ⟨a.r⁻¹ ^ (n+1), by rintro _ ⟨j,rfl⟩; exact a.norm_entry x n j⟩⟩

lemma norm_col (x : X) (n : ℕ) : ‖a.col x n‖ ≤ a.r⁻¹ ^ (n+1) :=
  lp.norm_le_of_forall_le (by have := a.rp; positivity) (a.norm_entry x n)

def disk (x : X) : Wheel (Web.B X) a.r where
  c := a.col x
  pos := a.rp
  bound := by
    refine ⟨a.r⁻¹, fun n =>
      (mul_le_mul_of_nonneg_right (a.norm_col x n) (pow_nonneg a.rp.le n)).trans ?_⟩
    rw [pow_succ',mul_assoc, ← mul_pow, inv_mul_cancel₀ a.rp.ne', one_pow, mul_one]

lemma disk_apply (x : X) {z : ℂ} (hz : ‖z‖ < a.r) (j : X × X) :
    (a.disk x).fn z j = a.entry x (fun y => (a.t x y - z)⁻¹) j := by
  let L := lp.evalCLM ℂ (fun _ => ℂ) ∞ j
  apply (L.hasSum ((a.disk x).hasSum hz)).unique
  simp_rw [map_smul]
  change HasSum (fun n => z^n * a.entry x (a.pole x n) j) _
  unfold entry
  split
  · rename_i h
    have ht := a.rp.trans_le (a.edge_norm h.2)
    have hq : ‖z / a.t x j.2‖ < 1 := by
      rw [norm_div, div_lt_one ht]
      exact hz.trans_le (a.edge_norm h.2)
    have hs := ((hasSum_geometric_of_norm_lt_one hq).mul_right (a.t x j.2)⁻¹).neg
    rw [← mul_inv, sub_mul, div_mul_cancel₀ _ (norm_pos_iff.mp ht), one_mul] at hs
    simpa [pole,pow_succ,div_eq_mul_inv,mul_pow,mul_assoc] using hs
  · simp [hasSum_zero]

lemma hol_simple (x : X) (z : ℂ) (y : X) (hy : y ∈ a.core x) (hne : y ≠ a.c x z) :
    HolAt (fun u => (a.t x u - z)⁻¹) y := by
  refine (((a.c x).symm.holAt (a.target hy)).fun_sub holAt_const).fun_inv
    (sub_ne_zero.mpr ?_)
  rintro rfl
  exact hne ((a.c x).right_inv (a.target hy)).symm

lemma block (x : X) (n : ℕ) : a.w.Block x (a.pole x n) (a.w.proj (a.col x n)) := by
  refine a.cut (x:=x) (mem_ball_self (by have := a.dp; positivity)) ?_ (fun _ => rfl)
  intro y hy hne
  have hp := a.hol_simple x 0 y hy (by rwa [a.center])
  simpa only [sub_zero] using! hp.fun_pow (n+1)

lemma block_simple (x : X) {z : ℂ} (hz : ‖z‖ < a.r) :
    a.w.Block (a.c x z) (fun u => (a.t x u - z)⁻¹) (a.w.proj ((a.disk x).fn z)) :=
  a.cut (a.near x hz).2 (a.hol_simple x z) (a.disk_apply x hz)

lemma t_ét (x : X) : ÉtAt (a.t x) x :=
  (a.c x).symm.étAt (by simpa [a.center] using (a.c x).map_source (a.src0 x))

lemma t_center (x : X) : a.t x x = 0 := by
  simpa only [t,a.center] using (a.c x).left_inv (a.src0 x)

lemma sharp (x : X) (n : ℕ) : Sharp x (mode n) (a.pole x n) := by
  rw [show mode n = (↑(n+1) : ℤ) * -1 by unfold mode; push_cast; ring]
  exact ((a.t_ét x).sharp (a.t_center x)).inv.pow (n+1)

lemma ride (x : X) {z : ℂ} (hz : ‖z‖ < a.r) :
    ∃ d : ℂ, d ≠ 0 ∧ ‖d‖ ≤ a.k * (a.k:ℝ) ∧
      a.w.proj ((a.disk x).fn z) = d • a.w.proj (a.col (a.c x z) 0) := by
  have hs := (a.near x hz).1
  let y := a.c x z
  refine ⟨_, (étAt_complex.mp ((a.t_ét y).comp ((a.c x).étAt hs))).2, ?_, ?_⟩
  · let S := a.c y '' closedBall 0 4
    have hs' : S ∈ 𝓝 y := by
      simpa only [a.center] using
        (a.c y).image_mem_nhds (a.src0 y) (closedBall_mem_nhds 0 (by norm_num : (0:ℝ)<4))
    have h : closedBall 0 4 ∩ a.c x ⁻¹' S ∈ 𝓝 z :=
      inter_mem (mem_of_superset (isOpen_ball.mem_nhds (by simpa using hz.trans_le a.r_le)) ball_subset_closedBall)
        ((a.c x).continuousAt hs hs')
    exact norm_deriv_le_of_lipschitzOn h ((a.std y).lip'.comp
      ((a.std x).lip.mono inter_subset_left) (fun _ hz => hz.2))
  · apply (a.block_simple x hz).eq ((a.block y 0).smul _)
    rw [show a.pole y 0 = (fun u => (a.t y u)⁻¹) by ext; simp [pole]]
    exact pole_change (a.c x) hs (a.t_ét y) (a.t_center y)

variable [CompactSpace X] [ConnectedSpace X]

def loom : Loom X a.w.Q where
  r := a.r
  pos := a.rp
  c x := a.c x
  center x := by simpa [a.center] using ((a.c x).continuousAt (a.src0 x)).tendsto
  inner t ht h := by
    refine ⟨t/a.k, div_pos ht a.kp, fun x => ?_⟩
    simpa [a.center] using (a.std x).inner_ball (by exact_mod_cast a.kp) (h.trans a.r_le)
  q x := (a.disk x).map a.w.proj
  bounded := ⟨_, fun x => (a.w.norm_proj_le _).trans (a.norm_col x 0)⟩
  ride := by
    refine ⟨_,mul_pos a.kp a.kp, fun x z hz => ?_⟩
    rw [Wheel.fn_map _ _ hz]
    exact a.ride x hz

def spectrum : Spectrum X where
  w := a.w
  l := a.loom
  pole := a.pole
  sharp := a.sharp
  block := a.block

end Atlas

lemma spectrum_exists (X : Type) [MetricSpace X] [Surface X] [GoodMetric X]
    [CompactSpace X] [ConnectedSpace X] : Nonempty (Spectrum X) :=
  (atlas_exists X).map (fun a => a.spectrum)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
