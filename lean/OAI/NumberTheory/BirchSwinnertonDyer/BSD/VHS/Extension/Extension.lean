module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Cell.Cell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Periodic.Periodic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Travel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Ortho
import Mathlib.Analysis.Analytic.Constructions

/-!
A periodic holomorphic flag extends if centered packets of disks have
bounded charts in moderately ill-conditioned bases. By periodicity the
flag motion in each disk is rapidly decaying; after allowance for polynomial
basis changes, all motions on a tail can be summed in a fixed basis.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
open Set Filter Topology Matrix
open scoped Matrix.Norms.Operator ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Extension

variable {w : ι → ℤ} {F : ℂ → Fil ι} {e : ℝ}
local notation "M" => Matrix ι ι ℂ
open Metric

def tip (n : ℕ) := Complex.I * n

def Packets (w : ι → ℤ) (F : ℂ → Fil ι) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (K : ℕ) (a : ℝ), 0 < a ∧
    ∀ᶠ n in atTop, ∃ g : M, Frames w (F (tip n)) g ∧
      ‖g‖ ≤ (n:ℝ)^K ∧ ‖g⁻¹‖ ≤ (n:ℝ)^K ∧
      ∀ z ∈ closedBall (tip n) (a*n), HolFilAt w F z ∧
        ∃ A, Frames w (F z) (g*A) ∧ ‖A-1‖ < ε

private lemma fast (he : 0 < e) (per : Function.Periodic F e)
    (pk : Packets w F) :
    ∃ K : ℕ, ∀ᶠ n in atTop, ∃ g : M, Frames w (F (tip n)) g ∧
      ‖g‖ ≤ (n:ℝ)^K ∧ ‖g⁻¹‖ ≤ (n:ℝ)^K ∧
      ∀ z, dist z (tip n) ≤ e+1 →
        ∃ A, Frames w (F z) (g*A) ∧ ‖A-1‖ ≤ 1 / (n:ℝ)^(4*K+2) := by
  obtain ⟨ε,hε,ch⟩ := Cell.radius w
  obtain ⟨K,a,ha,p⟩ := pk ε hε
  refine ⟨K, ?_⟩
  filter_upwards [p,tendsto_natCast_atTop_atTop.eventually
      (Periodic.fast (E := M) ha he (e+1) (4*K+2)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((e+1)/a))]
    with n pn bt dn
  obtain ⟨g,fg,bg,ig,localF⟩ := pn
  let b := fun z => Cell.chart w g (F z)
  have ok (z) (hz : z ∈ closedBall (tip n) (a*n)) :
      AnalyticAt ℂ b z ∧ Frames w (F z) (g*b z) ∧ ‖b z - 1‖ ≤ 1/2 :=
    ch fg.isUnit (localF z hz).1 (localF z hz).2
  refine ⟨g,fg,bg,ig,fun z dz => ⟨b z,(ok z (dz.trans ((div_le_iff₀' ha).mp dn))).2.1,?_⟩⟩
  refine bt _ (fun z => b z - 1) (fun x hx =>
    ⟨(ok x hx).1.sub analyticAt_const, (ok x hx).2.2.trans (by norm_num)⟩) ?_ z dz
  intro i
  dsimp only [b]
  rw [per.nat_mul i _,Cell.center fg,sub_self]

private lemma shift {X Y : Fil ι} {r s t : ℝ} {g h A C : M}
    (fg : Frames w X g) (bg : ‖g‖ ≤ s) (ig : ‖g⁻¹‖ ≤ s)
    (fa : Frames w Y (g*A)) (ba : ‖A-1‖ ≤ t)
    (uh : IsUnit h) (bh : ‖h‖ ≤ s) (ih : ‖h⁻¹‖ ≤ s)
    (fc : Frames w X (h*C)) (bc : ‖C-1‖ ≤ r) (hr : r ≤ 1) :
    ∃ D, Frames w Y (h*D) ∧ ‖D - 1‖ ≤ r + 2 * (s^4 * t) := by
  let T := g⁻¹ * (h*C)
  let D := h⁻¹ * ((g*A) * T)
  have f : Frames w Y (h*D) := by
    rw [show h*D = g*A*T from mat_mul_cancel uh _]
    exact fa.mul_right ((mat_inv_unit fg.isUnit).mul fc.isUnit)
      (fg.transition fc)
  have bs := (norm_nonneg g).trans bg
  have bt := (norm_nonneg _).trans ba
  have ct : ‖C‖ ≤ 2 := (mat_cost C).trans (by linarith)
  have bT : ‖T‖ ≤ s * (s*2) :=
    (norm_mul_le ..).trans (mul_le_mul ig
      ((norm_mul_le ..).trans (mul_le_mul bh ct (norm_nonneg _) bs))
      (norm_nonneg _) bs)
  refine ⟨D,f,?_⟩
  have e : D-C = h⁻¹ * ((g*(A-1))*T) := by
    rw [mul_sub,mul_one,sub_mul,mul_sub,
        show g*T = h*C from mat_mul_cancel fg.isUnit _, mat_inv_mul_cancel uh]
  have o : ‖D-C‖ ≤ 2 * (s^4 * t) := by
    rw [e,show 2*(s^4*t) = s * ((s*t)*(s*(s*2))) by ring]
    exact (norm_mul_le ..).trans (mul_le_mul ih ((norm_mul_le ..).trans
      (mul_le_mul ((norm_mul_le ..).trans (mul_le_mul bg ba (norm_nonneg _) bs))
        bT (norm_nonneg _) (by positivity))) (norm_nonneg _) bs)
  linarith [norm_sub_le_norm_sub_add_norm_sub D C 1]

private lemma delta {K : ℕ} {x : ℝ} (hx : 1 ≤ x) :
    2 * ((x^K)^4 * (1 / x^(4*K+2))) ≤ 4/x - 4/(x+1) := by
  have p : 0 < x := by linarith
  rw [← pow_mul,Nat.mul_comm K,pow_add]
  field_simp
  linarith

private lemma cover (he : 0 < e) (per : Function.Periodic F e)
    (pk : Packets w F) (ε : ℝ) (hε : 0 < ε) :
    ∃ h : M, IsUnit h ∧ ∀ᶠ z in high,
      ∃ A, Frames w (F z) (h*A) ∧ ‖A-1‖ < ε := by
  obtain ⟨K,hK⟩ := fast he per pk
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hK.and
    (tendsto_natCast_atTop_atTop.eventually
     ((eventually_ge_atTop (5:ℝ)).and (eventually_gt_atTop (4/ε)))))
  obtain ⟨⟨h,fh,bh,ih,_⟩,h5,h4⟩ := hN N le_rfl
  have p : 0 < (N:ℝ) := by linarith
  have uh := fh.isUnit
  let r := fun n : ℕ => 4/(N:ℝ) - 4/(n:ℝ)
  have small (n) : r n ≤ 4/(N:ℝ) := sub_le_self _ (by positivity)
  let hit := fun z n => ∃ A, Frames w (F z) (h*A) ∧ ‖A-1‖ ≤ r n
  have step (n) (hn : N ≤ n) (pr : hit (tip n) n)
      (z) (hz : dist z (tip n) ≤ e+1) : hit z (n+1) := by
    have hle : (N:ℝ) ≤ n := by exact_mod_cast hn
    obtain ⟨g,fg,bg,ig,move⟩ := (hN _ hn).1
    obtain ⟨A,fa,ba⟩ := move z hz
    obtain ⟨C,fc,bc⟩ := pr
    have hr := (small n).trans (show 4/(N:ℝ) ≤ 1 from (div_le_iff₀ p).mpr (by linarith))
    obtain ⟨D,fd,bd⟩ := shift fg bg ig fa ba uh
      (bh.trans (by gcongr)) (ih.trans (by gcongr)) fc bc hr
    refine ⟨D,fd,bd.trans ?_⟩
    simp only [r,Nat.cast_add,Nat.cast_one]
    linarith [delta (K := K) (by linarith : 1 ≤ (n:ℝ))]
  have pr (n) (hn : N ≤ n) : hit (tip n) n := by
    induction n,hn using Nat.le_induction with
    | base => exact ⟨1,by simpa,by simp [r]⟩
    | succ n hn ih =>
      apply step n hn ih
      rw [dist_eq_norm,tip,tip,Nat.cast_add,Nat.cast_one,mul_add,mul_one,
          add_sub_cancel_left,Complex.norm_I]
      linarith
  refine ⟨h,uh, high_iff.mpr ⟨N, fun z hz => ?_⟩⟩
  obtain ⟨y,ey,hy,ef⟩ := Periodic.strip he per z
  let n := ⌊z.im⌋₊
  have hn : N ≤ n := Nat.le_floor hz
  have d : dist y (tip n) ≤ e+1 := by
    rw [dist_eq_norm]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp [tip,ey]
    exact add_le_add hy (abs_le.mpr ⟨by
      linarith [show (n:ℝ) ≤ z.im from Nat.floor_le (by linarith)],
      sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le⟩)
  obtain ⟨A,f,b⟩ := step n hn (pr n hn) y d
  have t : 4/(N:ℝ) < ε :=
    (div_lt_iff₀ p).mpr ((div_lt_iff₀' hε).mp h4)
  exact ⟨A,ef.symm ▸ f,b.trans_lt ((small _).trans_lt t)⟩

open Function.Periodic

private lemma lift (he : 0 < e) (per : Function.Periodic F e)
    (hol : ∀ᶠ z in high, HolFilAt w F z) (pk : Packets w F) :
    ∃ g : ℂ → M, AnalyticAt ℂ g 0 ∧ IsUnit (g 0) ∧
      ∀ᶠ z in high, Frames w (F z) (g (qParam e z)) := by
  obtain ⟨ε,hε,ch⟩ := Cell.radius w
  obtain ⟨h,uh,tail⟩ := cover he per pk ε hε
  let b := fun z => Cell.chart w h (F z)
  have ok : ∀ᶠ z in high, AnalyticAt ℂ b z ∧ Frames w (F z) (h*b z) ∧
      ‖b z - 1‖ ≤ 1/2 :=
    (hol.and tail).mono fun _ p => ch uh p.1 p.2
  have pb : Function.Periodic b e := fun z => congrArg (Cell.chart w h) (per z)
  obtain ⟨g,ag,eq⟩ := Periodic.descend he pb (C := 1+1/2) (ok.mono fun _ p =>
    ⟨p.1,(mat_cost _).trans (by gcongr; exact p.2.2)⟩)
  have t : Tendsto b high (𝓝 (g 0)) := (ag.continuousAt.tendsto.comp
    ((qParam_tendsto he).mono_right nhdsWithin_le_nhds)).congr eq
  have bd : ‖g 0 - 1‖ ≤ 1/2 := le_of_tendsto (t.sub_const 1).norm (ok.mono fun _ p => p.2.2)
  have u := isUnit_one_sub_of_norm_lt_one (show ‖1-g 0‖ < 1 by
    rw [norm_sub_rev]; linarith)
  rw [sub_sub_cancel] at u
  exact ⟨fun q => h*g q,analyticAt_const.mul ag,uh.mul u,
    ok.mono fun z p => by dsimp only; rw [eq]; exact p.2.1⟩

lemma tail_disk {P : ℂ → Prop} (hp : ∀ᶠ z in high, P z) :
    ∀ᶠ n in atTop, ∀ z ∈ closedBall (tip n) (1/2*n), P z := by
  obtain ⟨Y,hY⟩ := high_iff.mp hp
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*Y))] with n hn
  intro z hz
  rw [mem_closedBall,dist_comm,dist_eq_norm] at hz
  have hi := (Complex.im_le_norm _).trans hz
  simp [tip] at hi
  exact hY z (by linarith)

theorem extend (he : 0 < e) (per : ∀ᶠ z in high, F (z + e) = F z)
    (hol : ∀ᶠ z in high, HolFilAt w F z)
    (pk : ∀ ε : ℝ, 0 < ε → ∃ (K : ℕ) (a : ℝ), 0 < a ∧
      ∀ᶠ n in atTop, ∃ g : M, Frames w (F (tip n)) g ∧
        ‖g‖ ≤ (n:ℝ)^K ∧ ‖g⁻¹‖ ≤ (n:ℝ)^K ∧
        ∀ z ∈ closedBall (tip n) (a*n), ∃ A, Frames w (F z) (g*A) ∧ ‖A-1‖ < ε) :
    ∃ g : ℂ → M, AnalyticAt ℂ g 0 ∧ IsUnit (g 0) ∧
      ∀ᶠ z in high, Frames w (F z) (g (qParam e z)) := by
  obtain ⟨Y,hY⟩ := high_iff.mp per
  let G := fun z : ℂ => if Y < z.im then F z else F 0
  have perG : Function.Periodic G e := by
    intro z
    by_cases h : Y < z.im
    · simp [G,h,hY _ h.le]
    · simp [G,h]
  have c : ∀ᶠ z in high, F z = G z ∧ HolFilAt w G z := by
    filter_upwards [high_im.eventually (eventually_gt_atTop Y),hol] with z hz hf
    have eq : F =ᶠ[𝓝 z] G :=
      (Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)).mono
        fun _ h => (_root_.ite_eq_left h).symm
    exact ⟨eq.self_of_nhds,hf.congr eq⟩
  have pkG : Packets w G := by
    intro ε hε
    obtain ⟨K,a,ha,p⟩ := pk ε hε
    refine ⟨K,min a (1/2), by positivity, ?_⟩
    filter_upwards [p,tail_disk c] with n pn cn
    obtain ⟨g,fg,bg,ig,hg⟩ := pn
    rw [(cn _ (mem_closedBall_self (by positivity))).1] at fg
    refine ⟨g,fg,bg,ig,fun z hz => ?_⟩
    obtain ⟨eq,hzG⟩ := cn z (closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)) hz)
    refine ⟨hzG,?_⟩
    rw [← eq]
    exact hg z (closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)) hz)
  obtain ⟨g,a,u,hg⟩ := lift he perG (c.mono fun _ h => h.2) pkG
  exact ⟨g,a,u,(c.and hg).mono fun _ h => h.1.1.symm ▸ h.2⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Extension
