module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Contact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Density
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph

open P2 Real

open Set _root_.MeasureTheory MeasureTheory Filter
open scoped Pointwise ENNReal
variable {F : Level} {I J Y Z : Type} [Fintype Y] [Fintype Z]
variable {S : Sides F I Y} {T : Sides F J Z}
variable {bad : Finset Nat.Primes} {R L X C W H δ : ℝ}

lemma energy_sum {ι : Type} {p : ι → Profile} (hr : ∀ i, (p i).Regular F)
    (ha : Pairwise fun i j => Apart (p i) (p j)) (v : Finset ι) :
    (∑ i ∈ v, p i).energy ≤
      (∑ i ∈ v, (p i).energy) + (∑ i ∈ v, p i).mu * (∑ i ∈ v, p i).nu := by
  have hs : (∑ i ∈ v, p i).Regular F := .sum fun i _ => hr i
  have hb (i) (_ : i ∈ v) := (hr i).bv
  have hc : -2 * ∑ i ∈ v, (p i).energy ≤ (∑ i ∈ v, p i).contact (∑ i ∈ v, p i) := by
    rw [Profile.BV.contact_sum_left hb hs.bv, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [(hr i).bv.contact_sum_right hb]
    calc
      _ ≤ (p i).contact (p i) := by
        rw [Profile.contact_self]
        linarith only [mul_nonneg (Profile.mu_nonneg (hr i).nonneg)
          (Profile.nu_nonneg (hr i).nonneg)]
      _ = ∑ j ∈ ({i} : Finset ι), (p i).contact (p j) := by rw [Finset.sum_singleton]
      _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.singleton_subset_iff.mpr hi)
          (fun j _ hj => ?_)
        exact (hr i).phase.contact_nonneg (hr j).phase
          (ha (Ne.symm (mt Finset.mem_singleton.mpr hj))).ae
  rw [Profile.contact_self] at hc
  linarith only [hc]

lemma first_moment {ι : Type} [Fintype ι] {m f : ι → ℝ} {c : ℝ}
    (hm : ∀ i, 0 ≤ m i) (hm' : ∑ i, m i ≤ c)
    (hf : ∑ i, f i ^ 2 * m i ≤ c) :
    ∑ i, f i * m i ≤ c := by
  have h : ∑ i, 2 * (f i * m i) ≤ ∑ i, (f i ^ 2 * m i + m i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    linarith only [mul_nonneg (sq_nonneg (f i - 1)) (hm i)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  linarith only [h,hf,hm']

structure Probe (S : Sides F I Y) (T : Sides F J Z) (C : ℝ) where
  i : I
  j : J
  u : Y → ℝ
  v : Z → ℝ
  u_nn : ∀ y, 0 ≤ u y
  v_nn : ∀ z, 0 ≤ v z
  u_sq : ∑ y, u y ^ 2 * S.mass (i,y) ≤ 1
  v_sq : ∑ z, v z ^ 2 * (T.cell (j,z)).vol ≤ C

namespace Probe

variable (d : Probe S T C)

def p (y) := d.u y • S.P (d.i,y)
def P := ∑ y, d.p y
def P2 := ∑ y, (d.u y ^ 2) • S.P (d.i,y)

lemma p_reg (y) : (d.p y).Regular F := (S.regP _).smul (d.u_nn _)
lemma P_reg : d.P.Regular F := .sum fun _ _ => d.p_reg _
lemma P2_reg : d.P2.Regular F := .sum fun _ _ => (S.regP _).smul (sq_nonneg _)

lemma p_apart : Pairwise fun y y' => Apart (d.p y) (d.p y') :=
  fun _ _ h => ((S.apartP d.i h).smul_left _).smul_right _

def q (z) := d.v z • T.Q (d.j,z)
def Q := ∑ z, d.q z
def Q2 := ∑ z, (d.v z ^ 2) • T.Q (d.j,z)

lemma q_reg (z) : (d.q z).Regular F := (T.regQ _).smul (d.v_nn _)
lemma Q_reg : d.Q.Regular F := .sum fun _ _ => d.q_reg _
lemma Q2_reg : d.Q2.Regular F := .sum fun _ _ => (T.regQ _).smul (sq_nonneg _)

lemma q_apart : Pairwise fun z z' => Apart (d.q z) (d.q z') :=
  fun _ _ h => ((T.apartQ d.j h).smul_left _).smul_right _

lemma P_mu : d.P.mu = ∑ y, d.u y * S.mass (d.i,y) := by
  simp only [P,p, Profile.mu_sum, Profile.mu_smul, S.muP]

lemma Q_nu : d.Q.nu = ∑ z, d.v z * (T.cell (d.j,z)).vol := by
  simp only [Q,q, Profile.nu_sum, Profile.nu_smul, T.nuQ]

lemma P2_mu : d.P2.mu ≤ 1 := by
  simp only [P2, Profile.mu_sum, Profile.mu_smul, S.muP]
  exact d.u_sq

lemma Q2_nu : d.Q2.nu ≤ C := by
  simp only [Q2, Profile.nu_sum, Profile.nu_smul, T.nuQ]
  exact d.v_sq

/-- On disjoint cells, at most one term contributes. -/
private lemma sum_val {ι : Type} [Fintype ι] {r : ι → Profile}
    (ha : Pairwise fun y z => Apart (r y) (r z)) (u : ι → ℝ) {x}
    (hx : (∑ y, u y • r y).down F x ≠ 0) :
    ∃ y, (r y).down F x ≠ 0 ∧
      ∀ v : ι → ℝ, (∑ z, v z • r z).down F x = v y * (r y).down F x := by
  rw [Profile.down_sum] at hx
  obtain ⟨y,_,hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  rw [Profile.down_smul] at hy
  refine ⟨y,right_ne_zero_of_mul hy,fun v => ?_⟩
  rw [Profile.down_sum, Finset.sum_eq_single_of_mem y (Finset.mem_univ _)]
  · rw [Profile.down_smul]
  · intro z _ hn
    have hz : (r z).down F x = 0 :=
      (mul_eq_zero.mp (ha hn (F.liftTime x))).resolve_right (right_ne_zero_of_mul hy)
    rw [Profile.down_smul,hz,mul_zero]

lemma P_val {x} (hx : d.P.down F x ≠ 0) :
    ∃ y, x ∈ (S.cell (d.i,y)).region ∧
      d.P.down F x = d.u y * S.ρ (d.i,y) ∧
      d.P2.down F x = d.u y ^ 2 * S.ρ (d.i,y) := by
  obtain ⟨y,hy,h⟩ := sum_val (S.apartP d.i) d.u hx
  refine ⟨y,S.downP_mem hy,?_⟩
  rw [← S.downP_eq (S.downP_mem hy)]
  exact ⟨h d.u,h (fun y => d.u y ^ 2)⟩

lemma Q_val {x} (hx : d.Q.down F x ≠ 0) :
    ∃ z, x ∈ (T.cell (d.j,z)).region ∧
      d.Q.down F x = d.v z * x.R⁻¹ ∧
      d.Q2.down F x = d.v z ^ 2 * x.R⁻¹ := by
  obtain ⟨z,hz,h⟩ := sum_val (T.apartQ d.j) d.v hx
  refine ⟨z,T.downQ_mem hz,?_⟩
  rw [← T.downQ_eq (T.downQ_mem hz)]
  exact ⟨h d.v,h (fun z => d.v z ^ 2)⟩

lemma mu_le : d.P.mu ≤ 1 := by
  rw [d.P_mu]
  exact first_moment (fun _ => (S.mass_pos _).le) (S.mass_sum d.i).le d.u_sq

variable (s : Scene S T bad R L X C W H δ)
include s

lemma apart_cell (y z) : Apart (d.p y) (d.q z) :=
  ((s.apart _ _).smul_left _).smul_right _

lemma apart : Apart d.P d.Q := by
  intro x
  rw [P, Profile.sum_apply, Finset.sum_mul]
  exact Finset.sum_eq_zero fun y _ => Apart.sum_right (fun z _ => d.apart_cell s y z) x

lemma nu_le : d.Q.nu ≤ C := by
  rw [d.Q_nu]
  exact first_moment (fun _ => (Cell.vol_pos _).le) (s.g.vol d.j) d.v_sq

lemma P_nu : d.P.nu ≤ 2 := calc
  _ ≤ 2 * d.P.mu := by
    rw [d.P_mu,P,Profile.nu_sum,Finset.mul_sum]
    refine Finset.sum_le_sum (fun y _ => ?_)
    rw [p, Profile.nu_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (s.nuP _) (d.u_nn _)
  _ ≤ _ := mul_le_of_le_one_right (by norm_num) d.mu_le

lemma Q_mu : d.Q.mu ≤ (C/L)*C := calc
  _ ≤ (C/L) * d.Q.nu := by
    rw [d.Q_nu,Q,Profile.mu_sum,Finset.mul_sum]
    refine Finset.sum_le_sum (fun z _ => ?_)
    rw [q,Profile.mu_smul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (s.muQ _) (d.v_nn _)
  _ ≤ _ := mul_le_mul_of_nonneg_left (d.nu_le s) (div_pos s.b.c0 s.b.l0).le

lemma P_energy : d.P.energy ≤ 2*s.b.S := calc
  _ ≤ (∑ y, (d.p y).energy) + d.P.mu * d.P.nu :=
    energy_sum d.p_reg d.p_apart _
  _ ≤ s.b.S + 2 := by
    apply add_le_add
    · calc
        _ ≤ ∑ y, s.b.S * (d.u y ^ 2 * S.mass (d.i,y)) := by
          refine Finset.sum_le_sum (fun y _ => ?_)
          rw [p,Profile.energy_smul,mul_left_comm]
          exact mul_le_mul_of_nonneg_left (s.energyP _) (sq_nonneg _)
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_of_le_one_right s.b.s0.le d.u_sq
    · exact (mul_le_of_le_one_left (Profile.nu_nonneg d.P_reg.nonneg) d.mu_le).trans (d.P_nu s)
  _ ≤ _ := by
    have h : C ≤ s.b.S := (le_mul_of_one_le_right s.b.c0.le s.b.r1).trans s.b.cr_le
    linarith only [h,s.b.cr]

private lemma Q_mu_mul {a} (ha : a ≤ C) : d.Q.mu * a ≤ s.b.T := by
  have h : C ^ 3 ≤ W * C ^ 4 :=
    (pow_le_pow_right₀ s.b.c1 (by decide : 3 ≤ 4)).trans
      (le_mul_of_one_le_left (pow_nonneg s.b.c0.le _) s.b.w1)
  calc
    _ ≤ d.Q.mu * C := mul_le_mul_of_nonneg_left ha (Profile.mu_nonneg d.Q_reg.nonneg)
    _ ≤ (C/L)*C*C := mul_le_mul_of_nonneg_right (d.Q_mu s) s.b.c0.le
    _ = C^3/L := by ring
    _ ≤ _ := div_le_div_of_nonneg_right h s.b.l0.le

lemma Q_energy : d.Q.energy ≤ 2*s.b.T := calc
  _ ≤ (∑ z, (d.q z).energy) + d.Q.mu * d.Q.nu :=
    energy_sum d.q_reg d.q_apart _
  _ ≤ _ := by
    rw [two_mul]
    exact add_le_add (s.energyQ_sum d.j d.v_sq) (d.Q_mu_mul s (d.nu_le s))

lemma contact :
    |d.P.contact d.Q - d.P.mu * d.Q.nu| ≤ 5*s.b.gap := by
  have hc : |d.P.cross d.Q| ≤ 4*s.b.gap := by
    refine (d.P_reg.bv.abs_cross_le d.Q_reg.bv).trans ?_
    calc
      _ ≤ 2 * √(2*s.b.S) * √(2*s.b.T) := by
        gcongr
        · exact d.P_energy s
        · exact d.Q_energy s
      _ = 2 * √((2*s.b.S) * (2*s.b.T)) := by
        rw [mul_assoc,sqrt_mul (mul_pos (by norm_num) s.b.s0).le]
      _ = 2 * √((2*s.b.gap)^2) := by
        rw [← s.b.gap_mul]
        unfold Budget.gap
        ring_nf
      _ = 4*s.b.gap := by
        rw [sqrt_sq (mul_pos (by norm_num) s.b.gap_pos).le]
        ring
  have he := d.Q_mu_mul s ((d.P_nu s).trans (by linarith only [s.b.cr]))
  have hp := mul_nonneg (Profile.mu_nonneg d.Q_reg.nonneg) (Profile.nu_nonneg d.P_reg.nonneg)
  rw [abs_le] at hc
  rw [Profile.contact,abs_le]
  constructor <;> linarith only [he,hp,hc,s.b.t_gap]

end Probe
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph
