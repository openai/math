module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph.Budget
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.ProfileData
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TimeCell.Cell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Strip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph

open P2 Real

open Set MeasureTheory Filter
open scoped Pointwise ENNReal
variable {F : Level} {I J Y Z : Type} [Fintype Y] [Fintype Z]
variable {S : Sides F I Y} {T : Sides F J Z}
variable {bad : Finset Nat.Primes} {R L X C W H δ : ℝ}

/-- Setting at a single scale, including numerical margin hypotheses. -/
structure Scene (S : Sides F I Y) (T : Sides F J Z) (bad : Finset Nat.Primes)
    (R L X C W H δ : ℝ) : Prop where
  g : Geom S T R L X C
  b : Budget R L X C W H δ
  energy : ∀ c : TimeCell, c.F = F → c.dur ∈ Icc (1/X^C) (1/X^6) →
    c.openProfile.energy ≤ W * exp c.b * c.mass
  card : bad.card ≤ √L
  unram : ∀ q, q ∉ bad → F.Unram q
  noArch : ∀ q, q ∉ bad → size q ≤ C*L → ∀ g : F.G,
    IsConj (F.res (ratPlace q).arithFrob) g → g^2 ≠ 1

namespace Cell

def strip (y : Cell F) : Strip F := ⟨y.a,y.b,y.g,y.lt.le⟩
def region (y : Cell F) := {x : F.Time | x.t ∈ y.core ∧ x.g = y.g}

lemma region_subset (y : Cell F) : y.region ⊆ y.strip.set :=
  fun _ hx => ⟨y.sub hx.1,hx.2⟩

lemma Apart.disjoint {y z : Cell F} (h : y.Apart z) : Disjoint y.region z.region :=
  Set.disjoint_left.mpr fun _ hy hz =>
    Set.disjoint_left.mp (h (hy.2.symm.trans hz.2)) hy.1 hz.1

end Cell

/-- Pointwise disjoint profiles. -/
def Apart (P Q : Profile) : Prop := ∀ x, P x * Q x = 0

namespace Apart
variable {P Q : Profile} (h : Apart P Q)
include h

lemma ae : ∀ᵐ x, P x * Q x = 0 := Eventually.of_forall h

lemma inf_eq (hp : 0 ≤ P) (hq : 0 ≤ Q) : P ⊓ Q = 0 := by
  apply le_antisymm _ (le_inf hp hq)
  intro x
  exact (mul_eq_zero.mp (h x)).elim (fun e => inf_le_left.trans e.le)
    (fun e => inf_le_right.trans e.le)

lemma smul_left (a : ℝ) : Apart (a • P) Q := by
  intro x
  rw [Profile.smul_apply, mul_assoc, h, mul_zero]

lemma smul_right (a : ℝ) : Apart P (a • Q) := by
  intro x
  rw [Profile.smul_apply, mul_left_comm, h, mul_zero]

omit h in
lemma sum_right {ι : Type} {q : ι → Profile} {t : Finset ι} (h : ∀ i ∈ t, Apart P (q i)) :
    Apart P (∑ i ∈ t, q i) := by
  intro x
  rw [Profile.sum_apply, Finset.mul_sum]
  exact Finset.sum_eq_zero fun i hi => h i hi x

end Apart

namespace Sides
variable (S)

/-- Source profile. -/
def P (y : I × Y) : Profile := S.ρ y • (S.cell y).tc.openProfile

/-- Sink profile for unit vertical thickness. -/
def Q (y : I × Y) : Profile := (S.cell y).tc.reflect.openProfile.transpose

/-- Actual sink profile in the diagram. -/
def sink (H : ℝ) (y : I × Y) : Profile := (H*S.ρ y) • S.Q y

lemma mass_le (y : I × Y) : S.mass y ≤ 1 := by
  obtain ⟨i,y⟩ := y
  rw [← S.mass_sum i]
  exact Finset.single_le_sum (f := fun z => S.mass (i,z)) (fun _ _ => (S.mass_pos _).le)
    (Finset.mem_univ _)

private lemma regular (c : TimeCell) : Profile.Regular c.F c.openProfile :=
  ⟨⟨⟨c.openProfile_nonneg,c.compact_openProfile⟩,c.lowerSemicontinuous_openProfile⟩,
    c.bv_openProfile,c.atLevel_openProfile⟩

lemma regP (y) : Profile.Regular F (S.P y) :=
  (regular (S.cell y).tc).smul (S.pos y).le

lemma regQ (y) : Profile.Regular F (S.Q y) :=
  (regular (S.cell y).tc.reflect).transpose

lemma muP (y) : (S.P y).mu = S.mass y := by
  rw [P, Profile.mu_smul, TimeCell.mu_openProfile]; rfl

lemma nuQ (y) : (S.Q y).nu = (S.cell y).vol := by
  rw [Q, Profile.nu_transpose, TimeCell.mu_openProfile, TimeCell.reflect_mass]; rfl

variable {y : I × Y}

lemma P_eq {x} (hx : F.resTime x ∈ (S.cell y).region) : S.P y x = S.ρ y := by
  rw [P, Profile.smul_apply, TimeCell.openProfile_apply_of_mem, mul_one]
  rw [TimeCell.interior_set]
  exact hx

lemma memP {x} (hx : S.P y x ≠ 0) : F.resTime x ∈ (S.cell y).region := by
  rw [P, Profile.smul_apply, TimeCell.openProfile_apply, TimeCell.interior_set] at hx
  have := mem_of_indicator_ne_zero (right_ne_zero_of_mul hx)
  exact this

lemma memQ {x} (hx : S.Q y x ≠ 0) : F.resTime x ∈ (S.cell y).region := by
  rw [Q, TimeCell.reflect_openProfile_transpose_apply, TimeCell.openProfile_apply,
    TimeCell.interior_set] at hx
  have := mem_of_indicator_ne_zero (right_ne_zero_of_mul hx)
  exact this

lemma apartP (i) : Pairwise fun y y' => Apart (S.P (i,y)) (S.P (i,y')) := by
  intro y y' h x
  by_contra hn
  exact Set.disjoint_left.mp (S.apart i _ _ h).disjoint
    (S.memP (left_ne_zero_of_mul hn)) (S.memP (right_ne_zero_of_mul hn))

lemma apartQ (i) : Pairwise fun y y' => Apart (S.Q (i,y)) (S.Q (i,y')) := by
  intro y y' h x
  by_contra hn
  exact Set.disjoint_left.mp (S.apart i _ _ h).disjoint
    (S.memQ (left_ne_zero_of_mul hn)) (S.memQ (right_ne_zero_of_mul hn))

lemma downP_mem {x} (hx : (S.P y).down F x ≠ 0) : x ∈ (S.cell y).region := by
  simpa only [Level.resTime_liftTime] using S.memP hx

lemma downQ_mem {x} (hx : (S.Q y).down F x ≠ 0) : x ∈ (S.cell y).region := by
  simpa only [Level.resTime_liftTime] using S.memQ hx

lemma downP_eq {x} (hx : x ∈ (S.cell y).region) :
    (S.P y).down F x = S.ρ y :=
  S.P_eq (by simpa only [Level.resTime_liftTime] using hx)

lemma downQ_eq {x} (hx : x ∈ (S.cell y).region) :
    (S.Q y).down F x = x.R⁻¹ := by
  rw [Profile.down, Q, TimeCell.reflect_openProfile_transpose_apply,
    TimeCell.openProfile_apply_of_mem, mul_one, Level.liftTime_R]
  rw [TimeCell.interior_set]
  change F.resTime (F.liftTime x) ∈ (S.cell y).region
  simpa only [Level.resTime_liftTime] using hx

end Sides

namespace Scene
variable (s : Scene S T bad R L X C W H δ)
include s

/-- Reset δ to the sharper rate. -/
lemma tighten : Scene S T bad R L X C W H (100*(s.b.S/H)) where
  g := s.g
  b := s.b.tighten
  energy := s.energy
  card := s.card
  unram := s.unram
  noArch := s.noArch

lemma apart (y z) : Apart (S.P y) (T.Q z) := by
  intro x
  by_contra hx
  obtain ⟨hy,_⟩ := S.memP (left_ne_zero_of_mul hx)
  obtain ⟨hz,_⟩ := T.memQ (right_ne_zero_of_mul hx)
  exact (s.g.lt y z).not_ge (hz.1.trans hy.2).le

lemma P_support (y x) (hx : S.P y x ≠ 0) :
    |x.t| ≤ 1/2 ∧ S.P y x = S.ρ y :=
  let h := S.memP hx
  ⟨s.g.src_small ((S.cell y).sub h.1), S.P_eq h⟩

lemma nuP (y) : (S.P y).nu ≤ 2 * S.mass y := by
  refine (Profile.nu_le_of_support (T:=(S.cell y).b) (S.regP y).nonneg
    (fun _ hx => (S.memP hx).1.2.le)).trans ?_
  rw [S.muP]
  exact mul_le_mul_of_nonneg_right (s.g.src_exp (right_mem_Icc.mpr (S.cell y).lt.le)) (S.mass_pos y).le

lemma muQ (z) : (T.Q z).mu ≤ (C/L) * (T.cell z).vol := by
  refine (Profile.mu_le_of_support (T:=(T.cell z).a) (T.regQ z).nonneg
    (fun _ hx => (T.memQ hx).1.1.le)).trans ?_
  rw [T.nuQ]
  exact mul_le_mul_of_nonneg_right
    (s.g.snk_exp (left_mem_Icc.mpr (T.cell z).lt.le)) (T.cell z).vol_pos.le

lemma energyP (y) : (S.P y).energy ≤ s.b.S * S.mass y := by
  have hy := S.pos y
  have hw := s.b.w0
  have hm := S.mass_pos y
  rw [Sides.P, Profile.energy_smul]
  calc
    _ ≤ S.ρ y ^ 2 * (W * exp (S.cell y).b * (S.cell y).vol) :=
      mul_le_mul_of_nonneg_left (s.energy (S.cell y).tc rfl (s.g.fine_src y)) (sq_nonneg _)
    _ = W * S.ρ y * exp (S.cell y).b * S.mass y := by unfold Sides.mass; ring
    _ ≤ W * (C*R) * 2 * S.mass y := by
      have := s.b.c0
      have := s.b.r0
      gcongr
      · exact s.g.rho_src y
      · exact s.g.src_exp (right_mem_Icc.mpr (S.cell y).lt.le)
    _ ≤ _ := mul_le_mul_of_nonneg_right s.b.s2 hm.le

lemma energyQ (z) : (T.Q z).energy ≤ W * (C/L) * (T.cell z).vol := by
  rw [Sides.Q, Profile.energy_transpose]
  refine (s.energy _ rfl (by rw [TimeCell.reflect_dur]; exact s.g.fine_snk z)).trans ?_
  rw [TimeCell.reflect_mass]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (s.g.snk_exp (left_mem_Icc.mpr (T.cell z).lt.le)) s.b.w0.le) (T.cell z).vol_pos.le

lemma smallP (y) : (S.P y).mu ≤ 1/100 := by
  rw [S.muP]; exact s.g.src_mass_ok s.b y

lemma costP {A : ℝ} (ha : A ≤ W) (y) :
    (S.P y).energy + (2 + A*S.ρ y) * (S.P y).nu + (A*S.ρ y) * S.mass y ≤
      δ * H * S.mass y := by
  have h' := mul_le_mul ha (s.g.rho_src y) (S.pos y).le s.b.w0.le
  have h : A*S.ρ y ≤ s.b.S := by linarith only [h', s.b.s2, s.b.s1]
  have hm := (S.mass_pos y).le
  calc
    _ ≤ s.b.S * S.mass y + (2+s.b.S) * (2 * S.mass y) + s.b.S * S.mass y :=
      add_le_add (add_le_add (s.energyP y)
        (mul_le_mul (by gcongr) (s.nuP y) (Profile.nu_nonneg (S.regP y).nonneg)
          (add_nonneg (by norm_num) s.b.s0.le))) (mul_le_mul_of_nonneg_right h hm)
    _ ≤ δ * H * S.mass y := by
      rw [← mul_assoc, ← add_mul, ← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith only [s.b.s1, s.b.s_le]) hm

lemma energyQ_sum (j) {v : Z → ℝ}
    (hv : ∑ z, v z ^ 2 * (T.cell (j,z)).vol ≤ C) :
    ∑ z, (v z • T.Q (j,z)).energy ≤ s.b.T := by
  calc
    _ ≤ ∑ z, W * (C/L) * (v z ^ 2 * (T.cell (j,z)).vol) := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [Profile.energy_smul, mul_left_comm _ (v z ^ 2)]
      exact mul_le_mul_of_nonneg_left (s.energyQ _) (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hv
        (mul_pos s.b.w0 (div_pos s.b.c0 s.b.l0)).le).trans s.b.t2

lemma regQ (z) : Profile.Regular F (T.sink H z) :=
  (T.regQ z).smul (mul_pos s.b.h0 (T.pos z)).le

omit s in
lemma sink_nu_sum (j) : ∑ z, (T.sink H (j,z)).nu = H := by
  simp only [Sides.sink, Profile.nu_smul, T.nuQ, mul_assoc, ← Finset.mul_sum, T.total, mul_one]

lemma sink_mu (z) : (T.sink H z).mu ≤ H*s.b.T * T.mass z := by
  rw [Sides.sink, Profile.mu_smul]
  calc
    _ ≤ H*T.ρ z * (C/L * (T.cell z).vol) :=
      mul_le_mul_of_nonneg_left (s.muQ z) (mul_pos s.b.h0 (T.pos z)).le
    _ = H*(C/L)* T.mass z := by unfold Sides.mass; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left s.b.cl_le s.b.h0.le) (T.mass_pos z).le

lemma smallQ (z) : (T.sink H z).mu ≤ 1/100 :=
  (s.sink_mu z).trans ((mul_le_of_le_one_right
    (mul_pos s.b.h0 s.b.t0).le (T.mass_le z)).trans s.b.ht_small)

lemma sink_energy_sum (j) : ∑ z, (T.sink H (j,z)).energy ≤ H^2*s.b.T := by
  simp only [Sides.sink, mul_smul, Profile.energy_smul (a:=H), ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (s.energyQ_sum j (v := fun z => T.ρ (j,z)) (s.g.rho_sq j)) (sq_nonneg _)

lemma sink_mu_sum (j) : ∑ z, (T.sink H (j,z)).mu ≤ H*s.b.T := by
  refine (Finset.sum_le_sum (fun z _ => s.sink_mu (j,z))).trans ?_
  rw [← Finset.mul_sum, T.mass_sum, mul_one]

/-- Upper bound with relative error term 2 H T ~ W H/L, which
can be sharper than the δ demanded by ProfileData. -/
lemma sink_cost (j) :
    ∑ z, (H * (T.sink H (j,z)).mu + (T.sink H (j,z)).nu + (T.sink H (j,z)).energy) ≤
      H * (1 + 2*(H*s.b.T)) := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sink_nu_sum]
  linarith only [mul_le_mul_of_nonneg_left (s.sink_mu_sum j) s.b.h0.le, s.sink_energy_sum j]

lemma costQ (j) :
    ∑ z, (H * (T.sink H (j,z)).mu + (T.sink H (j,z)).nu + (T.sink H (j,z)).energy) ≤
      H * (1 + δ) :=
  (s.sink_cost j).trans (mul_le_mul_of_nonneg_left
    (by linarith only [s.b.ht_le,s.b.dpos]) s.b.h0.le)

end Scene
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph
