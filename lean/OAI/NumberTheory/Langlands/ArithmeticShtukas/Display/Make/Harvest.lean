module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Prep
import Mathlib.Tactic.LinearCombination

/-!
# Harvest from patches

Elementary argument in the low cloud: if we have columns landing near the
kernels on all patches with a lower bound on the sum of image lengths, we
can get the needed length estimate on *every* patch. Near-Gauss upper
bounds transfer throughout the annulus (columns have small slack).
And easier reverse estimate for the backward relations, for which
we just need to span near Gauss.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make

open scoped Ac
open Cloud Wires

open Filter bip

variable {B : Cloud} {D : DiskChart}

variable [B.Central] {P : Pod B D} {a : Band D}
variable {X Y Z : B.N} {d ε : ℝ}

open scoped Topology

variable {J : Type} [Fintype J]

/-- A board of patch target functions with common limiting rank. -/
structure Board (a : Band D) (J : Type) (X Y : B.N) (d : ℝ) where
  mat (j : J) (z : D.Pt) : Mor (B.W.eval d X) (B.W.eval d Y)
  size : ℝ
  limit (j : J) : Tendsto (fun z => rk (mat j z).range) a.g.f (𝓝 size)

namespace Board

variable (b : Board a J X Y d)

def capacity : ℝ := len B.C (B.W.eval d X) - b.size

omit [B.Central] [Fintype J] in
lemma limit_ker (j : J) :
    Tendsto (fun z => rk (b.mat j z).ker) a.g.f (𝓝 b.capacity) :=
  (tendsto_const_nhds.sub (b.limit j)).congr fun z =>
    (eq_sub_of_add_eq (Length.ker_add_rk _ (b.mat j z))).symm

structure Harvest (P : Pod B D) (δ : ℝ) where
  Z : B.N
  p : J → Form P (bip Z X) d
  q : J → Form P Y d
  plus (j : J) : Column a (p j) δ
  minus (j : J) : Slack a (q j) δ
  into (j : J) (z : a.End) :
    gap ((p j).proj.spot z) (b.mat j z).ker ≤ δ
  onto (j : J) (z : a.End) :
    gap (b.mat j z).range ((q j).spot z) ≤ δ
  total (z : a.End) :
    (Fintype.card J : ℝ) * b.capacity - δ ≤ ∑ j, rk ((p j).proj.spot z)
  bound (z : a.End) :
    ∑ j, rk ((q j).spot z) ≤ (Fintype.card J : ℝ) * b.size + δ

namespace Harvest

variable {b} {δ : ℝ} (h : b.Harvest P δ)

lemma plus_cap (law : P.Law) (e : 0 < δ) (j) (y : a.End) :
    rk ((h.p j).proj.spot y) ≤ b.capacity + 4*δ := by
  have l : ∀ᶠ z in a.g.f, rk (b.mat j z).ker ≤ b.capacity + δ :=
    (b.limit_ker j).eventually (ge_mem_nhds (lt_add_of_pos_right _ e))
  obtain ⟨z,⟨l',up⟩,hz⟩ :=
    ((l.and ((h.plus j).proj_excess.upper law e)).and a.ae).exists
  have g : gap ((h.p j).proj.spot z) (b.mat j z).ker ≤ δ := h.into j ⟨z,hz⟩
  linear_combination up y + (delta _ _).trans g + l'

private lemma force (j : J) {u : J → ℝ} {c : ℝ}
    (nn : ∀ i, 0 ≤ u i) (le : ∑ i, u i ≤ c) :
    u j ≤ c :=
  (Finset.single_le_sum (fun i _ => nn i) (Finset.mem_univ j)).trans le

lemma hit (law : P.Law) (e : 0 < δ) (k : (4 * (Fintype.card J : ℝ) + 4) * δ ≤ ε) (j) :
    Hits a (h.p j).proj.spot (fun z => (b.mat j z).ker) ε := by
  have l : ∀ᶠ z in a.g.f, rk (b.mat j z).ker ≤ b.capacity + δ :=
    (b.limit_ker j).eventually (ge_mem_nhds (lt_add_of_pos_right _ e))
  filter_upwards [a.ae, l] with z hz lz
  have nn : 0 ≤ (Fintype.card J : ℝ) * δ := by positivity
  refine ⟨(h.into j ⟨z,hz⟩).trans ?_, fun y => ?_⟩
  · linarith
  have le : b.capacity + 4*δ - rk ((h.p j).proj.spot y) ≤ ε := by
    refine force j (fun i => sub_nonneg.mpr (h.plus_cap law e i y)) ?_
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linear_combination k + h.total y + 3*e
  linear_combination le + lz + 3*e

lemma close (e : 0 < δ) (k : (4 * (Fintype.card J : ℝ) + 4) * δ ≤ ε) (j) :
    ∀ᶠ z in a.g.f, dist ((h.q j).spot z) (b.mat j z).range ≤ ε := by
  have l : ∀ᶠ z in a.g.f, ∀ i, b.size - δ ≤ rk (b.mat i z).range :=
    eventually_all.mpr fun i => (b.limit i).eventually (le_mem_nhds (sub_lt_self _ e))
  filter_upwards [a.ae, l] with z hz lz
  have g i : gap (b.mat i z).range ((h.q i).spot z) ≤ δ := h.onto i ⟨z,hz⟩
  have nn (i) : 0 ≤ rk ((h.q i).spot z) - (b.size - 2*δ) := by
    linear_combination (delta _ _).trans (g i) + lz i
  have t : ∑ i, rk ((h.q i).spot z) ≤ (Fintype.card J : ℝ) * b.size + δ :=
    h.bound ⟨z,hz⟩
  have n : 0 ≤ (Fintype.card J : ℝ) * δ := by positivity
  have le : rk ((h.q j).spot z) - (b.size - 2*δ) ≤ ε - δ := by
    refine force j nn ?_
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linear_combination t + k + 2*n + 2*e
  rw [dist_comm, dist_formula]
  linear_combination le + 2*g j + lz j

end Harvest
end Board

/-- Each matrix is present on a board with arbitrarily good harvest. -/
def Crop (P : Pod B D) (a : Band D) : Prop :=
  ∀ ⦃X Y⦄ (m : Ink P X Y) (d : ℝ), 0 < d →
    ∃ (J : Type) (_ : Fintype J) (b : Board a J X Y d) (j : J),
      (∀ z, b.mat j z = B.W.coeff (m.atPt z) d) ∧
      ∀ δ : ℝ, 0 < δ → Nonempty (b.Harvest P δ)

private lemma small (J : Type) [Fintype J] {ε : ℝ} (e : 0 < ε) :
    ∃ δ, 0 < δ ∧ δ ≤ ε ∧ (4 * (Fintype.card J : ℝ) + 4) * δ ≤ ε := by
  have t : 0 < 4 * (Fintype.card J : ℝ) + 4 := by positivity
  refine ⟨_ / _, div_pos e t,
    div_le_self e.le (by linarith [(show 0 ≤ (Fintype.card J : ℝ) by positivity)]),
    (mul_div_cancel₀ _ t.ne').le⟩

lemma Crop.plus (c : Crop P a) (law : P.Law) : KPlus P a := by
  intro X Y m d hd ε e
  obtain ⟨J,inst,b,j,f,r⟩ := c m d hd
  obtain ⟨δ,t,u,k⟩ := small J e
  obtain ⟨h⟩ := r δ t
  have ker : m.kernel d = fun z => (b.mat j z).ker := funext fun z => by rw [f]; rfl
  exact ⟨_,_,(h.plus j).weaken u, ker.symm ▸ h.hit law t k j,
    fun z => by rw [ker]; exact (h.into j z).trans u⟩

lemma Crop.minus (c : Crop P a) : KMinus P a := by
  intro X Y m d hd ε e
  obtain ⟨J,inst,b,j,f,r⟩ := c m d hd
  obtain ⟨δ,t,u,k⟩ := small J e
  obtain ⟨h⟩ := r δ t
  exact ⟨_, Osc.weaken (h.minus j) u, by simpa only [f] using h.close t k j⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make
