module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Fielding.Collect
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Affine
import OAI.Topology.Langlands.LatticeFiniteLimit

/-!
# Ribbon and mesh transfer via common pricing tests

For a ribbon, one side meets each test's middle threshold too. For a
mesh use Scene's transfer with affine threshold rails; in the hypothesis
use finer literal partitions so all thresholds shift affinely to first
order up to necessary one-sided slack. Besides toll compatibility this
relies on the ability to screen over *common* test families.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Turn

open Topology.Langlands

open Filter MPoly Twist
open scoped _root_.Topology

lemma parts {r : ℚ} (s : Partition r) (j : Fin s.n) :
    0 ≤ s.time j ∧ s.time j ≤ s.time (j+1 : ℕ) ∧ s.time (j+1 : ℕ) ≤ r :=
  ⟨s.zero ▸ s.mono (Nat.zero_le _),s.mono (Nat.le_succ _), (s.mono j.isLt).trans_eq s.last⟩

lemma part_cover {r : ℚ} (s : Partition r) (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) (r:ℝ)) :
    ∃ j : Fin s.n, z ∈ Set.Icc (s.time j : ℝ) (s.time (j+1 : ℕ)) := by
  by_contra bad
  have step (j : ℕ) (hj : j < s.n) (h : (s.time j:ℝ) ≤ z) : (s.time (j+1):ℝ) < z :=
    lt_of_not_ge fun h' => bad ⟨⟨j,hj⟩, h, h'⟩
  have all (j : ℕ) (hj : j ≤ s.n) : (s.time j:ℝ) ≤ z := by
    induction j with
    | zero => simpa [s.zero] using hz.1
    | succ j ih => exact (step j hj (ih (by omega))).le
  have fin := step (s.n-1) (by have := s.pos; omega) (all _ (by omega))
  rw [Nat.sub_add_cancel s.pos,s.last] at fin
  exact fin.not_ge hz.2

lemma fine {r : ℚ} (hr : 0 ≤ r) (M : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ s : Partition r, ∀ j : Fin s.n,
      ((s.time (j+1 : ℕ):ℝ) - s.time j) * M ≤ ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max ((r : ℝ) * M / ε) 0)
  have hp : (0 : ℝ) < n := (le_max_right ..).trans_lt hn
  have hp' : (0 : ℚ) < n := by exact_mod_cast hp
  let s : Partition r :=
    { n := n
      time := fun i => i * (r / n)
      pos := by exact_mod_cast hp
      mono := fun _ _ h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
      zero := by simp
      last := by field_simp }
  refine ⟨s, fun j => ?_⟩
  simp only [s]
  push_cast
  apply le_trans (b := (r:ℝ)*M/n)
  · exact le_of_eq (by ring)
  exact (div_le_iff₀ hp).mpr
    (show (r:ℝ) * M ≤ ε * n by
      rw [mul_comm ε]
      exact (div_le_iff₀ he).mp ((le_max_left ..).trans hn.le))

open scoped RankMetric

private lemma all_tests {L ι α : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    [Fintype ι] (W : ι → α → L) {x : L}
    (h : ∀ s : Finset α, x ≤ ⨆ j, s.inf (W j)) :
    x ≤ ⨆ j, ⨅ a, W j a := by
  classical
  let := Ranked.metricSpace L
  have conv (I : Finset ι) : Tendsto (fun s : Finset α => I.sup fun j => s.inf (W j)) atTop
      (𝓝 (I.sup fun j => ⨅ a, W j a)) :=
    Tendsto.finset_sup_nhds_apply (fun _ _ => tendsto_finset_inf _)
  specialize conv Finset.univ
  simp only [Finset.sup_eq_iSup,Finset.mem_univ,iSup_true] at conv
  exact ge_of_tendsto conv (Eventually.of_forall h)

variable {μ L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable {B : Fielding μ L} {f g : Poly μ}

/-- Width placement sufficiently deep for all mesh cells. -/
def MeshFits (B : Fielding μ L) (p : Base μ) (t : Tw μ) (w : Weights) (f g : Poly μ) (r : ℚ) : Prop :=
  ∀ ⦃x y⦄, 0 ≤ x → x ≤ y → y ≤ r →
    B.fits (p + chargeCell w f g r x y) (t + marks f g r x y)

lemma Fielding.Works.mesh [Finite μ] [SceneAPI] (h : B.Works)
    (p : Base μ) (t : Tw μ) (w : Weights) (hf : Good f) (hg : Good g) (hn : f + g ≠ 0)
    {r : ℚ} (hr : 0 ≤ r) (hp : B.fits p (t + atom (f+g) r)) (hout : MeshFits B p t w f g r)
    (s : Partition r) :
    B.cut p (t + atom (f+g) r) ≤ ⨆ j : Fin s.n,
      let x := s.time j; let y := s.time (j+1 : ℕ)
      B.cut (p + chargeCell w f g r x y) (t + marks f g r x y) := by
  classical
  apply all_tests
  intro A
  let test (i : A) := i.val.val
  let R (i : A) : Rail μ := ⟨(test i).dial, (test i).origin p t w g r,
    (test i).priceL f g - (test i).priceR w f g⟩
  have hr' : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  refine le_trans ((h.read hp).affine h.hu h.hc h.tells R hr'
    (fun j : Fin s.n => s.time j) (fun j => s.time (j+1 : ℕ)) (part_cover s) ?_)
    (iSup_mono fun j => ?_)
  swap
  · rw [Finset.inf_eq_iInf]
    refine le_iInf₂ fun S hS => iInf_le_of_le (⟨S,hS⟩ : A) ?_
    obtain ⟨hx,hxy,hy⟩ := parts s j
    exact Score.ge_antitone _ (S.1.levelCell_le p t hf hg w hx hy hxy)
  · intro ε he
    obtain ⟨M,hM⟩ := (Set.finite_range (fun i => (test i).priceR w f g)).bddAbove
    obtain ⟨d,hd⟩ := fine hr M he
    refine (h.sources.mesh p t w hf hg hn hr d).mp ?_
    apply Eventually.mono _ (fun F hall hF => hF.trans (iSup_le hall))
    refine eventually_all.mpr fun j => ?_
    obtain ⟨hx,hxy,hy⟩ := parts d j
    have hp' := hout hx hxy hy
    filter_upwards [eventually_all.mpr fun i : A => i.val.property hp'] with F hF
    have hz : (d.time j : ℝ) ∈ Set.Icc (0:ℝ) ↑r :=
      ⟨by exact_mod_cast hx,by exact_mod_cast hxy.trans hy⟩
    refine le_iSup_of_le _ (le_iSup_of_le hz (le_iInf fun i => (hF i).trans ?_))
    have le := ((test i).le_levelCell p t hf hg w hx hy
      ((mul_le_mul_of_nonneg_left (hM (Set.mem_range_self i))
        (sub_nonneg.mpr (by exact_mod_cast hxy))).trans (hd j)))
    exact Dial.lit_anti le

lemma Fielding.ribbon (B : Fielding μ L) (p : Base μ) (t : Tw μ)
    (hf : Good f) (hg : Good g) {d : ℚ} (hd : 0 ≤ d)
    {n k : ℕ} (hk : k ≤ n) :
    let S (i : ℕ) := B.cut p (t + (atom f (i*d) + atom g (((n : ℚ)-i)*d)))
    (⨆ i : Fin (k+1), S i) ⊓ (⨆ i : Fin (n-k+1), S (k+i)) ≤ S k := by
  intro S
  refine le_iInf fun Z => ?_
  have hp : (0 : ℝ) ≤ d := by exact_mod_cast hd
  rcases le_total (Z.1.charge g - Z.1.charge f) 0 with h|h
  · apply le_trans inf_le_left
    refine iSup_le fun i => (B.cut_le _ _ Z).trans ?_
    have hi : i.val ≤ k := by omega
    apply Score.ge_antitone
    rw [Z.1.ribLevel p t hf hg hd hk,Z.1.ribLevel p t hf hg hd (hi.trans hk)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonpos_right (by exact_mod_cast hi) h) hp)
  · apply le_trans inf_le_right
    refine iSup_le fun i => (B.cut_le _ _ Z).trans ?_
    have hi : k+i.val ≤ n := by omega
    apply Score.ge_antitone
    rw [Z.1.ribLevel p t hf hg hd hk,Z.1.ribLevel p t hf hg hd hi]
    gcongr
    omega

end Turn
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
