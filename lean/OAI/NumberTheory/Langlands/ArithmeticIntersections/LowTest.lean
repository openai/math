module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SuccessiveAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws
public import OAI.NumberTheory.Langlands.Profile.LayerInduction
public import OAI.NumberTheory.Langlands.Degree.Capacity
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermDepth
public import OAI.NumberTheory.Langlands.Profile.Translate
public import OAI.NumberTheory.Langlands.Sb.BoxPlusRank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.CutBound
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Stairs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Cheap.CheapMap

/-!
# Successive estimate for general profiles
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

variable {R : Arith}

namespace Arith.Bundle

lemma Cheap.boxPlus [NeutralTensor R] {A B : R.Bundle} {X : ℝ → A.Cut} {Y : ℝ → B.Cut}
    (hx : A.Cheap X) (hy : B.Cheap Y) (ha : A.Neutral) (hb : B.Neutral) :
    (A.tensor B).Cheap (fun n => (X n).boxPlus (Y n)) :=
  (hx.tRight hb).sup (hy.tLeft ha) (ha.tensor hb)

lemma dist_boxPlus_r (A B : R.Bundle) (X : A.Cut) (Y Y' : B.Cut) :
    dist (X.boxPlus Y) (X.boxPlus Y') ≤ A.rank * dist Y Y' := by
  simp only [dist_eq_rdist, rdist, Sb.gap_boxPlus_right, ← mul_add]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (A.cut_rank_nonneg X)) (rdist_nonneg ..)

end Arith.Bundle

namespace KernelSource

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G] {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
variable {k : KernelSource R G} {w : ℝ}

namespace Good

variable (hk : k.Good s m) (hw : 0 ≤ w) {A : R.Bundle}
include hk hw

lemma cheap_lowTest [Arith.NeutralTensor R] {Y : ℝ → A.Cut}
    (hy : A.Cheap Y) (ha : A.Neutral) (f : Profile G) :
    (A.tensor (k.T w)).Cheap (k.lowTest w A Y f) :=
  hy.boxPlus (hk.cheap hw f) ha (hk.source.neutral hw)

variable (A) (Y : ℝ → A.Cut)

lemma lowTest_zero : k.lowTest w A Y 0 = fun _ => ⊤ := by
  funext n
  simp [lowTest, hk.ker_zero hw]

lemma lowTest_sup (f g : Profile G) :
    k.lowTest w A Y (f ⊔ g) = fun n => k.lowTest w A Y f n ⊓ k.lowTest w A Y g n := by
  funext n
  unfold lowTest
  rw [Profile.right_sup, hk.ker_sup hw, Sb.boxPlus_inf]

lemma lowTest_anti : Antitone (k.lowTest w A Y) :=
  fun _ _ h _ => Sb.boxPlus_mono le_rfl (hk.ker_antitone hw (Profile.right_mono _ h))

lemma dist_lowTest (f g : Profile G) (n : ℝ) :
    dist (k.lowTest w A Y f n) (k.lowTest w A Y g n) ≤ A.rank * (k.mult * dist f g) := by
  apply (A.dist_boxPlus_r (k.T w) ..).trans
  apply mul_le_mul_of_nonneg_left _ (R.rank_nonneg _)
  simpa only [Profile.dist_right] using hk.dist_ker_le hw (f.right (tauBack n)) (g.right (tauBack n))

end Good

variable {A : R.Bundle}

variable [T2Space G] [SecondCountableTopology G] [Arith.Ambient R] [SuccessiveAPI]

/-- Consequence of successive lemma for a whole test. -/
lemma Good.gain_profile (hk : k.Good s m) (hw : 0 ≤ w)
    {F : Profile G} {M : ℝ} (hf : LowerSemicontinuous F.toFun) (hM : ∀ z, F z ≤ M)
    (ha : A.Neutral) {X Y : ℝ → A.Cut} (hy : A.Cheap Y)
    (f : Profile G) {D : ℝ → ℝ} (hd : ∀ n, 0 ≤ D n)
    (hs : ∀ (U : Profile.Cell G) (t : ℝ), 0 < t → (∀ z ∈ U, t ≤ f z) →
      Allows s m F U t A X Y D) :
    (A.tensor (k.T w)).Gain F.moment (fun n => (X n).boxPlus (k.ker w F))
      (k.lowTest w A Y f)
      (fun n => k.mult * F.moment * (f.mass + f.suppCell.size * M) * D n) := by
  let L (g : Profile G) := (A.tensor (k.T w)).Gain F.moment
    (fun n => (X n).boxPlus (k.ker w F)) (k.lowTest w A Y g)
    (fun n => k.mult * F.moment * (g.mass + g.suppCell.size * M) * D n)
  have approx {ε : ℝ} (hε : 0 < ε) : ∃ g ≤ f, dist g f < ε ∧ L g := by
    apply f.approx_layer L _ _ _ hε
    · simp only [L, hk.lowTest_zero hw, Profile.mass_zero, Profile.suppCell_zero,
        Profile.Cell.size_bot, zero_mul, add_zero, mul_zero]
      exact .top
    · intro g j _ _ hd' hg hj
      unfold L at hg hj ⊢
      rw [hk.lowTest_sup hw, Profile.mass_sup_of_disjoint hd', Profile.suppCell_sup,
        Profile.Cell.size_sup hd']
      convert hg.inf hj using 1
      ext; ring
    · intro U t a ht hta hau
      unfold L
      rw [Profile.suppCell_layer U ht, U.mass_layer ht.le, ← mul_add]
      exact hk.gain_layer hw hf hM ht.le ha hy (hs U t ht fun z hz => hta.le.trans (hau z hz))
  refine Arith.Bundle.Gain.closed F.moment_nonneg fun δ hδ => ?_
  have hn : 0 ≤ A.rank := R.rank_nonneg _
  have hp := hk.mult_pos
  obtain ⟨g, hgf, hg, hg'⟩ := approx (div_pos hδ
    (show 0 < A.rank * k.mult + 1 by positivity))
  refine ⟨_, _, _, hg', sub_le_self _ hδ.le, fun n => ⟨?_, ?_⟩⟩
  · apply (hk.dist_lowTest hw A Y f g n).trans
    rw [← mul_assoc, dist_comm]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      dist_nonneg).trans ((lt_div_iff₀' (by positivity)).mp hg).le
  · apply le_add_of_le_of_nonneg _ hδ.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add (Profile.mass_le_mass hgf) (mul_le_mul_of_nonneg_right
        (Profile.Cell.size_le (Profile.suppCell_le hgf)) ((F.nonneg 1).trans (hM 1))))
      (mul_nonneg hp.le F.moment_nonneg)) (hd n)

variable [GermRankAPI]

/-- `transfer:slope` at the level of cylinders. -/
lemma Good.cylinder_slope (hk : k.Good s m) (hw : 0 ≤ w)
    {F : Profile G} (hf : LowerSemicontinuous F.toFun) (ha : A.Neutral) :
    (A.tensor (k.T w)).degree.capacity ((tLeft A.gen).sub (k.ker w F)) F.moment = 0 := by
  obtain ⟨U, _, _, _, hu⟩ := Profile.Cell.exists_mem
    (Filter.univ_mem (f := 𝓝 (1 : TimeGroup G)))
  let t := w / U.size
  have ht := div_nonneg hw hu.le
  have hd : Allows s m F U t A (fun _ => ⊥) (fun _ => ⊥) (fun _ => 0) :=
    ⟨fun _ => le_rfl, ⟨_, fun _ => le_rfl⟩, 2, one_lt_two,
      by intros; rw [ReturnGerm.directed_eq, gap_self, ReturnGerm.lim_const, mul_zero]⟩
  obtain ⟨M,hM⟩ := F.bdd
  have h : A.Clear ⊥ := A.d_bot
  have hg := hk.gain_layer hw hf (fun z => (le_abs_self _).trans (hM z)) ht ha h.cheap hd
  have hb : k.lowTest w A (fun _ => ⊥) (U.layer t) = fun _ => ⊥ := by
    funext n
    rw [lowTest, hk.ker_bot hw, Sb.bot_boxPlus, AF.sub_bot]
    rw [Profile.mass_right, U.mass_layer ht, mul_div_cancel₀ _ hu.ne']
  unfold t at hb
  simp only [Sb.bot_boxPlus, hb, mul_zero] at hg
  refine le_antisymm (Degree.capacity_le_of_forall _ (fun X hx d hd => ?_))
    (Degree.capacity_nonneg ..)
  have hz : (A.tensor (k.T w)).Earns F.moment (fun _ => X) (fun _ => d + F.moment * rk X) :=
    Arith.Bundle.Pays.exact_of (.of_forall fun _ => by rw [add_sub_cancel_right]; exact hd)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨_, he⟩ := ((hg (fun _ => hx) hz).rank (ha.tensor (hk.source.neutral hw)) hε).exists
  rwa [sub_zero, inf_bot_eq, Sb.rk_bot, mul_zero, sub_le_iff_le_add] at he

lemma Good.zero_capacity (hk : k.Good s m) (hw : 0 ≤ w)
    {F : Profile G} (hf : LowerSemicontinuous F.toFun) :
    (k.T w).degree.capacity (k.ker w F) F.moment = 0 := by
  let A := k.T 1
  have ha : A.Neutral := hk.source.neutral zero_le_one
  have hr : 0 < A.rank := (mul_pos hk.mult_pos zero_lt_one).trans_eq
    (hk.source.rank zero_le_one).symm
  refine le_antisymm (Degree.capacity_le_of_forall _ (fun X hx d hd => ?_))
    (Degree.capacity_nonneg ..)
  have h := (A.tensor (k.T w)).degree.le_capacity F.moment ((tLeft A.gen).sub_mono hx)
    (Arith.Bundle.le_d_tLeft ha hd)
  rw [hk.cylinder_slope hw hf ha, Sb.rk_tLeft_sub] at h
  apply nonpos_of_mul_nonpos_right _ hr
  rwa [mul_add, mul_left_comm A.rank]

end KernelSource
end OAI.NumberTheory.Langlands.ArithmeticIntersections
