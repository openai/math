module

public import OAI.NumberTheory.Langlands.BlochKato.World.Bellows.Smoke
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand.Partition
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Stamp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Contact
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Lower-envelope recipe stairs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World.Bellows

open ArithmeticIntersections Price _root_.MeasureTheory

open Filter _root_.Topology GaloisReciprocity.Winding
open scoped NNReal

abbrev Recipe (F : GField) := F.G → Profile F.G
abbrev Stepper := FBand (Real.log 2)

variable {F : GField} (f : Recipe F)

/-- Greatest lower bound of the age on one floor of the staircase. -/
def tread (I : Stepper) (i : F.G) : ℝ :=
  sInf ((fun t => f i (Multiplicative.ofAdd t,i)) '' I.region)

theorem le_tread {I : Stepper} {i : F.G} {x : ℝ}
    (h : ∀ t ∈ I.region, x ≤ f i (Multiplicative.ofAdd t,i)) :
    x ≤ tread f I i := by
  refine le_csInf (I.region_nonempty.image _) ?_
  rintro _ ⟨t,ht,rfl⟩; exact h t ht

theorem tread_nonneg (I : Stepper) (i : F.G) : 0 ≤ tread f I i :=
  le_tread f fun _ _ => (f i).nonneg_apply _

theorem tread_le {I : Stepper} {t : ℝ} (ht : t ∈ I.region) (i : F.G) :
    tread f I i ≤ f i (Multiplicative.ofAdd t,i) := by
  refine csInf_le ⟨0,?_⟩ ⟨t,ht,rfl⟩
  rintro _ ⟨z,hz,rfl⟩; exact (f i).nonneg_apply _

def pane (I : Stepper) : Recipe F :=
  fun i => stamp I i (tread f I i)

theorem pane_le (I : Stepper) : pane f I ≤ f := by
  intro i z
  rw [pane,stamp_apply,max_eq_left (tread_nonneg ..)]
  split
  · rename_i h; rw [← h.2]; exact tread_le f h.1 _
  exact (f i).nonneg_apply _

theorem pane_mem {I : Stepper} {i : F.G} {z}
    (h : pane f I i z ≠ 0) : z.1.toAdd ∈ I.region := by
  by_contra hn
  exact h (by rw [pane,stamp_apply,ite_eq_right (mt And.left hn)])

abbrev Mesh (s : Finset Stepper) :=
  Pairwise fun I J : s => Disjoint I.val.region J.val.region

def stair (s : Finset Stepper) : Recipe F := ∑ I : s, pane f I

variable {s : Finset Stepper} (hs : Mesh s)
include hs

theorem stair_at (I : s) {z : TimeGroup F.G} (hz : z.1.toAdd ∈ I.val.region)
    (i : F.G) :
    stair f s i z = pane f I i z := by
  rw [stair, Finset.sum_apply,Profile.sum_apply]
  exact Fintype.sum_eq_single I fun J h => not_ne_iff.mp fun hn =>
    Set.disjoint_left.mp (hs h) (pane_mem f hn) hz

theorem stair_le : stair f s ≤ f := by
  intro i z
  by_cases h : ∃ I : s, pane f I i z ≠ 0
  · obtain ⟨I,h⟩ := h
    rw [stair_at f hs I (pane_mem f h)]
    exact pane_le f _ i z
  rw [stair, Finset.sum_apply,Profile.sum_apply,Finset.sum_eq_zero]
  · exact (f i).nonneg_apply _
  · exact fun I _ => not_ne_iff.mp fun hn => h ⟨I,hn⟩

omit hs

theorem log_two_le (p : Nat.Primes) : Real.log 2 ≤ logPrime p :=
  Real.log_le_log (by norm_num) (by exact_mod_cast p.prop.two_le)

variable {f} (hf : Air.Mono f)
include hf

omit hf in
private theorem pane_ne {I : Stepper} {i : F.G} {z} (h : pane f I i z ≠ 0) :
    f i z ≠ 0 :=
  ne_of_gt ((lt_of_le_of_ne ((pane f I i).nonneg_apply z) (Ne.symm h)).trans_le
    (pane_le f I i z))

theorem pane_overlap {I J : Stepper} (d : Disjoint I.region J.region)
    (v : FinPlace F) (i j : F.G) :
    overlap v (pane f I i) (pane f J j) = 0 := by
  refine overlap_zero ?_
  intro x y hx hy hm
  have e := pane_ne hx
  have e2 := pane_ne hy
  have ht := hf.short e e2
  have hs := hf.short e2 e
  obtain ⟨a,_⟩ := hm.close ((abs_sub_lt_iff.mpr ⟨hs,ht⟩).trans_le (log_two_le _))
  exact False.elim (Set.disjoint_left.mp d (pane_mem _ hx)
    (a.symm ▸ pane_mem _ hy))

private theorem tread_near (i : F.G) (z) (hc : ContinuousAt (f i) z)
    (hn : f i z ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ I : Stepper, z.1.toAdd ∈ I.region → I.len < δ →
      f i z - ε ≤ pane f I i z := by
  have he := hf.label hn
  subst i
  have c : ContinuousAt (fun t => f z.2 (Multiplicative.ofAdd t,z.2)) z.1.toAdd :=
    ContinuousAt.comp (g := f z.2) (f := fun t => (Multiplicative.ofAdd t,z.2))
      hc (by fun_prop)
  obtain ⟨δ,hd,h⟩ := Metric.continuousAt_iff.mp c ε hε
  refine ⟨δ,hd,fun I hz hl => ?_⟩
  rw [pane,stamp_apply,ite_eq_left ⟨hz,rfl⟩,max_eq_left (tread_nonneg ..)]
  refine le_tread _ fun t ht => ?_
  have d : dist t z.1.toAdd < δ := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    unfold FBand.len at hl
    constructor <;> linarith only [hl,hz.1,hz.2,ht.1,ht.2]
  exact sub_le_comm.mp ((abs_sub_lt_iff.mp (h d)).2.le)

theorem stair_approx : ∃ s : ℕ → Finset Stepper, (∀ n, Mesh (s n)) ∧
    ∀ i, Tendsto (fun n => stair f (s n) i) atTop (𝓝 (f i)) := by
  choose s part len using (fun n : ℕ => FBand.exists_partition_small
    (show -(n : ℝ) ≤ n from neg_le_self (Nat.cast_nonneg n))
    (Real.log_pos (by norm_num : (1:ℝ) < 2))
    (show (0:ℝ) < 1 / (n+1) by positivity))
  have mesh (n) : Mesh (s n) := fun I J h =>
    (part n).disjoint I.property J.property (mt Subtype.ext h)
  refine ⟨s,mesh,fun i => Profile.tendsto_of_dominated (f i) ?_
    (.of_forall fun n => stair_le f (mesh n) i)⟩
  have ae : ∀ᵐ z ∂TimeGroup.kappa F.G, ContinuousAt (f i) z := by
    obtain ⟨a,ha⟩ := hf.age i
    rw [funext ha]
    exact a.ae_cont
  filter_upwards [ae] with z hz
  refine tendsto_order.2 ⟨fun b hb => ?_,fun b hb =>
    .of_forall fun n => (stair_le f (mesh n) i z).trans_lt hb⟩
  by_cases hn : f i z = 0
  · rw [hn] at hb
    exact .of_forall fun n => hb.trans_le ((stair f (s n) i).nonneg_apply _)
  obtain ⟨c,hbc,hc⟩ := exists_between hb
  obtain ⟨δ,hδ,h⟩ := tread_near hf i z hz hn _ (sub_pos.mpr hc)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (-z.1.toAdd)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop z.1.toAdd),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)]
      with n lo hi small
  obtain ⟨I,hm,hz⟩ := ((part n).mem z.1.toAdd).mpr ⟨neg_lt.mp lo,hi⟩
  rw [stair_at f (mesh n) ⟨I,hm⟩ hz]
  exact lt_of_lt_of_le (by rwa [sub_sub_cancel]) (h I hz ((len n I hm).trans_lt small))

theorem smoke_bound {E : Base} [E.Regular] [E.R.GroupingKit]
    {p : Nat.Primes} {m x : ℝ}
    (h : ∀ s : Finset Stepper, Mesh s →
      ∑ I : s, Air.cost E p (pane f I) * m ≤ x) :
    Air.cost E p f * m ≤ x := by
  obtain ⟨s,hs,hf'⟩ := stair_approx hf
  refine le_of_tendsto ((smoke_tendsto (fun n => stair_le f (hs n)) hf').mul_const m)
    (.of_forall fun n => ?_)
  rw [stair,smoke_sum,Finset.sum_mul]
  · exact h _ (hs n)
  · exact fun _ _ hn => pane_overlap hf (hs n hn)

end OAI.NumberTheory.Langlands.BlochKato.World.Bellows
