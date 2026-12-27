module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Depth

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.ActorReduction

/-! # Reduction modulo p and rank cost of powering

All operators on the high coefficient window reduce because the low window
is the quotient by p. For commuting operators, the distance of large
Frobenius powers is bounded by n times the distance downstairs. To see
this, write the difference of powers as a product, with n geometric-series
factors `harp` whose reduced ranks are bounded by the reduced difference
rank. By `cost` we may peel a factor at that cost and advance one power
of p.

Hence p^n-th powers of low late operators lift to high late operators:
lift stagewise approximants, then power. They needn't commute directly,
but any pair will commute with a distant third one.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Jump
open SharedCat Common.Hodge Marker


open FM
attribute [-simp] End.one_def End.mul_def

variable {p : Nat.Primes}

open Topology CategoryTheory.Limits
open scoped RankMetric

namespace Window.Companion
variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
    {W : Window p C} {n : ℕ} (c : W.Companion n)

abbrev air : Air p C := ⟨c.lo,c.room_char⟩

lemma trench_drop (t) : (W.trench t).push c.drop = c.lo.trench t := by
  simp only [Window.trench,Ampl.Package.sub,drop,← amp.cut_push,c.tail_red]

lemma drop_surj : Function.Surjective (ap c.drop) := by
  intro y
  have hy : y ∈ (W.trench 0).push c.drop := by
    rw [c.trench_drop,c.lo.trench_zero]; exact mem_top _
  obtain ⟨x,_,e⟩ := (mem_push ..).mp hy
  exact ⟨x,e⟩

def reduction : Reduction p W.room c.lo.room := ⟨_, c.drop_surj, c.drop_kernel⟩

def rho := c.reduction.rho

lemma rho_links (a) : Links c.drop a (c.rho a) := c.reduction.rho_links _

lemma rho_desk (u a I) :
    c.rho ((W.desk u).rewrite a I) = (c.lo.desk u).rewrite a I :=
  c.reduction.rho_eq (c.match_pad _ _ _)


lemma continuous_rho : Continuous c.rho := c.reduction.continuous_rho

lemma power_bound {a b : End W.room} (h : Commute a b) {k : ℕ} (le : n ≤ k) :
    dist (a^(p^k : ℕ)) (b^(p^k : ℕ)) ≤ n * dist (c.rho a) (c.rho b) :=
  c.reduction.power_bound c.room_killed h le

lemma lift_stage (M) : c.lo.stage M ≤ (W.stage M).map c.rho :=
  c.lo.stage_le.mpr fun u hu => ((c.lo.desk u).ring_le _).mpr fun a I =>
    ⟨_,W.desk_stage hu ((W.desk u).rewrite_mem a I),c.rho_desk u a I⟩

end Window.Companion
namespace Window
variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
    (W : Window p C)

def outskirts : Subring (End W.room) where
  carrier := {a | ∀ᶠ u in wideMarkers, (W.desk u).Central a}
  zero_mem' := by
    simp only [_root_.Set.mem_ofPred_eq] at *
    exact Eventually.of_forall fun _ _ _ => Commute.zero_left _
  one_mem' := by
    simp only [_root_.Set.mem_ofPred_eq] at *
    exact Eventually.of_forall fun _ _ _ => Commute.one_left _
  neg_mem' h := by
    simp only [_root_.Set.mem_ofPred_eq] at *
    exact h.mono fun _ hu _ hx => (hu _ hx).neg_left
  add_mem' h g := by
    simp only [_root_.Set.mem_ofPred_eq] at *
    exact (h.and g).mono fun _ hu _ hx => (hu.1 _ hx).add_left (hu.2 _ hx)
  mul_mem' h g := by
    simp only [_root_.Set.mem_ofPred_eq] at *
    exact (h.and g).mono fun _ hu => hu.1.mul hu.2

lemma peers_stage {a M} (ha : a ∈ W.stage M) :
    ∀ᶠ d in atTop, W.stage d ≤ W.peers a := by
  have le : W.stage M ≤ W.outskirts :=
    W.stage_le.mpr fun u _ _ hx => W.distant_desk u hx
  have h : ∀ᶠ u in wideMarkers, (W.desk u).Central a := le ha
  exact W.eventually_stage (h.mono fun _ hu _ hx => W.peers_mem.mpr (hu _ hx).symm)

namespace Companion
variable {W} {n : ℕ} (c : W.Companion n)


lemma lift_power {a} (ha : a ∈ c.lo.late) :
    ∃ b ∈ W.late, c.rho b = a^(p^n : ℕ) := by
  have step (i : ℕ) :
      ∃ b ∈ W.stage i, dist (c.rho b) a ≤ 1 / (i+1:ℝ) := by
    obtain ⟨x,hx,e⟩ := Metric.mem_closure_iff.mp
      (show a ∈ closure (c.lo.stage i : Set (End c.lo.room)) from c.lo.mem_late.mp ha i)
      (1 / (i+1:ℝ)) (by positivity)
    obtain ⟨b,hb,rfl⟩ := c.lift_stage i hx
    exact ⟨b,hb,by rw [dist_comm]; exact e.le⟩
  choose b hb he using step
  have ht : Tendsto (fun i => c.rho (b i)) atTop (𝓝 a) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) he
      tendsto_one_div_add_atTop_nhds_zero_nat)
  let f := fun i => b i ^ (p^n : ℕ)
  suffices CauchySeq f by
    obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete this
    refine ⟨z,W.mem_late.mpr fun M =>
      (W.stage M).isClosed_topologicalClosure.mem_of_tendsto hz ?_,
      tendsto_nhds_unique ((c.continuous_rho.tendsto z).comp hz) ?_⟩
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop M)]
        with i hi using
          (W.stage M).le_topologicalClosure (pow_mem (W.stage_anti hi (hb i)) _)
    simp only [Function.comp_def,f,map_pow]
    exact ht.pow _

  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq (ε/2/(n+1:ℝ)) (by positivity)
  have small (i) (hi : N ≤ i) : ∀ᶠ j in atTop, dist (f i) (f j) < ε/2 := by
    filter_upwards [eventually_ge_atTop N,
      tendsto_natCast_atTop_atTop.eventually (W.peers_stage (hb i))] with j hj he
    have e := W.peers_mem.mp (he (hb j))
    exact (c.power_bound e.symm le_rfl).trans_lt
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg).trans_lt
        ((lt_div_iff₀' (by positivity)).mp (hN i hi j hj)))
  refine ⟨N,fun i hi j hj => ?_⟩
  obtain ⟨k,h1,h2⟩ := ((small i hi).and (small j hj)).exists
  linarith [dist_triangle_right (f i) (f j) (f k)]

end Window.Companion
end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
