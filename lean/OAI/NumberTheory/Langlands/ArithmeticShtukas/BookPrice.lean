module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Tabs
public import OAI.CategoryTheory.Langlands.ReductionTail
import OAI.NumberTheory.Langlands.LatticeModifications.SaleBook

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands

open Filter Topology
open scoped Ac
variable [GenericKit.{0}]

lemma dist_tail {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {X : FB C} (x : Sb (gen C X)) {s r d : ℝ}
    (hs : s ∈ Set.Icc 0 d) (hr : r ∈ Set.Icc 0 d) :
    dist (genTail d s x) (genTail d r x) = dist s r * rk x := by
  wlog h : s ≤ r
  · rw [dist_comm,dist_comm s]
    exact this x hr hs (le_of_not_ge h)
  have le : genTail d s x ≤ genTail d r x := by
    simpa only [lower_genTail hr.2 (sub_nonneg.mpr h), sub_sub_cancel] using
      _root_.OAI.NumberTheory.Langlands.LatticeModifications.push_tau_le (r-s) (genTail d r x)
  change rdist _ _ = _
  rw [rdist_of_le le, rk_genTail_of_le hr.2, rk_genTail_of_le hs.2, max_eq_left hr.1,
    max_eq_left hs.1, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h)]
  ring

structure Matched {X : Type*} [Lattice X] [OrderBot X] [OrderTop X] [Ranked X]
    (x y : X) (r : ℝ) : Prop where
  left : gap x y ≤ r
  right : gap y x ≤ r
  rank : rk x = rk y


namespace Showroom.Frame

variable [Wires.ExtensionKit.{0,0}]
variable {D : Cloud} [D.Central] {S : Stage D} {X : D.N}
variable {B : Cloud} [B.Central] {R : Stage B} {I : Type} {U : UFrame I}
variable {f : I → TFun D.N B.N} (G : Frame S R U f)
variable (p : GenRaw R f X) {H r : ℝ}

lemma stitch_tail (cost : I → ℝ) (lim : Tendsto cost U.f (𝓝 r))
    (bound : ∀ i, cost i ∈ Set.Icc 0 H) (le : r ≤ H) :
    G.stitch (fun i => genTail H (cost i) (p i)) =
      (up _ le).push (G.snap r p) := by
  have r' := isClosed_Icc.mem_of_tendsto lim (.of_forall bound)
  rw [snap,← G.up_push]
  apply (G.eq_iff ..).mpr
  simp_rw [← genTail_of_le le, fun i => dist_tail (p i) (bound i) r']
  simpa using (lim.dist (tendsto_const_nhds (x := r))).mul (G.tendsto_rank_genStitch p)

lemma match_tail (cost : I → ℝ) (lim : Tendsto cost U.f (𝓝 r))
    (bound : ∀ i, cost i ∈ Set.Icc 0 H) {v : ℝ} (due : ∀ᶠ i in U.f, rk (p i) = v)
    (q : S.Cut H X) (rank : rk q = r * v) {err : ℝ} (hn : 0 ≤ err)
    (hb : 0 < r → ∀ le : r ≤ H, ∃ b, q = (up _ le).push b ∧ gap (G.snap r p) b ≤ err) :
    Matched (G.stitch (fun i => genTail H (cost i) (p i))) q err := by
  let u := G.stitch (fun i => genTail H (cost i) (p i))
  have size : rk u = r * v := by
    refine tendsto_nhds_unique (G.length _) ((lim.mul_const v).congr' ?_)
    filter_upwards [due] with i hi
    change _ = rk (genTail H (cost i) (p i))
    rw [rk_genTail_of_le (bound i).2, max_eq_left (bound i).1, hi]
  have le : gap u q ≤ err := by
    have r' := isClosed_Icc.mem_of_tendsto lim (.of_forall bound)
    rcases r'.1.eq_or_lt with e|e
    · unfold gap
      rw [size, ← e, zero_mul]
      exact (sub_nonpos.mpr (rk_nonneg _)).trans hn
    obtain ⟨b,rfl,hb'⟩ := hb e r'.2
    rw [show u = _ from G.stitch_tail p cost lim bound r'.2]
    exact (Mor.gap_push ..).trans hb'
  refine ⟨le,?_,size.trans rank.symm⟩
  change gap q u ≤ _
  simpa [gap,inf_comm,rank,size] using le

end Showroom.Frame
end OAI.NumberTheory.Langlands.ArithmeticShtukas
