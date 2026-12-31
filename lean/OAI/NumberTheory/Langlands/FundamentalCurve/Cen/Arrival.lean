module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Launch
public import Mathlib.Order.Filter.Curry

/-!
# Shuttle limit

At stage n use any launch (priced shift v). The limit first lets scale tend
to infinity (chamber read by query), then lets n tend to infinity, recovering
the tightened profile and eliminating the pearl error.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac

variable {R : Arith} [Ambient R]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {p : PrimePlaces R} {s : Sample p G}
variable [T2Space G] [SecondCountableTopology G]
variable [KernelAPI]

open scoped RankMetric

lemma rim_tighten {T U : Room R} (a : T.Emb U) (g h : Guest s U)
    (E : Finset (Pattern G T)) (P : LProfile G) :
    Tendsto (fun n => rimCut a g h E (tighten P n)) atTop (𝓝 (rimCut a g h E P)) := by
  unfold rimCut
  refine (tendsto_bond g h (tighten_mono P) (tighten_le P) (tendsto_mass_tighten P)).inf_nhds ?_
  refine Tendsto.finset_inf_nhds_apply (fun q _ => Tendsto.sup_nhds ?_ tendsto_const_nhds)
  refine tendsto_bond g h (fun _ _ h z => add_le_add (tighten_mono P h z) le_rfl)
    (fun n z => add_le_add (tighten_le P n z) le_rfl) ?_
  simp only [LProfile.mass_add]
  exact (tendsto_mass_tighten P).add_const _

variable {T : Room R}

lemma Chamber.val_tighten (C : Chamber s T) (M : Source s) (a b : ℝ) (P : LProfile G) :
    Tendsto (fun n => C.val M a b (tighten P n)) atTop (𝓝 (C.val M a b P)) := by
  unfold val cut eval
  refine Tendsto.div_const ?_ _
  exact (continuous_rk.tendsto _).comp
    (tendsto_const_nhds.inf_nhds (rim_tighten ..))

section
variable {K : Type}

def landing (K : Type) : Filter (ℕ × TimeGroup K) := atTop.curry (high K)

omit [KernelAPI] in
instance [Nonempty K] : (landing K).NeBot := by
  rw [← frequently_true_iff_neBot, landing, frequently_curry_iff]
  exact (Eventually.of_forall fun _ => (frequently_true_iff_neBot _).mpr inferInstance).frequently

omit [KernelAPI] in
lemma nested {f : ℕ × TimeGroup K → ℝ} {g : ℕ → ℝ} {x : ℝ}
    (hg : Tendsto g atTop (𝓝 x))
    (hf : ∀ n, Tendsto (fun z => f (n,z)) (high K) (𝓝 (g n))) :
    Tendsto f (landing K) (𝓝 x) := by
  intro s hs
  rw [Filter.mem_map, landing, mem_curry_iff]
  filter_upwards [hg.eventually (eventually_eventually_nhds.mpr hs)] with n hn
  exact (hf n).eventually hn

end

namespace Launch

variable [ChargeTensorAPI] [HighAPI]
  (hn : T.Neutral) {M : Source s} {v : ℝ} {P : LProfile G} (b : ℝ)
include hn

lemma lands (L : ∀ n, Launch M P v n)
    (C : Chamber s T) (a : ℝ) :
    Tendsto (fun i => (L i.1).price b i.2 C a / (L i.1).weight)
      (landing G) (𝓝 (C.val M (a+v) b P)) := by
  let f (i : ℕ × TimeGroup G) :=
    cap i.2 (deck M T b).space (C.opp (M.seat b) (tighten P i.1) i.2) (a+v)
  have h := nested (f := f) (C.val_tighten M (a+v) b P) fun n =>
    C.query hn M (a+v) b (tighten P n)
  have he : Tendsto Margin.eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hd : Tendsto (fun i => (deck M T b).space.rank * Margin.eps i.1) (landing G) (𝓝 0) := by
    simpa using (nested (K := G) (f := fun i => Margin.eps i.1) he
      (fun _ => tendsto_const_nhds)).const_mul (deck M T b).space.rank
  refine h.congr_dist ?_
  refine squeeze_zero (fun i => dist_nonneg) ?_ hd
  intro i
  rw [dist_comm, Real.dist_eq]
  exact (L _).quote ..

lemma passes {n : ℕ} (L : Launch M P v n) (C : Chamber s T) (a : ℝ) :
    (C.toll M a b L.u 0 P.rev - C.toll M a b L.u L.F P.rev) / L.weight ≤
      C.val M (a+v) b (tighten P n) + (deck M T b).space.rank * Margin.eps n := by
  refine le_of_tendsto_of_tendsto'
    (((C.front_toll M a b _ _ _ hn).sub (C.front_toll M a b _ _ _ hn)).div_const _)
    ((C.query hn M _ _ _).add_const _) ?_
  intro z
  refine (div_le_div_of_nonneg_right (L.pays b z C a) L.weight_pos.le).trans ?_
  exact sub_le_iff_le_add'.mp (abs_le.mp (L.quote b z C a)).2

/-- Exact mode: when source capacity / weight converges to Y, the difference
is a defect. -/
lemma difference (L : ∀ n, Launch M P v n)
    (hw : ∀ n, (L n).w = (L n).F.mass + P.moment)
    (Y : Chamber s T → ℝ → ℝ)
    (h : ∀ C a n, C.toll M a b (L n).u 0 P.rev = (L n).weight * Y C a) :
    Defect (fun C a => C.val M (a+v) b P - Y C a) := by
  refine Defect.limit (l := landing G) (fun i =>
    ((L i.1).defect b i.2 (hw i.1)).div (L i.1).weight_pos.le) ?_
  intro C a
  simp only [sub_div]
  refine (lands hn b L C a).sub (nested tendsto_const_nhds ?_)
  intro n
  have hs := (C.front_toll M a b (L n).u 0 P.rev hn).div_const (L n).weight
  rw [h, mul_div_cancel_left₀ _ (L n).weight_pos.ne'] at hs
  exact hs

end Launch

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
