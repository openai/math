module
public import OAI.NumberTheory.BSD.C10.Stage.Rank
public import OAI.NumberTheory.BSD.C10.Query.W
public import OAI.NumberTheory.BSD.Prob.Penalty.OK
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C10
variable {e : Engine} {E : e.P.External}

/-- Cost of a one-target penalty, pointwise. -/
abbrev PConfig.F (p : PConfig) (X : QHerm p.A) (b : QCol p.A) :
    Formula e p.cfg E → ℝ → ℝ → ℝ :=
  capCost (p.rank X) (p.W X b)

namespace XStage
variable {I : Idx} {Ω : Sample} (s : XStage I Ω) (Z : QHerm I) (x : QCol I)

/-- Averaged query pressure. -/
def W (t : ℝ) (P : Penalty (Formula e s.cfg E)) : ℝ :=
  Ω.mean fun y => s.p.W (s.varX Z y) (s.B*x) t P

/-- Averaged one-target cost. -/
abbrev F : Formula e s.cfg E → ℝ → ℝ → ℝ :=
  capCost (s.rho Z) (s.W Z x)

theorem W_eq (t : ℝ) (P : Penalty (Formula e s.cfg E)) :
    s.W Z x t P = Ω.mean (fun y => s.p.W (s.varX Z y) (s.B * x) t P) := rfl

theorem F_eq (V : Formula e s.cfg E) (t u : ℝ) :
    s.F Z x V t u = Ω.mean (fun y => s.p.F (s.varX Z y) (s.B * x) V t u) := by
  unfold F PConfig.F capCost
  rw [Sample.mean_sub, Sample.mean_const_mul]
  rfl

end XStage
end OAI.NumberTheory.BSD.C10

namespace OAI.NumberTheory.BSD

variable {L M : Type*} {W : ℝ → Penalty L → ℝ} {W' : ℝ → Penalty M → ℝ}
  {r : L → ℝ} {r' : M → ℝ}

theorem capCost_transport_mul (f : L → M) (c : ℝ)
    (hr : ∀ V, r' (f V) = r V * c)
    (hW : ∀ t P, W' t (P.push f) = W t P * c) (V : L) (t s : ℝ) :
    capCost r' W' (f V) t s = capCost r W V t s * c := by
  unfold capCost
  rw [hr, ← Penalty.one_push, hW, sub_mul, mul_assoc]

theorem capCost_transport (f : L → M)
    (hr : ∀ V, r' (f V) = r V)
    (hW : ∀ t P, W' t (P.push f) = W t P) (V : L) (t s : ℝ) :
    capCost r' W' (f V) t s = capCost r W V t s := by
  unfold capCost
  rw [hr, ← Penalty.one_push, hW]

theorem capCost_scale_strike {S : ℝ → Penalty L → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ t P, S (a*t) (P.scale a) = a * W t P) (V : L) (t s : ℝ) :
    capCost r S V (a*t) (a*s) = a * capCost r W V t s := by
  unfold capCost
  rw [← mul_add, ← Penalty.one_scale _ _ ha, h, mul_sub, mul_assoc]

end OAI.NumberTheory.BSD

open Filter Topology Set
theorem OAI.NumberTheory.BSD.Penalty.continuous_summed {T α : Type*} [TopologicalSpace T]
    (P : OAI.NumberTheory.BSD.Penalty α) {f : T → α → ℝ} (hf : ∀ x, Continuous (f · x)) :
    Continuous fun t => P.sum (f t) := by
  induction P using Penalty.induction with
  | zero => exact continuous_const
  | cons _ _ x _ ih =>
    simp only [add_sum, one_sum]
    exact (continuous_const.mul (hf x)).add ih

namespace OAI.NumberTheory.BSD.C10.Sample
open Penalty
variable (Ω : Sample)

theorem mean_penalty_sum {α : Type*} (P : Penalty α) (f : Ω → α → ℝ) :
    Ω.mean (fun ω => P.sum (f ω)) = P.sum (fun i => Ω.mean (fun ω => f ω i)) := by
  induction P using Penalty.induction with
  | zero => simp
  | cons _ _ _ _ ih => simp only [add_sum, one_sum, mean_add, mean_const_mul, ih]

section Pressure
variable {L : Type*} [Min L] [Max L] [Top L] [Bot L]
variable {r : Ω → L → ℝ} {W : Ω → ℝ → Penalty L → ℝ}
  (hr : ∀ x, Continuous (r · x)) (hW : ∀ t P, Continuous (W · t P))
include hr hW

theorem pressureAx_mean (h : ∀ ω, PressureAx (r ω) (W ω)) :
    PressureAx (fun x => Ω.mean (r · x)) (fun t P => Ω.mean (W · t P)) where
  r_bot := (Ω.mean_congr (fun ω => (h ω).r_bot)).trans (Ω.mean_const _)
  r_inf_bot x := (Ω.mean_congr (fun ω => (h ω).r_inf_bot x)).trans (Ω.mean_const _)
  r_inf_top x := Ω.mean_congr (fun ω => (h ω).r_inf_top x)
  r_inf_comm x y := Ω.mean_congr (fun ω => (h ω).r_inf_comm x y)
  r_val x y := by rw [← mean_add, ← mean_add]; exact Ω.mean_congr fun ω => (h ω).r_val x y
  nonneg t P := Ω.mean_nonneg (hW ..) fun ω => (h ω).nonneg ..
  swap t P Q R := Ω.mean_congr fun ω => (h ω).swap ..
  merge t a b ha hb x P := Ω.mean_congr fun ω => (h ω).merge t ha hb x P
  top t a ha P := Ω.mean_congr fun ω => (h ω).top t ha P
  bot t a ha P := Ω.mean_congr fun ω => (h ω).bot t ha P
  move t a ha x y P := by
    rw [← mean_sub, ← mean_sub, ← mean_const_mul]
    exact Ω.mean_mono ((hW ..).sub (hW ..)) (continuous_const.mul ((hr _).sub (hr _)))
      fun ω => (h ω).move t ha x y P
  sort_pair t P Q := by
    rw [← mean_add, ← mean_add]
    exact Ω.mean_mono ((hW ..).add (hW ..)) ((hW ..).add (hW ..)) fun ω => (h ω).sort_pair ..

theorem pressureOK_mean (h : ∀ ω, PressureOK (r ω) (W ω)) :
    PressureOK (fun x => Ω.mean (r · x)) (fun t P => Ω.mean (W · t P)) where
  toPressureAx := Ω.pressureAx_mean hr hW fun ω => (h ω).toPressureAx
  base t := by rw [← mean_const_mul]; exact Ω.mean_congr fun ω => (h ω).base t

end Pressure

/-- Mean of a locally Lipschitz function along a compact family of paths,
the paths assumed uniformly Lipschitz. We specialize to domain
open in a locally compact space. -/
theorem locallyLipschitzOn_mean
    {T S : Type*} [PseudoMetricSpace T] [LocallyCompactSpace T] [PseudoMetricSpace S]
    {D : Set T} {R : Set S} {K : NNReal} {f : T → Ω → S} {g : S → ℝ}
    (ho : IsOpen D)
    (hc : ContinuousOn (fun z => f z.1 z.2) (D ×ˢ Set.univ))
    (hl : ∀ x, LipschitzOnWith K (fun t => f t x) D)
    (hR : ∀ t ∈ D, ∀ x, f t x ∈ R)
    (hg : LocallyLipschitzOn R g) :
    LocallyLipschitzOn D (fun t => Ω.mean fun x => g (f t x)) := by
  intro t ht
  obtain ⟨U, hUc,hUt,hUD⟩ := exists_compact_subset ho ht
  have hci := (hUc.prod isCompact_univ).image_of_continuousOn
    (hc.mono (prod_mono hUD Subset.rfl))
  obtain ⟨L, hL⟩ := (hg.mono (image_subset_iff.mpr
    fun _ h => hR _ (hUD h.1) _)).exists_lipschitzOnWith_of_compact hci
  refine ⟨L * K, U, nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp hUt),
    Ω.lipschitzOnWith_mean fun x => hL.comp ((hl x).mono hUD) ?_⟩
  exact fun u hu => ⟨(u,x), ⟨hu, trivial⟩, rfl⟩

end OAI.NumberTheory.BSD.C10.Sample
