module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationMore
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReplicaBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UIOperations
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic

/-!
# Admissibility of replica sequences

A single positive-rank lower comparison suffices to prove UI of the source.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Replica

open scoped Ac Topology
open Filter

variable {R : Arith}

@[instance_reducible]
def source (f : Replica R) : R.Bundle := Bundle.of f.sub.obj

theorem source_rank {f : Replica R} (hf : IsTorsion f.quot) :
    f.source.rank = f.target.rank := by
  unfold quot at hf
  rw [Bundle.rank_eq_rk, Bundle.rank_eq_rk, R.rk_exact f.sub.short, R.rk_eq_zero.mpr hf,
    add_zero]
  rfl
/-- Comparison through an integral lift in swapped cylinder order. -/
theorem cross {f g : Replica R} :
    f.Below g ↔ ∃ h : Mor (g.target.tensor f.source).obj (g.source.tensor f.target).obj,
      h ≫ₐ g.sub.incl ▷ₐ f.target.obj = g.target.obj ◁ₐ f.sub.incl := by
  have m := (R.exact_right f.target.obj).map_monic g.sub.incl_monic
  rw [cylinder', Sb.top_tensor, Sb.tensor_top]
  exact ⟨fun l => ⟨_, m.lift_seq _ l⟩, fun ⟨h,e⟩ => by
    change (g.target.obj ◁ₐ f.sub.incl).range ≤ _
    rw [← e]
    exact Mor.range_seq_le ..⟩
variable [Compatible R]

omit [Compatible R] in
private theorem epic_of_rank {A B : R.Bundle} {f : Mor A.obj B.obj}
    (m : f.Monic) (h : A.rank = B.rank) : (R.η.map f).Epic := by
  rw [A.rank_eq_rk, B.rank_eq_rk] at h
  exact (len_faithful R.G).epic_of_rk (((len R.G).rk_monic (R.exact.map_monic m)).trans h)

theorem Good.down {f g : Replica R} (hf : f.Good) (hg : g.Good) (l : f.Below g)
    (x : ℝ) : f.target.rank * g.source.dNeg (x - f.target.avg) ≤
      (g.target.tensor f.source).dNeg x := by
  obtain ⟨h,e⟩ := cross.mp l
  have m : h.Monic := by
    apply Mor.Monic.of_seq (g := g.sub.incl ▷ₐ f.target.obj)
    rw [e]
    exact (R.exact_left g.target.obj).map_monic f.sub.incl_monic
  have r : (g.target.tensor f.source).rank = (g.source.tensor f.target).rank := by
    calc
      _ = g.target.rank * f.source.rank := R.rank_tensor ..
      _ = g.source.rank * f.target.rank := by rw [source_rank hf.2, source_rank hg.2]
      _ = _ := (R.rank_tensor ..).symm
  apply (g.source.dNeg_tensor_ge f.target _).trans
  rw [sub_add_cancel]
  exact Bundle.dNeg_le_of_gen_epic _ _ (epic_of_rank m r) x
theorem ui_source [DeviationAPI] {I : Type} {U : UFrame I}
    (f : I → Replica R) (ok : ∀ᶠ i in U.f, (f i).Good)
    (ui : UI U (fun i => (f i).target))
    {k : Replica R} (good : k.Good) (lo : ∀ᶠ i in U.f, k.Below (f i)) :
    UI U (fun i => (f i).source) := by
  rw [ui_iff_deviation]
  refine ⟨?_, fun ε h => ?_, fun ε h => ?_⟩
  · obtain ⟨b,h⟩ := ui.rank
    exact ⟨b, (ok.and h).mono fun i e => le_of_eq_of_le (source_rank e.1.2) e.2⟩
  · obtain ⟨t,h⟩ := ui.upper' ε h
    exact ⟨t, h.mono fun i e => (Bundle.dPlus_monic _ (f i).target
      (f i).sub.incl_monic _).trans e⟩
  · obtain ⟨t,h⟩ := (ui.tensor (UI.const U k.source)).lower' _ (mul_pos good.1 h)
    refine ⟨t - k.target.avg,?_⟩
    filter_upwards [ok,lo,h] with i o l b
    exact le_of_mul_le_mul_left ((good.down o l t).trans b) good.1
lemma focus_norm {A : R.Bundle} {x y : ℝ} (h : A.Focused x y) :
    A.dAbs x ≤ 3 * y * A.rank := by
  have hp : A.dPlus x ≤ y * A.rank := by
    refine Bundle.dPlus_le_of_monic _ (fun {X} f hf => ?_)
    let i := hf.iso f.range.incl_monic f.range.range_incl.symm
    simpa only [← R.deg_iso i, ← R.rk_iso i] using h.1 f.range
  unfold Bundle.dAbs Bundle.dNeg
  linarith [h.2]

variable [DeviationAPI]

/-- Normalization of a replica. -/
structure Boosts (x : ℝ) (f g : Replica R) : Prop where
  good : g.Good
  rank : g.target.rank = 1
  mass : g.mass = f.mass
  small {y} : f.target.Focused x y → g.target.dAbs 0 ≤ 3 * y
  below {h} : f.Below h → g.Below h
  above {h : Replica R} : h.Below f → h.Below g
theorem boost (v : R.Place)
    (rich : ∀ r : ℝ, 0 < r → ∃ A : R.Bundle, A.Neutral ∧ A.rank = r)
    (x : ℝ) (f : Replica R) (h : f.Good) :
    ∃ g, Boosts x f g := by
  obtain ⟨A,n,r⟩ := rich _ (inv_pos.mpr h.1)
  let B := A.shift v (-x / v.weight)
  have t : B.dAbs (-x) = 0 := by
    rw [Bundle.dAbs_shift,mul_div_cancel₀ _ v.weight_pos.ne',sub_self]
    exact A.neutral_iff_dAbs.mp n
  have rb : B.rank = f.target.rank⁻¹ := r
  have p : 0 < B.rank := by rw [rb]; exact inv_pos.mpr h.1
  refine ⟨f.lift B,(h.lift p).1,?_,(h.lift p).2, fun {y} hy => ?_,
    (lift_left _ _ p).mpr, (lift_right _ _ p).mpr⟩
  · calc
      _ = B.rank * f.target.rank := R.rank_tensor ..
      _ = _ := by rw [rb,inv_mul_cancel₀ h.1.ne']
  · have q := B.dAbs_tensor_le f.target (-x) x
    rw [neg_add_cancel,t,mul_zero,zero_add] at q
    refine q.trans ((mul_le_mul_of_nonneg_left (focus_norm hy) p.le).trans_eq ?_)
    rw [rb,mul_left_comm,inv_mul_cancel₀ h.1.ne',mul_one]
/-- Data ready for the passage to ultralimit. -/
structure Ready (f : ℕ → Replica R) (m : ℝ) : Prop where
  good : ∀ᶠ n in atTop, (f n).Good
  mass : Tendsto (fun n => (f n).mass) atTop (𝓝 m)
  rank : ∀ᶠ n in atTop, (f n).target.rank = 1
  small : Tendsto (fun n => (f n).target.dAbs 0) atTop (𝓝 0)
  lower : ∃ k : Replica R, k.Good ∧ ∀ᶠ n in atTop, k.Below (f n)

theorem normalize (v : R.Place)
    (rich : ∀ r : ℝ, 0 < r → ∃ A : R.Bundle, A.Neutral ∧ A.rank = r)
    (f : ℕ → Replica R) (c m : ℝ) (h : ∀ᶠ n in atTop, (f n).Good)
    (l : Tendsto (fun n => (f n).mass) atTop (𝓝 m))
    (t : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (f n).target.Focused c ε)
    (k : Replica R) (good : k.Good) (lo : ∀ᶠ n in atTop, k.Below (f n)) :
    ∃ g, Ready g m ∧ ∀ᶠ n in atTop, Boosts c (f n) (g n) := by
  classical
  let g n := if a : (f n).Good then (boost v rich c (f n) a).choose else k
  have hs : ∀ᶠ n in atTop, Boosts c (f n) (g n) := h.mono fun n a => by
    simp only [g,dite_eq_left a]
    exact (boost v rich c (f n) a).choose_spec
  refine ⟨g, ⟨hs.mono (fun _ b => b.good), l.congr' (hs.mono fun _ b => b.mass.symm),
    hs.mono (fun _ b => b.rank), ?_,
    k,good,(hs.and lo).mono (fun _ b => b.1.above b.2)⟩, hs⟩
  refine tendsto_order.2 ⟨fun _ z =>
    Eventually.of_forall fun _ => z.trans_le (Bundle.dAbs_nonneg ..), fun ε he => ?_⟩
  filter_upwards [hs,t (ε / 4) (by positivity)] with n a b
  exact (a.small b).trans_lt (by linarith)

theorem Ready.ui {U : UFrame ℕ} (u : U.f ≤ atTop)
    {f : ℕ → Replica R} {m} (h : Ready f m) :
    UI U (fun i => (f i).target) ∧ UI U (fun i => (f i).source) := by
  obtain ⟨_,b,l⟩ := h.lower
  refine (fun ui => ⟨ui, ui_source f (h.good.filter_mono u) ui b (l.filter_mono u)⟩) ?_
  refine UI.of_escape ⟨1,(h.rank.filter_mono u).mono (fun _ e => e.le)⟩ fun ε he => ⟨0, ?_⟩
  simp only [Bundle.escape,neg_zero]
  exact (h.small.eventually (ge_mem_nhds he)).filter_mono u

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Replica
