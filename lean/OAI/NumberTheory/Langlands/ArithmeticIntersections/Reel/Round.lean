module

public import OAI.Logic.Langlands.Mix.Batch
public import OAI.Logic.Langlands.Mix.TrayTensor
public import OAI.NumberTheory.Langlands.UFrame.RepeatExact
public import OAI.NumberTheory.Langlands.Slot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Play
import OAI.NumberTheory.Langlands.EvalRestriction
import OAI.NumberTheory.Langlands.Length.Profile
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
Slot machines a complement. A fine quadrature rule over evaluation space,
varying along a countably incomplete ultrafilter. Each stage a finite tray;
batch ultralimit as a local tensor extension.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open CategoryTheory.Langlands

open Logic.Langlands.Mix _root_.MeasureTheory Filter Set
open scoped Topology Ac

variable (C : Ac.{0}) [Abel C] [TauDepth C] [Measured C] [LocalCore C]

structure Round where
  I : Type
  U : UFrame I
  ci : U.CI
  J : I → Type
  [fin : ∀ i, Fintype (J i)]
  [ne : ∀ i, Nonempty (J i)]
  w : ∀ i, Weights (J i)
  e : ∀ i, J i → Eval C
  st (X : C) : Tendsto (fun i => ∑ j, ((w i).w j : ℝ) * evlen (e i j) X) U.f (𝓝 (len C X))

attribute [instance] Round.fin Round.ne Round.ci

namespace Round

private theorem approx (s : Finset C) {ε : ℝ} (h : 0 < ε) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (w : Weights J) (e : J → Eval C),
      ∀ X ∈ s, dist (∑ j, (w.w j : ℝ) * evlen (e j) X) (len C X) < ε := by
  let f (e : Eval C) (X : s) := evlen e X.val
  have c : Continuous f := continuous_pi fun i => continuous_evlen i.val
  have b : (∫ e, f e ∂evalLaw C) ∈ closure (convexHull ℝ (range f)) :=
    (convex_convexHull ℝ _).closure.integral_mem isClosed_closure
      (.of_forall fun e => subset_closure (subset_convexHull ℝ _ (mem_range_self e)))
      (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  obtain ⟨z,hz,d⟩ := Metric.mem_closure_iff.mp b ε h
  obtain ⟨J,fi,w,g,pos,sum,mem,rfl⟩ := mem_convexHull_iff_exists_fintype.mp hz
  have n : Nonempty J := by
    by_contra! h'
    simp at sum
  choose e p using mem
  simp_rw [← p] at d
  let r : Weights J := ⟨fun j => ⟨_,pos j⟩,NNReal.eq (by erw [NNReal.coe_sum]; exact sum)⟩
  refine ⟨J,fi,n,r,e,fun X hx => ?_⟩
  have dx := lt_of_le_of_lt (dist_le_pi_dist _ _ (⟨X,hx⟩ : s)) d
  rw [eval_integral (fun _ => integrable_evlen _), Finset.sum_apply] at dx
  rw [← integral_evlen, dist_comm]
  exact dx

instance : Nonempty (Round C) := by
  classical
  let I := Finset C × ℕ
  let U : UFrame I := ⟨Ultrafilter.of (atTop ×ˢ atTop)⟩
  have le : U.f ≤ atTop ×ˢ atTop := Ultrafilter.of_le (atTop ×ˢ atTop)
  have fst : Tendsto Prod.fst U.f atTop := tendsto_fst.mono_left le
  have snd : Tendsto Prod.snd U.f atTop := tendsto_snd.mono_left le
  choose J fi ne w e good using (fun i : I => approx C i.1
    (show 0 < (1 : ℝ) / (i.2 + 1 : ℝ) from by positivity))
  refine ⟨⟨I,U,⟨⟨_,snd⟩⟩,J,w,e,?_⟩⟩
  intro X
  refine Metric.tendsto_nhds.mpr fun ε pos => ?_
  filter_upwards [fst.eventually (eventually_ge_atTop ({X} : Finset C)),
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp snd).eventually
      (gt_mem_nhds pos)] with i hx d
  exact lt_trans (good i X (hx (Finset.mem_singleton_self _))) d

variable {C} (r : Round C)

def batch : Batch (fun i (_ : r.J i) => C) where
  p := r.w
  law i j := Measure.dirac (r.e i j)
  prob _ _ := inferInstance

abbrev recipe := r.batch.recipe r.U

def wire (X : C) (i) : tray (fun _ : r.J i => C) := tray.family fun _ => X

lemma moderate (X : C) : r.recipe.Moderate (r.wire X) := by
  rw [recipe, Batch.moderate]
  obtain ⟨d,hd⟩ := LocalCore.torsion X
  obtain ⟨b,h⟩ := bounded_evlen_h X
  exact ⟨⟨d, .of_forall fun _ _ => killed_iff_tau.mpr hd⟩,
    b, .of_forall fun _ _ _ => .of_forall fun e => ((evlen e).profile_zero_le_iff X b).mpr (h e)⟩

variable [Serre.Available.{0}] [LocalLimitsKit.{0,0}] [SemTensor C] [TailTensor C]

def fill : STFun C r.recipe.cat :=
  r.recipe.plan.intoST (fun _ => STFun.pi (fun _ => STFun.id C)) r.moderate

lemma good : r.fill.LocalTensor where
  toLocalExact := by
    refine .of_map_tau ?_ (fun _ _ => rfl)
    apply ULPlan.into_exact
    exact .of_forall fun _ _ _ _ _ _ h =>
      ⟨(tray.mono _).mpr fun _ => h.monic, (tray.mid _ _).mpr fun _ => h.exact,
        (tray.epi _).mpr fun _ => h.epic⟩
  unital := ⟨IsoA.refl _⟩

set_option backward.isDefEq.respectTransparency.types false in
omit [LocalLimitsKit] in
lemma len_fill (X : C) : len _ (r.fill X) = len C X := by
  refine tendsto_nhds_unique (r.recipe.transfers (r.fill X)) ?_
  refine (r.st X).congr' (.of_forall fun i => ?_)
  change _ = r.recipe.mean i (r.wire X i)
  rw [recipe, Batch.mean]
  simp only [batch, integral_dirac]
  rfl

end Round


/-- Positive ranks available on constant-rank wires. -/
def Stocked : Prop := ∀ d : ℝ, 0 < d → ∃ X : FB C, ∀ e, evlen e (win 1 X) = d

namespace Round

variable {C} (r : Round C)
  [Serre.Available.{0}] [LocalLimitsKit.{0,0}]

/-- Manufacture capacity for complement by phasing out rank fluctuations with
opposite fluctuations on auxiliary wires. -/
theorem complement (s : Stocked C) : FBComplement r.recipe.cat := by
  constructor
  intro X
  let R := r.recipe
  let a := win 1 X
  let d i e := R.scale i e (a.rep i)
  obtain ⟨b,bnd⟩ := (R.rep_moderate a).scaleBound
  let t := max (b+1) 1
  have t1 : 1 ≤ t := le_max_right _ _
  choose y hy using fun i j =>
    s (max 1 (t - d i (tray.pick j (r.e i j)))) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  let Y i := tray.bundle (y i)
  have stage i : ∀ᵐ e ∂R.law i, evlen e (win 1 (Y i)) = max 1 (t - d i e) := by
    refine (r.batch.ae r.U i _).mpr fun j _ => ?_
    rw [show ae (r.batch.law i j) = pure (r.e i j) from ae_dirac_eq _]
    exact hy i j (r.e i j)
  have ok : R.ZoomOK Y := by
    refine ⟨t, .of_forall fun i => (stage i).mono fun e h => ?_⟩
    exact h.trans_le (max_le t1 (sub_le_self _ ((R.scale _ _).nonneg _)))
  let a' := win 1 (R.zoom Y ok)
  refine ⟨R.zoom Y ok, t, zero_lt_one.trans_le t1, fun e => ?_⟩
  change evlen e (bip a' a) = t
  rw [Length.bip]
  obtain ⟨A,hA⟩ := R.exists_reader e
  refine tendsto_nhds_unique ((hA a').add (hA a)) ?_
  have h : ∀ᶠ i in r.U.f, ∀ᵐ f ∂R.law i,
      t = R.scale i f (a'.rep i) + d i f := by
    filter_upwards [bnd] with i hi
    filter_upwards [stage i, hi] with f stage_eq (hb : d i f ≤ b)
    rw [show a'.rep i = win (R.depth i 1) (Y i) from rfl, R.scale_win_one,
      stage_eq, max_eq_right (show 1 ≤ t - d i f by have : b+1 ≤ t := le_max_left _ _; linarith),
      sub_add_cancel]
  exact tendsto_const_nhds.congr' (A.ae _ h)

end Round


open Arith

variable {C} [SemTensor C] [TailTensor C]

theorem mul_to_play
    {D : Ac.{0}} [Abel D] [TauDepth D] [Measured D] [LocalCore D]
    [SemTensor D] [TailTensor D]
    (F : STFun C D) (g : F.LocalTensor)
    (hl : ∀ X, len D (F X) = len C X) :
    ∃ p : Play C D, p.F = F := by
  choose r law using g.restrict_eval hl
  exact ⟨⟨F, g, hl, r, law⟩, rfl⟩

lemma Stocked.play {D : Ac.{0}} [Abel D] [TauDepth D] [Measured D] [LocalCore D]
    [SemTensor D] [TailTensor D]
    (s : Stocked C) (p : Play C D) : Stocked D := by
  intro d hd
  obtain ⟨X, h⟩ := s d hd
  exact ⟨p.good.fbT X, fun e => (p.ev_eq e (win 1 X)).trans (h _)⟩

/-- Extension with positive rank complement. -/
theorem with_slot [Serre.Available.{0}] [LocalLimitsKit.{0,0}]
    (s : Stocked C) {P : Prop}
    (h : ∀ {D : Ac.{0}} [Abel D] [TauDepth D] [Measured D] [LocalCore D]
      [SemTensor D] [TailTensor D] [LengthComplete D] [FBComplement D],
        Play C D → P) : P := by
  let r : Round C := Classical.choice inferInstance
  let := r.complement s
  obtain ⟨p, _⟩ := mul_to_play _ r.good r.len_fill
  exact h p

variable {R : Arith} (v : R.Place) [v.Central]

def FullRank (R : Arith) : Prop := ∀ d : ℝ, 0 < d → ∃ X : R.Bundle, X.rank = d

lemma stocked (h : FullRank R) : Stocked v.Tors := by
  intro d hd
  obtain ⟨X,rfl⟩ := h d hd
  exact ⟨_,fun e => v.evlen_formal_dim e X⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
