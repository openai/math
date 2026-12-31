module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.LogPrice
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-!
# Prices capped by site set

For a probe, supremum price among subordinate trials supported on the
specified site set. This restores a width-dependent soft-sum inequality
for splitting by labels.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene

open Analysis.Langlands

open scoped Ac
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed Patchwork

variable {D : Ac.{0}} [Tensor D] {good : D → Prop} {H : Type} [Zero H]
variable (p : Scene D H good) (w : Finset (H × ℝ))

open scoped ENNReal

variable {I J : Type} [Finite I] [Finite J]

omit [Finite I] in
def FitsCap (a : Trial H good I) : Prop :=
  a.A.On w ∧ a.B.On w ∧ a.F.On w

def capped (x : Probe p.data I) : EReal :=
  ⨆ a : {a // FitsCap w a ∧ p.ofTrial a ≤ x}, (p.ofTrial a.val).price

lemma capped_bound {x : Probe p.data I} {a} (ha : FitsCap w a) (hx : p.ofTrial a ≤ x) :
    (p.ofTrial a).price ≤ p.capped w x :=
  le_iSup (fun a : {a // FitsCap w a ∧ p.ofTrial a ≤ x} => (p.ofTrial a.val).price) ⟨a,ha,hx⟩

lemma capped_le (x : Probe p.data I) : p.capped w x ≤ x.price :=
  iSup_le fun a => Probe.price_mono a.property.2

lemma capped_mono : Monotone (p.capped w (I := I)) :=
  fun _ _ h => iSup_le fun a => p.capped_bound w a.property.1 (a.property.2.trans h)

lemma price_le_capped {x : Probe p.data I} {r : EReal}
    (h : ∀ u, w ⊆ u → p.capped u x ≤ r) : x.price ≤ r := by
  classical
  rw [← p.iSup_trials x, Probe.price_iSup]
  apply iSup_le
  rintro ⟨a, ha⟩
  let sites (A : Ports D) :=
    (Set.finite_range (fun i => ((0 : H), A.time i))).toFinset
  let u := w ∪ ((sites a.A ∪ sites a.B) ∪ a.F.support)
  refine le_trans (p.capped_bound u ?_ ha) (h u Finset.subset_union_left)
  have mem (A : Ports D) (i) : (0, A.time i) ∈ sites A :=
    (Set.Finite.mem_toFinset _).mpr ⟨i,rfl⟩
  exact ⟨fun i => Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (mem _ i))),
    fun i => Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (mem _ i))),
    a.F.on_support.mono (Finset.subset_union_right.trans Finset.subset_union_right)⟩

lemma capped_le_push (x : Probe p.data I) (f : I → J) :
    p.capped w x ≤ p.capped w (x.push f) := by
  apply iSup_le
  rintro ⟨a, h₁, h₂⟩
  rw [← Probe.price_push f, ← ofTrial_push]
  exact p.capped_bound w h₁ (by rw [ofTrial_push]; exact Probe.push_mono f h₂)

lemma capped_push (x : Probe p.data I) {f : I → J} (hf : Function.Injective f) :
    p.capped w (x.push f) = p.capped w x := by
  refine le_antisymm ?_ (p.capped_le_push ..)
  cases isEmpty_or_nonempty I
  · refine (p.capped_le w _).trans ?_
    rw [Probe.price_push, Probe.price_empty]
    exact bot_le
  · refine (p.capped_le_push w _ (Function.invFun f)).trans ?_
    rw [← Probe.push_comp, (Function.leftInverse_invFun hf).id, Probe.push_id]

lemma capped_prod (x : Probe p.data I) (y : Probe p.data J) :
    p.capped w x + p.capped w y ≤ p.capped w (x.pull Prod.fst * y.pull Prod.snd) := by
  rw [capped, capped, Probe.iSup_add]
  apply iSup_le
  rintro ⟨a, ⟨ha,hb,hf⟩, hx⟩
  rw [Probe.add_iSup]
  apply iSup_le
  rintro ⟨a', ⟨ha',hb',hf'⟩, hy⟩
  rw [← Probe.price_prod, ← ofTrial_pull, ← ofTrial_pull, ← ofTrial_mul]
  apply p.capped_bound w
  · refine ⟨?_, ?_, ?_⟩
    · rintro (i|i)
      · exact ha i
      · exact ha' i
    · rintro (i|i)
      · exact hb i
      · exact hb' i
    · exact fun _ h _ _ => ⟨hf h _ _, hf' h _ _⟩
  · rw [ofTrial_mul, p.ofTrial_pull Prod.fst a, p.ofTrial_pull Prod.snd a']
    exact mul_le_mul' (Probe.pull_mono _ hx) (Probe.pull_mono _ hy)

open Tensor (soft wexp wlog)

private lemma exp_soft {d : ℝ} (hd : 0 < d) (f : Bool → WithBot ℝ) :
    expAt d (wExtend (soft d f)) =
      expAt d (wExtend (f true)) + expAt d (wExtend (f false)) := by
  have e (x : WithBot ℝ) : expAt d (wExtend x) = ENNReal.ofReal (wexp (↑(d⁻¹) * x)) := by
    cases x with
    | bot =>
      rw [WithBot.mul_bot (by exact_mod_cast inv_ne_zero hd.ne'), wExtend_bot, expAt.bot hd]
      exact ENNReal.ofReal_zero.symm
    | coe x =>
      rw [wExtend_coe, expAt.coe, ← WithBot.coe_mul, mul_comm, div_eq_mul_inv]
      rfl
  have nn (x) : 0 ≤ wexp x := by
    cases x with
    | bot => exact le_rfl
    | coe x => exact (Real.exp_pos x).le
  rw [soft, ite_eq_left hd, finsum_eq_sum_of_fintype, Fintype.sum_bool, e (f true), e (f false),
    ← ENNReal.ofReal_add (nn _) (nn _)]
  generalize wexp _ + wexp _ = x
  rw [wlog]
  split
  next h =>
    rw [← WithBot.coe_mul, wExtend_coe, expAt.coe, mul_div_cancel_left₀ _ hd.ne',
      Real.exp_log h]
  next h =>
    rw [WithBot.mul_bot (by exact_mod_cast hd.ne'), wExtend_bot, expAt.bot hd,
      ENNReal.ofReal_of_nonpos (le_of_not_gt h)]

lemma expAt_le {d : ℝ} (hd : 0 < d) {x : EReal} {y : ℝ≥0∞} :
    expAt d x ≤ y ↔ x ≤ ENNReal.log (y ^ d) := by
  rw [← EReal.exp_le_exp_iff, ENNReal.exp_log, ← expAt.inv hd, ENNReal.rpow_le_rpow_iff hd]

private lemma trial_split (t : I → Bool) (a : Trial H good I) (ha : FitsCap w a) :
    Trial.price p a ≤ soft (p.width w) (fun b =>
      Trial.price p (a.pull (Subtype.val : {i // t i = b} → I))) := by
  let f (b : Bool) (j : a.I) := ∑ᶠ i : {i // t i = b}, a.f i j
  have e : (fun j => ∑ᶠ i, a.f i j) = fun j => ∑ᶠ b, f b j :=
    funext fun j => (finsum_gather t (fun _ i => a.f i j)).symm
  rw [Trial.price, e]
  refine p.law.sum_le f w a.legal.source a.legal.target a.legal.scores ?_ ha.1 ha.2.1 ha.2.2
  exact fun b => (a.legal.pull Subtype.val).total.runs

lemma capped_split (hw : 0 < p.width w) (x : Probe p.data I) (t : I → Bool) :
    let c := fun b => p.capped w (x.pull (Subtype.val : {i // t i = b} → I))
    expAt (p.width w) (p.capped w x) ≤ expAt (p.width w) (c true) + expAt (p.width w) (c false) := by
  dsimp only
  rw [expAt_le hw]
  apply iSup_le
  rintro ⟨a, ha, h⟩
  rw [← expAt_le hw, price_ofTrial]
  refine (expAt.mono hw (wExtend_mono (p.trial_split w t a ha))).trans ?_
  rw [exp_soft hw]
  have bound (b : Bool) :
      wExtend (Trial.price p (a.pull (Subtype.val : {i // t i = b} → I))) ≤
      p.capped w (x.pull (Subtype.val : {i // t i = b} → I)) := by
    rw [← price_ofTrial]
    refine p.capped_bound w ha ?_
    rw [p.ofTrial_pull _ a]
    exact Probe.pull_mono _ h
  exact add_le_add (expAt.mono hw (bound true)) (expAt.mono hw (bound false))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene
