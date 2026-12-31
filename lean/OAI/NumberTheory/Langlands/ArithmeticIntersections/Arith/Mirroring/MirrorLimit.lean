module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirroring.MirrorData
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Conjugation.ConjugationStrong
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ConjugationSame
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalCuts
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
import Mathlib.Topology.Instances.EReal.Lemmas
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut

/-!
# Degree relaxation for the conjugate arithmetic limit
-/

@[expose] public section

noncomputable section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirroring

variable {I : Type} {U : UFrame I} {R R' : I → Arith}
variable {T L T' L' : Arith} {s : Map T L} {s' : Map T' L'}
variable (p : ALim U R s) (r : ∀ i, Reversal (R' i) (R i))
variable {t : Reversal T T'} {l : Reversal L L'}
variable (c : Conjugation t l s.toTMap s'.toTMap)

open Filter Topology

/-- Conjugation on cuts in a target leg. -/
def turned (A : T.Bundle) (X : (s.bundle A).Cut) :
    (s'.bundle (t.bundle A)).Cut :=
  (c.app A.gen).hom.push (l.cut X)

theorem turned_bijective (A : T.Bundle) : Function.Bijective (turned c A) :=
  (c.app A.gen).sub.bijective.comp (l.anti.cutEquiv _).bijective

theorem turned_sub (A : T.Bundle) (X : A.Cut) :
    turned c A (s.g.sub X) = s'.g.sub (t.cut X) := c.push_cut X

theorem d_turned (A : T.Bundle) (X : (s.bundle A).Cut) :
    (s'.bundle (t.bundle A)).d (turned c A X) = (s.bundle A).d X - ↑A.deg := by
  have e := (l.bundle (s.bundle A)).d_iso (s'.bundle (t.bundle A)) (c.bundle A) (l.cut X)
  have d : (s.bundle A).deg = A.deg := s.deg_eq _
  rw [l.d_cut, d, Bundle.mapIso_hom, c.map_bundle_hom] at e
  exact e

variable {A : ∀ i, (R' i).Bundle} (u : UI U A)

theorem rev_wide (X : ∀ i, (A i).Cut) :
    (revData p r c).wideCut u X =
      turned c _ (p.wideCut (u.reverse r) (fun i => (r i).cut (X i))) := by
  unfold ALimData.wideCut turned
  rw [l.cut_pull, rev_iso, rev_gCut]
  let e := l.g.iso (p.iso (u.reverse r))
  let f := c.app (p.bundle (u.reverse r)).gen
  let Z := l.cut (p.gCut (u.reverse r).gen (fun i => (r i).cut (X i)))
  change (f.inv ≫ₐ e.inv).pull Z = f.hom.push (e.hom.push Z)
  rw [Mor.seq_pull, ← f.push_eq_pull, ← e.push_eq_pull]

private theorem d_rev_plus {A : T.Bundle} (X : A.Cut) :
    (t.bundle A).d (t.cut X) = A.d X + ↑(t.bundle A).deg := by
  rw [t.d_cut, t.deg_bundle, EReal.coe_neg]
  rfl

private theorem add_limit {f : I → EReal} {x} (hf : Tendsto f U.f (𝓝 x))
    {g : I → ℝ} {y} (hg : Tendsto g U.f (𝓝 y)) :
    Tendsto (fun i => f i + (g i : EReal)) U.f (𝓝 (x + ↑y)) :=
  (EReal.continuousAt_add (p := (x, y)) (.inr (by simp)) (.inr (by simp))).tendsto.comp
    (hf.prodMk_nhds (EReal.tendsto_coe.mpr hg))

theorem rev_deg :
    Tendsto (fun i => (A i).deg) U.f (𝓝 ((revData p r c).bundle u).deg) := by
  change Tendsto _ _ (𝓝 (t.bundle (p.bundle (u.reverse r))).deg)
  rw [t.deg_bundle]
  simpa only [Reversal.deg_bundle, neg_neg] using (p.deg (u.reverse r)).neg

theorem rev_upper (X) : (revData p r c).Upper u X := by
  intro x hx
  rw [rev_wide]
  erw [d_turned, EReal.le_sub_iff_add_le (by simp) (by simp)]
  apply p.upper
  exact (add_limit hx (p.deg (u.reverse r))).congr fun i =>
    (d_rev_plus (t := r i) (X i)).symm

theorem rev_lower (Y) : (revData p r c).Lower u Y := by
  obtain ⟨Z, e⟩ := (turned_bijective c (p.bundle (u.reverse r))).surjective Y
  subst Y
  obtain ⟨W, he, h⟩ := p.lower (u.reverse r) Z
  choose X hX using fun i => (r i).cut_surjective (P := (A i).gen) (W i)
  refine ⟨X, ?_, ?_⟩
  · rw [rev_wide]
    exact congrArg _ ((congrArg _ (funext hX)).trans he)
  erw [d_turned, show ∀ (x : EReal) (y : ℝ), x - ↑y = x + ↑(-y) from by
    intro x y; rw [EReal.coe_neg]; rfl]
  refine (add_limit h (p.deg (u.reverse r)).neg).congr fun i => ?_
  rw [← hX, d_rev_plus, add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]

theorem rev_reg (t : Reversal T T') (h : T.Reg) : T'.Reg :=
  letI := h.coherent
  letI := t.coherent
  reg_of_coherent _

/-- Reverse an arithmetic limit. -/
@[implicit_reducible]
def revLimit : ALim U R' s' where
  toALimData := revData p r c
  reg_src i := rev_reg (r i).symm (p.reg_src i)
  reg := rev_reg t p.reg
  reg_wide := rev_reg l p.reg_wide
  exact := rev_exact p r c
  rank := rev_rank p r c
  eso := rev_eso p r c
  cuts := rev_cuts p r c
  strong := c.strong_iff.mp p.strong
  same := c.same_iff.mp p.same
  deg := rev_deg p r c
  upper := rev_upper p r c
  lower := rev_lower p r c
  cover := rev_cover p r c

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirroring
