module

public import OAI.NumberTheory.Langlands.AG.Thin
public import OAI.NumberTheory.Langlands.AG.Tiny.Trim
public import OAI.NumberTheory.Langlands.AG.QIdeal.Defines.DefinedRange

public import OAI.NumberTheory.Langlands.AG.Tiny.Trim.TrimAction
public import OAI.NumberTheory.Langlands.AG.StampThin

import OAI.NumberTheory.Langlands.AG.QIdealDescent
import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.PerfectionPullback

/-! # Cuts of thinned ideals have limit the reduced locus -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.QIdeal

open Space

variable {k : Type} [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    {X Y : Space k} [IsPerfect p X] [IsPerfect p Y]

/-- Sum of all thinnings. -/
def thinSum (I : QIdeal X) : QIdeal X := ⨆ n, I.thin p n

variable (I : QIdeal X)

lemma thin_le (n : ℕ) : I.thin p n ≤ I.thinSum p := le_iSup _ n

lemma pull_thinSum (f : Y ⟶ X) :
    (I.thinSum p).pull f = (I.pull f).thinSum p := by simp [thinSum, pull_thin]

@[simp] lemma vanishing_thinSum : (I.thinSum p).vanishing = I.vanishing :=
  compl_injective (show (I.thinSum p).good = I.good by simp [thinSum, Set.iUnion_const])

lemma val_thinSum {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) :
    (I.thinSum p).val x = (I.val x).radical := by
  rw [thinSum, val_iSup]
  ext a
  rw [← I.exists_mem_thin p]
  exact Submodule.mem_iSup_of_directed _
    (Monotone.directed_le fun _ _ h => I.thin_monotone p h x)


variable [ChartedAPI k]

variable {I} in
lemma le_thinSum (hx : Charted X) {J : QIdeal X} (h : I.vanishing ⊆ J.vanishing) :
    J ≤ I.thinSum p := by
  obtain ⟨U, a, ha, hs⟩ := hx.atlas
  have f := ha.etale.smooth
  have w : FpqcJoint (fun _ : Unit => a) :=
    .of_flat_lfp (fun _ => f.flat) (fun _ => f.locallyFinitePresentation) fun y => ⟨(), hs y⟩
  have := ha.domain.qcSepScheme
  have := ha.domain.charted.isPerfect p
  refine w.ideal_le fun _ => Chart.joint.fpqc.ideal_le fun c _ y => ?_
  have := (isPerfect_spec p _).mp (c.openImm.isPerfect p)
  change J.val (a.app (U.map y c.x)) ≤ (I.thinSum p).val (a.app (U.map y c.x))
  erw [a.naturality, J.naturality, (I.thinSum p).naturality, val_thinSum]
  apply Ideal.map_mono
  rw [Ideal.radical_eq_sInf]
  refine le_sInf ?_
  rintro P ⟨e, hp⟩
  exact h (a := point (a.app c.x) ⟨P, hp⟩) e


omit [IsPerfect p Y] in
lemma defines_thinSum {z : Y ⟶ X} (hx : Charted X) (hr : Reduced Y)
    (hz : ClosedImm z) (hw : Set.range (ptMap z) = I.vanishing) :
    (I.thinSum p).Defines z := by
  let K := I.thinSum p
  obtain ⟨J, d⟩ := hz.exists_ideal
  have j : J ≤ K := le_thinSum p hx ((hw.symm.trans d.pt_range).subset)
  obtain ⟨f, e⟩ := K.closedImm_zeros.exists_lift hr z (by
    rw [hw, K.defines_zeros.pt_range]
    exact (vanishing_thinSum ..).symm.subset)
  have e' : J = K := by
    refine j.antisymm (zeros_le_iff.mp ?_)
    rw [← d.range]
    rintro A _ ⟨y, rfl⟩
    rw [← e]
    exact (f.app y).2
  subst J
  exact d


lemma mem_red_thin (hx : Charted X) {A : CommAlgCat.{0} k} (x : X A) :
    (X.red I.vanishing).mem x ↔ ∀ n, (I.thin p n).zeros.mem x := by
  have d := I.defines_thinSum p hx (reduced_red _) (hx.red_closed I.isClosed_vanishing) (range_red _)
  rw [← Subsp.range_ι (X.red I.vanishing), d.range]
  simp [mem_zeros, thinSum]

def trim (hx : Charted X) : Tiny.Trim X where
  cut n := (I.thin p n).zeros
  edge := X.red I.vanishing
  anti := zeros_anti.comp_monotone (I.thin_monotone p)
  mem := mem_red_thin p I hx
  closed _ := closedImm_zeros _

end OAI.NumberTheory.Langlands.AG.QIdeal

namespace OAI.NumberTheory.Langlands.AG.EStamp

open Space

variable {k : Type} [Field k] [ChartedAPI k]
    (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    {X : Space k} [IsPerfect p X] {G : GD X} [IsPerfect p G.arr]

def trim (s : EStamp G) (hx : Charted X) : Tiny.Trim X where
  cut n := (s.thin p n).ideal.zeros
  edge := X.red s.supp
  anti := by simp only [thin_ideal]; exact (s.ideal.trim p hx).anti
  mem x := by
    simp only [thin_ideal, supp, QIdeal.good, compl_compl]
    exact QIdeal.mem_red_thin p _ hx x
  closed _ := QIdeal.closedImm_zeros _

lemma fixed_trim (s : EStamp G) (hx : Charted X) :
    (s.trim p hx).Fixed G := by
  intro n A a h
  exact ((s.thin p n).invariant.val a).symm.trans h

end OAI.NumberTheory.Langlands.AG.EStamp
