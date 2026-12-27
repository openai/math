module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.ActIso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MerGal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.FrameRuleImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.FrameRule.Translate


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common BSD.Common.Hodge Disk
open scoped _root_.Matrix

variable {p : Nat.Primes} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {X : LocalRep p ι} {Y : LocalRep p κ}
  {B B' : MIso ι ι (Mer p)} {C : MIso κ κ (Mer p)}
  {i j : ℤ}

lemma IsDR.exists_isFrame (h : X.IsDR) (j : ℤ) :
    ∃ B, X.IsFrame j B := by
  exact FrameRule.exists_isFrame h j

namespace IsFrame

lemma isDR (h : X.IsFrame j B) : X.IsDR := by
  exact h.tests.isDR

lemma sameLattice (h : X.IsFrame j B) (h' : X.IsFrame j B') :
    B.SameLattice (Mer.of p) B' := by
  exact FrameRule.sameLattice h h'

lemma of_sameLattice (h : X.IsFrame j B) (h' : B.SameLattice (Mer.of p) B') :
    X.IsFrame j B' := by
  exact FrameRule.of_sameLattice h h'

lemma tensor (h : X.IsFrame j B) (k : Y.IsFrame j C) :
    (X.tensor Y).IsFrame j (B.tensor C) := by
  exact FrameRule.tensor h k

lemma dual (h : X.IsFrame j B) :
    X.dual.IsFrame j B.dual := by
  exact FrameRule.dual h

lemma sum (h : X.IsFrame j B) (k : Y.IsFrame j C) :
    (X.sum Y).IsFrame j (B.sum C) := by
  exact FrameRule.sum h k

variable (p ι j) in
lemma triv : (MatRep.triv ℤ_[p] (Gp p) ι).IsFrame j 1 := by
  exact FrameRule.triv p ι j

lemma phi (h : X.IsFrame j B) (i : ℤ) :
    X.IsFrame (j+i) (B.map (Mer.phi p i)) := by
  exact FrameRule.phi h i

lemma gal (h : X.IsFrame j B) (g : Gp p) :
    X.IsFrame j
      ((X.actIso g).map (algebraMap ℤ_[p] (Mer p)) * B.map (Mer.gal g)) := by
  exact FrameRule.gal h g

open scoped Topology in
lemma descends_of_eventually
    (h : X.IsFrame j B) (k : Y.IsFrame j C)
    {A : Matrix κ ι ℤ_[p]} (hA : ∀ᶠ g in 𝓝 1, Y.act g * A = A * X.act g) :
    (C.inv * A.map (algebraMap ℤ_[p] (Mer p)) * B.val).Descends (Mer.of p) := by
  exact FrameRule.descends_of_eventually h k hA

variable {lo hi : ℤ}

lemma lower (h : X.IsFrame j B) (hw : X.DRWeights lo hi) :
    ((↑(Mer.dUnit p j ^ (-lo)) : Mer p) • B.inv).Descends (Mer.of p) := by
  exact FrameRule.lower h hw

lemma upper (h : X.IsFrame j B) (hw : X.DRWeights lo hi) :
    ((↑(Mer.dUnit p j ^ hi) : Mer p) • B.val).Descends (Mer.of p) := by
  exact FrameRule.upper h hw

lemma forward (h : X.IsFrame i B) (h' : X.IsFrame j B')
    (hij : i ≤ j) (hw : X.DRWeights lo hi) :
    ((↑(Mer.xiProdUnit p i j ^ (-lo)) : Mer p) • (B'.inv * B.val)).Descends (Mer.of p) := by
  exact FrameRule.forward h h' hij hw

lemma backward (h : X.IsFrame i B) (h' : X.IsFrame j B')
    (hij : i ≤ j) (hw : X.DRWeights lo hi) :
    ((↑(Mer.xiProdUnit p i j ^ hi) : Mer p) • (B.inv * B'.val)).Descends (Mer.of p) := by
  exact FrameRule.backward h h' hij hw

lemma det (h : X.IsFrame j B) :
    ∃ u : (AInf p)ˣ, (↑(Mer.dUnit p j ^ X.totalWeight) : Mer p) * B.val.det = Mer.of p u := by
  exact FrameRule.det h

end IsFrame

lemma IsDR.isFrame (h : X.IsDR) (j : ℤ) : X.IsFrame j (X.frame j) := by
  have h0 : X.IsFrame 0 (X.frame 0) := by
    rw [frame_zero]
    exact Classical.epsilon_spec (h.exists_isFrame 0)
  simpa only [map_phi_frame, zero_add] using h0.phi j

lemma IsEquivariant.descends {A : Matrix κ ι ℤ_[p]} (hA : X.IsEquivariant Y A)
    (h : X.IsFrame j B) (k : Y.IsFrame j C) :
    (C.inv * A.map (algebraMap ℤ_[p] (Mer p)) * B.val).Descends (Mer.of p) :=
  h.descends_of_eventually k (Filter.Eventually.of_forall hA)

namespace IsFrame

variable {hi : ℤ} {w : ℕ}

lemma inv_descends (h : X.IsFrame j B) (hw : X.DRWeights 0 hi) :
    B.inv.Descends (Mer.of p) := by
  simpa only [neg_zero, zpow_zero, Units.val_one, one_smul] using h.lower hw

lemma inc (h : X.IsFrame i B) (h' : X.IsFrame j B')
    (hij : i ≤ j) (hw : X.DRWeights 0 hi) :
    (B'.inv * B.val).Descends (Mer.of p) := by
  simpa only [neg_zero, zpow_zero, Units.val_one, one_smul] using h.forward h' hij hw

lemma dec (h : X.IsFrame i B) (h' : X.IsFrame j B')
    (hij : i ≤ j) (hw : X.DRWeights 0 w) :
    (Mer.of p (AInf.xiProd p i j ^ w) • (B.inv * B'.val)).Descends (Mer.of p) := by
  simpa only [zpow_natCast, Units.val_pow_eq_pow_val, Mer.val_xiProdUnit, map_pow]
    using h.backward h' hij hw

end IsFrame
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep
