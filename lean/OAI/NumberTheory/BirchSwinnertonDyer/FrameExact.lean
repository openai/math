module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.FrameRules
public import OAI.NumberTheory.BirchSwinnertonDyer.Matrix.MatrixSplitting
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.FrameRuleImpl


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

theorem Matrix.Descends.sub {m n R S : Type*} [Ring R] [Ring S] {f : R →+* S}
    {A B : Matrix m n S} (h : A.Descends f) (k : B.Descends f) : (A - B).Descends f := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := k
  exact ⟨a-b, Matrix.ext fun _ _ => _root_.map_sub f ..⟩

namespace BSD.P4.MatRep

open BSD.Common BSD.Common.Hodge Disk
open scoped _root_.Matrix

variable {p : Nat.Primes} {ι κ ν : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {X : LocalRep p ι} {Y : LocalRep p κ}
  {A : MIso ι ι (Mer p)} {B : MIso κ κ (Mer p)}
  {i : Matrix κ ι ℤ_[p]} {j lo hi : ℤ}

lemma IsEquivariant.inv_mul_descends
    (hi : X.IsEquivariant Y i)
    (h : X.IsFrame j A) (k : Y.IsFrame j B)
    {r : Matrix ι κ ℤ_[p]} (hr : r * i = 1)
    {D : Matrix ι ν (Mer p)}
    (hD : (B.inv * i.map (algebraMap ℤ_[p] (Mer p)) * D).Descends (Mer.of p)) :
    (A.inv * D).Descends (Mer.of p) := by
  exact FrameRule.saturation hi h k hr hD

lemma IsEquivariant.mul_val_descends
    (hi : X.IsEquivariant Y i)
    (h : X.IsFrame j A) (k : Y.IsFrame j B)
    {s : Matrix ι κ ℤ_[p]} (hs : i * s = 1)
    {D : Matrix ν κ (Mer p)}
    (hD : (D * i.map (algebraMap ℤ_[p] (Mer p)) * A.val).Descends (Mer.of p)) :
    (D * B.val).Descends (Mer.of p) := by
  have ht : sᵀ * iᵀ = 1 := by rw [← Matrix.transpose_mul, hs, Matrix.transpose_one]
  have hb := hi.dual.inv_mul_descends k.dual h.dual ht (D := Dᵀ) (by
    simpa only [Matrix.transpose_map, MIso.inv_dual, Matrix.transpose_mul,
      Matrix.mul_assoc] using hD.transpose)
  simpa only [MIso.inv_dual, Matrix.transpose_mul, Matrix.transpose_transpose]
    using hb.transpose

lemma IsFrame.descends_of_weights
    (h : X.IsFrame j A) (k : Y.IsFrame j B) {m : ℤ}
    (hx : X.DRWeights lo m) (hy : Y.DRWeights m hi) (f : Matrix κ ι ℤ_[p]) :
    (B.inv * f.map (algebraMap ℤ_[p] (Mer p)) * A.val).Descends (Mer.of p) := by
  have hf : (f.map (algebraMap ℤ_[p] (Mer p))).Descends (Mer.of p) := by
    exact ⟨f.map (algebraMap ℤ_[p] (AInf p)), rfl⟩
  have hh := ((k.lower hy).mul hf).mul (h.upper hx)
  rwa [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Units.val_mul, zpow_neg, inv_mul_cancel, Units.val_one, one_smul] at hh

variable [Fintype ν] [DecidableEq ν]
    {Z : LocalRep p ν} {C : MIso ν ν (Mer p)} {π : Matrix ν κ ℤ_[p]}

lemma IsFrame.splitting
    (h : X.IsFrame j A) (k : Y.IsFrame j B) (l : Z.IsFrame j C)
    (hi' : X.IsEquivariant Y i) (hπ : Y.IsEquivariant Z π)
    (e : Matrix.Splitting i π)
    (hy : Y.DRWeights lo hi) (hpure : Z.DRWeights lo lo ∨ X.DRWeights hi hi) :
    (A.inv * e.r.map (algebraMap ℤ_[p] (Mer p)) * B.val).Descends (Mer.of p) ∧
    (B.inv * e.s.map (algebraMap ℤ_[p] (Mer p)) * C.val).Descends (Mer.of p) := by
  let f := algebraMap ℤ_[p] (Mer p)
  have hid : i.map f * e.r.map f + e.s.map f * π.map f = 1 := (e.map f).id
  rcases hpure with hp | hp
  · have hs := l.descends_of_weights k hp hy e.s
    refine ⟨?_, hs⟩
    rw [Matrix.mul_assoc]
    apply hi'.inv_mul_descends h k e.ri
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (i.map _), eq_sub_of_add_eq hid,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, B.inv_val]
    apply (Matrix.Descends.one _).sub
    simpa only [Matrix.mul_assoc, C.val_inv_mul] using hs.mul (hπ.descends k l)
  · have hr := k.descends_of_weights h hy hp e.r
    refine ⟨hr, ?_⟩
    apply hπ.mul_val_descends k l e.ps
    rw [add_comm] at hid
    rw [Matrix.mul_assoc B.inv, eq_sub_of_add_eq hid, Matrix.mul_sub,
      Matrix.mul_one, Matrix.sub_mul, B.inv_val]
    apply (Matrix.Descends.one _).sub
    simpa only [Matrix.mul_assoc, A.val_inv_mul] using (hi'.descends h k).mul hr

end BSD.P4.MatRep

end OAI.NumberTheory.BirchSwinnertonDyer
