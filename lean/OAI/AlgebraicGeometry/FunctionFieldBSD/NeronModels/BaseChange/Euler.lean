module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.VolumeTransfer
import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Facts
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.BaseChange.Lie
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.NumberTheory.Transcendence.Geo.QC.Affine

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

public lemma Base.euler_card (B : Base) {M : B.X.Mod} (h : M.FP) :
    (B.q : ℚ) ^ M.euler B.π =
      (Nat.card (M.H 0) : ℚ) / Nat.card (M.H 1) := by
  have := B.π.noetherian_dom
  have : Order.krullDim B.X ≤ 1 := (B.X.topologicalKrullDim_eq.symm.trans B.dim).le
  have ne : (B.q : ℚ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans B.q_gt).ne'
  have card (i) : Nat.card (M.H i) = B.q ^ M.h B.π i := by
    let := M.scalar B.π.spSections
    have := h.finite_H B.π i
    exact Module.natCard_eq_pow_finrank
  rw [M.euler_dim_one B.π this, zpow_sub₀ ne,zpow_natCast,zpow_natCast,card,card,
    Nat.cast_pow,Nat.cast_pow]


public lemma WeilRes.volumeEuler {B C : Base} {f : BaseCover B C}
    {G : AGp B.X} {H : AGp C.X} [Smooth G.alg.π] [Smooth H.alg.π]
    (w : WeilRes f.hom H G) :
    (C.q : ℚ) ^ C.lieEuler H = (B.q : ℚ) ^ B.lieEuler G := by
  have eq (i) : Nat.card (H.lieBundle.H i) = Nat.card (G.lieBundle.H i) :=
    Nat.card_congr (Equiv.ofBijective _ (w.lie_isPush.bijective_H_affine
      G.vb_lieBundle.fp.qc i))
  rw [Base.lieEuler,Base.lieEuler,C.euler_card H.vb_lieBundle.fp,
    B.euler_card G.vb_lieBundle.fp,eq,eq]

end OAI.AlgebraicGeometry.FunctionFieldBSD
