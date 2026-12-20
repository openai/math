module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundEval
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.DualPB

/-! Regularity bounds on pullbacks. -/

public section
open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.LineBundle.Polarized
open ModSh

variable {X Y : Scheme.{0}} {L : X.Line} {K : Y.Line}

/-- Pullback bound uniform even as the map varies.
`q` is the scaling on polarizations. -/
lemma regular_pull (pol : L.Polarized) (pol' : K.Polarized) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ (f : Y ⟶ X) (q : ℤ), 0 < q →
      (f.lineMap L).Isomorphic (K ^ q) →
      ∀ {M : X.Mod} {b : ℤ}, M.VB → M.Regular L b →
        (M.pb f).Regular K (q * (b+C)) := by
  have := pol'.noetherian
  obtain ⟨A,hA,res⟩ := pol.regular_resolution (QC.dimBound Y)
  obtain ⟨D,hD,rD⟩ := Y.𝒪.vbOfRank_self.fp.exists_regular pol'
  refine ⟨A+D,by omega, ?_⟩
  intro f q hq e M b v r
  refine (res v.fp r).regular v (fun N => N.pb f)
    (fun h => (h.pb f).fp.qc) (fun s _ _ h => ⟨_,_,s.pb h f⟩) ?_
  intro a ha n
  refine Regular.of_equiv (Regular.pi ?_) (pbPi _ f).symm
  intro _
  refine Regular.of_equiv ?_ (pbLine f _).symm
  rw [map_zpow]
  obtain ⟨j⟩ := isomorphic_iff_equiv.mp (e.zpow (-a))
  refine Regular.of_equiv ?_ j.symm
  rw [← zpow_mul]
  refine (rD.line _).mono ?_
  calc
    D - q * -a = D + q * a := by ring
    _ ≤ q * D + q * (b+A) := add_le_add (le_mul_of_one_le_left hD (by omega))
      (mul_le_mul_of_nonneg_left ha.2 hq.le)
    _ = _ := by ring

lemma bound_pull (pol : L.Polarized) (pol' : K.Polarized) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ (f : Y ⟶ X) (q : ℤ), 0 < q →
      (f.lineMap L).Isomorphic (K ^ q) →
      ∀ {M : X.Mod} {b : ℤ}, M.HasBound L b →
        (M.pb f).HasBound K (q * (b+C)) := by
  obtain ⟨C,hC,t⟩ := pol.regular_pull pol'
  exact ⟨C,hC, fun f q hq e _ _ h =>
    ⟨h.vb.pb f, t f q hq e h.vb h.regular,
      (t f q hq e h.vb.dual h.regular_dual).of_equiv (h.vb.pbDual f)⟩⟩

end OAI.NumberTheory.Transcendence.LineBundle.Polarized
