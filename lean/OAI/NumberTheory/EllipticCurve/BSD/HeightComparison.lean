module

public import OAI.NumberTheory.EllipticCurve.NeronTate.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HeightAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Change.Change
import Mathlib

noncomputable section

namespace OAI.NumberTheory.EllipticCurve.BSD

open OAI.NumberTheory.BirchSwinnertonDyer
open BirchSwinnertonDyer.BSD.Common BirchSwinnertonDyer.BSD.Common.Cubic
open BirchSwinnertonDyer.BSD.Comparator.Elliptic BSDSpec.Elliptic
open _root_.WeierstrassCurve CategoryTheory
open scoped Classical

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

public lemma points_finite : Module.Finite ℤ E.toAffine.Point := by
  have := AV.mordellWeil ℚ (ec E).toAV
  exact Module.Finite.of_surjective (mw E).symm.toIntLinearEquiv.toLinearMap (mw E).symm.surjective

public lemma rank_points : Module.finrank ℤ E.toAffine.Point = (ec E).rank :=
  (mw E).toIntLinearEquiv.finrank_eq

private lemma kills_torsion {M : Type} [AddCommGroup M] (f : M →ₗ[ℤ] M →ₗ[ℤ] ℝ) :
    Submodule.torsion ℤ M ≤ f.ker := by
  intro x hx
  obtain ⟨n, hn⟩ := (Submodule.mem_torsion_iff x).mp hx
  have ht : (n.val : ℤ) • f x = 0 := by
    rw [← map_smul]
    exact (congrArg f hn).trans (map_zero f)
  exact (smul_eq_zero.mp ht).resolve_left (nonZeroDivisors.ne_zero n.prop)

public lemma exists_pairing : ∃! b, IsNeronTatePairing E b := by
  let e := (mw E).toIntLinearEquiv.toLinearMap
  let f := (((ec E).pairing.compl₂ e).comp e)
  let b : LatticeBilinearForm E :=
    f.liftQ₂ _ _ (kills_torsion f) (kills_torsion f.flip)
  have h : IsNeronTatePairing E b := by
    constructor
    · intro x y
      obtain ⟨P, rfl⟩ := (mordellWeilTorsion E).mkQ_surjective x
      obtain ⟨Q, rfl⟩ := (mordellWeilTorsion E).mkQ_surjective y
      exact (ec E).pairing_canonical.symm (mw E P) (mw E Q)
    · intro P
      simp only [Affine.Point.naiveHeight_eq_logHeight]
      exact naive_tendsto E P
  exact ⟨b, h, fun _ h' => h'.unique h⟩

omit [E.IsElliptic] in
public lemma pairing_value {b : LatticeBilinearForm E} (hb : IsNeronTatePairing E b)
    (P Q : E.toAffine.Point) :
    pairing E P Q = b (Submodule.Quotient.mk P) (Submodule.Quotient.mk Q) := by
  have ht (X : E.toAffine.Point) :
      canonicalHeight E X = b (Submodule.Quotient.mk X) (Submodule.Quotient.mk X) :=
    by simpa only [canonicalHeight, naiveHeight, Affine.Point.naiveHeight_eq_logHeight] using (hb.2 X).limUnder_eq
  simp only [pairing, ht, Submodule.Quotient.mk_add, map_add, LinearMap.add_apply]
  rw [hb.1 (Submodule.Quotient.mk Q) (Submodule.Quotient.mk P)]
  ring

public lemma determinant {b : LatticeBilinearForm E} (hb : IsNeronTatePairing E b)
    {r : ℕ} (e : Module.Basis (Fin r) ℤ (MordellWeilLattice E)) :
    (Matrix.of fun i j => b (e i) (e j)).det = (ec E).regulator := by
  let P : Fin r → E.toAffine.Point := Quotient.out ∘ e
  have g : IsMWBasis P := ⟨e, fun i => (Submodule.Quotient.mk_out (e i)).symm⟩
  have h := (ec E).regulator_eq_det (g.map (mw E))
  rw [h]
  congr 1
  ext i j
  change b (e i) (e j) = (ec E).pairing (mw E (P i)) (mw E (P j))
  rw [← pairing_eq, pairing_value E hb]
  simp only [P, Function.comp_apply, Submodule.Quotient.mk_out]

private lemma regulator_iso {A B : AV ℚ} (e : A.toGS ≅ B.toGS) :
    A.regulator = B.regulator := by
  let i := algebraMap ℚ ℚ
  let u := GS.isoPt e i
  let v := GS.isoPt (AV.dualIso e) i
  have hp := A.isMWBasis_mwP
  obtain ⟨Q, hq⟩ := B.dual.exists_isMWBasis_of_rank
    (B.rank_dual.trans (AV.rank_congr A B u).symm)
  rw [AV.regulator_eq _ hp (hq.map v), AV.regulator_eq _ (hp.map u) hq]
  have adj (x : A.pts ℚ) (y : B.dual.pts ℚ) :
      B.height i (u x) y = A.height i x (v y) := AV.height_adj i (A := A) (B := B) e.hom x y
  simp only [Function.comp_apply, adj, i]

public lemma regulator_change (C : VariableChange ℚ) :
    (ec (C • E)).regulator = (ec E).regulator :=
  regulator_iso (A := (ec (C • E)).toAV) (B := (ec E).toAV) (Change.iso C rfl)

end OAI.NumberTheory.EllipticCurve.BSD
