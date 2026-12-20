module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.VB
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.PushRank
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Projection
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBase
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic

/-!
# Projection along finite maps
-/

noncomputable section
open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence

variable {X Y : Scheme.{0}} {k : Type} [Field k]
  (f : Y ⟶ Sp k) (g : X ⟶ Y) [IsFinite g] {d : ℕ}

namespace ModSh

public lemma degree_pb_eq_tensDiff {V : Y.Mod} (hv : V.QC) (r : ℕ) :
    (V.pb g).degree (g ≫ f) r =
      tensDiff (fun M : Y.Mod => M.euler f) V r (X.𝒪.self.fwd g) := by
  have sf := X.𝒪.vb_self.fp.qc
  rw [degree, tensDiff, (V.tensorComm _).euler_eq f,
    (projection g sf hv).euler_eq f, euler_fwd f (sf.tensor (hv.pb g)),
    (tensorLid _).euler_eq _, euler_fwd f sf, nsmul_eq_mul]

private lemma vb_self_fwd [IsLocallyNoetherian Y] [Flat g]
    (hg : ∀ y, g.finrank y = d) : (X.𝒪.self.fwd g).VBOfRank d := by
  simpa using X.𝒪.vbOfRank_self.fwd g hg

public theorem VBOfRank.degree_pb [IsProper f] (hd : Order.krullDim Y ≤ 1)
    [Flat g] (hg : ∀ y, g.finrank y = d) {V : Y.Mod} {r : ℕ} (hv : V.VBOfRank r) :
    (V.pb g).degree (g ≫ f) r = d * V.degree f r := by
  have := f.noetherian_dom
  rw [degree_pb_eq_tensDiff f g hv.fp.qc, degree_eq_tensDiff, ← nsmul_eq_mul]
  exact ((dimInvariant_euler f).tensDiff hv).eq_smul_vb (by simpa) (vb_self_fwd g hg)

end ModSh
namespace LineBundle
open ModSh

public lemma degree_map_eq_diff (L : Y.Line) :
    (g.lineMap L).degree (g ≫ f) =
      diff (fun M : Y.Mod => M.euler f) L (X.𝒪.self.fwd g) := by
  rw [degree_eq_diff, diff, diff, (fwdTwist _ _ _).euler_eq f, twist_self,
    euler_fwd f (g.lineMap L).qc, euler_fwd f X.𝒪.vb_self.fp.qc]

public lemma inter_map_eq_diff (L K : Y.Line) :
    (g.lineMap L).inter (g ≫ f) (g.lineMap K) =
      diff (diff (fun M : Y.Mod => M.euler f) L) K (X.𝒪.self.fwd g) := by
  rw [inter, ← map_mul, degree_map_eq_diff, degree_map_eq_diff, degree_map_eq_diff, diff_mul]
  abel

variable [IsProper f] [Flat g]

public theorem degree_finite_flat (hd : Order.krullDim Y ≤ 1)
    (hg : ∀ y, g.finrank y = d) (L : Y.Line) :
    (g.lineMap L).degree (g ≫ f) = d * L.degree f := by
  have := f.noetherian_dom
  rw [degree_map_eq_diff, degree_eq_diff, ← nsmul_eq_mul]
  exact ((dimInvariant_euler f).diff L).eq_smul_vb (by simpa) (vb_self_fwd g hg)

public theorem inter_finite_flat (hd : Order.krullDim Y ≤ 2)
    (hg : ∀ y, g.finrank y = d) (L K : Y.Line) :
    (g.lineMap L).inter (g ≫ f) (g.lineMap K) = d * L.inter f K := by
  have := f.noetherian_dom
  rw [inter_map_eq_diff, inter_eq_diff, ← nsmul_eq_mul]
  exact (((dimInvariant_euler f).diff L).diff K).eq_smul_vb (by simpa) (vb_self_fwd g hg)

end LineBundle
end OAI.NumberTheory.Transcendence
