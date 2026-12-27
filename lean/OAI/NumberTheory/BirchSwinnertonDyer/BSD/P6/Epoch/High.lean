module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Scheme
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PCat.EvalFlag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Sample
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prominence.Furnace.Furnace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.HighImpl


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch

open _root_.CategoryTheory CategoryTheory Limits P3.Vol P3.Stars SharedCat Depth

/-- An absolute number of reserve vertices for the telescope argument. -/
noncomputable def boundary : ℕ := ⌊Prominence.Furnace.exponent⌋₊ + 2

attribute [local instance] Abelian.hasFiniteBiproducts
-- Keep TC search cheap.
attribute [local irreducible] FlagBan.instPreadditive

/-- For any invariant flag: vanishing after any additive realization, in sufficiently high degrees
and with sufficiently many vertices (vertex in degree 1 + r). -/
theorem high (e : Epoch) {s : Finset ℝ} (hs : e.Zone s)
    (W : FlagOn e.R.W.arch)
    (invFlag : (e.RS s : Set _) ⊆ {f : End e.R.W.arch | W.bundle.Pres W.bundle f})
    (J : Finset ℝ) (hJ : J ⊆ s)
    (r k : ℤ) (hk : boundary + 1 < k - r) (hsize : k - r + 2 + boundary ≤ J.card)
    {A : Type*} [Category* A] [Abelian A]
    [HasLimitsOfSize.{0,0} A] [AB5StarOfSize.{0,0} A]
    (U : FKar (EntNCat (FlagBan ℝ e.R.sat)) ⥤ A) [U.Additive]
    (F : FaceLimit (e.spark hs none 0 ⋙ PCat.evalFlag W.bundle _ () invFlag ⋙ U)) :
    IsZero (((faceCochain r J).obj F.diagram).homology k) :=
  by
    refine e.high_impl hs W invFlag _ ?_ J hJ r k hk hsize U F
    unfold boundary
    push_cast
    linarith [Nat.lt_floor_add_one Prominence.Furnace.exponent]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch
