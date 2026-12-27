module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC.CacheBetti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Mixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Gm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.HodgeZip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fuse

/-!
# Mixed Hodge compatibility of purity, trace and duality
-/


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open CategoryTheory Hodge
open scoped Common.Analytic

variable {R : Type} [CommRing R]

namespace QP

namespace ClosedCodim

variable {X Y U : QP R} {i : Y ⟶ X} {j : U ⟶ X} {d : ℕ}
variable (h : ClosedCodim i d) (t : Complement i j) (s : R →+* ℂ)

public theorem filtered_purity :
    ((Y.MHS s).twist (-d)).Filtered ((Dia.pair j).MHS s) (h.purity_linear t s ℂ ℂ).map :=
  filtered_twist_source (Y.MH_good s) ((Dia.pair j).MH_good s) fun c => (hodgeGood s c).purity h t

public theorem filtered_gysin :
    ((Y.MHS s).twist (-d)).Filtered (X.MHS s) (h.gysin_linear s ℂ ℂ).map :=
  filtered_twist_source (Y.MH_good s) (X.MH_good s) fun c => (hodgeGood s c).gysin h

public theorem filtered_residue :
    (U.MHS s).Filtered ((Y.MHS s).twist (-d)) (h.residue_linear t s ℂ ℂ).map :=
  filtered_twist_target (U.MH_good s) (Y.MH_good s) fun c => (hodgeGood s c).residue h t

end ClosedCodim

variable (X : QP R) {d : ℕ} (p : X.Proj) (h : X.Dim d) (s : R →+* ℂ)

include h in
public theorem filtered_trace :
    (X.MHS s).Filtered (tate ℂ (-d)) (X.trace p s ℂ) :=
  filtered_tate_target (X.MH_good s) fun c => (hodgeGood s c).trace p h

include h in
public theorem product_pd :
    (X.MHS s).Product (X.MHS s) (tate ℂ (-d)) (X.pd p s ℂ) :=
  product_tate_target (X.MH_good s) (X.MH_good s) fun c => (hodgeGood s c).pd p h

public theorem MH_winding :
    (gmMark s).winding ℂ ∈ ((gm R).MH s).W 2 ∧
    (gmMark s).winding ℂ ∈ ((gm R).MH s).F 1 ∧
    (gmMark s).winding ℂ ∈ ((gm R).MH s).G 1 :=
  MH_winding_core s

end QP

public theorem SNC.product_pd (K : SNC R) [LinearOrder K.D.I] {d : ℕ} (h : K.X.Dim d) (s : R →+* ℂ) :
    (K.cache.MHS s).Product (K.U.MHS s) (tate ℂ (-d)) (K.pd s ℂ) :=
  product_tate_target (K.cache.MH_good s) (K.U.MH_good s) fun c => (QP.hodgeGood s c).cachePD K h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
