module
public import OAI.NumberTheory.Langlands.Cutter
public import OAI.NumberTheory.Langlands.UFrame.Cataract

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Cloud
open scoped Ac
open LatticeModifications PIT Bench Thread Filter DG _root_.CategoryTheory Reservoir

variable (A : Cloud) [QLinear A.C]


variable [Serre.Available.{0}] [Brew] {I : Type} (U : UFrame I) (w : ℝ)

local notation "B" => U.brew (River.P (A.river I))

abbrev refloat : AF (Depths.Win A.C w) (Depths.Win (B).C w) :=
  U.cataract A.center w

lemma refloat_exact : (A.refloat U w).Exact :=
  U.cataract_exact A.center w

lemma refloat_len (X) : len _ (A.refloat U w X) = len _ X :=
  U.cataract_len A.center w X

lemma refloat_panel (X : A.N) :
    A.refloat U w (A.W.panel w X) = (B).W.panel w (A.moored U X) := rfl

lemma refloat_coeff (X Y : A.N) (f : A.W.Mat X Y) :
    (A.refloat U w).map (A.W.paneCoeff le_rfl f) =
      (B).W.paneCoeff le_rfl
        (U.bmat (A.river I).P (A.moored U X) (A.moored U Y) (A.fleet U X Y (fun _ => f))) :=
  U.cataract_coeff A.center w X Y f

end OAI.NumberTheory.Langlands.Cloud
