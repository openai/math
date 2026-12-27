module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.IV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Charge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori
public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion

/-!
# Degree offsets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
open BSDSpec Ports Abelian Common

open Classical in
def offsets (B : Basin) : Offsets where
  δ A := if h : A.IsAV then B.degree h.av.toGS else 0
  torus := B.degree (GS.Gm ℚ)

lemma offsets_eq (B : Basin) {A : Points ℚ} (h : A.IsAV) :
    (offsets B).δ A = B.degree h.av.toGS := dite_eq_left h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
