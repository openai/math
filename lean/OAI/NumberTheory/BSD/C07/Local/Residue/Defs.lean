module

public import OAI.NumberTheory.BSD.C04.LocalEval.Defs
public import OAI.NumberTheory.BSD.Central.Point.Core

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.AC.Place

/-- Durations shrinking to zero, by halving. -/
def tick (n : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ n

variable {A : AC} [A.Tensor]

/-- Residue point: a specialization point computing lengths from
the infinitesimal germ at an evaluation. -/
structure Residue (v : A.Place) (ω : v.Eval) where
  P : A.Point
  [tensorFlat : P.D.TensorFlat]
  [tensorVol : P.D.TensorVol]
  /-- Through `P.F`, objects reduced at any fixed positive duration
  compare canonically to the unreduced objects via the projection. -/
  link {t : ℝ} (ht : 0 < t) (B : A.Bundle) :
    P.F.Link (v.R t B) (P.obj B)
  rel_proj {t : ℝ} (ht : 0 < t) (B : A.Bundle) :
    (P.link B).relHom (link ht B) (v.proj t B.obj) (P.obj B).id
  rel_spec {t : ℝ} (ht : 0 < t) (B : A.Bundle) (U : B.Cut) :
    (link ht B).relCut (v.spec t B U) (P.spec B U)
  tendsto_vol (X : A.C.Obj) :
    Tendsto (fun n => ω.slice.wt ((v.red (tick n)).obj X) / tick n) atTop
      (𝓝 (P.F.obj X).vol)

namespace Residue

attribute [instance] tensorFlat tensorVol

variable {v : A.Place} {ω : v.Eval} (r : v.Residue ω)

/-- Reduce a morphism given at any positive duration. -/
def map {t : ℝ} (ht : 0 < t) (B C : A.Bundle) (f : v.R t B ⟶ₒ v.R t C) :
    r.P.obj B ⟶ₒ r.P.obj C :=
  (r.link ht B).map (r.link ht C) f

end Residue

class ResidueGap : Prop where
  exists_residue {A : AC} [A.Tensor] (v : A.Place) (ω : v.Eval) :
    Nonempty (v.Residue ω)

export ResidueGap (exists_residue)

end OAI.NumberTheory.BSD.AC.Place
