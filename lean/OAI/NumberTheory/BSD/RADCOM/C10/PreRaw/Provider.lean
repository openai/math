module
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Service
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Pressure
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BareTheory
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.CohDefs
import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Cylinder
import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Ready
import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Prefixes
import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Fit
import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Dual

namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Diag C11

variable [Transfer.IntervalTheorems] [BareTheory.{1}] [Coh.ChartTheory]

namespace Engine

variable [UPTheory] {E : Engine} [E.F.toMap.Here] [E.D.Linear KB]
variable [E.N.Linear KB] [E.Φ.Linear KB]
variable {φ : CoreAction E.W E.G} [φ.Optimal] {M : Rig E.F E.L φ}

namespace Letter
variable (L : Letter E)

omit [E.F.toMap.Here] in
theorem quat_law : L.quat.Law :=
  ⟨L.law,L.spectator,L.scalars KB⟩

theorem finish (h : E.r.Ready M) (e) (s : L.display.Success L.β e) :
    (Raw.mk L.quat e).Valid L.β ∧ (M.worldGuard L.β).Holds (Raw.mk L.quat e) := by
  refine ⟨⟨L.quat_law,L.h.rk,L.zero_total,s.symm,fun _ _ _ _ A => (s.cell A).ei⟩,
    L.realize,L.vis,?_,L.ready h⟩
  exact ⟨L.valid,L.vis_valid,L.agrees,L.prefixes,L.compared s⟩

theorem pass (h : E.r.Ready M) :
    E.S.Pass L.β (M.worldGuard L.β) L.a L.s.y L.s.s L.g L.display where
  law := L.quat_law
  base := L.display_base
  fit := L.fit
  finish := L.finish h
  reg u := by rw [L.reg_letter,Regular,L.h.obj]
  degree := L.degree_letter
  slope := L.slope_letter
  slope_one := L.slope_one
  integral hf hk := L.coeff ⟨_,hf,hk⟩
  spectates {z u t _} he v ty x eq := by
    apply L.spectates (p := ⟨z,t⟩) ⟨⟨v,ty⟩,x⟩
    exact congrArg₂ Pr.mk he eq
  dual A := L.dual A

end Letter

theorem gateway (h : E.r.Ready M) (β : Beta) : E.S.Gateway β (M.worldGuard β) where
  split := E.split_slope
  letter {C σ} _ _ _ _ _ {X a y s g} k :=
    let L : E.Letter := { C, σ, a, β, X, s := ⟨y,s⟩, g, h := k }
    ⟨L.quat,L.display,L.pass h⟩

end Engine

public theorem gatewayService : GatewayService := by
  constructor
  intro _ ι U _ W V D _ _ _ _ _ d F here _ L _ _ G _ φ o M
    N _ _ _ _ _ _ _ n _ Φ _ _ _ _ lin ext S r β external law seated ready
  let E : Engine := { ι, U, W, V, D, F, L, G, N, Φ, ext, S, r, external, law, seated }
  exact @Engine.gateway _ _ _ _ E here d n lin φ o M ready β

end OAI.NumberTheory.BSD.RADCOM.C10
