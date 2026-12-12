module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Transport.LiftChart

/-!
# Matching lifts of tangential rays
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Groups Pink AG PurePeriod Matrix Set Filter _root_.Topology
open scoped Plot PointedDomain Matrix.Norms.Operator
open scoped Flank
open PeriodBounds.MarkedSystems

variable [DomainLaws] [PureDomainLaws] {s : System} {J : PointedDomain} {S B : Flank s}
  (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
  (sng : JacobiPresentation s J S B) (k : GeometricPeriods B)

namespace Scene
variable {E sng k} (r : Scene E sng k)
open scoped unitInterval

/-- A ray with lift. Here as elsewhere `i` is the path parameter, in `I = [0,1]`;
i=0 is the boundary. -/
structure Thread (x : r.X.H.Mark) where
  v : I → r.Star.Pt
  b : I → B.dom
  y : I → k.Sheets
  skyLim : Tendsto y (𝓝[>] 0) (sky (r.baseW x))
  lim : Tendsto (r.inStar ∘ v) (𝓝[>] 0) (𝓝 (r.foot x))
  cy : ContinuousOn y (Ioi 0)
  cv : ContinuousOn v (Ioi 0)
  cb : ContinuousOn b (Ioi 0)
  lies {i} : 0 < i → B.π (b i) = r.L.big (r.proj.pt (v i))
  coord {i} : 0 < i → r.glass (r.inStar (v i)) = skyDown (y i)

namespace Thread

variable {r} {x w : r.X.H.Mark} (a : r.Thread x)

/-- Matches the lift near the boundary specified by the marking. -/
def Tuned : Prop :=
  ∀ ⦃c f⦄, (r.post x).Cap c f → a.b =ᶠ[𝓝[>] 0] f ∘ a.y

lemma tuned {c f} (h : (r.post x).Cap c f) (e : a.b =ᶠ[𝓝[>] 0] f ∘ a.y) :
    a.Tuned :=
  fun _ _ cap => e.trans ((h.unique cap).comp_tendsto a.skyLim)


lemma Tuned.limit {a : r.Thread x} (t : a.Tuned) :
    Tendsto (fun i => (sng.E.f (-(a.y i).2)).val * k.P.e (a.b i))
      (𝓝[>] 0) (𝓝 (r.post x).note) := by
  obtain ⟨c,f,h⟩ := (r.post x).cap
  exact (h.limit.comp a.skyLim).congr' ((t h).mono fun i e => by beta_reduce; rw [e]; rfl)

def shift (eq : r.X.H.loc x = r.X.H.loc w) {g} (m : g ∈ B.Γ) : r.Thread w :=
  { a with
    b := B.act g ∘ a.b
    cb := (continuous_iff_continuousAt.mpr (fun _ => (DomainLaws.hol_act _ g _).continuousAt)).comp_continuousOn a.cb
    lies := fun i => ((DomainLaws.proj_fiber ..).mpr ⟨_,m,rfl⟩).symm.trans (a.lies i)
    lim := (show r.foot x = r.foot w from congrArg r.σ.pt eq) ▸ a.lim
    skyLim := (show r.baseW x = r.baseW w from congrArg (fun p : r.X.Pt => p ∘ r.w) eq) ▸ a.skyLim }

lemma Tuned.shift {a : r.Thread x} (t : a.Tuned) (eq : r.X.H.loc x = r.X.H.loc w)
    {g} (m : g ∈ sng.Γ) (e : J.act g (r.mast x) = r.mast w) :
    (a.shift eq (sng.I_mem m)).Tuned := by
  intro c f h
  obtain ⟨d,u,hu⟩ := (r.post x).cap
  have s := hu.moves h (congrArg r.ash eq)
    (congrArg (fun p : r.X.Pt => p ∘ r.w) eq) m e
  exact ((t hu).fun_comp (B.act _)).trans (EventuallyEq.symm (a.skyLim.eventually s))

def turn : r.Thread x :=
  { (a.shift rfl sng.insert) with
    y := fun i => ((a.y i).1,(a.y i).2+1)
    coord := fun h => (a.coord h).trans (Prod.ext rfl (e_step _).symm)
    skyLim := tendsto_sky_step.comp a.skyLim
    cy := a.cy.fst.prodMk (a.cy.snd.add continuousOn_const) }

lemma Tuned.turn {a : r.Thread x} (t : a.Tuned) : a.turn.Tuned := by
  intro c f h
  exact ((t h).fun_comp (B.act _)).trans
    (EventuallyEq.symm (a.skyLim.eventually h.turn))

lemma offset : ∃ g, ∃ m : g ∈ B.Γ, (a.shift rfl m).Tuned := by
  obtain ⟨c,f,h⟩ := (r.post x).cap
  have eq := r.compat h a.skyLim a.lim
    (eventually_nhdsWithin_of_forall fun _ => a.coord)
  have fb : k.C.p ∘ a.b =ᶠ[𝓝[>] 0] k.C.p ∘ f ∘ a.y := by
    filter_upwards [self_mem_nhdsWithin,eq] with i pos e
    exact congrArg k.C.u ((a.lies pos).trans e.symm)
  have basis := nhdsGT_basis_Ioc_of_exists_gt ⟨(1:I),zero_lt_one⟩
  obtain ⟨g,m,eg⟩ := k.patch (fun _ u =>
      let ⟨b,bp,t⟩ := basis.mem_iff.mp u
      ⟨_,basis.mem_of_mem bp,isPreconnected_Ioc,t⟩)
    (eventually_nhdsWithin_of_forall fun _ p => a.cb.continuousAt (Ioi_mem_nhds p))
    (by
      filter_upwards [self_mem_nhdsWithin,a.skyLim.eventually h.fly.hol] with i p fi
      exact fi.continuousAt.comp (a.cy.continuousAt (Ioi_mem_nhds p))) fb
  exact ⟨g,m, tuned _ h eg⟩

end Thread
end Scene
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
