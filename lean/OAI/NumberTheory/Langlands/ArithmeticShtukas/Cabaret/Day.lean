module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret.GProgram
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret.Sundeck.Abeam

/-!
# Dispatch for regular comparisons
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret

open ArithmeticIntersections

open LatticeModifications

section

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {B : Backdrop} {R Fw : WireSys B.N}
  {T : Orchard.Tree g K B R}
  {S : Dawnfold.Fleet T Fw} {D : Daylight g.setup}

theorem Sundeck.dispatch [R.Attained] [R.Independent] [Fw.Attained] [Fw.Independent]
    {good : Customs g.setup B} {t : Tuner}
    (k : Club D good) (desk : ClimateDesk good) (prep : S.Prepared good t) :
    GovernsR D S := by
  intro I U w s b x E C wide a a' μ μ' sub hx hy h l r d
  by_cases turn : Escapes a U ∧ Escapes a' U
  · have mem : ∀ u, b.col u ∈ x.shape := by
      rintro (_|_)
      · exact hx
      · exact hy
    have ll := ready k desk prep l.swing r.swing d turn.1 turn.2 l.velocity r.velocity E
    have rr := ready k desk prep r.swing l.swing d.symm turn.2 turn.1 r.velocity l.velocity E
    have c : Ensemble D good (a.near b x) (a'.near b x) E C.f x.shape :=
      ⟨sub,mem,ll.lineup,rr.lineup,ll.casts k mem,rr.casts k mem⟩
    -- Issue jointly like in the generic case.
    apply joint (audited h c.left.works l.near) (audited h c.right.works r.near)
    intro y hy' Ω
    have := h.ci
    obtain ⟨z,sw,u,v⟩ := c.share k (stipend_pos h y hy') (l.near y hy') (r.near y hy') Ω
    exact ⟨z,sw.mono (fun _ zi => Slot.Tatted.swatch zi),u,v⟩
  · exact governsR k desk prep sub hx hy h l r d

end

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    [VelocityKit.{0}] [Serre.Available.{0}]
    {W : Pallas g} {S : W.FarFleet} {D : Daylight g.setup}

theorem governsR_deck
    (k : Club D W.good) (desk : ClimateDesk W.good) (prep : S.Prepared W.good W.f.tuner) :
    GovernsR D S := by
  have : W.T.unary.Attained := by
    apply (W.T.axis ()).attained
    intro _ p _
    exact W.T.axis_surjective () p
  have : W.T.unary.Independent := (W.T.axis ()).independent
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ sub
  exact Sundeck.dispatch k desk prep sub

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret
