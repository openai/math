module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Driver
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Readback

/-!
# Data to salary
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Rush Supply Emission Filter
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {I : Type} {U : UFrame I}
  {L : Ac.{0}} [Tensor L] {R : RGov g K L}
  {d : Donor K} {Q : Service g.setup L d.p}


namespace Alidade

open FieldSetup Wall Paygrade
open AG AG.Space Cyclic

variable [Serre.Available.{0}] [Morning]

def Machine (l : g.setup.Scope d.p) {S : Script} {M : Film l L S}
    (dial : ∀ w, (M.year w).Buttons) : Prop :=
  ∀ [BM (Space l.ground.k)] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
    [MarkActionLaws d.p l.ground.k g.n g.setup.Emb] [Crossing d.p l.ground.k g.n g.setup.Emb]
    [WTProgram (l.roster Unit)] [WTBasicAPI (l.roster Unit)]
    {R : RGov g K L}
    {roots : g.setup.Emb → Fin g.n → ℂˣ}
    {Ξ : Galaxy g K} {o : Seal.Mode} {q : Fuel}
    {s : Sunset l} {b : s.Tables} {border : Legend.Patch l}
    (hd : d.p ∉ g.S₀)
    (r : (Service.mk l S M dial).RHitch R)
    (turns : States l roots)
    (put : (Ξ.orbit d hd).V →ₗ[ℂ] turns.orbit.V)
    (_ : ∀ k, put (Ξ.refund d hd k) = turns.orbit.refund d k)
    {v : Ticket l} (_ : Voucher turns v)
    (_ : Primed r q) (_ : Hours (bareDepot L o) R q)
    (_ : l.theta = g.frob d.F)
    (_ : b.Ready border) (_ : b.Subscribe) (_ : Horizon s)
    {f : M.Fountain (bareDepot L o)} {a : Ticket l → M.Tariff (bareDepot L o)}
    (_ : Sells b f a) (_ : f.Annual border),
    Ready hd (fun t : CapPrint (bareDepot L o) R Ξ =>
      (Service.mk l S M dial).CapRefund d r (a v) t ∧
      ExactFor t r hd (fun k z => Returns turns k (put z)) a)

private theorem machine (Q : Service g.setup L d.p) :
    Machine (d := d) Q.scope Q.dials := by
  intro _ _ _ _ _ _ _ R roots Ξ o q s b border hd r turns put map v hv hr hours theta ready
    subscribe horizon f a sells annual
  have star : Daystar (Q := Q) (d := d) b border f a := ⟨ready,subscribe,horizon,sells,theta⟩
  refine Ready.map (star.provides hd turns put hr hours annual) ?_
  intro t eq
  refine ⟨?_,eq⟩
  apply Exact.refund eq
  intro k hk
  rw [map]
  exact clew_refund theta hk hv

theorem signal (l : g.setup.Scope d.p) {S : Script} {M : Film l L S}
    (dial : ∀ w, (M.year w).Buttons) :
    Machine (d := d) l dial :=
  machine ⟨l,S,M,dial⟩

end Alidade
end OAI.NumberTheory.Langlands.ArithmeticShtukas
