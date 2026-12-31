module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Lens
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Claim
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTProgram.State
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Income
public import OAI.NumberTheory.Langlands.LatticeModifications.Banquet

/-!
# Profile from a dawn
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
open AbsPlan

open Film.Fountain _root_.CategoryTheory Wall.Ordnance.ChartBook.Bounty
variable [Serre.Available.{0}] {D : Depot L} {r : Q.RHitch R} {q : Fuel} {m : Multiplier}
variable {t t' : Ray g d} {B C : Forecourt Q.scope} {c : Face}
    {border : Legend.Patch Q.scope}

open AG Wall

structure Dawn (r : Q.RHitch R) (border : Legend.Patch Q.scope)
    (src : Q.film.Fountain D) (m : Multiplier) (n : ℕ)
    (lens : Lens D R d Q) : Prop
    extends lens.Focused border n where
  rate [BM (Space (Q.scope.roster Unit).k)] [WTProgram (Q.scope.roster Unit)]
    {p : AbsPlan g K} {x : Palette g.clock mainU} {i : R.Pad mainU}
    (ray : Ray g d) {y} {t : Terrain Q.scope y} :
    Lens.Aims ray p R n x i →
    ((⟨_,t⟩ : Sigma (Terrain Q.scope)) = ⟨_,ray.terrain Q⟩) →
    ∀ {q : Q.scope.Quake} {h : q.SoundWave} {A : Ordnance (q.form h)}
      {b : q.Table h A} {paint},
    Source border (b.plain x.shape paint) t n →
    ∀ {u v w}, WTProgram.State A (q.dial h x.shape paint) u v w →
    ∀ (z) (a : Q.film.Tariff D),
    (∀ᶠ k in atTop,
      (src.spray (b.plain x.shape paint) t k).income u v w z =
        a.fee x.shape x.shape t k) →
    (lens.pay i (ray.cost p.vista) t (b.plain x.shape paint)).income u v w z =
      (ray.cost p.vista)⁻¹ •
        Q.rClaim r a (fun _ => m) x.shape x.shape (fun _ => ray.terrain Q) i

end Alidade
end OAI.NumberTheory.Langlands.ArithmeticShtukas
