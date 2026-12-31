module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Freight

/-! # Strict wage criterion -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart

open LatticeModifications DG _root_.CategoryTheory

private theorem equal_direct [SealLaw] {ι : Type} {L : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab ι}
    {A B : Scene L} (a : Trim A) (b : Trim B)
    {u f g} (p : Direct A B u f) (q : Direct A B u g) :
    f = g :=
  (strict_iff.mpr p).unique (strict_iff.mpr q) a b (Scene.dense_id a.ready _)

namespace TwinBooth
open PIT Wall Lab Teller Tyrol

variable {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ]
  {Q : Counter S σ} {A B : Venue (orthant σ)}
  {D E : Type} [AddCommGroup D] [AddCommGroup E]
  {k : Login Q D E} {I J : Type} {M : Machine I} {N : Machine J}

/-- Strict spoke with witnesses, at a given map of horizontal graphs. -/
def StrictSpoke (X : TwinBooth k M) (Y : TwinBooth k N)
    (a : X.both.bare.C ⟶ A.C) (b : Y.both.bare.C ⟶ B.C)
    (j : X.hedge.grove.graph.Map Y.hedge.grove.graph) (f : A.C ⟶ B.C) : Prop :=
  ∃ n h g, X.both.Valid n ∧ Y.both.Valid n ∧
    Direct X.both.scene Y.both.scene (j.box (.id _)) h ∧
    Direct X.both.desk.scene Y.both.desk.scene (j.box (.id _)) g ∧
    a ≫ f = h ≫ b

lemma StrictSpoke.spoke [CanvasLaw] [CastLaw] [Chord.PlayLaw]
    {X : TwinBooth k M} {Y : TwinBooth k N} {a b j} {f : A.C ⟶ B.C}
    (l : X.StrictSpoke Y a b j f) :
    (X.stall a).Spoke (Y.stall b) f :=
  let ⟨_,_,_,x,y,p,q,e⟩ := l
  TwinBooth.spoke x y p q e

end TwinBooth

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.CategoryTheory _root_.Filter DG
open scoped Ac
open LatticeModifications Place Supply PIT Lander
open Mitten Cabinet Teller Wall Cart

set_option autoImplicit false
-- Avoid expanding station-dependent DG objects.
set_option backward.isDefEq.lazyProjDelta false

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} {s : g.Shop}
variable {Flt : Fleet B.rates p}
variable {I : Type} {U : UFrame I} {f : Face}
variable {z : Island l y}
variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
variable {Z : Finset ℕ} {σ : Type} {L : Legend l y Z σ}
variable {c : t.DayRights s l y Flt} {μ : Mist l y t} {M : Maze t c.mood z L Q}
variable [JacketKit]

open Lab
variable {J : Type} {V : UFrame J}

namespace Freight

variable [CanvasLaw] [CastLaw]

theorem strictSpoke {d : Freight c μ M U} {e : Freight c μ M V}
    {α β a b n} (x : d.Paid (α := α) a n) (y : e.Paid (α := β) b n)
    {i : d.thin.hedge.grove.graph.Map e.thin.hedge.grove.graph}
    {j : d.wide.hedge.grove.graph.Map e.wide.hedge.grove.graph}
    {g} (p : Direct (d.narrowHall α) (e.narrowHall β) (i.box (.id _)) g)
    {h} (q : Direct (d.wideHall α) (e.wideHall β) (j.box (.id _)) h)
    {k} (r : Direct (d.wageHall α) (e.wageHall β) (j.box (.id _)) k)
    (sq : ∀ (u : d.Down) (v : e.Down), u.graph.comp i = j.comp v.graph) :
    (d.twin α).StrictSpoke (e.twin β) a b j g := by
  refine ⟨n,h,k,x.valid,y.valid,q,r,?_⟩
  obtain ⟨u,l⟩ := x.discount
  obtain ⟨v,t⟩ := y.discount
  have a' : Trim (d.wideHall α) := Cart.trim x.valid.polished.toProduction
  have h₀ := Direct.trans l p
  have h₁ := Direct.trans q t
  erw [Graph.Map.box_comp] at h₀ h₁
  erw [sq u v] at h₀
  exact Cart.equal_direct a' y.trim h₀ h₁

omit [CanvasLaw] [CastLaw] in
lemma refl (d : Freight c μ M U) (α : d.k.x.Reads) :
    Direct (d.narrowHall α) (d.narrowHall α)
      ((Graph.Map.id d.thin.hedge.grove.graph).box (.id _)) (𝟙 _) := by
  erw [Graph.Map.box_id]
  exact Direct.refl _

end Freight
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
