module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Winter
public import OAI.NumberTheory.Langlands.DG.Graph.Rep.Pad

/-!
# Lifting to given untrimmed stations

We isolate just the station data needed for the recore and
EP triangles of a Bronze lift, so the triangles can be stated
independently of the global model.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol
open Alps
open _root_.CategoryTheory Filter DG
open scoped _root_.Topology Ac
open LatticeModifications Place Supply Emission Rush

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

-- Avoid expanding station-dependent DG objects.
set_option backward.isDefEq.lazyProjDelta false

structure Inlay (hp : m.Polished) (s : g.Shop) (x : Channel l y U V) (f : Face) where
  pod (c : Cabin) : Pod (x.hall c) f
  epic (c : Cabin) (e : Bool) (σ : (x.hall c).Orbit) (n : (x.hall c).Pages m) :
    ((pod c).v ((x.hall c).ep e σ)).C ⟶ ((x.hall c).theater hp s (stage V) f n).C
  recore (c k : Cabin) (ρ : k.Reindex c) (α : (x.hall c).Reads) (β : (x.hall k).Reads) :
    ((pod c).v α).C ⟶ ((pod k).v β).C

namespace Inlay

variable {x : Channel l y U V} {f : Face} (d : Inlay hp s x f)
variable {T : Theme I} {K : Ac.{0}} [Tensor K] {b : Years K T} {i : T.Pad U}

abbrev crop {G H : Graph} (X : Wedge.Picture G) (u : H.Map G) :
    Wedge.Picture H := { X with gen := X.gen.pre u }

/-- Same lift criteria as Bronze, stripped of the dependence on the model. -/
def Lift (w : Bool → Wing hp s f x b i) : Prop :=
  ∃ rate, ∃ go : ∀ c (α : {α // (x.hall c).Adept α}),
      (home f b i).C ⟶ ((d.pod c).v α.val).C,
    (∀ c (α : {α // (x.hall c).Adept α}),
      (home f b i).Passport ((d.pod c).v α.val) (.id _) rate (go c α)) ∧
    (∀ c, ∃ (H : Graph) (u : H.Map (b.scene U f i.data).seed),
      (homePic f b i).gen.Padded u ∧
      Wedge.Picture.Pass (fun _ => crop (homePic f b i) u)
        (fun α : {α // (x.hall c).Adept α} => (d.pod c).pic α.val) (go c)) ∧
    (∀ c e σ, go c ((x.hall c).adeptEp e σ) ≫ d.epic c e σ ((w e).n.pull Sigma.fst) =
      (w e).go ≫ (x.hall c).echo hp s (stage V) f (w e).n) ∧
    (∀ (c k : Cabin) (ρ : k.Reindex c) (α : {α // (x.hall c).Adept α})
      (β : {β // (x.hall k).Adept β}), Policy.Recore ρ α.val β.val →
      go c α ≫ d.recore c k ρ α.val β.val = go k β)

end Inlay
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol
