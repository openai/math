module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ProbeCore
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.LocallyConstant.Algebra


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe u

namespace BSD.Probe

structure Stone (P : Probe.{u}) where
  X : P.C → Type u
  [nonempty (U) : Nonempty (X U)]
  [topology (U) : TopologicalSpace (X U)]
  [compact (U) : CompactSpace (X U)]
  [hausdorff (U) : T2Space (X U)]
  [totDisconn (U) : TotallyDisconnectedSpace (X U)]
  fwd {U V} : (U ⟶ V) → C(X U, X V)
  fwd_id (U) : fwd (𝟙 U) = .id _
  fwd_comp {U V W} (a : U ⟶ V) (b : V ⟶ W) :
    fwd (a ≫ b) = (fwd b).comp (fwd a)

namespace Stone

attribute [instance] nonempty topology compact hausdorff totDisconn

variable {P : Probe.{u}} (B : P.Stone)

abbrev L (U : P.C) (A : Type*) := LocallyConstant (B.X U) A

def pull {U V : P.C} {A : Type*} (a : V ⟶ U) : B.L U A → B.L V A :=
  LocallyConstant.comap (B.fwd a)

structure Privacy where
  bit {U : P.C} : B.L U Bool → Prop
  saturated {U : P.C} (x : B.L U Bool)
    (dep : ∀ u v, (∀ g, bit g → g u = g v) → x u = x v) : bit x
  bit_pull {U V : P.C} (a : V ⟶ U) {x : B.L U Bool} : bit x → bit (B.pull a x)
  bit_quiet {U : P.C} : P.k.quiet U → ∀ x : B.L U Bool, bit x
  -- Raw formulation here to keep imports light; equivalent to closure for Loc.
  bit_close {U : P.C} (x : B.L U Bool)
    (h : ∀ ⦃V⦄ (a : V ⟶ U) (e), 0 < e →
      ∃ (W : P.C) (b : W ⟶ V), P.loss b < e ∧ bit (B.pull (b ≫ a) x)) : bit x

namespace Privacy

variable {B} (q : B.Privacy)
variable {U : P.C}

def agree (u v : B.X U) : Prop :=
  ∀ g, q.bit g → g u = g v

/-- A label is readable when its value is determined by readable bits. -/
def read {A : Type*} (x : B.L U A) : Prop :=
  ∀ u v, q.agree u v → x u = x v

@[ext]
theorem ext {p q : B.Privacy}
    (h : ∀ U (x : B.L U Bool), p.bit x ↔ q.bit x) : p = q := by
  cases p
  cases q
  congr
  exact funext fun U => funext fun x => propext (h U x)

instance : PartialOrder B.Privacy where
  le p q := ∀ ⦃U : P.C⦄ ⦃x : B.L U Bool⦄, p.bit x → q.bit x
  le_refl _ _ _ h := h
  le_trans _ _ _ h k _ _ hx := k (h hx)
  le_antisymm _ _ h k := ext fun _ _ => ⟨fun a => h a, fun a => k a⟩

instance : InfSet B.Privacy where
  sInf S := {
    bit := fun x => ∀ p ∈ S, p.bit x
    saturated := fun x dep p hp =>
      p.saturated x fun u v h => dep u v fun g hg => h g (hg p hp)
    bit_pull := fun a _ h p hp => p.bit_pull a (h p hp)
    bit_quiet := fun h x p _ => p.bit_quiet h x
    bit_close := fun x h p hp =>
      p.bit_close x (fun _ a e he => by
        obtain ⟨W, b, hl, hb⟩ := h a e he
        exact ⟨W, b, hl, hb p hp⟩)
  }

instance : CompleteLattice B.Privacy := completeLatticeOfInf _ fun _ =>
  ⟨fun _ hp _ _ hx => hx _ hp, fun _ hp _ _ hx _ hq => hp hq hx⟩

end Privacy
end Stone
end BSD.Probe

end OAI.NumberTheory.BirchSwinnertonDyer
