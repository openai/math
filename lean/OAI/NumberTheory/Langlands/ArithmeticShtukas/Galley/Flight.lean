module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cover
public import OAI.NumberTheory.Langlands.Palm
public import OAI.NumberTheory.Langlands.LatticeModifications.Lens.Wind
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Flight between two eras

Slot-independent inputs to the across-years API. A gate on the large
active stock; lens on each (large) row; and the compatibility on
packets consisting of a single core wire. The compatibility predicate
is deliberately arrow-wise; no essential surjectivity or fullness
assumptions about the gate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
set_option backward.isDefEq.lazyProjDelta false

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Brine SSP

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type}
    {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
    {x : Brine K S U} {y : Brine K S V}

namespace Brine

variable (x : Brine K S U)

abbrev std (X : I → K) : x.Bundle := fun i => (x.salt i).wire (X i)

/-- Standard (core) wire. -/
abbrev Bark := {X : I → K // x.Short (x.std X)}

namespace Bark

variable {x}

/-- Slots occupied by a core wire in the two inventories. -/
abbrev left (X : x.Bark) : x.Spool := ⟨_, X.2⟩
abbrev tall (X : x.Bark) : x.H := x.t X.left

theorem exists_left (X : x.Spool) : ∃ k : x.Bark, k.left = X := by
  choose f e using fun i => (x.salt i).surj (X.1 i)
  have eq : x.std f = X.1 := funext e
  exact ⟨⟨f, eq.symm ▸ X.2⟩, Subtype.ext eq⟩

def unit (x : Brine K S U) : x.Bark :=
  ⟨fun _ => tUnit K, 1, .of_forall fun i => le_of_eq <|
    ((x.B i).rank_eq ((x.B i).F.iso (x.salt i).wire.unit)).symm.trans (x.B i).rank_unit⟩

def zip (X Y : x.Bark) : x.Bark :=
  ⟨fun i => X.1 i ⊗ₒ Y.1 i, by
    obtain ⟨r, h⟩ := (X.left ⊗ₒ Y.left).2
    exact ⟨r, h.mono fun i hi =>
      ((x.B i).rank_eq ((x.B i).F.iso ((x.salt i).wire.mul _ _))).symm.le.trans hi⟩⟩

def unity (x : Brine K S U) : Mor (tUnit x.Spool) (unit x).left :=
  ⟨fun i => (x.salt i).wire.unit.hom⟩

def mul (X Y : x.Bark) : Mor (X.left ⊗ₒ Y.left) (X.zip Y).left :=
  ⟨fun i => ((x.salt i).wire.mul _ _).hom⟩

def tallUnity (x : Brine K S U) : Mor (tUnit x.H) (unit x).tall :=
  (x.plan.iso _ _ (fun i => ((x.salt i).wire.seq (x.salt i).t).unit)).hom

def tallMul (X Y : x.Bark) : Mor (X.tall ⊗ₒ Y.tall) (X.zip Y).tall :=
  (x.plan.iso _ _ (fun i => ((x.salt i).wire.seq (x.salt i).t).mul _ _)).hom

theorem tallUnity_eq (x : Brine K S U) :
    tallUnity x = x.t.unit.hom ≫ₐ x.t.map (unity x) := by
  rw [t_unit, t_map, ULPlan.iso_hom, ← ULPlan.map_seq]
  rfl

theorem tallMul_eq (X Y : x.Bark) :
    X.tallMul Y = (x.t.mul _ _).hom ≫ₐ x.t.map (X.mul Y) := by
  rw [t_mul, t_map, ULPlan.iso_hom, ← ULPlan.map_seq]
  rfl

end Bark
end Brine

open Bark

structure Castor (g : Gate x.W y.W) (π : J → I) where
  short (X : x.Bark) : y.Short (y.std (X.1 ∘ π))
  iso (X : x.Bark) : IsoA (g.j X.tall) (Bark.tall (x := y) ⟨_, short X⟩)
  unit :
    g.j.unit.hom ≫ₐ g.j.map (tallUnity x) ≫ₐ (iso (unit x)).hom = tallUnity y
  tensor (X Y : x.Bark) :
    (g.j.mul _ _).hom ≫ₐ g.j.map (X.tallMul Y) ≫ₐ (iso (X.zip Y)).hom =
      (iso X).hom ⊗ₐ (iso Y).hom ≫ₐ
        tallMul (x := y) ⟨_, short X⟩ ⟨_, short Y⟩

namespace Castor

variable {g : Gate x.W y.W} {π : J → I} (k : Castor g π)

abbrev reach (X : x.Bark) : y.Bark := ⟨_, k.short X⟩

@[instance_reducible]
def cover (X : x.Bark) : Cover g X.left (k.reach X).left :=
  ⟨y.W.F.iso (k.iso X), y.W.stored.supports_passive _ _⟩

include k in
theorem exists_cover (V : x.Spool) : ∃ V', Nonempty (Cover g V V') := by
  obtain ⟨X, rfl⟩ := exists_left V
  exact ⟨_, ⟨k.cover X⟩⟩

end Castor

@[instance_reducible]
def Bow.cruise (z : Bow x) : Cruise K I :=
  ⟨U, z.M, z.v, fun i => (x.salt i).wire⟩

variable {g : Gate x.W y.W} {z : Bow x} {w : Bow y} {b : U.Branch V}

/-- The core compatibility condition. -/
def Castor.Compatible (k : Castor g b.base) (p : Scope z.rod b w.rod) : Prop :=
  ∀ (X Y : x.Bark)
    (f : Thick X.left.1 Y.left.1)
    (h : Thick (k.reach X).left.1 (k.reach Y).left.1),
    (∀ᶠ i in U.f, ∀ good,
      (p.foot i good).lens.Rel
        ((p.foot i good).src.cross (X.1 i)) ((p.foot i good).src.cross (Y.1 i)) (f i)
        (b.slice (fun i j => (y.B j).Arr
          ((y.salt j).wire (X.1 i)) ((y.salt j).wire (Y.1 i))) h i)) →
      g.map (x.cast _ _ f) ≫ₐ y.W.F.map (k.iso Y).hom =
        y.W.F.map (k.iso X).hom ≫ₐ y.cast _ _ h

structure Flight (z : Bow x) (w : Bow y) (b : U.Branch V) (g : Gate x.W y.W) where
  helm : Helm z.cruise w.cruise b
  free (r : S.Region) : S.Bank r → ∀ᶠ i in U.f, ∀ good,
    (helm.scope.foot i good).lens.Issues₂ ⊥ (fun _ => r)
  k : Castor g b.base
  latch : k.Compatible (z := z) (w := w) helm.scope
  carries : g.Carries b.base

theorem Cover.pass_of_passive {X Y : x.Spool} {X' Y' : y.Spool}
    (c : Cover g X X') (d : Cover g Y Y')
    {T : y.H} (e : IsoA T (g.j (x.t X))) {j : Mor T (y.t X')}
    {k : Mor (g.j (x.t Y)) (y.t Y')}
    (l : y.W.F.map e.hom ≫ₐ c.hom = y.W.F.map j)
    (r : d.hom = y.W.F.map k)
    (f : Mor X Y) (h : Mor X' Y')
    (eq : e.hom ≫ₐ g.j.map (x.t.map f) ≫ₐ k = j ≫ₐ y.t.map h) :
    c.pass d (x.Ws.F.map f) = y.Ws.F.map h := by
  apply c.bridge.hom_isIso.cancel_left.mp
  rw [hom_pass]
  apply (y.W.F.map_isIso e.hom_isIso).cancel_left.mp
  change _ ≫ₐ g.map (x.W.F.map _) ≫ₐ _ =
    _ ≫ₐ c.hom ≫ₐ y.W.F.map (y.t.map h)
  rw [raₐ% l, r, g.passive, ← AF.map_seq, ← AF.map_seq, ← AF.map_seq, eq]

theorem Ferry.hom_unit :
    y.W.F.map (pegleg g).j.unit.hom ≫ₐ (Cover.unit g).hom =
      y.W.F.map y.t.unit.hom := by
  change _ ≫ₐ y.W.F.map ((pegleg g).j.unit.inv ≫ₐ _) = _
  rw [← AF.map_seq, IsoA.hom_inv_seq]

variable {π : J → I} (k : Castor g π)

theorem Castor.pass_unity :
    (Cover.unit g).pass (k.cover (Bark.unit x)) (x.Ws.F.map (unity x)) =
      y.Ws.F.map (unity y) := by
  apply Cover.pass_of_passive _ _ _ Ferry.hom_unit (k := (k.iso _).hom) rfl
  change (_ ≫ₐ g.j.map x.t.unit.hom) ≫ₐ _ = _
  erw [Mor.seq_assoc, ← raₐ% AF.map_seq, ← tallUnity_eq, ← tallUnity_eq]
  exact k.unit

theorem Castor.pass_mul (X Y : x.Bark) :
    ((k.cover X).zip (k.cover Y)).pass (k.cover (X.zip Y)) (x.Ws.F.map (X.mul Y)) =
      y.Ws.F.map ((k.reach X).mul (k.reach Y)) := by
  refine Cover.pass_of_passive _ _ ((pegleg g).j.mul _ _) (k := (k.iso _).hom)
    (j := (k.iso X).hom ⊗ₐ (k.iso Y).hom ≫ₐ (y.t.mul _ _).hom) ?_ rfl _ _ ?_
  · erw [Ferry.hom_zip, AF.map_seq, ← Active.map_passive]
    rfl
  · change (_ ≫ₐ g.j.map (x.t.mul X.left Y.left).hom) ≫ₐ _ = _
    erw [Mor.seq_assoc, ← raₐ% AF.map_seq, ← tallMul_eq,
      Mor.seq_assoc (_ ⊗ₐ _), ← tallMul_eq]
    exact k.tensor X Y

theorem Cover.eq_of_pass {X Y : x.Spool} {X' Y' : y.Spool}
    {c c' : Cover g X X'} {d : Cover g Y Y'} {f : x.Ws.arr X Y} {h : y.Ws.arr X' Y'}
    (p : c.pass d f = h) (q : c'.pass d f = h) (hi : h.IsIso) :
    c = c' := by
  apply Ferry.ext
  apply hi.cancel_right.mp
  exact (p ▸ c.hom_pass d f : c.hom ≫ₐ h = _).trans
    (q ▸ c'.hom_pass d f : _ ≫ₐ h = _).symm

theorem Brine.spool_iso {X Y : x.Spool} {f : Mor X Y}
    (h : ∀ i, ((x.fiber i).map f).IsIso) : f.IsIso := by
  choose g lg rg using h
  exact ⟨⟨g⟩, U.spool_ext _ lg, U.spool_ext _ rg⟩

theorem Brine.Bark.unity_isIso : (unity x).IsIso :=
  spool_iso fun i => (x.salt i).wire.unit.hom_isIso

theorem Brine.Bark.mul_isIso (X Y : x.Bark) : (X.mul Y).IsIso :=
  spool_iso fun i => ((x.salt i).wire.mul _ _).hom_isIso

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
