module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Voyage.Port.Mint
public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Profit

/-! Transport fiscal law. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Voyage

open Display LatticeModifications Supply
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} {d : Place.Actual B p} {t : Timbral d}
open Filter _root_.Topology
open scoped Ac
open Capsule
open Ordinary
variable {I : Type} {U : UFrame I} (v : t.Voyage l y U)
open Epic
variable {σ : Type} (P : Legend.Patch l) (L : Legend l y v.A.slots σ)

lemma accepts {a : L.O.Fee} {H : I → ℝ} (k : Admits U H a) :
    Admits v.era (v.width H) a := by
  obtain ⟨lo,c,h,b,ae⟩ := k
  exact ⟨lo,c,h,b,v.fst.tendsto.eventually ae⟩

namespace Port

variable {v P L}
variable (o : v.Port P L)
include o

lemma profit {H : I → ℝ} (pos : ∀ i, 0 < H i) {x}
    (earn : ∀ {z w g}, v.Wing P L z w g →
      (v.farm L w).Profit v.era (v.width H) L.O x) :
    (v.mine L).Profit U H L.O x where
  pay {a r} va adm weak := by
    constructor
    · intro hr
      apply le_of_forall_pos_le_add
      intro ε he
      obtain ⟨z,w,g,wing,h⟩ := (o.florin pos va adm).reach hr ε he
      exact sub_le_iff_le_add.mp (((earn wing).pay va (v.accepts L adm) weak).mp h)
    · intro h
      obtain ⟨z,w,g,wing⟩ := o.wing
      exact o.earns pos va adm wing (((earn wing).pay va (v.accepts L adm) weak).mpr h)
  leak {a b t r} va ka vb kb l hb := by
    apply Mine.reaches_of_eps
    intro ε he
    obtain ⟨z,w,g,wing,h⟩ := (o.florin pos vb kb).reach hb ε he
    rw [sub_right_comm]
    exact o.earns pos va ka wing ((earn wing).leak va (v.accepts L ka) vb (v.accepts L kb) l h)

end Port
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Voyage
