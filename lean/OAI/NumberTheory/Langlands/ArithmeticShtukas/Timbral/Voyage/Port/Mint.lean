module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Voyage.Brass
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Season.Fair.SeasonHits
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Season.SeasonWins

/-! Prove wage comparison theorems with no additional socioeconomic input. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Voyage.Port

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
variable {v P L}
variable (o : v.Port P L)
include o

variable {H : I → ℝ} {a : L.O.Fee}
variable (pos : ∀ i, 0 < H i) (ha : L.O.Valid a) (adm : Admits U H a)
include pos ha adm

lemma earns {z w g} (wing : v.Wing P L z w g) {r}
    (h : (v.farm L w).Reaches v.era (v.width H) a r) :
    (v.mine L).Reaches U H a r := by
  obtain ⟨R,f⟩ := o.brass_fair pos ha adm
  have gain := f.lower v.core z (r := r) ((v.brass_raw f ha wing).symm.lower
    (Mine.reaches_iff_lower.mp h))
  rw [v.brass_lineup] at gain
  exact Mine.reaches_iff_lower.mpr gain

lemma florin :
    t.Florin P L U v.f v.x v.z v.A H a := by
  obtain ⟨R,f⟩ := o.brass_fair pos ha adm
  constructor
  · intro m j p q e hp
    have h : Hits U v.cap.mass ((v.brass L H a R).lineup v.core) p := by
      rw [v.brass_lineup]
      exact Mine.catches_iff_hits.mp hp
    have k := f.replay_hits v.core m j (q := q) e h
    rw [v.brass_lineup] at k
    exact Mine.catches_iff_hits.mpr k
  · intro hv z w g wing _ p q seen e hp
    have h : Hits U v.cap.mass ((v.brass L H a R).lineup v.core) p := by
      rw [v.brass_lineup]
      exact Mine.catches_iff_hits.mp hp
    have k := f.ep_hits v.core z hv pos (q := q) seen e h
    exact Mine.catches_iff_hits.mpr ((v.brass_raw f ha wing).hits k)
  · intro r hr ε he
    have h : Lower U v.cap.mass v.cap.unit r ((v.brass L H a R).lineup v.core) := by
      rw [v.brass_lineup]
      exact Mine.reaches_iff_lower.mp hr
    obtain ⟨z,hz,w⟩ := f.reach v.core h he
    obtain ⟨_,_,wing⟩ := o.trap z hz
    exact ⟨_,_,_,wing,Mine.reaches_iff_lower.mpr ((v.brass_raw f ha wing).lower w)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Voyage.Port
