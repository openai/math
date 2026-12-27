module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister.Coffee.Beam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Renewal.Unipotent
import OAI.NumberTheory.BirchSwinnertonDyer.LongExact

/-!
# Reprice in the rational basis once summability is known
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits Subobject
open BSD.SharedCat

namespace BSD.P4.Canister.Coffee
open Probe P3 Vol Paired Local Parity _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex
open Canister Filling Strict Renewal

variable {P : Probe.{0}} {p : Nat.Primes}
  {H : Pair P.RAb ℤ} {A : PairedSlot p H}
  {r : Radius p} {j : ℕ} {S : ℤ → ℝ}

variable [P.Saturated] {W : P.RAb}
  {R : CochainComplex P.RAb ℤ} {s : Well r j A R} {L : ∀ i, Subobject (R.X i)}
  (c : Coffee s L)

local notation "Q" => Frac.functor (some (p : ℕ)) (C := P.RAb)
local notation "♭" => CategoryTheory.Functor.map Q

lemma reprice (u : W ⟶ c.S.cycles 1)
    (disk : ∀ i, Quenched p ((down.obj c.YD).homology i))
    {cost residue : ℝ}
    (inside : Worth p (coho c.S) (♭ (u ≫ c.S.homologyπ 1)) residue)
    (bill : Clay p (coho (cokernel c.burst)) cost)
    (grade : Grade p (coho (flask s.cross))) :
    Clay p (coho (down.obj c.YD)) (nu (coho (flask s.cross)) (c.aim u) + cost - residue) := by
  let f (i) := (asIso (homologyMap c.anchor i)).symm ≪≫ asIso (homologyMap c.grow i)

  have only := c.solo disk u ⟨inside.base, inside.single⟩
  have anchor : Worth p (coho (flask s.cross)) (c.aim u) (nu (coho (flask s.cross)) (c.aim u)) :=
    ⟨inside.adm, grade, only.1, only.2, rfl⟩
  have g := (anchor.iso f rfl).viaLES bill (IsSES.cokernel c.burst).les
  refine inside.reverse g c.ses.les ?_ disk
  have shift : ♭ (f 1).hom ≫ ♭ (homologyMap c.burst 1) = (c.beam 1).hom := by
    rw [← cancel_epi (♭ (homologyMap c.anchor 1)), c.anchor_beam,
      homologyMap_comp c.grow, ← Functor.map_comp, ← Functor.map_comp]
    rw [show (f 1).hom = _ from Iso.trans_hom .., assoc, Iso.symm_hom, asIso_inv, asIso_hom,
      IsIso.hom_inv_id_assoc]
  erw [aim, assoc, shift, assoc, assoc, Iso.inv_hom_id, comp_id]

end BSD.P4.Canister.Coffee

namespace BSD.P4.Canister.Crown
open Probe P3 Vol Paired Local Parity _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex
open Canister Filling Strict Renewal

variable {P : Probe.{0}} {p : Nat.Primes}
  {H : Pair P.RAb ℤ} {A : PairedSlot p H}
  {r : Radius p} {j : ℕ} {S : ℤ → ℝ}

variable (b : Crown r j A S)
local notation "σ" => std b.V.R

def toll := altSum p b.X (split σ b.ref)

/-- The shallow input. Killed powers; the price applies when clay. -/
structure Due (credit : ℝ) : Prop where
  kill (i) : Quenched p (b.X_sub.complex.homology i)
  price {x} : Clay p (coho b.X_sub.complex) x → x = b.toll - credit

lemma woven : Woven p σ b.ref b.X :=
  ⟨b.tails, b.heads, ⟨b.rapid, b.tails_close.symm⟩, ⟨b.rapid, b.heads_close.symm⟩,
    (funext b.X_eq).symm⟩

lemma zero : IsZero (σ 0).pt := by
  rw [IsZero.iff_id_eq_zero]
  apply biprod.hom_ext
  · exact (b.mute _ (by decide)).eq_of_tgt ..
  · exact (b.mute _ le_rfl).eq_of_tgt ..

lemma fits : Renewal.Fits b.X_sub.complex (b.V.blocks.d σ) b.X (fun i => (b.X i).arrow) :=
  ⟨fun i => (b.X i).arrow_mono, fun i => by rw [imageSubobject_mono, mk_arrow],
   fun i => by rw [← b.V.complex_d]; exact b.X_sub.ι.comm ..⟩

variable [P.Saturated]

/-- Clay on enlarging the shoulder lattice to X; shoulder and reference
are both paired, so their relative cost drops out. -/
lemma credit :
    Clay p (fun i => cokernel (ofLE _ _ (b.gold_le i))) b.toll := by
  let gold : Near p b.ref b.gold := ⟨b.rapid, b.gold_close.symm⟩
  have shoulder : Woven p σ b.ref (split σ b.gold) := ⟨_, _, gold, gold, rfl⟩
  have free := shoulder.near.delta
  rw [cancel_paired σ gold] at free
  rw [show b.toll = -(0 + -b.toll) by abel]
  exact (free.trans b.woven.near.delta.symm).clay fun n =>
    (shoulder.near.trans b.woven.near.symm).at_arrow (.cokernel (ofLE _ _ (b.gold_le n)))
      (ofLE_arrow ..)

end BSD.P4.Canister.Crown

namespace BSD.P4.Canister.Foil
open Probe P3 Vol Paired Local Parity _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex
open Canister Filling Strict Renewal

variable {P : Probe.{0}} {p : Nat.Primes}
  {H : Pair P.RAb ℤ} {A : PairedSlot p H}
  {r : Radius p} {j : ℕ} {S : ℤ → ℝ}

variable {R : CochainComplex P.RAb ℤ} {s : Well r j A R} {L : ∀ i, Subobject (R.X i)}
  {c : Coffee s L} {b : Crown r j A S} {credit : ℝ}
  (f : Foil c b)

def rollH (i j) (h : i+1=j) :
    (down.obj c.YD).homology i ≅ b.X_sub.complex.homology j :=
  asIso (down.cohom _ _ _ h) ≪≫ asIso (homologyMap f.roll _)

include f

lemma kill (due : b.Due credit) (i) :
    Quenched p ((down.obj c.YD).homology i) :=
  (due.kill _).of_epi (f.rollH i _ rfl).inv

lemma price (due : b.Due credit) {y} (clay : Clay p (coho (down.obj c.YD)) y) :
    -y = b.toll - credit :=
  due.price <| clay.prev.iso fun i => f.rollH _ _ (sub_add_cancel i _)

lemma quotient [P.Saturated] {x}
    (right : Clay p (fun i => cokernel (ofLE _ _ (c.bark_le i))) x) :
    Clay p (coho (cokernel c.burst)) (-b.toll + x) := by
  choose u v e using f.bill (IsSES.cokernel c.burst)
  exact (b.credit.next.ses right e).coho

end BSD.P4.Canister.Foil

end OAI.NumberTheory.BirchSwinnertonDyer
