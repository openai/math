module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Refract
public import OAI.NumberTheory.Langlands.LatticeModifications.CrateJacket
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Role
public import OAI.NumberTheory.Langlands.Cloud.Spree.SpreeOp

/-!
# Timbral dye

Testing at every ordinary endpoint. On an actor wearing any jacket
we use the associated ink; legality of car arrows is tested in this
ink.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

open LatticeModifications LatticeModifications.Place Display Yard
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} {p : Nat.Primes}
variable {m : Actual B p} (t : Timbral m)
variable (v : t.Valid)
variable (a : Band (chart p)) (c : Cabin)

def dye : Dye (t.actor a c).op where
  B := (c.V.brew fun _ => m.A).op
  F := .id _
  idx := a.Ends c.J
  test z := (((t.slide a).rig c.V).ep z).op (((v.valid a).holds c.V).ep_scalar z)
  whisk z Z := ⟨Z, AI.refl (tRight Z),
    (((v.valid a).holds c.V).ep_whisk z (Ac.Obj.unop Z)).op _⟩
  shake z b := ⟨b, (((v.valid a).holds c.V).ep_move z b).op _⟩

variable [QLinear B.N]

def medium (w : ℝ) : Coat.Medium (t.root a c).armor.B.A :=
  letI := (t.root a c).minusQ
  (t.dye v a c).medium w

def paletteStock (w : Height) : Coat.Stock ((t.root a c).armor.eye w) (t.medium v a c w) :=
  letI := (t.root a c).minusQ
  (t.dye v a c).stock w

lemma inner (w : ℝ) {X Y : (t.actor a c).op.N} (f : Mor X Y) :
    (t.medium v a c w).ok ((t.actor a c).op.W.wire.map f) :=
  (t.dye v a c).inner w f

lemma wire_ok (w : ℝ) {X Y : B.N.op} (f : Mor X Y) :
    (t.medium v a c w).ok ((t.root a c).armor.B.F.map ((t.root a c).wire.map f)) :=
  t.inner v a c w ((t.Demb a c).op.map f)

lemma wire_mul_ok (w : ℝ) (X Y : B.N.op) :
    (t.medium v a c w).admits ((t.root a c).armor.B.F.iso ((t.root a c).wire.mul X Y)) := by
  let := (t.root a c).minusQ
  let u := ((t.Demb a c).op.mul X Y)
  let i := (t.actor a c).op.armorInner.incl
  constructor
  · change (t.medium v a c w).ok ((t.root a c).armor.B.F.map (aid _ ≫ₐ i.map u.hom))
    rw [Mor.aid_seq]
    exact t.inner v a c w u.hom
  · change (t.medium v a c w).ok ((t.root a c).armor.B.F.map (i.map u.inv ≫ₐ aid _))
    rw [Mor.seq_aid]
    exact t.inner v a c w u.inv

lemma wire_unit_ok (w : ℝ) :
    (t.medium v a c w).admits ((t.root a c).armor.B.F.iso ((t.root a c).wire.unit)) := by
  let := (t.root a c).minusQ
  let u := ((t.Demb a c).op.unit)
  let i := (t.actor a c).op.armorInner.incl
  constructor
  · change (t.medium v a c w).ok ((t.root a c).armor.B.F.map (aid _ ≫ₐ i.map u.hom))
    rw [Mor.aid_seq]
    exact t.inner v a c w u.hom
  · change (t.medium v a c w).ok ((t.root a c).armor.B.F.map (i.map u.inv ≫ₐ aid _))
    rw [Mor.seq_aid]
    exact t.inner v a c w u.inv

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape} {g : Foundry B S} (s : g.Shop)
variable (x : Host l y) {r : (t.script x).Record} {T : Supply.Tray}

/-- Stationary through-width ink. -/
def ink (w : ℝ) (j : (t.costume s x).Jacket r T) :
    j.coat.Ink (t.here x).armor.B.A where
  toMedium := t.medium v x.1.a x.2 w
  unit := by
    let u := (g.costumer.ambient T).unit.hom
    change (t.medium v x.1.a x.2 w).ok
      ((t.here x).armor.B.F.map ((t.here x).wire.unit.hom ≫ₐ (t.here x).wire.map u))
    rw [AF.map_seq]
    exact (t.medium v x.1.a x.2 w).seq (t.wire_unit_ok v x.1.a x.2 w).1 (t.wire_ok _ _ _ _ u)
  unit_inv := by
    let u := (g.costumer.ambient T).unit.inv
    change (t.medium v x.1.a x.2 w).ok
      ((t.here x).armor.B.F.map ((t.here x).wire.map u ≫ₐ (t.here x).wire.unit.inv))
    rw [AF.map_seq]
    exact (t.medium v x.1.a x.2 w).seq (t.wire_ok _ _ _ _ u) (t.wire_unit_ok v x.1.a x.2 w).2
  mul e := by
    let f := (g.costumer.ambient T).mul e
    change (t.medium v x.1.a x.2 w).ok
      ((t.here x).armor.B.F.map (((t.here x).wire.mul _ _).hom ≫ₐ (t.here x).wire.map f))
    rw [AF.map_seq]
    exact (t.medium v x.1.a x.2 w).seq (t.wire_mul_ok v x.1.a x.2 w _ _).1 (t.wire_ok _ _ _ _ f)

lemma ink_deep (w : Height) (j : (t.costume s x).Jacket r T) :
    (t.ink v s x w j).Deep ((t.here x).armor.eye w) :=
  letI := (t.here x).minusQ
  (t.dye v x.1.a x.2).deep w

lemma ink_res {d w : ℝ} (le : d ≤ w) (j : (t.costume s x).Jacket r T)
    {X Y : (t.here x).armor.B.N} {k}
    {f : Car ((t.costume s x).gear r) (t.here x).armor.B.A k X Y} :
    (t.ink v s x w j).Legal f → (t.ink v s x d j).Legal f
  | ⟨_, rep, o⟩ => ⟨_, rep, Dye.ok.res o le⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
