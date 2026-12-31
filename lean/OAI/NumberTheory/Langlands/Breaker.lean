module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Flares.Tug
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Afloat

/-! Shipping across a literal dust layout. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open scoped Ac
open LatticeModifications Place

theorem Cloud.port_cyl [Wires.ExtensionKit.{0,0}] (A : Cloud) [QLinear A.C]
    (w : {x : ℝ // 0 < x}) {K : Ac.{0}} [Tensor K] (T : TFun K A.N)
    (X Y : K) (p : Sb (A.W.aperture w (T X))) :
    ((A.armor.port w).pull (T.seq A.armorInner.incl)).cyl Y p =
      ((A.W.aperture w).map (T.mul X Y).hom).push ((A.armor.socket w).rcyl (T Y) p) := by
  erw [Porthole.pull_cyl]
  change (((A.armor.socket w).eye.eval.map (aid _ ≫ₐ
    (A.armorInner.incl.map _))).push _) = _
  rw [Mor.aid_seq]
  rfl

namespace ArithmeticShtukas.Timbral.Flares
open Yard

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew]
variable [GenericKit.{0}]
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes}
variable (m : Actual B p) (c : Cabin) (w : Height)

abbrev bay := (keel m c).hold w

lemma spool_mul (X Y : B.N.op) (i : c.J) :
    ((bay m c w).peek i).map ((spool m c).mul X Y).hom =
      (m.emb.op.mul X Y).hom := by
  change aid _ ≫ₐ (m.emb.op.mul X Y).hom = _
  rw [Mor.aid_seq]

theorem packs : Packs m c w := by
  let s := bay m c w
  let G := spool m c
  let : QLinear (loft m c).C := (epLens m c).qLinear
  let := m.toPodium.minusQ
  let : QLinear s.A.op.C := m.toPodium.minusQ
  let : QLinear s.B.op.C := (epLens m c).qLinear
  refine ⟨{ sp := fun {X} => s.ship (G X), sends := ?_, cyl := ?_ },fun _ _ => rfl⟩
  · intro X Y f a b hi
    exact ((s.ship_push (G X) (G Y) (fun i => s.G.map ((s.peek i).map (G.map f))) a).ge.trans
      (s.ship_le_ae _ (.of_forall hi)))
  · intro X Y a
    refine ((loft m c).port_cyl w G X Y _).trans ?_
    let f := (G.mul X Y).hom
    change ((s.F.map f).push (s.dst.rcyl (G Y) (s.ship (G X) a))) = _
    erw [← s.load_map,← s.ship_rcyl,← s.ship_push]
    refine congrArg _ (funext fun i => ?_)
    refine Eq.trans ?_ (m.A.op.port_cyl w m.emb.op X Y (a i)).symm
    exact congrArg (fun g => (s.G.map g).push _) (spool_mul m c w X Y i)

set_option backward.isDefEq.respectTransparency.types false in
theorem tug : Tug m where
  packs := packs m
  pull c w {X Y} f q := by
    let s := bay m c w
    let G := spool m c
    exact (s.ship_pull (G X) (G Y) (fun i => s.G.map ((s.peek i).map (G.map f))) q).symm
  gaps c w X q r := by
    let s := bay m c w
    have i := (s.rk_ship X q).sub (s.rk_ship X (fun j => q j ⊓ r j))
    rw [s.ship_inf] at i
    exact i

end ArithmeticShtukas.Timbral.Flares
end OAI.NumberTheory.Langlands
