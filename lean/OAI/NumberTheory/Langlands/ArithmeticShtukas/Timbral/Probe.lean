module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.TintClear
public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Tower
public import OAI.NumberTheory.Langlands.Cloud.CloudScalar
import OAI.NumberTheory.Langlands.Wires.Free

/-!
# A probe at a year

Candidates for Waist films. Both EP and Slot probes. Produces rich
glass for any family of probes, thus suitable for crossings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
open scoped Ac
open LatticeModifications LatticeModifications.Place Coat Display Yard Cloud

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} {p : Nat.Primes}
variable {m : Actual B p} (t : Timbral m)
variable (v : t.Valid)
variable (a : Band (chart p)) (c : Cabin)

structure Lens where
  A : Cloud
  [central : A.Central]
  [qLinear : QLinear A.C]

attribute [instance] Lens.central Lens.qLinear

abbrev Lens.heart (L : Lens) (w : Height) := (L.A.armorSocket w).H

abbrev yearLens [QLinear B.N] : Lens where
  A := (t.actor a c).op
  qLinear := (t.root a c).minusQ

abbrev clock [QLinear B.N] (w : Height) (pay : ℝ) :
    Scale ((t.root a c).armor.socket w).H.C :=
  letI := (t.yearLens a c).qLinear
  (t.yearLens a c).A.scalar w pay

structure Probe (L : Lens) where
  F : AF (t.actor a c).op.N L.A.N
  readout : (t.actor a c).op.Spree L.A F
  shines : (t.dye v a c).Shines readout
  scalar : readout.Scalar

variable [QLinear B.N]

theorem bright_ker (w : Height) (X : (t.root a c).armor.B.N)
    (q : Sb (((t.root a c).armor.eye w).eval X)) :
    ∃ f : (t.root a c).armor.B.Arr X X,
      (t.paletteStock v a c w).paid f ∧ (((t.root a c).armor.eye w).map f).ker = q := by
  let Y : (t.actor a c).op.N := X
  obtain ⟨f,h,k⟩ := ((v.valid a).holds c.V).generator w Y.unop
    ((t.actor a c).op.spread w Y q).unop
  obtain ⟨f,rfl⟩ := (t.actor a c).W.lift f
  refine ⟨_, (t.pays_iff v a c f).mpr k, ((t.actor a c).op.spread w Y).injective ?_⟩
  refine (spread_ker _).trans ?_
  change ((t.actor a c).W.coeff f w).op.ker = _
  rw [← Sb.op_range, h]
  exact Sb.op_unop _

variable {t v a c} {L : Lens}
namespace Probe
variable (s : t.Probe v a c L)

abbrev film (w : Height) :
    Film ((t.root a c).armor.eye w) (t.medium v a c w) (L.heart w) :=
  letI : QLinear (t.actor a c).op.C := (t.root a c).minusQ
  s.shines.film w

lemma scale (w : Height) (X) : ((s.film w).wash X).scale = s.readout.scale := rfl

lemma redeems (w : Height) : (s.film w).Redeems (t.paletteStock v a c w) :=
  letI : QLinear (t.actor a c).op.C := (t.root a c).minusQ
  s.shines.redeems w

variable {w : Height}
variable {X Y : (t.root a c).armor.B.N} {f : (t.root a c).armor.B.Arr X Y}

lemma rel (hf : (t.medium v a c w).ok f) :
    s.readout.Rel w ((t.actor a c).op.W.coeff f w) (long ((s.film w).sp f)) :=
  spot_rel _ (s.shines.print hf)

lemma ker (hf : (t.paletteStock v a c w).paid f) :
    ((s.film w).sp f).ker =
      (s.film w).wash X (((t.root a c).armor.eye w).map f).ker := by
  apply (L.A.spread w (s.F X)).injective
  refine (spread_ker _).trans (Eq.trans ?_ (Spree.spread_tintWash _ _).symm)
  erw [spread_ker]
  exact (s.rel (Dye.pays.ok hf)).covers_iff_ker.mp (s.shines.covers hf)

variable {ι : Type} (family : ι → t.Probe v a c L) (w : Height) (pay : ℝ)

@[instance_reducible]
def book : Coat.Book ((t.root a c).armor.eye w) (t.medium v a c w)
    (t.clock a c w pay) (L.heart w) where
  Slot := ι
  film i := (family i).film w
  cut _ := L.A.scalar w pay
  follows i X := Spree.follows_tintWash ((family i).scalar w pay X)

theorem generates : (book family w pay).glass.Generates :=
  Coat.Book.generates _ (t.stock_full v a c w) (fun i => (family i).redeems w)

theorem cogenerates : (book family w pay).glass.Cogenerates := by
  intro X q
  obtain ⟨f,h,rfl⟩ := t.bright_ker v a c w X q
  exact ⟨_,⟨f,Dye.pays.ok h,fun _ => rfl⟩,fun i => (family i).ker h⟩

end Probe
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
