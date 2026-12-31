module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Voyage.Port
public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Mine.MineWins

/-! Season for Epic fees. -/

@[expose] public section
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

abbrev brass (H : I → ℝ) (a : L.O.Fee) (R : ℝ) : t.Season l y U where
  base i := {
    v := v.env i
    Z := v.A.slots
    w := v.word i
    n := 0
    moor := True
    H := H i
    R := R
    spot p := a (L.loc (p.pose (v.env i).center))
    fee m b := a (Host.pier L (v.env i,m) b)
  }
  P := v.cap.mass
  D := v.cap.unit

abbrev mMine (m : I → Cabin) := t.ore L (v.fx m) v.z v.A

lemma brass_lineup (H a R) (m : I → Cabin) :
    (v.brass L H a R).lineup m = (v.mMine L m).bids H a := by
  funext i n
  ext
  constructor
  · rintro ⟨x,⟨hx,k⟩,rfl⟩
    exact ⟨x,⟨hx,k trivial⟩,rfl⟩
  · rintro ⟨x,⟨hx,k⟩,rfl⟩
    exact ⟨x,⟨hx,fun _ => k⟩,rfl⟩

variable {P L} {H : I → ℝ} {a : L.O.Fee}

lemma Port.brass_fair {v : t.Voyage l y U} {L : Legend l y v.A.slots σ} {a} (o : v.Port P L)
    (pos : ∀ i, 0 < H i) (ha : L.O.Valid a) (adm : Admits U H a) :
    ∃ R, (v.brass L H a R).Fair := by
  obtain ⟨lo,c,hc,bd,ae⟩ := adm
  have hp : 0 < c+1 := by linarith
  refine ⟨c+1,fun n δ hd => ⟨δ/(c+1),div_pos hd hp,?_⟩⟩
  filter_upwards [ae,v.glitters n (div_pos hd hp)] with i h g
  exact {
    glitter := g
    h := v.valid
    pos := pos i
    cap := hp
    nonneg := (div_pos hd hp).le
    bound _ := ⟨lo _, (bd _).trans (le_min h (le_add_of_nonneg_right one_pos.le))⟩
    due m b := (v.env i).pier_tendsto L.O L.loc m.V o.honest.tucked b ha.mem
    slack := hd
    mass := v.cap.mass_pos i
    unit := v.cap.unit_pos i
    cost := by
      change (c+1) * (δ/(c+1)*_) ≤ δ*v.cap.mass i
      rw [← mul_assoc,mul_div_cancel₀ _ hp.ne',Shed.cap_mass]
  }

lemma brass_raw {R} (fair : (v.brass L H a R).Fair) (ha : L.O.Valid a)
    {z w g} (wing : v.Wing P L z w g) :
    Like v.era ((v.brass L H a R).raw v.core z)
      ((v.farm L w).bids (v.width H) a) := by
  intro n
  obtain ⟨_,_,h⟩ := fair n 1 one_pos
  filter_upwards [v.fst.tendsto.eventually h,wing.stays,wing.anchor] with j hj g k
  have eq := hj.toOK.raw_eq (z := (v.env j.1).inc (z j)) (w := w j) (u := fun p => a (L.loc p))
    (fun s hs => g s (v.live.slots hs))
    (fun p x hp => k p x hp a ha.mem)
  refine eq.trans ?_
  ext
  constructor
  · rintro ⟨x,⟨hx,m⟩,rfl⟩
    exact ⟨x,⟨hx,m trivial⟩,rfl⟩
  · rintro ⟨x,⟨hx,m⟩,rfl⟩
    exact ⟨x,⟨hx,fun _ => m⟩,rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Voyage
