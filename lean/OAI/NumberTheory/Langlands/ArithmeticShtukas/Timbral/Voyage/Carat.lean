module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Voyage.Funded.Patina
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Voyage.Treasury

/-! Putting together wage economy. -/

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
open Mirror
variable {g : I → Gear} {X}

lemma seen (s : Shipment g X v.cap)
    (h : (s.crate (v.mine L).store U).Healthy)
    {a} (room : (s.crate (v.mine L).store U).Room a) :
    ∃ p : Nugget v.cap (Shipment.depth g),
      (∀ i, t.Visible v.x v.z v.A (fun i => (g i).c.pos) p i) ∧
      (s.crate (v.mine L).store U).Full a (s.coin p) := by
  classical
  obtain ⟨k,hk⟩ := h.exists_meet room
  erw [← s.coin_sup] at hk
  refine ⟨_,fun i => ?_,hk⟩
  dsimp only [Visible]
  induction (k i) using Finset.induction_on with
  | empty =>
    erw [Finset.sup_empty]
    exact Low.Door.on_bot ..
  | insert x _ _ ih =>
    erw [Finset.sup_insert]
    exact Low.Door.On.sup ((t.shed_on (v.x i) (v.word i) x _ (g i).c.pos).tau_push _) ih

variable {v} {r : ℝ}

lemma Funded.healthy [U.CI] (h : v.Funded r) (s : Shipment g X v.cap) :
    (s.crate (v.mine L).store U).Healthy :=
  Shed.Sky.healthy (fun i => (v.x i).pier L) h.sky (fun _ => t.shed_sound _) s

variable {P L}

lemma Funded.gold (h : v.Funded r) (o : v.Port P L)
    (profit : ∀ [U.CI] {H}, (∀ i, 0 < H i) →
      ∀ {z w g}, v.Wing P L z w g →
        (v.farm L w).Profit v.era (v.width H) L.O (L.width g v.A)) :
    ∃ x, v.tone L x ∧ t.Gold P L U v.f v.x v.z v.A x := by
  obtain ⟨x,tx,wide⟩ := o.pitch
  refine ⟨x,tx,?_⟩
  constructor
  · exact fun pos _ ha k => o.florin pos ha k
  · intro _ g X s
    have hv := h.healthy L s
    have l := Shipment.legit (v.mine L).store h.sky.valid hv.ordered
    refine s.to_mineral _ o.honest.sound o.honest.free l
      (s.gilt _ o.honest.sound wide hv ?_)
    have pos (i) : 0 < Shipment.depth g i := (g i).c.pos
    refine o.profit pos (fun wing => ?_)
    rw [tendsto_nhds_unique tx (v.color wing)]
    exact profit pos wing
  · intro _ g X s
    exact fun room => v.seen L s (h.healthy L s) room

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Voyage
