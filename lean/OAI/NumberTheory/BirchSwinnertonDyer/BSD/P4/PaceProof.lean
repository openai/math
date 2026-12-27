module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Endpoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gust
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LitWidth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ratio

/-!
# Pace: the estimates

Take a Fleet with varying Design, lanes of index n,
puncture sets basic in v. Inside the archive we have

* Lane width via Basin density → Lithe → lit slender.
  In particular on fixed short and long endpoints this gives
  exponential decay up to polynomial factors, since v can be
  logarithmic in n.
* Neutral-delay prices for both endpoint coordinate directions
  and coefficient maps on the lane via the calm price rule.
* PM-twisted Pond estimates via static steps and Wind.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory P2 Log Wide OpenPort _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol Rope

variable {I : Type} {u v : I → ℝ}
    {S : I → Finset Nat.Primes}

lemma Calm.Good.flash {R : Realization} {X Y : I → Calm R} {f : ∀ i, X i ⟶ Y i}
    {c} (h : Good u f c)
    (hx : Glow u v (fun i => (X i).toShore.sea 0))
    (hy : Glow u v (fun i => (Y i).toShore.sea 0))
    (mc : PoleCtrl v c) (ms : SmallSet Place.sizeR u (fun i => opens (S i))) :
    Ticks u v 0 0 (fun i => (flashMap (S i) (f i)).mat) :=
  (h.runsY hx hy mc ms (.zero _) (.zero _) (fun _ => arch_mem_opens _)).pmformal

variable {B : Basin} {D : I → Design} {n : I → ℤ}

namespace LaneRig

variable (h : LaneRig u v D n) (B) (Y : Primary)
include h

lemma spurGlow (x : ∀ i, Center (n i)) :
    Glow u v (fun i => (B.spur (D i) Y 0 (x i)).toShore.sea 0) :=
  Shore.Tame.glow (h.tier.spur_tame B Y x) (h.tier.spur_width B Y x) h.slow (.const ..)

lemma hubGlow :
    Glow u v (fun i => (B.hub (D i) Y (n i)).toShore.sea 0) :=
  Shore.Tame.glow (h.hub_tame B Y) (h.hub_width B Y) h.slow (.const ..)

variable (ms : BasicSet Place.sizeR v (fun i => opens (S i)))
include ms

lemma giveTicks (x : ∀ i, Center (n i)) :
    Ticks u v 0 0 (fun i => (flashMap (S i) (B.give (D i) Y (x i))).mat) :=
  (h.give B Y x).flash (h.spurGlow B Y x) (h.hubGlow B Y) (.zero _) (ms.small h.slow)

lemma takeTicks (x : ∀ i, Center (n i)) :
    Ticks u v 0 0 (fun i => (flashMap (S i) (B.take (D i) Y (x i))).mat) :=
  (h.take B Y x).flash (h.hubGlow B Y) (h.spurGlow B Y x) (h.bill _) (ms.small h.slow)

lemma coeffTicks {Y Z : Primary} (f : Y ⟶ Z) :
    Ticks u v 0 0 (fun i => (flashMap (S i) (B.hubCoeff (D i) f (n i))).mat) :=
  (h.hubCoeff B f).flash (h.hubGlow B Y) (h.hubGlow B Z) (.zero _) (ms.small h.slow)

lemma slenderFlash :
    Slender Ban.rank v (fun i => n i)
      (fun i => (flash (S i) (B.hub (D i) Y (n i))).seq.base) :=
  Lithe.lightY (A := fun i => (B.hub (D i) Y (n i)).toShore.sea 0)
    (h.lithe B Y (.const _ 0)) ms.card (.zero _) (fun _ => arch_mem_opens _)

end LaneRig


namespace OpenPort.Cove.Control

variable {c : I → Cove B}

lemma sails_pmL (hc : Cove.Control v c) (s : Sounder u v)
    (Y : Primary) {p : I → Place ℚ} (hp : ExpLin v (fun i => (p i).sizeR)) :
    Pond.Sails (pmSys _) u v (fun i => (c i).pmL Y (p i)) :=
  (hc.blowsL s Y hp).twist s.slow (hc.staticSailsL s Y hp)

lemma sails_pmY (hc : Cove.Control v c) (s : Sounder u v)
    {Y : Primary} (y : ∀ i, Entry (c i).S Y) :
    Pond.Sails (pmSys _) u v (fun i => (c i).pmY ⟨Y,y i⟩) :=
  (hc.blowsY s y).twist s.slow (hc.staticSailsY s y)

end OpenPort.Cove.Control


namespace OpenPort.Fleet.Control

variable {F : I → Fleet B} {Y Z : Primary} (h : Fleet.Control v F)
    (s : Sounder u v) (hn : Poly u (fun i => n i))
    (y : ∀ i, Entry (F i).S Y)
include h s hn

lemma rigging : LaneRig u v (fun i => (F i).d) n := ⟨s,h.design,hn⟩

lemma lane_slender :
    Slender Ban.rank v (fun i => n i) (fun i => ((F i).lane ⟨Y,y i⟩ (n i)).seq.base) :=
  (h.rigging s hn).slenderFlash B Y h.cove.places

lemma coeff_ticks (z : ∀ i, Entry (F i).S Z) (f : Y ⟶ Z) :
    Ticks u v 0 0 (fun i =>
      ((F i).laneCoeff (U := ⟨Y,y i⟩) (V := ⟨Z,z i⟩) ⟨f⟩ (n i)).mat) :=
  (h.rigging s hn).coeffTicks B h.cove.places f

lemma endpoints : Lines.Crew u v n (fun i => (F i).lines ⟨Y,y i⟩) :=
  let k := h.rigging s hn
  let ms := h.cove.places
  { format := (k.hubGlow B Y).formatY (ms.small s.slow) (.zero _) (fun _ => arch_mem_opens _)
    forward := fun t => (k.comp t).giveTicks B Y (ms.comp t)
    backward := fun t => (k.comp t).takeTicks B Y (ms.comp t) }

end OpenPort.Fleet.Control

lemma OpenPort.flash_single (S : Finset Nat.Primes)
    {R : P2.Realization} {X Y : Calm R} (f : X ⟶ Y) :
    Ticks 0 0 0 0 (fun _ : Unit => (flashMap S f).mat) := by
  have glow (Z : Calm R) : Glow 0 0 (fun _ : Unit => Z.toShore.sea 0) :=
    ⟨.refl _,Z.tame.frame (.const ..),.const ..,.const ..⟩
  obtain ⟨a,h⟩ := f.exists_still
  exact Calm.Good.flash (c := fun _ => a) h (glow X) (glow Y) (.const ..) (.const ..)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
