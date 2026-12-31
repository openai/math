module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.String
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Chord.Retune

/-!
# Changing the zero decoder

In Unit modifications the zero decoder can differ from the
ordinary-column identification by a Light action. Since this
commutes with all legs and is bijective (because both identifications
are), the leg tests are insensitive to this change.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal Classical
open TP
open Studio Scale
open scoped DC
open Twist
open Local Fabric

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

open ENV

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]

open Gazette Function
variable {s : Theater K p} {k x z : ℕ}

theorem cap_guard {R : Type} [Ring R] {F : Fabric R (Paint K)}
    {L : Set (Paint K)} {e e' : ℝ →+o Paint K} (h : F.CoTimer e e' L) :
    F.CapGuard e' [e] L := by
  intro t ht
  obtain ⟨a,ha,g⟩ := h t ht
  exact ⟨a,ha,Covers.singleton g⟩

abbrev Reachable (s : Theater K p) (y m x L d) :=
  (s.g.W.F m).CapSeen (timer p (tack K y)) (caps K p x) L d

theorem here (s : Theater K p) (x m L d) : Reachable s x m x L d :=
  (s.g.W.F m).capSeen_of_mem (List.mem_cons.mpr (.inl rfl))

abbrev actor (g : s.Light) (y) {m x L d} (h : Reachable s y m x L d) (a : Light p) :=
  ((g.lit m y).capAct h a).cycles 0

theorem commute (g : s.Light) {m x L d y z}
    (h : Reachable s y m x L d) (k : Reachable s z m x L d) (a b : Light p) :
    Commute (actor g y h a) (actor g z k b) :=
  (Lit.Comm.cap ((g.clock m).comm y z) h k a b).map (DC.End.cyclesRing _ 0)


/-- Range-of-B test after applying A, on two identifications of the
variable. -/
theorem change_echo {R V U : Type} [Ring R] [AddCommGroup V] [Module R V]
    {A B D : Module.End R V} (ac : Commute A D) (bc : Commute B D)
    {x y : U → V} (hx : Bijective x) (hy : Bijective y) (h : ∀ u, D (x u) = y u) (u) :
    A (x u) ∈ B.range ↔ A (y u) ∈ B.range := by
  have square v : A (D v) = D (A v) := DFunLike.congr_fun ac.eq v
  have square' v : B (D v) = D (B v) := DFunLike.congr_fun bc.eq v
  have inj : Injective D := by
    intro a b hab
    obtain ⟨_,rfl⟩ := hx.2 a
    obtain ⟨_,rfl⟩ := hx.2 b
    rw [h,h] at hab
    rw [hy.1 hab]
  rw [←h,square]
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨D v,by rw [square',hv]⟩
  · rintro ⟨v,hv⟩
    obtain ⟨t,rfl⟩ := hy.2 v
    exact ⟨x t,inj (by rw [←square',h,hv])⟩

namespace Band
variable {S : Shader p Unit} (b : Band s S)

abbrev white (y m) {x L} (hy : Guard s y m x L) (d) :=
  (b.lens y 0 0 m hy d).comp (b.light y m x L d)

/-- On the zero patch, ordinary nominal column identification and
decoded Light differ by a Light action. -/
def Steep (g : s.Light) : Prop :=
  ∀ y m x L (hy : Guard s y m x L) d (h : Reachable s y m x L d),
    let W := b.white y m hy d
    let C := col s x m L d
    ∃ a, (∀ u, actor g y h a (W u) = C u) ∨ (∀ u, actor g y h a (C u) = W u)

namespace Plays
variable {b} {ρ : AbsGal ℚ →* Matrix Unit Unit ℤ_[p]} {g : s.Light}
    (hb : b.Plays ρ)
include hb

/-- Joint leg test on the decoded zero patch is the nominal joint
leg test. -/
theorem whiten (hs : b.Steep g)
    (y m x L) (hy : Guard s y m x L)
    (hf : ((b.staff.patch y 0 0).F m).CapGuard (timer p (tack K y)) (caps K p x) L)
    (d) (h : Reachable s y m x L d)
    (t : Light p) (r : ℝ) (k : ℕ) (u) :
    Striated g k x m L d r (actor g y h t (b.white y m hy d u))
      ↔ Striated g k x m L d r (actor g y h t (col s x m L d u)) := by
  obtain ⟨a,ha⟩ := hs y m x L hy d h
  have bw : Bijective (b.white y m hy d) :=
    (hb.lens_bij _ _ _ _ _ hf d).comp (hb.light_bij ..)
  have ac := commute g h h t a
  have bc := commute g (here s x m L d) h (leg p 0 r ^ k) a
  rcases ha with h'|h'
  · exact change_echo ac bc bw (col_bij ..) h' u
  · exact (change_echo ac bc (col_bij ..) bw h' u).symm

theorem wax (hs : b.Steep g) (x m L d r k u) :
    Striated g k x m L d r (b.white x m (Fabric.capGuard_one _ _ L) d u)
      ↔ Striated g k x m L d r (col s x m L d u) := by
  have w := hb.whiten hs x m x L (Fabric.capGuard_one _ _ L)
    (Fabric.capGuard_one _ _ L) d (here s x m L d) 1 r k u
  unfold actor at w
  rw [map_one] at w
  exact w

end Plays
end Band

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
