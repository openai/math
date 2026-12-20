module

public import OAI.NumberTheory.HeckeWeil.Flats.Press.Geo.Refresh

/-! # Verify refresh routing -/

set_option autoImplicit false

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.HeckeWeil.Flats.Press.Geo

open scoped Classical
open Finset Filter
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

namespace Refresh

variable (a : Batch)
variable {k : ℕ} {D B Y : Type}
  [Fintype D] [Fintype B] [Fintype Y] [AddCommGroup Y]
variable (f : Fabric D B (Y × Vec k)) (good : f.Good) (room : Room a D)

local notation "pat" => pattern a f

def slot b p (i : Vec k) := spot a (schedule a f b) (some p) i

def target b (pin : Port D × Vec k) :=
  (some pin.1, slot a f (nb f b (some pin.1)) (rev pin.1) (off f b pin.1 + pin.2))

include good room

/-- Bundle match across cable: sizes agree, and translation maps packets to packets. -/
lemma same_bundle b p q i j (h : slot a f b p i = slot a f b q j) :
    target a f b (p, i) = target a f b (q, j) := by
  obtain ⟨heq, hj⟩ := (spot_eq a (schedule_ok a f room b) _ _ _ _).mp h
  obtain rfl : p = q := Option.some.inj heq
  refine Prod.ext rfl ((spot_eq a (schedule_ok a f room _) _ _ _ _).mpr ⟨rfl, ?_⟩)
  change top ((schedule a f _).u (back (some p))) (off f b p + i) =
    top ((schedule a f _).u (back (some p))) (off f b p + j)
  rw [u_back a f good, top_add, top_add, hj]

lemma slot_direction b p i j :
    direction a f b (slot a f b p i) (.inl j) = target a f b (p, i) := by
  have h : ∃ pin, wired a (near a f b none) (slot a f b p i) pin := ⟨(p, i), rfl⟩
  rw [direction, step, link, dite_eq_left h]
  exact same_bundle a f good room b h.choose.1 p h.choose.2 i h.choose_spec

/-- Cell for exit. -/
def atSlot (z : B × Y × Vec k) (p : Port D) : Cell (shape a D k) B Y :=
  ((z.1, slot a f z.1 p z.2.2), z.2.1)

/-- Connector sends cell to partner cell. -/
lemma goes z p j t m :
    ((pat).plan m).graph.send (.inl j, t) (atSlot a f z p) =
      atSlot a f (f.graph.send p z) (rev p) := by
  rw [atSlot, sent, slot_direction a f good room]
  rfl

lemma graph_good m : ((pat).plan m).graph.Good := by
  rintro ⟨j | j, t⟩ ⟨⟨b, x⟩, y⟩
  · rw [rev]
    by_cases h : ∃ pin, wired a (near a f b none) x pin
    · obtain ⟨⟨p, i⟩, hx⟩ := h
      change slot a f b p i = x at hx
      subst x
      change ((pat).plan m).graph.send _ (((pat).plan m).graph.send _ (atSlot a f (b, y, i) p)) =
        atSlot a f (b, y, i) p
      rw [goes a f good room, goes a f good room, good.1, rev_rev]
    have fixed (t) : ((pat).plan m).graph.send (.inl j, t) ((b, x), y) = ((b, x), y) := by
      rw [sent, direction, step, link, dite_eq_right h]
      simp [nb, offset]
    rw [fixed, fixed]
  · rw [rev, send_mesh, send_mesh]
    exact congrArg (fun s => ((b, x.1, s), y)) (a.mesh.back j x.2)

omit good room

def host (z : Box (shape a D k) B Y) (s : Fin a.M) : Cell (shape a D k) B Y :=
  ((z.1.1, z.1.2, s), z.2)

lemma bij m : Function.Bijective ((pat).plan m).pullNode := by
  exact (Equiv.mk ((pat).plan m).pullNode
    (fun z => (host a z.1 z.2, ()))
    (by rintro ⟨⟨⟨_, _⟩, _⟩, ⟨⟩⟩; rw [pull]; rfl)
    (by rintro ⟨⟨⟨_, _⟩, _⟩, _⟩; simp only [host, pull])).bijective

/-- Source decoding by tag. -/
def decode (x : At (shape a D k) (Dir a) B Y) :
    ((B × Y × Vec k) × D) ⊕ (Box (shape a D k) B Y × Edge a) :=
  Sum.elim
    (fun t => Sum.inl ((x.1.1.1, x.1.2, t.2), t.1))
    (fun e => Sum.inr (((x.1.1.1, x.1.1.2.1), x.1.2), e))
    x.2.2

lemma inject m : Function.Injective ((pat).srcBoth m (host a)) :=
  Function.LeftInverse.injective (g := decode a) (by rintro (_ | _) <;> rfl)

include good room

lemma valid : (pat).Valid f.graph where
  partition := active_iff a f
  graph := graph_good a f good room
  bij := bij a f
  hosted m := by
    refine ⟨host a, ?_, ?_, ?_, inject a f m⟩
    · rintro ⟨⟨⟨_, _⟩, _⟩, ⟨⟩⟩
      rw [pull]
      rfl
    · intro z d
      refine Prod.ext (goes a f good room z (d, false) 0 false m).symm
        (Prod.ext rfl ?_)
      let z' := f.graph.send (d, false) z
      change (Sum.inl (d, (f.graph.send (rev (d, false)) z').2.2) : _ ⊕ Edge a)
        = Sum.inl (d, z.2.2)
      unfold z'
      rw [good.1]
    · intro z e
      exact Prod.ext (send_mesh a f m e.1 false z.1.1 (z.1.2, e.2) z.2).symm rfl

end OAI.NumberTheory.HeckeWeil.Flats.Press.Geo.Refresh
