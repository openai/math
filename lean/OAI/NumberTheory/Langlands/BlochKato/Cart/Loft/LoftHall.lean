module

public import OAI.NumberTheory.Langlands.BlochKato.Cart.Loft.Venue
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneRel
import OAI.NumberTheory.Langlands.Mark.Register
import OAI.NumberTheory.Langlands.Mark.Exists

/-!
# Venue evaluation and thermal states
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato


open Section ArithmeticIntersections.Packet Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]


namespace Cart.Loft

variable {C : Cart F} {R : Scope F.Generic F.Model} {P : R.Pool}
  (h : C.Loft R P)

variable {A A' : Lab finiteKit}

abbrev localGeo : Geo finiteKit := h.venue.stab

def hall (p : Place A) (y : State h.localGeo A) := h.val (h.venue.eval p y)

def j : Interaction C.X h.localGeo where
  val {A} x y := Classical.epsilon fun r => ∀ p : Place A, R.J (C.draw p x) (h.hall p y) = r

def site : C.Site R where
  H := h.localGeo
  J := h.j
  hall := h.hall

theorem hall_mem (p : Place A) (y) : h.hall p y ∈ P.set := h.mem_val _

variable [Scope.RoomAPI] [Scope.SunAPI] [Fam.SweepAPI] [StabilizeAPI]

theorem hall_dist (p : Place A) (y z) :
    dist (h.hall p y) (h.hall p z) = dist y z :=
  (h.dist_eq _ _).symm.trans (h.stab.dist_eval p y z)

theorem hall_iso (p : Place A) : Isometry (h.hall p) :=
  Isometry.of_dist_eq (h.hall_dist p)

theorem hall_on (p : Place A) (y) : On p.wires (h.hall p y) :=
  h.on.mp (h.stab.on p y)

theorem hall_zero (p : Place A) : h.hall p 0 = 0 := by
  rw [hall,h.stab.zero,h.val_zero]

theorem hall_anchor (p : Place A) (a) :
    h.hall p (anchor _ _ a) = C.bar R p.wires a := by
  rw [hall,h.stab.anchor,h.vl p.isReg]

theorem hall_sends {p q : Place A} {c} (e : p.Sends q c) (y) :
    c • h.hall p y = h.hall q y := by
  rw [hall, hall, ← h.val_gate, h.stab.sends e]

theorem hall_push (p : Place A') (g : Gate A A') (y) :
    h.hall p (push g y) = h.hall (p.trans g.toEquiv.symm) y := by
  rw [hall,hall,h.stab.push]

theorem hall_tens (p : Place A) (q : Place A') (d) (x y) :
    h.hall (p.prod q d) (x ⊗ₑ y) = P.tensor (h.hall p x) (h.hall q y) := by
  rw [hall,h.stab.tens,h.vt (h.stab.on p x) (h.stab.on q y) d]
  rfl

theorem hall_surj (p : Place A) {u} (hu : u ∈ P.set) (i : Holds p.wires u)
    (l : C.Level R p.wires u) : ∃ y, h.hall p y = u := by
  obtain ⟨y,e⟩ := h.stab.surj A p ⟨u,hu⟩ (h.holds.mpr i) ((h.parallel p.isReg).mpr l)
  exact ⟨y,congrArg h.val e⟩

theorem value (p : Place A) (x y) : h.j x y = R.J (C.draw p x) (h.hall p y) := by
  have w : ∃ r, ∀ q : Place A, R.J (C.draw q x) (h.hall q y) = r := by
    refine ⟨R.J (C.draw p x) (h.hall p y), fun q => ?_⟩
    obtain ⟨c,e⟩ := p.exists_sends q
    rw [← h.hall_sends e, ← h.cart.draw_sends e, h.beam.gate.J]
  exact (Classical.epsilon_spec w p).symm

theorem hall_tone (p : Place A) (t : Tone A) :
    h.hall p (t.state _) = R.sun (C.draw p (t.state _)) := by
  let Q (A : Lab finiteKit) x y := ∀ p : Place A,
    Fueled P (C.draw p x) ∧ h.hall p y = R.sun (C.draw p x)
  refine (Tone.state_rel Q ?_ ?_ ?_ t p).2
  · intro _ _ q
    rw [h.hall_anchor, h.cart.draw_anchor]
    exact ⟨h.fuel_line q.isReg _,rfl⟩
  · intro _ _ _ _ _ i _
    rw [h.hall_push,h.cart.draw_push]
    exact i _
  · intro A A' x y x' y' i k v
    obtain ⟨q⟩ : Nonempty (Place A') := inferInstance
    obtain ⟨p,d⟩ := Place.exists_disjoint A q.isReg.local'
    obtain ⟨c,e⟩ := (p.prod q d).exists_sends v
    have g := apart_of_on (h.cart.draw_on p x) (h.cart.draw_on q x') d
    rw [← h.cart.draw_sends e, ← h.hall_sends e, h.cart.draw_tens, h.hall_tens]
    refine ⟨h.fuel_gate c (h.fuel_add (i p).1 (k q).1 g), ?_⟩
    rw [h.beam.gate.sun,(i p).2,(k q).2,h.sun_add (i p).1 (k q).1 g]

theorem realizes : h.site.Realizes where
  value p x y := (h.value p x y).symm
  dist := h.hall_dist
  zero := h.hall_zero
  on := h.hall_on
  level p y := (h.parallel p.isReg).mp (h.stab.parallel p y)
  rank p y := h.rank (h.hall_mem p y)
  tone := h.hall_tone
  sends := h.hall_sends
  push := h.hall_push

end Cart.Loft

end OAI.NumberTheory.Langlands.BlochKato
