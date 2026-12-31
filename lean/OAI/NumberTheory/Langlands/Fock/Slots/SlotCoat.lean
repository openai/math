module

public import OAI.NumberTheory.Langlands.Fock.GridChassis
public import OAI.NumberTheory.Langlands.Fock.Strand
public import OAI.NumberTheory.Langlands.Fock.Slots.SlotOps
public import OAI.NumberTheory.Langlands.Fock.Wardrobe

/-! The wardrobe from sturdy strands; categorical part. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fock.Slots

open DG DG.Modal Strand

set_option backward.isDefEq.lazyProjDelta false

variable {Λ : Type} {A B : DGCat.{0}} {R : DG.Shape} {π : Enh B (R ⤇ A)}
    (f : Λ → Strand π) (L : Labels Λ)

@[instance_reducible]
def frame : FrameDG (fun u => room R A (Lane.slots u))
    (fun u i => room R B (Lane.others u i)) where
  prod p := spin R (f (L.tag p)).prod p.pass
  see h := castAt π (Lane.step h)
  act p := fun h => spin R (f (L.tag p)).act (p.active h)

@[instance_reducible]
def pattern (R : DG.Shape) : Pattern (fun u => plane R (Lane.slots u)) where
  split p := split R p.pass
  cocomm p := cocomm R p.pass
  coassoc p q r s := coassoc R p.pass q.pass r.pass s.pass

abbrev bottom (R : DG.Shape) (A : DGCat.{0}) (u : Grade) :=
  root R A (Lane.slots u)

theorem on_frame : Ornaments.OnBin (pattern R) (bottom R A) (mult f L) (frame f L).prod :=
  fun p => spins R (f (L.tag p)).prod p.pass

variable {i : ℕ}

@[instance_reducible]
def liftRay {u : Grade} (h : .inr i ∈ u) :
    LiftBeam ((frame f L).beam h) (plane R (Lane.others u i)) (Strand.ray π) where
  up := root R B _
  dn := marked R A (Lane.step h)
  extendsProj := casts π (Lane.step h)

def cells : (frame f L).Cells :=
  fun p => fun h =>
    Anchor.projectTwo (f (L.tag p)).cell
      (casts π (Lane.step h)) (casts π (Lane.step (p.right h)))
      (spins R (f (L.tag p)).act (p.active h))
      (spins_marked R (f (L.tag p)).prod (p.active h) p.pass
        (Lane.step h) (Lane.step (p.right h)))

theorem cells_lift {u v w} (p : PCut u v w) (h : .inr i ∈ v) :
    LiftRole (bottom R A u) (liftRay f L h) (liftRay f L (p.right h))
      (split R (p.active h)) (f (L.tag p)).role
      ((frame f L).role (cells f L) p h) where
  up := spins R (f (L.tag p)).act (p.active h)
  dn := spins_marked R (f (L.tag p)).prod (p.active h) p.pass (Lane.step h) (Lane.step (p.right h))
  see :=
    Anchor.liftTwo_projectTwo (f (L.tag p)).cell
      (casts π (Lane.step h)) (casts π (Lane.step (p.right h)))
      (spins R (f (L.tag p)).act (p.active h))
      (spins_marked R (f (L.tag p)).prod (p.active h) p.pass
        (Lane.step h) (Lane.step (p.right h)))

theorem lifts {o : Ornaments (mult f L)} {t : Ornaments (frame f L).prod}
    (e : Ornaments.Extends (pattern R) (bottom R A) o t)
    {u v w uv vw uvw} (p : PCut u v uv) (q : PCut uv w uvw)
    (r : PCut v w vw) (s : PCut u vw uvw) (h : .inr i ∈ w) :
    LiftStage
      (bottom R A u) (bottom R A v) (liftRay f L h)
      (bottom R A uv) (liftRay f L (r.right h)) (liftRay f L (q.right h))
      (split R p.pass) (split R (q.active h)) (split R (r.active h))
      (split R (s.active (r.right h)))
      (sceneAt f L o p q r s) ((frame f L).stage t (cells f L) p q r s h) where
  p := spins R (f (L.tag p)).prod p.pass
  q := cells_lift f L q h
  r := cells_lift f L r h
  s := cells_lift f L s (r.right h)
  assoc :=
    assoc_marked R (p := p.pass) (q := q.pass) (e.ass p q r s)
      (q.active h) (Lane.step h) (Lane.step (q.right h))

variable [Stable A] [Stable B]

theorem frame_good (h : Sturdy f L) : (frame f L).chassis.Good := by
  obtain ⟨o, firm, passes⟩ := h
  obtain ⟨t,e⟩ := Ornaments.extend _ _ o (on_frame f L)
  refine FrameDG.good (frame f L) t (cells f L) (firm e) ?_
  intro _ _ _ _ _ _ p q r s i h
  obtain ⟨_,g⟩ := passes p q r s
  exact (lifts f L e p q r s h).solved g (coassoc R p.pass (q.active h)
    (r.active h) (s.active (r.right h)))

open Wardrobe (ring)

@[instance_reducible]
def coil (R : DG.Shape) (g : Bia A B B) : Bin (ring (room R A)) (ring (room R B)) :=
  fun p => (spin R g p).biaf

theorem coil_base (R : DG.Shape) (g : Bia A B B) : origin (coil R g) = g.biaf :=
  congrArg Bia.biaf (spin_base R g)

@[instance_reducible]
def coat : Wardrobe Λ (ring (room R A)) (ring (room R B)) where
  showAt a := (castAt π a).af
  prod l := coil R (f l).prod
  act l := coil R (f l).act

theorem coat_good (h : Sturdy f L) : ((coat f).chassis L).Good :=
  frame_good f L h

theorem coat_base : (coat f).base = fun l => (f l).act.biaf :=
  funext fun _ => coil_base ..

end OAI.NumberTheory.Langlands.Fock.Slots
