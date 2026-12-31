module

public import OAI.NumberTheory.Langlands.DG.TouchLift

/-!
# A lifting problem

Two objects upstairs, arrows downstairs out of them. The arrows form
an invertible cospan. We ask to connect the objects upstairs by an
isomorphism making the triangle commute downstairs.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.DG
open CategoryTheory

structure LiftPair (B D : DGCat.{0}) where
  x : B.Obj
  y : B.Obj
  l : Cord D
  r : Cord D

namespace LiftPair

variable {B D B' D' : DGCat.{0}}
    (p : LiftPair B D) (π : Enh B D)

def Ready : Prop :=
  ∃ t, p.l.Links (π.ob p.x) t ∧ p.r.Links (π.ob p.y) t

def Connects : Prop :=
  ∃ z : Cord B, z.Links p.x p.y ∧ π.route z ≫ₛ p.r = p.l

def send (f : Strict B B') (g : Strict D D') : LiftPair B' D' :=
  ⟨f.obj p.x, f.obj p.y, g.wire p.l, g.wire p.r⟩

theorem send_eq (x y : B.Obj) (l r : Cord D) (f : Strict B B') (g : Strict D D') :
    send ⟨x,y,l,r⟩ f g = ⟨f.obj x, f.obj y, g.wire l, g.wire r⟩ := rfl

variable {p π}

theorem Connects.send (h : p.Connects π) (ready : p.Ready π)
    {f : Strict B B'} {g : Strict D D'} {π' : Enh B' D'}
    (comm : ∀ z, g.wire (π.route z) = π'.route (f.wire z)) :
    (p.send f g).Connects π' := by
  obtain ⟨z,l,c⟩ := h
  obtain ⟨_,_,r⟩ := ready
  refine ⟨_, l.wire f, ?_⟩
  change π'.route (f.wire z) ≫ₛ g.wire p.r = g.wire p.l
  rw [← comm, ← g.wire_seq _ _ ((l.route π).align r), c]

section
open Anchor
variable {K : Shape}

/-- Sufficient rigidity hypotheses to lift on touchstones. -/
structure ControlAt (t : Touch K) (π : Enh B D) (x y : Diag K B) : Prop where
  rigid : t.Rigid x y
  detect : t.Detect (π.comp x) (π.comp y)
  faithful (i j) : π.Injects (x.ob (t.v i)) (y.ob (t.v j))

theorem of_touch {p : LiftPair (K ⤇ B) (K ⤇ D)}
    {π' : Enh (K ⤇ B) (K ⤇ D)}
    (ext : Unary (std K B) (std K D) π π')
    (ready : p.Ready π') {t : Touch K} (h : ControlAt t π p.x p.y)
    (at_tip : ∀ i, (p.send (vert B (t.v i)) (vert D (t.v i))).Connects π) :
    p.Connects π' := by
  obtain ⟨_,l,r⟩ := ready
  obtain ⟨z,k,c⟩ := r.factor l
  obtain ⟨u,j,e⟩ := h.rigid.lift h.detect h.faithful ext k (by
    intro i
    obtain ⟨x,a,d⟩ := at_tip i
    have s : (π.route x).tgt = (π'.ob p.y).ob (t.v i) := by
      rw [ext.post]
      exact (a.route π).tgt
    refine ⟨x, a, (r.tip (t.v i)).cancel_right s (k.tip _).tgt ?_⟩
    rw [← Cord.tip_seq z _ (k.align r), c]
    exact d)
  exact ⟨u,j,by rw [e,c]⟩

end

/-- Whisker into the image. -/
theorem whisker [π.h.ReflectsIsomorphisms]
    {t} (l : p.l.Links (π.ob p.x) t) (r : p.r.Links (π.ob p.y) t)
    {x y : B.Obj} {a : Cord B} {c : Cord D} {b : Cord B}
    (ha : a.Links x p.x) (hc : c.Links t (π.ob y)) (hb : b.Links p.y y)
    (eq : π.route b = p.r ≫ₛ c)
    (u : Cord B) (s : u.src = x) (g : u.tgt = y)
    (eu : π.route u = π.route a ≫ₛ p.l ≫ₛ c) :
    p.Connects π := by
  have hu : u.Links x y := by
    refine ⟨s,g,?_⟩
    have h : (π.route u).Invertible := by
      rw [eu]; exact ((ha.route π).seq (l.seq hc)).inv
    have : IsIso (π.h.map u.hom) := h
    exact isIso_of_reflects_iso u.hom π.h
  obtain ⟨z,k,h⟩ := hb.factor (ha.back_links.seq hu)
  have e : a ≫ₛ z ≫ₛ b = u := by
    rw [h, ← Cord.seq_assoc, ha.seq_back, hu.id_seq]
  refine ⟨z,k, hc.cancel_right r.tgt l.tgt ?_⟩
  rw [Cord.seq_assoc, ← eq]
  refine (ha.route π).cancel_left (k.route π).src l.src ?_
  rw [← π.route_seq z b (k.align hb),
    ← π.route_seq _ _ (ha.align (k.seq hb)), e, eu]

end LiftPair
end OAI.NumberTheory.Langlands.DG
