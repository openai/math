module
public import OAI.Geometry.PlaneColoring.Band.Air.Rules

/-!
# Routing the search for flight and sight witnesses

Auxiliary rules for more efficient certificate generation. They aid
reverse lookup: given a bow, which squares could support it? Given a
sight, how do possible corner pairs relate to the two-frame relationship
in that sight?
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Band.Air
open Book Pipes

variable {H : Cover} {s : Score H} {d : Tree}

def Spin (t : Ty) (g : GI) : Prop :=
  t.crown ∧ g.stab t

def Station (A : Atlas) (s : Score H) (z : SqId) (u : Ix) : Prop :=
  Square.Any A s z ∧ eligible (A.square z) u

theorem spin_info (t g) : Spin t g → t.crown ∧ g.stab t := id

theorem station_info (A : Atlas) (s : Score H) (z u) :
    Station A s z u → Square.Any A s z ∧ eligible (A.square z) u := id

/-- Frame heading from transformed near corner to untransformed opposite corner. -/
def tilt (z : Square) (u : Ix) (g : GI) : GI :=
  (across z u (opp u)).comp g.inv

/-- Frame relationship: l as h, but up to a stabilizer on the far end. -/
def Deflect (t : Ty) (h l f : GI) : Prop :=
  Spin t f ∧ h.valid ∧ l = f.inv.comp h

theorem deflect_info (t h l f) :
    Deflect t h l f → Spin t f ∧ h.valid ∧ l = f.inv.comp h := id

variable (A : Atlas)

/-- Some conditions on a sight witness that are independent of the node
contexts. Record the tilt so we can index modulo the far stabilizer. -/
def SightRow (s : Score H) (a b : Ty) (k : Span) (l : GI)
    (z : SqId) (u : Ix) (g : GI) : Prop :=
  Station A s z u ∧ face (A.square z) u ∧
    Spin a g ∧
    a = ((A.square z).corner u).ty ∧
    b = ((A.square z).corner (opp u)).ty ∧
    k = radius ((A.square z).gap u) ∧ l = tilt (A.square z) u g

theorem sightRow_info (s : Score H) (a b k l z u g) :
    SightRow A s a b k l z u g →
    Station A s z u ∧ face (A.square z) u ∧
    Spin a g ∧
    a = ((A.square z).corner u).ty ∧
    b = ((A.square z).corner (opp u)).ty ∧
    k = radius ((A.square z).gap u) ∧ l = tilt (A.square z) u g := id

variable [d.Good]
variable (p : PreferredFrames d s) (c : CanonicalCosets)

/-- Sight row supported at its near endpoint. -/
def Aim (e : Epoch) (i : Ctx) (a b : Ty) (k : Span) (l : GI)
    (z : SqId) (u : Ix) (g : GI) : Prop :=
  SightRow A s a b k l z u g ∧ Post A p c e i z u g

theorem aim_info (e i a b k l z u g) :
    Aim A p c e i a b k l z u g →
    SightRow A s a b k l z u g ∧ Post A p c e i z u g := id

theorem post_reach (e i z u g) :
    Post A p c e i z u g →
    p.node.Pair i (here (A.square z) u g).p (here (A.square z) u g).d
      (here (A.square z) u g).q ∧ Square.One A p c e z u (canon d c ⟨i,g⟩) :=
  fun h => h.2.2.2

private theorem post_base {e i z u g}
    (h : Post A p c e i z u g) :
    Station A s z u ∧ Spin (d.ty i) g := by
  rcases h with ⟨he,ht,hg,-,ho⟩
  refine ⟨⟨Square.one_any A p c _ _ _ _ ho, he⟩, ?_, hg⟩
  rw [ht]
  simp only [eligible, crowned, Bool.and_eq_true] at he
  exact he.1.1.2

variable [Sound] [Census s]
open Sound

theorem post_course (e i z u g) :
    Post A p c e i z u g →
    ∃ b : Bool, Station A s z u ∧ Spin (d.ty i) g ∧
      (A.square z).pair u = (if b then here (A.square z) u g
        else (here (A.square z) u g).swap).turn g.inv ∧
      Square.One A p c e z u (canon d c ⟨i,g⟩) := by
  intro h
  obtain ⟨station,spin⟩ := post_base A p c h
  rcases h with ⟨he,ht,hg,-,ho⟩
  obtain ⟨f,m,_⟩ := station.1
  simp only [eligible, crowned, Bool.and_eq_true] at he
  have hu := he.1.1.1
  rw [ht, ← m.ty u hu] at hg
  let v := m.view u hu
  let w := v.turn g hg
  have back : w.delta v = g.inv := by
    have hf : w.f = g.comp v.f := rfl
    exact frame_inj (View.valid_delta ..) (valid_inv ..)
      (by simp [View.frame_delta, hf])
  unfold here
  rw [← m.pair u hu, ← v.pair_turn g hg]
  suffices ∀ a b : Ang, ∃ k : Bool, (if k then bow (w.pair a b) else (bow (w.pair a b)).swap)
      = w.pair a b by
    obtain ⟨k,hk⟩ := this (f.dir u false) (f.dir u true)
    refine ⟨k,station,spin,?_,ho⟩
    rw [hk, ← back, w.pair_delta v rfl]
  intro a b
  rcases bow_spec (w.pair a b) with h|h
  · exact ⟨true,h⟩
  · rw [h, ← w.pair_swap]
    exact ⟨false,(w.pair_swap ..).symm⟩

variable [H.Good] [H.HasParity] [A.Good s] [CanonicalCosets.Good d c]

theorem sight_seek (e i q k) :
    Sight p e i q k →
    ∃ z u g,
      Deflect (d.ty q.i) q.g (tilt (A.square z) u g)
        (farFrame (A.square z) u (opp u) g q.g) ∧
      Aim A p c e i (d.ty i) (d.ty q.i) k (tilt (A.square z) u g) z u g ∧
      Post A p c e q.i z (opp u) (farFrame (A.square z) u (opp u) g q.g) ∧
      Square.Two A p c e z u (canon d c ⟨i,g⟩) (opp u)
        (canon d c ⟨q.i, farFrame (A.square z) u (opp u) g q.g⟩) := by
  intro h
  obtain ⟨z,u,g,hx,hf,hk,hy,htwo⟩ := sight_square A p c _ _ _ _ h
  obtain ⟨station,sx⟩ := post_base A p c hx
  obtain ⟨-,sy⟩ := post_base A p c hy
  have hv : q.g.valid := by
    obtain ⟨_,_,_,v,w,_,_,delta,_⟩ := h
    rw [← delta]
    exact View.valid_delta ..
  refine ⟨z,u,g,⟨sy,hv,?_⟩,⟨⟨station,hf,sx,hx.2.1,hy.2.1,hk,rfl⟩,hx⟩,hy,htwo⟩
  exact frame_inj (valid_comp ..) (valid_comp ..) (by simp [tilt, farFrame, mul_assoc])

end OAI.Geometry.PlaneColoring.Band.Air
