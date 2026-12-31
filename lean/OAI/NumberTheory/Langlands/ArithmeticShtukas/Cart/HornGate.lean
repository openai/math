module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Booth
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Push
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Walk.Belt

/-!
# Passing the gate with horizontal zigzags

Bare and paid arrows follow walks compatible at login. The paid walk
is over a horizontal walk (same for all yaws), with the prescribed
vertical edges.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart

open LatticeModifications Lab PIT _root_.CategoryTheory DG Wall Teller Chord Tyrol

-- Avoid expanding stage-dependent DG objects.
set_option backward.isDefEq.lazyProjDelta false

variable {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ]
    {Q : Counter S σ} (X Y : Booth Q)

def Zoned (w : Walk X.desk.B.seeds Y.desk.B.seeds) : Prop :=
  ∃ (h : Walk X.desk.B.grove.graph Y.desk.B.grove.graph)
    (j : (PIT.relief X.desk.B.edict.head.eff).Map (PIT.relief Y.desk.B.edict.head.eff)),
    w = h.box j ∧ ∀ d y, j.obj (y - X.desk.bill d) = j.obj y - Y.desk.bill d

variable {X Y}

theorem horn_gate [CanvasLaw] [CastLaw] [PlayLaw]
    {n m} (x : X.Valid n) (y : Y.Valid m)
    {v f} (p : Full X.scene Y.scene v f)
    {w g} (q : Full X.desk.scene Y.desk.scene w g)
    (login : v.post Y.login = w.pre X.login)
    (z : Zoned X Y w) :
    X.Gate Y f := by
  refine ⟨p.fare, g, q.fare, ?_, ?_⟩
  · intro V h k e
    apply x.polished.valid.ready.check_of_match
    have a : (v.post Y.login).Follows
        ((gens X.scene).post (f ≫ k).h) (Y.gen.post h.h) :=
      (((p.follows.post k.h).left ((gens X.scene).postIso (f.hComp k))).right e).push
    rw [login] at a
    exact (a.compare
      (((q.follows.post h.h).left (X.gen.postIso (g.hComp h))).pull X.login)).some
  · obtain ⟨i,j,rfl,H⟩ := z
    rintro d a b ⟨e,k⟩ ⟨e',l⟩
    have r := y.on_.polished.valid
    apply k.backs x.on_.polished.valid (Route.enters_id _) q.fare
      (r.ready.seated _) (r.bench _)
    refine q.follows.drives ?_ l
    intro u t
    rw [turnbill_off, turnbill_off]
    simpa only [sub_eq_add_neg] using (H (time t • d) u).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
