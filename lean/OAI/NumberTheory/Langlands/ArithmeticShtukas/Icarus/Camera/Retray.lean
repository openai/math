module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Slate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Camera.Landing

/-!
# Camera tray and batch bookkeeping

We want to use markings over the common tray, yet for applications
the actual D-reels are assembled over the trays given by D records.
Record a witness that two cameras and their images agree even though
their tray parameters may be spelled differently.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Camera
open scoped Ac
open LatticeModifications PIT Supply

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
variable {x : Costume E S} {r : S.Record} {T R : Tray} {c : Canvas K}
variable {P Q : Pattern K} {u t : Bead K}
variable {b b' : Pattern x.B.N}

abbrev act (v : x.View) (f : Mat (x.gear r) x.B.A b b') :=
  (x.eye v).map f.eval

section

variable (a : Camera x r T) (v : x.View)

lemma binder_twins {p : Ticket x P} {q : Ticket x Q}
    (hp : b = p.pkt) (hq : b' = q.pkt)
    {f : Mat (x.gear r) x.B.A b b'} {g}
    (h : Twins a.jacket p q g f) :
    (a.binder v p hp).Square (a.binder v q hq)
      ((live x v).see.map g.eval) (act v f) := by
  subst b b'
  obtain ⟨_,m,k⟩ := h
  rw [k.eq]
  exact a.binder_match v _ _ m

lemma binder_peg {l : Lapel K} (w : l.Wear x)
    {f : Mat (x.gear r) x.B.A b b'}
    {n : ParcelNote x r T u t} {m}
    (h : a.Sign (a.observation v) n m)
    (copy : Carbon f (w.wrap n.num)) (fixed : n.peg = aid _) :
    ∃ g, (∀ hp hq, (a.binder v (w.onBead u) hp).Square
      (a.binder v (w.onBead t) hq) g (act v f)) ∧
      (live x v).see.graphSb g = m.knot l := by
  refine ⟨_, ?_, h.knot_id w fixed⟩
  intro hp hq
  subst b b'
  rw [copy.eq]
  exact a.binder_snap v _ _ (h.good.num_masks a.still w)

end

variable {v : x.View}

/-- Also used on EP, transporting the D aisle of a duet. -/
def gatehouse (a : Camera x r R) (i : Image v a.ink c)
    (e : R = T) (p : Ticket x P) (b) :
    Mor (c.see (pocket E T P)) (a.club i b) :=
  Eq.ndrec (motive := fun t => Mor (c.see (pocket E t P)) (a.club i b))
    (a.door i p b) e

inductive Retray (a : Camera x r T) (i : Image v a.ink c) :
    {R : Tray} → (d : Camera x r R) → Image v d.ink c → Prop where
  | refl : Retray a i a i

lemma gatehouse_iso (d : Camera x r R) (j : Image v d.ink c)
    (e : R = T) (p : Ticket x P) (hp : b = p.pkt) :
    (d.gatehouse j e p b).IsIso := by
  subst T
  exact d.door_iso j p hp

namespace Retray

variable {a : Camera x r T} {i : Image v a.ink c}
variable {d : Camera x r R} {j : Image v d.ink c}
variable (rfl' : Retray a i d j) (e : R = T)

include rfl'

lemma rim (p : Ticket x P) (hp : b = p.pkt) {y} (h : a.Tint i y) (s) :
    (d.gatehouse j e p b).push (y.cut P s) = d.fence j b s := by
  cases rfl'
  exact a.door_fence i p hp h s

lemma static {p : Ticket x P} {q : Ticket x Q}
    {f : Mat (x.gear r) x.B.A b b'} {g}
    (h : Twins a.jacket p q g f) :
    ∃ z, d.lease j f z ∧
      d.gatehouse j e p b ≫ₐ z = c.see.map g.eval ≫ₐ d.gatehouse j e q b' := by
  cases rfl'
  obtain ⟨_,m,k⟩ := h
  have hp := k.left
  have hq := k.right
  subst b b'
  rw [k.eq]
  exact a.dock_static i p q m

lemma post [HemKit] {l : Lapel K} (w : l.Wear x)
    {f : Mat (x.gear r) x.B.A b b} {m : Mat (x.gear r) x.B.A b b'}
    {g h} {n : ParcelNote x r T (pearl K g) (pearl K h)} {y}
    (s : a.Sign i n y)
    (cf : Carbon f (w.wrapOne n.first))
    (cm : Carbon m (w.wrapOne n.second)) :
    Mist.Passage (d.gatehouse j e (w.atOne g) b) (d.gatehouse j e (w.atOne h) b')
      (d.lease j f) (d.lease j m) (y.knot l) := by
  cases rfl'
  have hp := cm.left
  have hq := cm.right
  subst b b'
  rw [cf.eq, cm.eq]
  have hems := HemKit.one a s.good w
  exact a.dock_pair i _ _ hems.peg hems.num (hems.knot s)

end Retray
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Camera
