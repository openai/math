module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Photo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.StrokeBleach
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Frost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Receive

/-!
# Fine print of a finite stroke

A copy of the horizontal column is **received** on a finite pin after
clearing by a natural number if it has all the required away-from-p
sensor formulas (see Fax). Here we give the recipe converting any
such local Sat arrow into the rational insertion on bands: descend
to spokes, evaluate on sections, read the dressed arrow. This is
the formula specifying the pigment from which bleach will be made.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory P2 SharedCat

namespace Marking

abbrev msg {Y} (B : Marking Y) (p : Nat.Primes) : Fax.Msg where
  A := B.E
  p := p
  input := (B.input p).toFormIn
  safe := (B.input p).safe

end Marking

namespace WX

variable {C : Context} (W : WX C)

abbrev snow (p : Nat.Primes) : W.Plc := .const _ (.finite p)

abbrev layer (k : ℝ) : W.Depth := .const _ k

end WX

namespace Fax

abbrev dur (k l : ℝ) : Cut ℝ := ⟨max (l-k) 0, le_max_right ..⟩
attribute [local irreducible] Γ Γmap

namespace Msg

variable {C : Context} (m : Msg) (W : WX C)

lemma q_pin (i k l) :
    m.q W i (dur k l) = W.pin i (W.snow m.p) (W.layer l - W.layer k) := by
  apply Subtype.ext
  rw [W.coe_pin, W.pole_apply]
  refine congrArg (fun z : W.P => (LegTwist.unary i z : W.T)) ?_
  exact Ctrl.ext (funext fun _ => (Pole.uniform_single ..).symm)

/-- Horizontal arrow on a pin, together with receipt certificate. -/
structure Drop [Subsingleton W.α] (i : W.I) (k l c : ℝ) (d : ℕ) where
  val : m.Letter W i (dur k l) c
  paid : m.Paid d
  receipt : Receives d val

variable {W} {p : W.Pose} {X : Ribbon}
variable {c : ℝ} {d : ℕ} (k l : ℝ)
variable (h : p.Lays (fun _ => X.tag 1)) (h' : p.Lays (fun _ => X.prim m.A c))

abbrev ps :=
  h.frost (W.snow m.p) (W.layer l - W.layer k)

lemma pin_sub : [m.q W p.root (dur k l)] ⊆ m.ps k l h := by
  rw [m.q_pin]
  exact h.pin_sub_frost ..

/-- Descend a letter to the marked slot. -/
def daub (f : m.Letter W p.root (dur k l) c) :
    Sat (h.sysR (W.snow m.p) (W.layer l - W.layer k))
        (h'.sysR (W.snow m.p) (W.layer l - W.layer k)) 0 :=
  f.descend (QSlot.killed_of_subset _ (m.pin_sub k l h))
    (QSlot.killed_of_subset _ (m.pin_sub k l h))

variable {m k l} [Subsingleton W.α] (D : m.Drop W p.root k l c d)

abbrev Drop.slot := m.daub k l h h' D.val

abbrev Drop.onSlot (a : W.Cap) :
    h.cabinR (W.snow m.p) a (W.layer l - W.layer k) ⟶
    h'.cabinR (W.snow m.p) a (W.layer l - W.layer k) :=
  (D.slot h h').Γ.app _ _ (h.same_top h' _)

/-- AQ matrix developed from the received arrow. -/
def Drop.dab (i : W.α) :
    ((X.tag 1).flake C m.p).B k l ⟶ ((X.prim m.A c).flake C m.p).B k l :=
  h.photo h' (W.snow m.p) (W.layer l) (W.layer l)
    ((W.snow m.p).get_single (-(W.layer k))) ((W.snow m.p).get_single (-(W.layer k))) i
    (D.onSlot h h' ((W.snow m.p).single (-(W.layer k))))

lemma Drop.photo {a : W.Cap} (ha : (W.snow m.p).get a = -(W.layer k)) (i : W.α) :
    h.photo h' (W.snow m.p) (W.layer l) (W.layer l) ha ha i (D.onSlot h h' a) =
      D.dab h h' i :=
  h.photo_constant h' _ _ ha i _ _ (h.same_top h') (D.slot h h')

lemma Drop.shutter (i : W.α) :
    C.Q.map (h.shutter h' (W.snow m.p)
        (W.layer k) (W.layer l) (W.layer k) (W.layer l) i (D.onSlot h h' _)) =
      D.dab h h' i :=
  (h.photo_single h' (W.snow m.p) (W.layer l) (W.layer l) i
    (W.layer k) (W.layer k) (D.onSlot h h' _)).symm

variable (m C k l c X)

/-- Local predicate specifying the insertion on a band interval.
For every realization at an integer multiple d, the associated
matrix is d times the insertion. -/
def Hue
    (x : ((X.tag 1).flake C m.p).B k l ⟶ ((X.prim m.A c).flake C m.p).B k l) : Prop :=
  ∀ {W : WX C} [Subsingleton W.α] {p : W.Pose}
    (h : p.Lays (fun _ => X.tag 1)) (h' : p.Lays (fun _ => X.prim m.A c))
    {d : ℕ} (D : m.Drop W p.root k l c d) (i : W.α),
    D.dab h h' i = d • x

def hue : ((X.tag 1).flake C m.p).B k l ⟶ ((X.prim m.A c).flake C m.p).B k l :=
  Classical.epsilon (m.Hue C X c k l)

end Msg
end Fax

namespace Marking

variable {Y} (B : Marking Y) (C : Context) (p : Nat.Primes)

def pigment : B.Formula C p :=
  fun X c k l => (B.msg p).hue C X c k l

end Marking

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
