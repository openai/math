module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Face

/-!
# The normalized lapel: at unit instead of wired unit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac

open Supply PIT

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
variable {x : Costume E S} {r : S.Record} {T : Tray}

/-- Unit bead of requested grade. -/
abbrev pearl (K : Ac.{0}) [Tensor K] (g : Grade) : Bead K := ⟨g,tUnit K⟩

namespace Lapel
abbrev pearls (l : Lapel K) (g : Grade) := l.pkt (pearl K g)
namespace Wear
variable {l : Lapel K} (w : l.Wear x)

abbrev atWire (g : Grade) : Ticket x (l.pearls g) := w.onBead (pearl K g)
abbrev atOne (g : Grade) : Ticket x (l.pearls g) :=
  (w.lft.pair (.single (.one x))).pair w.rgt

variable {G : Graded x.B.N Grade} {g h : Grade}

abbrev wrapOne (f : Ent G x.B.A (pearl _ g) (pearl _ h)) :
    Mat G x.B.A (w.atOne g).pkt (w.atOne h).pkt :=
  (Mat.wl (p := .single (pearl _ g)) (q := .single (pearl _ h)) w.lft.pkt (fun _ _ => f)).wr w.rgt.pkt

end Wear
end Lapel

section
variable {g h : Grade}

namespace Hem
variable (x) (G : Graded x.B.N Grade)

abbrev over (g) : Ent G x.B.A (pearl _ g) (x.atom (pearl K g)) :=
  Ent.ofEq _ _ rfl (x.B.F.map x.wire.unit.hom)

abbrev under (g) : Ent G x.B.A (x.atom (pearl K g)) (pearl _ g) :=
  Ent.ofEq _ _ rfl (x.B.F.map x.wire.unit.inv)

variable {G}
abbrev tie (f : Ent G x.B.A (x.atom (pearl K g)) (x.atom (pearl K h))) :
    Ent G x.B.A (pearl _ g) (pearl _ h) :=
  Ent.seq (over x G g) (Ent.seq f (under x G h))

end Hem

namespace ParcelNote

variable (n : ParcelNote x r T (pearl K g) (pearl K h))

abbrev first := Hem.tie x n.pin
abbrev second := Hem.tie x n.num
abbrev firstLift := Hem.tie x n.pegLift
abbrev secondLift := Hem.tie x n.numLift

end ParcelNote
end

/-! ### Holding two wearers accountable -/

variable {S' : Script} {y : Costume E S'}

inductive Tab.Ditto : {X : K} → Tab x X → Tab y X → Prop where
  | pure (X) : Ditto (.pure x X) (.pure y X)
  | one : Ditto (.one x) (.one y)
  | pair {A B : K} {a a'} {b b'} :
      Ditto (X := A) a a' → Ditto (X := B) b b' → Ditto (a.pair b) (a'.pair b')

namespace Ticket
variable {P Q : Pattern K}

def Ditto (p : Ticket x P) (p' : Ticket y P) :=
  ∀ i, (p.tab i).Ditto (p'.tab i)

lemma Ditto.pair {p : Ticket x P} {p'} {q : Ticket x Q} {q'}
    (hp : p.Ditto (y := y) p') (hq : q.Ditto (y := y) q') :
    (p.pair q).Ditto (p'.pair q') :=
  fun _ => .pair (hp _) (hq _)

end Ticket

namespace Lapel.Wear
variable {l : Lapel K} {w : l.Wear x} {w' : l.Wear y}

def Ditto (w : l.Wear x) (w' : l.Wear y) :=
  w.lft.Ditto w'.lft ∧ w.rgt.Ditto w'.rgt

lemma Ditto.atOne (h : w.Ditto w') (g : Grade) :
    (w.atOne g).Ditto (w'.atOne g) :=
  .pair (.pair h.1 fun _ => .one) h.2

end Lapel.Wear

section

variable {N C : Ac.{0}} [Tensor N] {G : Graded N Grade} {F : AF N C} {A : Active F}
variable {p q s p' q' s' p'' q'' : Pattern N}
  {f : Mat G A p q} {f' : Mat G A p' q'} {f'' : Mat G A p'' q''}

def transferMat (f : Mat G A p q) (e : p = p') (d : q = q') :
    Mat G A p' q' :=
  d ▸ e ▸ f

inductive Carbon (f : Mat G A p q) : {p' q' : Pattern N} → Mat G A p' q' → Prop where
  | refl : Carbon f f

namespace Carbon
variable (h : Carbon f f')
include h

lemma symm : Carbon f' f := by cases h; exact .refl
lemma trans (k : Carbon f' f'') : Carbon f f'' := by cases h; exact k
lemma left : p = p' := by cases h; rfl
lemma right : q = q' := by cases h; rfl

lemma transfer (e : p = p') (d : q = q') : transferMat f e d = f' := by cases h; rfl

lemma wr (e : s = s') : Carbon (f.wr s) (f'.wr s') := by cases h; cases e; exact .refl
lemma wl (e : s = s') : Carbon (f.wl s) (f'.wl s') := by cases h; cases e; exact .refl
lemma seq {z : Mat G A q s} {z' : Mat G A q' s'} (k : Carbon z z') :
    Carbon (f.seq z) (f'.seq z') := by cases h; cases k; exact .refl

omit h

lemma transferMat (f : Mat G A p q) (e : p = p') (d : q = q') : Carbon f (transferMat f e d) := by
  subst p' q'; exact .refl

lemma eq {f' : Mat G A p q} (h : Carbon f f') : f = f' := h.transfer rfl rfl

end Carbon
end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
