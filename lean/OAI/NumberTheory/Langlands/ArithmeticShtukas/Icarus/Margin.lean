module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Atlas.Gutter

/-!
# Vertical stamp compatibility
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac

open PIT Supply

section

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
variable {x : Costume E S} {r : S.Record} {T : Tray}
variable {P Q R : Pattern K}
variable {j : x.Jacket r T} {p : Ticket x P} {q : Ticket x Q}
variable {f : Engraving E T P Q} {m : p.line q r}

lemma Match.wr (h : Match j p q f m) (u : Ticket x R) :
    Match j (p.pair u) (q.pair u) (f.wr R) (m.wr u.pkt) := by
  rintro ⟨t,i⟩ ⟨s,k⟩
  by_cases e : i = k
  · subst k
    erw [Mat.wr_same, Mat.wr_same m u.pkt]
    exact ((h t s).whiskR (u.tab i)).regrade _
  · erw [Mat.wr_ne f R _ _ e, Mat.wr_ne m u.pkt _ _ e]
    exact Chrome.zero ..

abbrev nick (E : Costumer K) (T : Tray) (g : Grade) :
    Engraving E T (.single (pearl K g)) (.single (pearl K g)) :=
  fun _ _ => .id _ _ _

variable (j) (g : Grade)

lemma nick_match (u : Ticket x (.single (pearl K g))) :
    Match j u u (nick E T g) (fun _ _ => .id _ _ _) := by
  intro i k
  cases i; cases k
  simpa only [Tab.mid] using!
    (Chrome.idle j (u.tab ()) (u.tab ()) (aid _)).regrade (sub_self g).symm

abbrev hatch (E : Costumer K) (T : Tray) (l : Lapel K) (g : Grade) :
    Engraving E T (l.pearls g) (l.pearls g) :=
  ((nick E T g).wl l.L).wr l.R

variable {l : Lapel K} (w : l.Wear x)

lemma wire_hatch :
    Match j (w.atWire g) (w.atWire g) (hatch E T l g) (w.wrap (.id _ _ _)) :=
  ((nick_match j g (.wire x _)).wl w.lft).wr w.rgt

lemma one_hatch :
    Match j (w.atOne g) (w.atOne g) (hatch E T l g) (w.wrapOne (.id _ _ _)) :=
  ((nick_match j g (.single (.one x))).wl w.lft).wr w.rgt

end

open PIT Supply Place Display Alps DG

namespace Atlas
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet} {T : I → Tray}
variable {z : Cache k n T} {c : Cabin} {e : Bool}

namespace Cache.Binding

variable {b : Tablet} (r : z.Binding b c)
variable (a : b.line) (v : Aglet I)

lemma hatchMatch :
    (r.row a).Matches (a := v) (b := v) (r.row a) z
      (r.old.stroke a (.id _ _)) (r.d.stroke a (.id _ _)) := by
  refine ⟨fun i => hatch _ _ (((r.row a).shape) i) (v.grade i), ?_, ?_⟩
  · exact r.oldOK.mono fun _ h g => ⟨_,wire_hatch _ _ _,(h g).leaf.strokeW a (k := v) (l := v) (.id _ _)⟩
  · exact r.dOK.mono fun _ h => ⟨_,one_hatch _ _ _,h.leaf.stroke a (k := x.onwards v) (l := x.onwards v) (.id _ _)⟩

end Cache.Binding
end Atlas

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
