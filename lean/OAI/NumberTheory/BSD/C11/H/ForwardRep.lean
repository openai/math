module

public import OAI.NumberTheory.BSD.C11.H.Forward
public import OAI.NumberTheory.BSD.C11.C.Lift.Rep
public import OAI.NumberTheory.BSD.C11.F.Resolve.Defs
import OAI.NumberTheory.BSD.C06.Lex.Push
import OAI.NumberTheory.BSD.Prob.Label.Map

/-!
# Transport lemmas for represented families and score resolutions
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD

open HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage

section

variable {L M : Type*} [RankLat L] [RankLat M]
variable {α : Type*} [MeasurableSpace α]
variable {x : Label L α} {y : Label M α} {f : L → M}

lemma Label.Push.mass_of_len (h : x.Push f y) (hl : ∀ a, len (f a) = len a) :
    y.mass = x.mass := by
  ext s _
  rw [← y.ofReal_len_ev, h.ev, hl, x.ofReal_len_ev]

namespace Degree

variable {D : Degree L} {E : Degree M} {g : α → ℝ}

lemma Resolved.forward (h : D.Resolved x g)
    (hf : D.CallForward E f) (hp : x.Push f y) (hl : ∀ a, len (f a) = len a) :
    E.Resolved y g where
  integrable := hp.mass_of_len hl ▸ h.integrable
  reg s := by rw [hp.ev]; exact hf.reg (h.reg s)
  d hs := by rw [hp.ev, hf.d (h.reg _), h.d hs, hp.mass_of_len hl]
  call t := by
    have fb : f ⊥ = ⊥ := by simpa using (hp.ev ∅).symm
    have ft : f ⊤ = ⊤ := by simpa using (hp.ev Set.univ).symm
    rw [hp.mass_of_len hl, ← h.call]
    change E.callBetween ⊥ ⊤ t = _
    rw [← fb, ← ft, hf.callBetween D.reg_bot D.reg_top bot_le]
    rfl

end Degree
end

namespace LexMod

open Palette ShaFiniteness.Stage.Obj

variable {S : LexChart} {C K : Stage}
variable {P : AddFun C K} [P.LExact] [P.RExact]
variable {X : C.Obj} {Y : K.Obj} {l : P.Link X Y}
variable {R : (sheets X).Domain} {T : (sheets Y).Domain}
variable {F : LexMod S C} {G : LexMod S K} (k : Link P F G)

def Link.relRep (l : P.Link X Y) (a : F.Rep R) (b : G.Rep T) : Prop :=
  ∀ V, l.relWindow (k.link V) (a.obj V) (b.obj V)

@[implicit_reducible]
def Rep.forward (a : F.Rep R) (h : R.Forward T l) : G.Rep T where
  obj V := h.window (k.link V) (a.obj V)

lemma Rep.rel_forward (a : F.Rep R) (h : R.Forward T l) :
    k.relRep l a (a.forward k h) :=
  fun _ => h.rel _ _

variable [C.Full] [K.Full] {k}
variable {D : ColumnChart X} {E : ColumnChart Y}
variable {r : R ≤ D.chart.domain} {a : F.Rep R} {b : G.Rep T}

lemma Rep.Valid.forward (h : a.Valid (D.chart.windows r))
    (t : T ≤ E.chart.domain)
    (hf : D.Forward E l) (hk : k.relRep l a b) :
    b.Valid (E.chart.windows t) where
  integral U V f :=
    hf.integral t (hk U) (hk V) (k.rel_mapObj ..) (h.integral U V f)
  satMono U V _ h' :=
    hf.satMono t (hk U) (hk V) (k.rel_mapObj ..) (h.satMono U V h')
  strictEpi U V _ h' :=
    hf.strictEpi t (hk U) (hk V) (k.rel_mapObj ..) (h.strictEpi U V h')

end LexMod
end OAI.NumberTheory.BSD
