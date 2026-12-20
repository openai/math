module

public import OAI.NumberTheory.BSD.RADCOM.C09.Star.Grid
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Desk
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Kit

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10
open C09 Sheet
open scoped Classical

/-- Further-exit relation. For individuals use inclusion of portions.
For spread plugs, exit to a smaller parameter in `(0,1]`. -/
inductive Plug.To : Plug → Plug → Prop
| refl (p : Plug) : To p p
| spr {w : NW → ℝ} {r r' : ℝ} (hl : 0 < r') (hle : r' ≤ r) (hu : r ≤ 1) :
    To (.spr w r) (.spr w r')
| ind {w : NW → ℝ} {l r l' r' : ℝ} (h : Set.Ico l' r' ⊆ Set.Ico l r) :
    To (.ind w l r) (.ind w l' r')

/-- Portion `[0,b)` at a passive vertex of width `b`. -/
def Plug.passive (b : ℝ) : Plug :=
  .ind (fun _ => b) 0 b

/-- Passive individual vertex. Use the convention that the full exit length is
exactly `b`. -/
structure Ind.Passive {I : Type} (v : Ind I) : Prop where
  ask : v.ask = 0
  length : v.h = v.b

/-- Add a background. -/
@[instance_reducible]
def Atom.plusBg {I : Type} (A : Atom I) (E : Edges A.K Packet) : Atom I :=
  { A with bg := A.bg + E }

/-- Auxiliary slots partitioned. -/
structure AuxSplit {I₁ I₂ I : Type} [Finite I₁] [Finite I₂] {A₁ : Atom I₁} {A₂ : Atom I₂}
    {A : Atom I} {f₁ : I₁ ↪ I} {f₂ : I₂ ↪ I}
    (e₁ : AtomEmb f₁ A₁ A) (e₂ : AtomEmb f₂ A₂ A) : Prop where
  spr : Split e₁.spr e₂.spr
  ind : Split e₁.ind e₂.ind

/-- Disjoint union of atoms (colors not required to match). -/
structure AtomSplit {I₁ I₂ I : Type} [Finite I₁] [Finite I₂] {A₁ : Atom I₁} {A₂ : Atom I₂}
    {A : Atom I} {f₁ : I₁ ↪ I} {f₂ : I₂ ↪ I}
    (e₁ : AtomEmb f₁ A₁ A) (e₂ : AtomEmb f₂ A₂ A) : Prop extends AuxSplit e₁ e₂ where
  anc : Split f₁ f₂
  cross : ∀ k₁ k₂, A.bg (e₁.ind k₁) (e₂.ind k₂) = 0

/-- Complement of the range. -/
def offRange {I I' : Type} [Fintype I'] (f : I ↪ I') : Finset I' :=
  Finset.univ.filter fun i => i ∉ Set.range f

namespace Kit

/-- Exit object of passive slot. -/
def passiveWindow (s : Kit) (k : ℕ) (b : ℝ) : s.N.Ob :=
  s.plug (.ind k) (.passive b)

section

variable (s : Kit) {I I' : Type} [Fintype I] [Fintype I']

/-- Individuals' product, varying portions. -/
def trayWindows (A : Atom I) (l r : A.K → ℝ) : s.N.Ob :=
  Finset.univ.ten fun k => s.window (A.ind k) (A.ink k) (l k) (r k)

/-- Exit to portions on individuals. -/
def trayProject (A : Atom I) (l r : A.K → ℝ) : s.N.Arr :=
  Finset.univ.ten fun k => s.project (A.ind k) (A.ink k) (l k) (r k)

/-! ### Restricted products -/

def ancOn (t : I ↪ ℕ) (S : Finset I) : s.N.Ob :=
  S.ten fun i => s.plug (.anc (t i)) .anc

def plateOn (P : Pins I) (c : P.J ↪ Shade) (S : Finset P.J) : s.N.Ob :=
  S.ten fun j => s.plug (.spr (c j)) (s.sprPlug P j 1)

def trayOn (A : Atom I) (S : Finset A.K) : s.N.Ob :=
  S.ten fun k => s.full (A.ind k) (A.ink k)

def panelRest {A : Atom I} {B : Atom I'} {f : I ↪ I'} (e : AtomEmb f A B) :
    s.N.Ob :=
  s.plateOn B.spr B.tint (offRange e.spr) * s.trayOn B (offRange e.ind)

def boardRest {A : Atom I} {B : Atom I'} {f : I ↪ I'} (t' : I' ↪ ℕ) (e : AtomEmb f A B) :
    s.N.Ob :=
  s.ancOn t' (offRange f) * s.panelRest e

/-! ### Recoloring isos -/

def ancRetag (t t' : I ↪ ℕ) : s.N.Arr :=
  Finset.univ.ten fun i => s.retag (.anc (t i)) (.anc (t' i)) .anc

def plateRetag (P : Pins I) (c c' : P.J ↪ Shade) : s.N.Arr :=
  Finset.univ.ten fun j => s.retag (.spr (c j)) (.spr (c' j)) (s.sprPlug P j 1)

def trayRetag (A : Atom I) (d' : A.K ↪ ℕ) : s.N.Arr :=
  Finset.univ.ten fun k =>
    s.retag (.ind (A.ink k)) (.ind (d' k)) (s.indPlug (A.ind k) 0 (A.ind k).h)

def panelRetag (A : Atom I) (c' : A.spr.J ↪ Shade) (d' : A.K ↪ ℕ) : s.N.Arr :=
  s.plateRetag A.spr A.tint c' * s.trayRetag A d'

def boardRetag (t t' : I ↪ ℕ) (A : Atom I) (c' : A.spr.J ↪ Shade) (d' : A.K ↪ ℕ) :
    s.N.Arr :=
  s.ancRetag t t' * s.panelRetag A c' d'

/-- Panel retagging to target colors. -/
def panelMap {A : Atom I} {B : Atom I'} {f : I ↪ I'} (e : AtomEmb f A B) : s.N.Arr :=
  s.panelRetag A (e.spr.trans B.tint) (e.ind.trans B.ink)

/-- Board retagging to target colors. -/
def boardMap {A : Atom I} {B : Atom I'} {f : I ↪ I'} (t : I ↪ ℕ) (t' : I' ↪ ℕ)
    (e : AtomEmb f A B) : s.N.Arr :=
  s.ancRetag t (f.trans t') * s.panelMap e

/-- External cylinder imposing a diagonal on passive slots of an atom, independent of
existing background. -/
def passivePanel (A : Atom I) (i j : A.K) (p : Packet) : s.N.Cut :=
  (s.plate A.spr A.tint).full *
    (s.passive (A.ink i) (A.ink j) (A.ind i).b (A.ind j).b p *
      (s.trayOn A (Finset.univ.filter fun k => k ≠ i ∧ k ≠ j)).full)

end

/-! ### Laws -/

/-- Plug laws: strict separation of slots, exit functoriality and rank.
Use `s.plug_apart` etc with a kit `s`.

Exits are always typed; considered as exits only when the `To` predicate holds.
When it doesn't, the construction can use the zero arrow. -/
class PlugLaw (s : Kit) : Prop where
  plug_apart {c d : Hue} {p q : Plug} (h : c ≠ d) :
    (s.plug c p).Apart (s.plug d q)
  plug_apart_extra (c p) (Y : s.N.Ob) (k) :
    (s.plug c p).Apart (Y.tag (s.extra k))
  retag_on (c d p) : s.retag c d p :ₒ s.plug c p ⟶ s.plug d p
  retag_self (c p) : s.retag c c p = (s.plug c p).id
  retag_comp (c d e p) :
    s.retag d e p ⊚ s.retag c d p = s.retag c e p
  exit_on (c p q) : s.exit c p q :ₒ s.plug c p ⟶ s.plug c q
  exit_self (c p) : s.exit c p p = (s.plug c p).id
  exit_epi (c) {p q : Plug} (h : p.To q) : (s.exit c p q).Epi
  exit_comp (c) {p q u : Plug} (h : p.To q) (h' : q.To u) :
    s.exit c q u ⊚ s.exit c p q = s.exit c p u
  retag_exit (c d p q) :
    s.retag c d q ⊚ s.exit c p q = s.exit d p q ⊚ s.retag c d p
  rk_plug_anc (c) : (s.plug c .anc).rk = 1
  rk_plug_spr_le (c w r) : (s.plug c (.spr w r)).rk ≤ 1
  rk_plug_spr (c) {w : NW → ℝ} {r : ℝ} (hw : 1 ≤ w)
      (hp : 0 < r) (hr : r ≤ 1) :
    (s.plug c (.spr w r)).rk = r ^ s.a
  rk_plug_ind_le (c w l r) :
    (s.plug c (.ind w l r)).rk ≤ max (r - l) 0
  rk_plug_ind (c) {w : NW → ℝ} {l r : ℝ} (hl : l ≤ r)
      (hw : ∀ x, r - l ≤ w x) :
    (s.plug c (.ind w l r)).rk = r - l

export PlugLaw (plug_apart plug_apart_extra retag_on retag_self retag_comp exit_on exit_self
  exit_epi exit_comp retag_exit rk_plug_anc rk_plug_spr_le rk_plug_spr
  rk_plug_ind_le rk_plug_ind)

/-- Elementary atom laws for finite and limiting kits. -/
class AtomLaw (s : Kit) : Prop extends PlugLaw s where
  /-- Typing of atoms. -/
  atom_le {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I) :
    s.atom t A ≤ (s.board t A).full
  /-- No interactions. -/
  atom_free {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I)
      (hm : A.spr.mat = 0) (hi : ∀ k, (A.ind k).ask = 0) (hb : A.bg = 0) :
    s.atom t A = (s.board t A).full
  /-- Restriction (color-preserving). -/
  atom_emb {I I' : Type} [Fintype I] [Fintype I'] {A : Atom I} {B : Atom I'} {f : I ↪ I'}
      (t' : I' ↪ ℕ) {e : AtomEmb f A B} (he : e.Preserving) :
    s.atom t' B ≤ s.atom (f.trans t') A * (s.boardRest t' e).full
  /-- Equivariance under colored reindexing. -/
  atom_iso {I I' : Type} [Fintype I] [Fintype I'] {A : Atom I} {B : Atom I'} {f : I ↪ I'}
      (t : I ↪ ℕ) (t' : I' ↪ ℕ) {e : AtomEmb f A B}
      (hf : Function.Surjective f) (he : e.Full) :
    s.atom t' B = (s.boardMap t t' e).map (s.atom t A)
  /-- Disjoint product. -/
  atom_split {I₁ I₂ I : Type} [Fintype I₁] [Fintype I₂] [Fintype I]
      {A₁ : Atom I₁} {A₂ : Atom I₂} {A : Atom I} {f₁ : I₁ ↪ I} {f₂ : I₂ ↪ I}
      (t : I ↪ ℕ) {e₁ : AtomEmb f₁ A₁ A} {e₂ : AtomEmb f₂ A₂ A}
      (h : AtomSplit e₁ e₂) (h₁ : e₁.Preserving) (h₂ : e₂.Preserving) :
    s.atom t A = s.atom (f₁.trans t) A₁ * s.atom (f₂.trans t) A₂
  /-- Approximate passive diagonals from above by grids. Also gives typing. -/
  passive_grille (k l b b' p) :
    (s.passiveWindow k b).Grille (s.passiveWindow l b') (s.passive k l b b' p)
  /-- Exhibit a passive edge after exiting. -/
  atom_passive {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I)
      {i j : A.K} (h : i ≠ j) (hi : (A.ind i).Passive) (hj : (A.ind j).Passive)
      (hz : A.bg i j = 0) (p : Packet) :
    s.atom t (A.plusBg (.single i j p)) =
      s.atom t A ⊓ (s.anc t).full * s.passivePanel A i j p

export AtomLaw (atom_le atom_free atom_emb atom_iso atom_split passive_grille atom_passive)

end Kit

end OAI.NumberTheory.BSD.RADCOM.C10
