module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Draw
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Defs
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Trials.Separator

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet Filter

/-- Venue for trial executions. -/
structure Arena (T : Tower) (W : Coh) [W.Here] (P : GoodSet) [W.RRegular P] where
  v : VMark T .E W P
  A : HMat ℕ
  B : Box
  w : ℝ

/-- Single trial win kernels, with external bundles. -/
structure Engine (T : Tower) (W : Coh) [W.Here] (P : GoodSet) [W.RRegular P] where
  /-- Tensor product of external factors. -/
  ext : Finset Draw → W.C.Ob
  /-- Win kernel (`L` venue; `t` trial; `e,l` threshold and slope;
  `i,s` success axis and sign). -/
  win (L : Arena T W P) (t : Draw) (e l : ℝ) (i : Fin 4) (s : Bool) : W.G.Cut

/-- Pure y marker step coefficient for the naturality hypothesis. -/
def Draw.dy (t : Draw) : ℚ := (1/50) * t.w.a

def Draw.rise (t : Draw) : HMat ℕ := t.dy • HMat.diagId {t.y}

theorem Draw.dy_pos (t : Draw) : 0 < t.dy := mul_pos (by norm_num) t.w.a_pos

variable {T : Tower} {W : Coh} [W.Here] {P : GoodSet} [W.RRegular P]

namespace Arena
variable (L : Arena T W P)

abbrev slot := L.v.q.S L.A L.B L.w

abbrev gslot := W.η.ob L.slot

abbrev ρ := (L.v.q.rf L.A).ρ

abbrev res (b : Box) := (L.v.q.rf L.A).res L.B b L.w

abbrev clk (b : Box) := (W.η.arr (L.res b)).ker

abbrev packet (t : Draw) := L.v.q.axes L.A t.y L.B L.w

abbrev raised (t : Draw) := L.v.q.S (L.A + t.rise) L.B L.w

abbrev marker (t : Draw) :=
  (L.v.vertical L.B L.w).map L.A (L.A + t.rise)

end Arena

/-- Legal trial at a ready venue. Refers to the support of the marker pencil. -/
structure Arena.Game (L : Arena T W P) (ready : VMark T .E W P → Prop) (t : Draw) :
    Prop where
  ready : ready L.v
  eye : t.At L.v.y L.A

/-- Compatible shift of box and thresholds for win-kernel naturality. -/
structure Draw.Shift (t : Draw) (B B' : Box) (e e' l g : ℝ) : Prop where
  gap : 0 ≤ g
  smaller : B'.box (B'.h + g) ≤ B
  threshold : e = e' + l*g
  left : t.w.Legal B e l
  right : t.w.Legal B' e' l

namespace Engine
variable (o : Engine T W P)

/-- Single trial extern. -/
abbrev x (t : Draw) := o.ext {t}

abbrev gx (t : Draw) := W.η.ob (o.x t)
abbrev gext (D : Finset Draw) := W.η.ob (o.ext D)

/-- Bundle used by a finite batch. -/
abbrev host (L : Arena T W P) (D : Finset Draw) := L.slot * o.ext D

/-- Corresponding multiplier. -/
def mult (L : Arena T W P) (D : Finset Draw) : ℝ := L.ρ * W.r (o.ext D)

/-- The actual clock-reading kernel in a batch. -/
def clock (L : Arena T W P) (D : Finset Draw) (b : Box) : W.G.Cut :=
  L.clk b * (o.gext D).full

/-- The actual win kernel in a batch. -/
def wins (L : Arena T W P) (D : Finset Draw) (t : Draw) (e l : ℝ)
    (i : Fin 4) (s : Bool) : W.G.Cut :=
  o.win L t e l i s * (o.gext (D.erase t)).full

/-- Extern laws. -/
structure Extern : Prop where
  empty : o.ext ∅ = 1
  apart {D} {t : Draw} (hc : Compatible D) (hd : ∀ u ∈ D, Disjoint t.supp u.supp) :
    (o.x t).Apart (o.ext D)
  insert {D} {t : Draw} (hc : Compatible D) (hd : ∀ u ∈ D, Disjoint t.supp u.supp) :
    o.ext (insert t D) = o.x t * o.ext D
  neutral {D} (hc : Compatible D) : W.Neutral (o.ext D)
  pos {D} (hc : Compatible D) : 0 < W.r (o.ext D)
  rank (t : Draw) : W.r (o.x t) = 1 / t.w.a

variable (ready : VMark T .E W P → Prop)

/-- Typed and natural win kernels. -/
structure Natural : Prop where
  le {L t} (h : Arena.Game L ready t) (e l i s) :
    o.win L t e l i s ≤ (L.gslot * o.gx t).full
  illegal {L t e l} (h : Arena.Game L ready t) (he : ¬ t.w.Legal L.B e l) (i s) :
    o.win L t e l i s = (L.gslot * o.gx t).full
  /-- Generic vertical naturality. An arrow between vertical slots
  respects the y-packets, clock-reading kernels (at all corresponding
  subboxes) and marker-action arrows for the pure y-step.
  Then with the trial extern tensored in, the arrow takes win to win. -/
  carries {L L' t e e' l g} {f f' : W.G.Arr}
      (h : Arena.Game L ready t) (h' : Arena.Game L' ready t)
      (hs : t.Shift L.B L'.B e e' l g)
      (on : f :ₒ L.gslot ⟶ L'.gslot)
      (packet : ∀ z b, f.map (L.packet t z b) ≤ L'.packet t z b)
      (clk : ∀ b ≤ L'.B, f.map (L.clk (b.box (b.h + g))) ≤ L'.clk b)
      (on' : f' :ₒ W.η.ob (L.raised t) ⟶ W.η.ob (L'.raised t))
      (square : ∀ a ∈ T.H t.rise,
        f' ⊚ W.η.arr (L.marker t a) = W.η.arr (L'.marker t a) ⊚ f)
      (i s) :
    (f * (o.gx t).id).map (o.win L t e l i s) ≤ o.win L' t e' l i s

  /-- Same generically with an unrelated trial spectator `U,U'` (or unit)
  included in each vertical side from the start. -/
  carries_more {L L' t e e' l g} {f f' : W.G.Arr} {U U' : W.G.Ob}
      (h : Arena.Game L ready t) (h' : Arena.Game L' ready t)
      (hs : t.Shift L.B L'.B e e' l g)
      (hU : U = 1 ∨ ∃ r, U = o.gx r ∧ Disjoint t.supp r.supp)
      (hU' : U' = 1 ∨ ∃ r, U' = o.gx r ∧ Disjoint t.supp r.supp)
      (on : f :ₒ L.gslot * U ⟶ L'.gslot * U')
      (packet : ∀ z b, f.map (L.packet t z b * U.full) ≤ L'.packet t z b * U'.full)
      (clk : ∀ b ≤ L'.B,
        f.map (L.clk (b.box (b.h + g)) * U.full) ≤ L'.clk b * U'.full)
      (on' : f' :ₒ W.η.ob (L.raised t) * U ⟶ W.η.ob (L'.raised t) * U')
      (square : ∀ a ∈ T.H t.rise,
        f' ⊚ W.η.arr (L.marker t a) * U.id = W.η.arr (L'.marker t a) * U'.id ⊚ f)
      (i s) :
    (f * (o.gx t).id).map (o.win L t e l i s * U.full) ≤
      o.win L' t e' l i s * U'.full
  /-- Local vertical naturality, for reductions and specialized kernels. -/
  spec_carries {p : Nat.Primes} {d : ℝ} (hp : p ∈ P) (hd : 0 ≤ d)
      {L L' t e e' l g} {f f' : W.C.Arr}
      (h : Arena.Game L ready t) (h' : Arena.Game L' ready t)
      (hs : t.Shift L.B L'.B e e' l g)
      (on : f :ₒ (W.place p).red d L.slot ⟶ (W.place p).red d L'.slot)
      (packet : ∀ z b,
        f.map ((W.place p).spec d L.slot (L.packet t z b)) ≤
          (W.place p).spec d L'.slot (L'.packet t z b))
      (clk : ∀ b ≤ L'.B,
        f.map ((W.place p).redArr d (L.res (b.box (b.h + g)))).ker ≤
          ((W.place p).redArr d (L'.res b)).ker)
      (on' : f' :ₒ (W.place p).red d (L.raised t) ⟶ (W.place p).red d (L'.raised t))
      (square : ∀ a ∈ T.H t.rise,
        f' ⊚ (W.place p).redArr d (L.marker t a) =
        (W.place p).redArr d (L'.marker t a) ⊚ f)
      (i s) :
    (f * (o.x t).id).map ((W.place p).spec d (L.slot * o.x t) (o.win L t e l i s)) ≤
      (W.place p).spec d (L'.slot * o.x t) (o.win L' t e' l i s)

/-- The first `n` indices of a cell, identified with actual draws by `d`
and realized by this particular batch via a bundle isomorphism `f`. -/
structure Stage (c : Cell W.G) (Q : W.C.Ob) (w : ℝ) (n : ℕ)
    (L : Arena T W P) (D : Finset Draw) (d : ℕ → Draw) (f : W.C.Arr) : Prop where
  ready : ready L.v
  plays : Plays D L.v.y L.A
  box : c.box = L.B
  width : w = L.w
  mult : c.ρ = o.mult L D
  on : f :ₒ o.host L D ⟶ Q
  iso : f.Iso
  mem {j} : j < n → d j ∈ D
  inj : Set.InjOn d (Set.Iio n)
  widths {j} : j < n → c.w j = (d j).w
  clk (b) : (W.η.arr f).map (o.clock L D b) = c.clk b
  wins {t : Trial} (ht : t.n < n) (i s) :
    (W.η.arr f).map (o.wins L D (d t.n) t.e t.l i s) = c.win t i s

/-- A trial cell over a bundle, admitting finite realization. -/
structure Built (c : Cell W.G) (Q : W.C.Ob) (w : ℝ) : Prop where
  host : c.host = W.η.ob Q
  repeat_width (w : Width) : ∃ᶠ n in atTop, c.w n = w
  realizes (n) (hn : 0 < n) : ∃ L D d f, o.Stage ready c Q w n L D d f

end Engine

/-- Exact specialization of positive kernels. -/
def Cell.Spec {W : Coh} [W.Here] (c : Cell W.G) (P : GoodSet) (Q : W.C.Ob) : Prop :=
  ∀ ⦃p : Nat.Primes⦄ ⦃d : ℝ⦄, p ∈ P → 0 ≤ d → ∀ e : Expr,
    let v := W.place p
    v.spec d Q (c.kern e) =
      e.kern (v.red d Q).full ⊥ (fun i => v.spec d Q (c.gen i))

namespace Engine

variable (o : Engine T W P) (ready : VMark T .E W P → Prop)

/-- Basic laws (separate: mixed signal). -/
structure Laws : Prop extends o.Extern, o.Natural ready where
  good {c Q w} : o.Built ready c Q w → c.Good
  spec {c Q w} : o.Built ready c Q w → c.Spec P Q
  cheap (M : ℝ) : 10 ≤ M → ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 0.54 →
    ∃ K : ℝ, ∀ ⦃G : QGroup⦄ ⦃F : PhaseRF W P G⦄ ⦃B : Box⦄ ⦃c : Cell W.G⦄,
      B.ell = ℓ → 0 < B.h → c.box = B → c.ρ = F.fam.ρ →
      o.Built ready c (F.fam.S B B.mass) B.mass →
      c.Cheap F B M K

end Engine
end OAI.NumberTheory.BSD.RADCOM.Trials
