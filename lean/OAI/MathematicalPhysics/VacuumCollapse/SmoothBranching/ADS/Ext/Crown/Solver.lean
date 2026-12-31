module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Operands
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkChief

/-!
# Staged solves: the solution algorithm

These definitions already prescribe all the expansions on one
snapshot. They need no licensing assumptions, bookkeeping data,
spectator variables, or even a choice of terminal grammar.

* `Tape.score`, `Tape.ink`: operators and input series for the
  algorithms of `B.Score.Core`. Reserved letters have specific
  uses: each pen stamps its writing; single-note guest seeds use
  one stamp per payment.
* `screen`: solve without tones, without dependence of the
  programs on clocks, and without any corrections to the bed.
  Output: mean Einstein density and effective Hamiltonian after
  eliminating everything. Evaluation is at the depth for the
  current year.

`Veil` allows auxiliary calls using decorated pen seeds (e.g., to
extract constraints on coefficients); `screen` always uses zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Counter Pen ZoomCalc

variable [Request] [Design] [Forecast] [Zoom] {p : Plan} {σ : Type}

namespace Tape

variable (t : Tape p) (years : p.Leaf → Year)

abbrev snap [Press] (i : p.Leaf) :=
  (t.stage i).snap (years i).menu i.cell

abbrev drum (i : p.Leaf) :=
  (t.stage i).leaflet.drum (years i).menu i.cell

variable [Press] [Chief]

abbrev device (i : p.Leaf) :=
  (t.snap years i).device ((years i).key i.cell)

def score : Score p.tune where
  Λ := t.Λ
  pipe := p.noteCases _
    (fun i j θ => ((t.device years i).pilot i.seat j θ).toPipe)
    (fun h _ => (t.guest h).pipe)
    t.tone

theorem pipe_pen (i : p.Leaf) (j : Fin 3) :
    (t.score years).pipe (i.seat.note j) =
      fun θ => ((t.device years i).pilot i.seat j θ).toPipe :=
  p.noteCases_pen ..

theorem pipe_guest (h : p.visits) :
    (t.score years).pipe (p.guestNote h) = fun _ => (t.guest h).pipe :=
  p.noteCases_guest ..

theorem pipe_tone (h : p.rings) (j : Fin p.tone.notes) :
    (t.score years).pipe (p.toneNote h j) = t.tone h j :=
  p.noteCases_tone ..

variable (s : Stamps p (fun i => (years i).menu) σ) (f : Veil p (fun i => (years i).menu))
  (k : Play p σ)

def ink : Score.Ink p.tune σ where
  bed := k.bed
  seed := p.noteCases _
    (fun i => (t.device years i).seed i.seat (f i) (t.drum years i) (k.pen i) (s.pen i))
    (fun h => (t.guest h).thread p h s.guest)
    k.tone

theorem seed_pen (i : p.Leaf) (j : Fin 3) :
    (t.ink years s f k).seed (i.seat.note j) =
      (t.device years i).seed i.seat (f i) (t.drum years i) (k.pen i) (s.pen i) j :=
  p.noteCases_pen ..

theorem seed_guest (h : p.visits) :
    (t.ink years s f k).seed (p.guestNote h) = (t.guest h).thread p h s.guest :=
  p.noteCases_guest ..

theorem seed_tone (h : p.rings) (j : Fin p.tone.notes) :
    (t.ink years s f k).seed (p.toneNote h j) = k.tone h j :=
  p.noteCases_tone ..

/-! ### Dependence on snapshots -/

structure Same (t' : Tape p) : Prop where
  lambda : t.Λ = t'.Λ
  snap (i) : (t.snap years i).free = (t'.snap years i).free
  drum (i) : t.drum years i = t'.drum years i
  guest : t.guest = t'.guest
  tone : t.tone = t'.tone

namespace Same
variable {t years} {t' : Tape p}

theorem device (h : t.Same years t') (i) : t.device years i = t'.device years i := by
  unfold Tape.device
  rw [← Snap.device_free, h.snap, Snap.device_free]

theorem score (h : t.Same years t') : t.score years = t'.score years := by
  unfold Tape.score
  rw [h.lambda, funext h.device, h.guest, h.tone]

variable {s f k} {f' : Veil p (fun i => (years i).menu)} {k' : Play p σ}

theorem ink (h : t.Same years t') (hf : ∀ i θ, (f i θ).Same (f' i θ))
    (hb : k.bed = k'.bed)
    (hp : ∀ i θ, (k.pen i θ).Same (Print.staff (years i).menu) (k'.pen i θ))
    (ht : k.tone = k'.tone) :
    t.ink years s f k = t'.ink years s f' k' := by
  unfold Tape.ink
  rw [hb, funext h.device, funext h.drum, h.guest, ht]
  congr 2
  funext i j
  unfold Device.seed
  split
  · apply Series.ext
    intro n
    funext z
    exact congrFun ((t'.device years i).emit_same _ _ (hf i z.1) (hp i z.1) _ _ n) _
  · rfl

end Same
end Tape

/-! ### Screen

Since the algorithm uses just one year per occupied leaf (plus
one depth), it's insensitive to years in empty stands.
-/

variable [Press] [Chief]

def reply {t : Tune} [Finite σ] (d : ℕ) (s : Score t) (k : Score.Ink t σ) : MF × OH :=
  (fun x => (s.e k Set.univ).eval d (0,x),
   fun z => (s.ham k Set.univ).eval d (0,z))

def showCard (h : ¬p.rings) (years : p.Leaf → Year) (d : ℕ) (c : Card p K KC)
    (guest : Visitor p) (g : MF) : MF × OH :=
  let t := c.tape h guest
  reply d (t.score years) (t.ink years (Stamps.badge ..) 0 (c.play g))

def screen (h : ¬p.rings) (m : Mileage) (c : Card p K KC)
    (guest : Visitor p) (g : MF) : MF × OH :=
  showCard h (p.years m) m.y.depth c guest g

theorem screen_years (h : ¬p.rings) {m m' : Mileage} (hd : m.y.depth = m'.y.depth)
    (he : ∀ i : p.Leaf, i.year m = i.year m') :
    screen h m = screen h m' := by
  unfold screen
  rw [hd, show p.years m = p.years m' from funext he]

theorem screen_no_ahead (h : ¬p.rings) {m m' : Mileage} (hd : m.y = m'.y)
    (he : ¬p.occupied .ahead) :
    screen h m = screen h m' := by
  refine screen_years h (congrArg _ hd) fun i => ?_
  unfold Plan.Leaf.year
  have hi := i.occupied
  revert hi
  cases i.stand
  · exact fun hg => (he hg).elim
  · exact fun _ => hd

namespace Card

/-- Match at each occupied leaf, ignoring movement guards and
allowing unused cells and off-staff lanes to change. -/
structure Same (c : Card p K KC) (menus : p.Leaf → Menu) (c' : Card p K KC) : Prop where
  lambda : c.Λ = c'.Λ
  leaflet (i) : (c.stage i).leaflet = (c'.stage i).leaflet
  stave (i) : ((c.stage i).lobby.stave i.cell).free = ((c'.stage i).lobby.stave i.cell).free
  base (i) : (c.stage i).lobby.base = (c'.stage i).lobby.base
  glass (i) : (c.stage i).lobby.glass i.cell = (c'.stage i).lobby.glass i.cell
  pen (i) : (c.pen i).Same (Print.staff (menus i)) (c'.pen i)

variable {c c' : Card p K KC} {m : Mileage}

omit [Chief] in
theorem Same.tape (hf : c.Same (p.menus m) c') (h : ¬p.rings) (guest : Visitor p) :
    (c.tape h guest).Same (p.years m) (c'.tape h guest) where
  lambda := hf.lambda
  snap i := by
    dsimp only [Tape.snap, Stage.snap, Lobby.snap, Card.tape, Snap.free]
    rw [hf.leaflet, hf.stave, hf.base, hf.glass]
  drum i := by
    dsimp only [Tape.drum, Card.tape]
    rw [hf.leaflet]
  guest := rfl
  tone := rfl

theorem Same.screen (hf : c.Same (p.menus m) c') (h : ¬p.rings) :
    Crown.screen h m c = Crown.screen h m c' := by
  funext guest g
  have hSame := hf.tape h guest
  refine congrArg₂ (reply m.y.depth) hSame.score ?_
  exact hSame.ink (fun _ _ => .refl _) rfl (fun i _ => hf.pen i) rfl

end Card

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown
