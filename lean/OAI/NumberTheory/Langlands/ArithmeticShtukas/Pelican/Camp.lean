module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Booking.License
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Season
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Plinth
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Ops
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Convertible

/-!
# Joint camp

Parameters for a single stage construction.
Two camps share a deck and fee requirements.
Each has apertures and a booking, before fixing
any joint-dock receipts.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG LatticeModifications Supply PIT Emission Shuttle Galley Podium

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Podium.Link a o} {M : Type}

variable {F G H : Face}

variable {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}
    {s : ℕ → ℕ} {d : ℕ} {x y : Panel} [GeneralizedBooleanAlgebra M]


namespace Deck
variable (D : Deck F G)

abbrev Addressing (a : Room K r) :=
  { v : Address a.bow F G (joint r) // v.Pitches D.d D.Q }

variable {D}

abbrev Addressing.tag (v : D.Addressing a) : D.Tag a := v.1.pick D.d v.2
abbrev Addressing.cell (v : D.Addressing a) := v.1.cell D.d

@[elab_as_elim]
abbrev addressCases {motive : D.Tag a → Sort*}
    (h : ∀ v : D.Addressing a, motive v.tag) :
    ∀ tag, motive tag
  | ⟨_,.make u k⟩ => h ⟨u,k⟩

end Deck

open Cuisine Tide Probe

structure Course (M : Type) (s : ℕ → ℕ) (d : ℕ) (x y : Panel) where
  D : Deck x.F y.F
  σ : Strait (x.twin y)
  Ω : M
  tx : Unit ⊕ x.F → ℚ
  ty : Unit ⊕ y.F → ℚ

variable (c : Course M s d x y)

namespace Course

abbrev SX := Set.Ici c.tx
abbrev SY := Set.Ici c.ty
abbrev X := ↥c.SX
abbrev Y := ↥c.SY
abbrev x₀ : c.X := ⟨c.tx,show c.tx ≤ c.tx from le_rfl⟩
abbrev y₀ : c.Y := ⟨c.ty,show c.ty ≤ c.ty from le_rfl⟩

abbrev xline (t : c.X) := bundle (x.deg s d) t.1
abbrev yline (t : c.Y) := bundle (y.deg s d) t.1

abbrev costX (w : Qty) (v : c.D.Addressing a) (t : c.X) :=
  w + v.1.xword.width + Booking.rate x s d t.1

abbrev costY (v : c.D.Addressing a) (t : c.Y) :=
  v.1.right.width + Booking.rate y s d t.1

end Course

set_option backward.isDefEq.respectTransparency.types false in
structure Camp (a : Room K r) where
  terms : Terms M a
  moon : a.bow.Y y.F (joint r)
  pitches : (Address.mk none moon).Pitches c.D.d c.D.Q
  loopX : Looper a.port a.recd (x.day s d)
  loopY : Looper a.port a.recd (y.day s d)
  deflate : Enh (home a x.F) (a.dock x.F (small r)).D
  pass : Brand (Enh (a.dock x.F (small r)).D (a.dock x.F (small r)).D)

namespace Camp

variable {c} (p : Camp c a)

abbrev trolley := p.terms.trolley x.F y.F c.Ω ⟨p.moon.w,p.moon.width⟩

abbrev key : c.D.Addressing a := ⟨⟨none,p.moon⟩,p.pitches⟩

abbrev cupX := p.loopX.cup x.F
abbrev cupY := p.loopY.cup y.F
abbrev ax := p.cupX.aperture
abbrev ay := p.cupY.aperture

abbrev buoyX : Buoy (arena a x.F) := ⟨_,_,p.ax,c.SX⟩
abbrev buoyY : Buoy (arena a y.F) := ⟨_,_,p.ay,c.SY⟩

structure Rich : Prop where
  xtoll (w) (hw : c.D.B.Core w) (v : c.D.Addressing a) (t) :
    c.σ.left.Wide (c.costX w v t) ∧ p.terms.lx (c.costX w v t)
  ytoll (v : c.D.Addressing a) (t) : c.σ.right.Wide (c.costY v t) ∧ p.terms.ly (c.costY v t)

structure Good : Prop extends Rich p where
  dx : a.PencilReady s d x p.loopX
  dy : a.PencilReady s d y p.loopY
  officeX : a.Good s x.F
  officeY : a.Good s y.F
  officeJ : a.Good s (x.F ∪ y.F)
  warm : a.Warmed s (x.F ∪ y.F)
  sound : c.σ.Sound
  up : a.Parity _ _ _ (widening a x.F)
  back : a.Parity _ _ _ p.deflate
  fits : p.pass.Fits (p.deflate.comp (widening a x.F)) (a.dock x.F (small r)).D.eta
  issued : Bill.Issued p.trolley


namespace Good
variable {p} (h : Good p)

abbrev payX (t : c.X) :=
  (h.dx.good .cache).tick (c.xline t)

abbrev payY (t : c.Y) :=
  (h.dy.good .big).tick (c.yline t)

include h

lemma visibleY (v : c.D.Addressing a) (t : c.Y) :
    p.ay.Sees v.1.right (c.yline t) :=
  (h.ytoll v t).1.1

lemma baselineX {w : Qty} (hw : c.D.B.Core w) (t : c.X) :
    let l := w + Booking.rate x s d t.1
    c.σ.left.Wide l ∧ p.terms.lx l := by
  have a : c.costX w p.key t = w + Booking.rate x s d t.1 :=
    congrArg (· + _) (add_zero w)
  dsimp only
  rw [← a]
  exact h.xtoll w hw p.key t

lemma visibleX {roles} (v : a.bow.Lad x.F roles) (hv : c.D.B.Core v.width) (t : c.X) :
    p.ax.Sees v (c.xline t) :=
  (h.baselineX hv t).1.1

lemma hotX (v : Bill.Cell a x.F) (hv : c.D.B.Core v.y.width) (t : c.X) :
    p.trolley.HotX (Bill.seed y.F v) (h.payX t) := by
  change p.terms.lx (v.y.width + (p.cupX.ruler.tag _).width)
  rw [(h.dx.good .cache).width]
  exact (h.baselineX hv t).2

lemma hotY (t : c.Y) : p.trolley.HotY (h.payY t) := by
  change p.terms.ly (p.moon.width + (p.cupY.ruler.tag _).width)
  rw [(h.dy.good .big).width]
  exact (h.ytoll p.key t).2

end Good
end Camp
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
