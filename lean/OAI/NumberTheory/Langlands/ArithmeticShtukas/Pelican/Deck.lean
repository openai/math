module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Address
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Harp
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Stand.Bond
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Drop
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Dock
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Wind
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Wing

/-!
# Shared staging for joint kernel actions
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG LatticeModifications Supply PIT Emission Shuttle Galley Podium

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Podium.Link a o} {M : Type}

variable {F G H : Face}

open Cache Probe

abbrev arena (a : Room K r) (F : Face) := a.dock F (big r)
abbrev home (a : Room K r) (F : Face) := (arena a F).D

abbrev ports (e : Podium.Link a o) (F : Face) : Hall.Pier :=
  ⟨home a F, home o F,e.pass F (big r)⟩

abbrev mid (F : Face) : F → ℂ := fun _ => Complex.I

omit [Serre.Available] in
lemma mem_mid (F : Face) : mid F ∈ F.cone.tube :=
  fun _ => lt_of_lt_of_eq one_pos Complex.I_im.symm

abbrev center (a : Room K r) (F : Face) := (arena a F).price (mid F)

abbrev widen (r : S.Routes) : Wind (small r) (big r) :=
  .byLe Layout.sub₁ le_rfl

abbrev larger (v : a.bow.Cell F (small r)) : a.bow.Cell F (big r) :=
  ⟨v.y.enlarge Layout.sub₁,v.X⟩

@[instance_reducible]
def subStand (a : Room K r) (F : Face) :
    Stand a.bow F (small r) (home a F) where
  vertex v := (mainStand (arena a F)).vertex (larger v)
  pass f := (arena a F).send ((widen r).drift f)

structure Deck (F G : Face) where
  d : Disjoint F.slots G.slots
  B : Crate F
  Q : Crate (F ∪ G)

abbrev depot (a : Room K r) (F G : Face) := a.dock (F ∪ G) (joint r)
abbrev cabinet (a : Room K r) (F G : Face) := mainStand (depot a F G)
abbrev jp (a : Room K r) (F G : Face) := (depot a F G).price (mid (F ∪ G))

section
variable (D : Deck F G)

abbrev Deck.Index (a : Room K r) := Range a.bow (joint r) D.Q
abbrev Deck.Input (a : Room K r) := Range a.bow (small r) D.B
abbrev Deck.Options (a : Room K r) (q : D.Index a) := Address.Seat D.d q
abbrev Deck.Tag (a : Room K r) := Sigma (D.Options a)

structure Base (a : Room K r) (M : Type) where
  cx : (subStand a F).ChoirData D.B
  cj : (cabinet a F G).ChoirData D.Q
  key : D.Tag a
  log : Row M (depot a F G).D.Obj

abbrev Deck.part (q : D.Tag a) := (cabinet a F G).point q.1
abbrev Deck.actor (i : D.Input a) := (subStand a F).point i

end

namespace Base

variable {D : Deck F G} [GeneralizedBooleanAlgebra M]

structure Valid (b : Base D a M) (Ω : M) : Prop where
  ec : (subStand a F).Sang (center a F) b.cx
  qc : (cabinet a F G).Sang (jp a F G) b.cj
  src : b.log.src = D.part b.key
  taps : ∃ t, Taps Ω b.log t

abbrev Core (D : Deck F G) (a : Room K r) (M : Type) :=
  Keel (cpx (D.Index a)) (depot a F G).D M

open Carousel

abbrev Deployed (b : Base D a M) (s : Core D a M) :=
  ∃ k, s.Sails k (cpx.single _ b.key.1) b.log (jp a F G) ∧ cells k = b.cj.seed

lemma Valid.deploy [RoofLaw] {b : Base D a M} {Ω : M} (h : b.Valid Ω) :
    ∃ s, b.Deployed s ∧ ∃ t, Taps Ω s.κ t := by
  obtain ⟨_,k,r,g⟩ := h.qc.rep
  have src : b.log.src = (cells k).obj b.key.1 := by rw [g]; exact h.src
  obtain ⟨s,m⟩ := floatKeel r.pres r.complete r.strong b.log _ src
  have := m.full
  have := m.faithful
  exact ⟨s,⟨k,m,g⟩,Taps.exists_preimage s.inc.h (by rw [m.row]; exact h.taps)⟩

lemma Valid.complete {b : Base D a M} {Ω : M} (h : b.Valid Ω) :
    (jp a F G).DirectComplete :=
  let ⟨_,_,r,_⟩ := h.qc.rep; r.complete

end Base

section
variable [Db.Law] {N : DGCat.{0}} [Stable N]

/-- One wing's plan of action on a deck. -/
structure Stage (D : Deck F G) (a : Room K r) (N : DGCat.{0}) (H : Face) where
  buoy : Buoy (arena a H)
  stops : Stops N (home a H)
  design : D.Tag a → Enh (home a F) N
  harp : Harp buoy stops (cabinet a F G) (D.Options a) (small r) D.B

variable {D : Deck F G}

namespace Stage

variable (s : Stage D a N H)

abbrev Sound (p : Audit N (home a H)) :=
  s.harp.Sounding (subStand a F) s.design (center a F) (jp a F G) p (mid H)

abbrev oct (b : Base D a M) (p : Audit N (home a H)) :=
  Harp.octave s.buoy s.stops b.cx (center a F) p (mid H)

variable [GeneralizedBooleanAlgebra M]

def Earns (b : Base D a M) (Ω : M)
    (stop : Enh N (home a H)) (l : Nick M (home a F) (home a H))
    (w : Brand (Enh (home a F) (home a H))) : Prop :=
  ∃ p, s.Sound p ∧ (s.oct b p).Fare Ω s.harp.dial b.log b.key (s.design b.key) stop l w

end Stage
end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
