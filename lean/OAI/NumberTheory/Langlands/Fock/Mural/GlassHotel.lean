module

public import OAI.NumberTheory.Langlands.Fock.Strand.ReelCanon
public import OAI.NumberTheory.Langlands.Fock.Thread
public import OAI.NumberTheory.Langlands.Fock.Venue.PassiveLift

/-! Hotel through a mirror. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fock.Mural

open DG LatticeModifications _root_.CategoryTheory Probe

set_option backward.isDefEq.lazyProjDelta false

variable {Q : DG.Graph} {α : Type} {d : α → ℕ}
    {C : DGCat.{0}} [Stable C] {I : Type} {B : VenueBook Q d C I}
    {s : Seal B.base} {E : Ac.{0}}
    {wire : Q.Obj → Q.Obj → Type} (u : Mural s wire)

/-- Colors of the wires on the sealed category. -/
@[instance_reducible]
def palette : Palette wire s.S := ⟨s.gen.ob, u.arrow⟩

variable [Fintype α] [Abel E] [PricingAPI] {r : Length E ℝ}
    {i : AF E C.triCat.ac} {P : Val C}

abbrev display (s : Seal B.base) : Enh s.S (cat ℚ d C) := s.test

structure Glass (r : Length E ℝ) (P : Val C) (i : AF E C.triCat.ac)
    (k : Mirror u.palette (display s)) : Prop where
  price (j : I) : Lit d (display s) P (s.price j)
  slice {N : Bia C C C} (h : P.1.Product P.1 P.1 N.tri) (x) :
    k.lit (((N.shade (shape ℚ d)).left ((enter i).obj x)).comp (display s))
  mild {A : Reel E s.S.triCat} (h : ∀ j : I, A.Projects (s.price j) r) (x)
    (F : Enh s.S s.S) (e : F.h ≅ A.leftAt x) : k.gentle F

variable {u} {k : Mirror u.palette (display s)}
    {w : Wallpaper E wire (Tick d)} (v : Venue r P.1 i) (g : u.Glass r P i k)
    {l : Ladder (Tick d) (shape ℚ d) C}

include g in
theorem Glass.unique {m} {f : w.Move m}
    {A A' : Reel E s.S.triCat} (h : u.Plays r f A) (h' : u.Plays r f A') :
    Nonempty (BiAI A.strip A'.strip) :=
  Reel.Carries.iso k.test_up (h.lifts.admits (g.mild h.projects))
    (h'.lifts.admits (g.mild h'.projects)) (f := f) h.on_wire h'.on_wire

include v g

theorem Glass.create [MoritaLaw] [FrontAPI] [QLinear E]
    (c : l.Marks (enter i) (u.palette.push (display s)) w)
    (t : l.Tests (enter i)) (mix : l.Shaded)
    {m} {f : w.Move m} (hr : ∀ x y, r (m x y) = r x * r y) (valid : f.Valid) :
    ∃ q : Thread k c f, q.strand.Priced P.1 ∧ u.Plays r f (q.strand.reel i) := by
  obtain ⟨W⟩ := v.weft m
  obtain ⟨q⟩ := Mirror.thread (c := c) (k := k) v.portal t mix valid W
    (g.slice (v.product W hr))
  have p : q.strand.Priced P.1 := v.product q.weft hr
  exact ⟨q,p, (q.strand.admits q.gentle).lifts, fun j => (g.price j).projects v p,
    q.strand.carries k q.gentle q.lifts⟩

theorem Glass.solved [WardrobeLaw] [MoritaLaw] [FrontAPI] [QLinear E]
    (c : l.Marks (enter i) (u.palette.push (display s)) w)
    (t : l.Tests (enter i)) (mix : l.Shaded) :
    u.Solved r w where
  extend hr _ valid := by
    obtain ⟨_,_,a⟩ := g.create v c t mix hr valid
    exact ⟨_,a⟩
  pair coh hr _ compat _ h _ price preserve p := by
    choose q priced plays using fun z => g.create v c t mix (hr z) (compat.valid z)
    obtain ⟨j,_,hk,θ,rfl⟩ := price
    exact ((g.price j).scale hk θ).pair v
      (Thread.sturdy t mix v.detects coh compat q) priced
      (fun z => g.unique (h z) (plays z)) preserve p

end OAI.NumberTheory.Langlands.Fock.Mural
