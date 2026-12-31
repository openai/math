module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Legitimate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Admitted
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Anchor
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Plain

/-!
The witnessed motion routes use the same return
as the whole palette road system.
-/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

open Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {L : Ac.{0}} [Tensor L]


variable [Serre.Available.{0}] {G : GGov g L} {q : Fuel}
variable {D : Depot L}
variable {n : ℕ} {x y : Parlor g} {i j : G.Pad mainU}

variable [Theme.GrowLaw] (l : D.BasicLaw) (high : GUp G q (loose g))
include l high

lemma Enters.eq_inc {f} (h : Enters G D x y i j f) :
    f = G.inc D (g.district (loose g) _) x y i j := by
  obtain ⟨a,v,rfl⟩ := h.passage
  rw [Via.eq_walk l (foyer high h.dst.allowed h.src.allowed.nonempty h.edge.sub) v]
  rfl

variable (more : D.Plus)
include more

lemma Commuting.byRoad {f} (h : Commuting G D n x y i j f) :
    G.ByRoad D (g.district (loose g) _) n x y i j f := by
  induction h with
  | entry a b e =>
      have hi := e.iso (safe_rank high) l more
      rw [e.eq_inc l high] at hi ⊢
      exact .inc ⟨a,e.src.apt⟩ ⟨b,e.dst.apt⟩ e.edge
        (e.src.time.2.trans e.dst.time.2.symm) hi
  | trans _ _ a b => exact .trans a b
  | symm _ a => exact .symm a

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {R : RGov g K L} {u : Traffic R G (loose g)}
variable {z : Fin g.n → ZF K g.ι}

lemma Travels.byMotion (t : Maker G) {board f}
    (h : Travels G D t.p t.j t.i board z (Maker.shift u (g.start z)) f) :
    ∃ f', t.ByMotion D u (g.start z) f' ∧ f ≫ board = board ≫ f' := by
  obtain ⟨⟨pf,temp,name,w⟩,a,b,c,r,s,e⟩ := h.path
  have pf₀ := h.enter.dst
  have v : pf = t.i.pal := a.face.trans pf₀.face.symm
  have d : temp = t.i.tempo := a.time.2.trans pf₀.time.2.symm
  have n : name = t.i.name := b.symm
  subst pf temp name
  exact ⟨_,⟨w,⟨a.member.2,c.links⟩,r,s.byRoad l high more,rfl⟩,e⟩

variable {p : Spark g}

theorem Travels.unique_of_traffic
    (single : ∀ (t : Maker G) ⦃f f'⦄, t.ByMotion D u (g.start z) f →
      t.ByMotion D u (g.start z) f' → f = f')
    {board f g'}
    (h : Travels G D p j i board z (Maker.shift u (g.start z)) f)
    (k : Travels G D p j i board z (Maker.shift u (g.start z)) g') :
    f = g' := by
  let t : Maker G := ⟨p,h.short,i,j,h.enter.dst.apt,h.enter.src.apt,
    h.enter.dst.time.2,h.enter.src.time.2⟩
  obtain ⟨r,a,e⟩ := h.byMotion l high more t
  obtain ⟨s,b,e'⟩ := k.byMotion l high more t
  cases single t a b
  have := h.enter.iso (safe_rank high) l more
  exact (cancel_mono board).mp (e.trans e'.symm)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
