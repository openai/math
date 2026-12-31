module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Measured
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Polarization
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay

/-!
Matched gauges on the very widening face in an entry.
-/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

open Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {L : Ac.{0}} [Tensor L]


def matched (col : Col → g.clock.Color) (X Y : Face) (z : X → ℂ) (w : Y → ℂ) :=
  image col X z = image col Y w

variable [Serre.Available.{0}] {G : GGov g L} {D : Depot L}
variable {x y : Parlor g} {i j : G.Pad mainU}

lemma Enters.widen (v : RankSafe G) (l : D.BasicLaw)
    {f} (h : Enters G D x y i j f) :
    ∃ col : Col → g.clock.Color,
      (∀ a ∈ y.shape, Tendsto (y.col a) mainU.f (𝓝 (col a))) ∧
      Measured (salon G D x j) (salon G D y j)
        (matched col x.shape y.shape)
        (D.enter mainU (G.years _) x.shape y.shape j.data) := by
  obtain ⟨a,t,rfl⟩ := h.passage
  have := t.iso (v y h.dst.allowed) l (h.src.time.2.trans h.dst.time.2.symm)
  obtain ⟨col,hc,m⟩ := h.correspond v l
  refine ⟨col,hc,fun z hz => (m z hz).1,?_⟩
  intro z hz w hw e
  have u := (t.passport (v y h.dst.allowed) l).shows
    (l.base.bench (h.src.age v).grown) (l.base.bench (h.gate v l).src)
    hz (.self hz)
  simpa only [IsIso.inv_hom_id_assoc,inv_one,mul_one] using!
    u.inv.trans ((m z hz).2 w hw e)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
