module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Camp.Alto

/-!
# Paid image at a cell

The lamp image unfolds through the small-room inlet in the
presence of an insertion; without an insertion we stay big.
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

variable {c : Course M s d x y} {p : Camp c a}

open Probe DG.Brand
open scoped Fuel
variable [Db.Law]

variable [Fuel] [S.Pulls] [a.U.CI] [o.U.CI]
variable {δ : ℝ} {t : Tour c u}


namespace Camp

variable (p) (v : Address a.bow x.F y.F (joint r)) (i : smallCell a x.F)

abbrev zeroLamp := p.ax.lamp (arena a x.F) (squeeze r)

/-- Image after normalizing the fold. -/
@[instance_reducible]
def page : (cat ℚ (x.deg s d) a.br.C).Obj :=
  match v.left with
  | none => p.zeroLamp.ob (largeVert i)
  | some _ => (p.tinyLamp v).ob (smallVert i)

@[instance_reducible]
def printEdge {i j} (f : a.bow.Arrow x.F (small r) i j) :
    ∀ v, (p.page v i ⟶ p.page v j)
  | ⟨none,_⟩ => p.zeroLamp.h.map ((subStand a x.F).pass f)
  | ⟨some _,_⟩ => (p.tinyLamp _).h.map ((little a x.F).send f)

abbrev lineItem (m : c.X) :=
  (p.page v i).ob (corner _ m.1)

abbrev pen {i j} (f : a.bow.Arrow x.F (small r) i j) (m : c.X) :=
  atV (p.printEdge f v) (corner _ m.1)

abbrev stroke {m n : c.X} (f : c.xline m ⟶ c.xline n) :=
  belt (p.page v i) f


namespace Good

variable {p} (h : p.Good) (v : Address a.bow x.F y.F (joint r)) (i : smallCell a x.F)

@[instance_reducible]
def crease : Brand (cat ℚ (x.deg s d) a.br.C).Obj :=
  match v.left with
  | none => 1
  | some _ => push (p.tinyLamp v) (h.fold i)

abbrev margin (m : c.X) := vertex (corner _ m.1) (h.crease v i)

lemma crease_ok :
    Fits (h.crease v i) ((p.lantern v).ob (largeVert i)) (p.page v i) := by
  rcases v with ⟨_|_,_⟩
  · exact Fits.refl _
  · exact (h.fold_ok i).push _

lemma margin_ok (m : c.X) :
    Fits (h.margin v i m) (p.focal v m (largeVert i)) (p.lineItem v i m) :=
  (h.crease_ok v i).vertex _

lemma margin_edge {i j} (f : a.bow.Arrow x.F (small r) i j) (m : c.X) :
    Across (h.margin v i m) (h.margin v j m)
      (p.string v m ((subStand a x.F).pass f)) (p.pen v f m) := by
  apply Across.vertex
  rcases v with ⟨_|_,_⟩
  · exact Across.refl _
  · dsimp only [lantern]
    rw [DGCat.Obj.comp_h_map]
    exact (h.fold_turns f).push _


lemma margin_tick {m n : c.X} (f : c.xline m ⟶ c.xline n) :
    Across (h.margin v i m) (h.margin v i n)
      (p.chime v f (largeVert i)) (p.stroke v i f) := by
  obtain ⟨e,q⟩ := h.crease_ok v i
  rw [margin,margin,←q,←sig_vertex,←sig_vertex]
  exact (across _ _).mpr (Mirror.line_naturality e.hom f)

end Good
end Camp

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
