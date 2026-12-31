module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Camp.Good.Token
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Mirror
import OAI.NumberTheory.Langlands.DG.PostH

/-!
# Soundness assembled from local slot criteria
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


namespace Camp.Good

variable (h : p.Good)

include h
lemma inkX : p.ax.Inked (arena a x.F) 1 :=
  (h.dx.opens .big).inked (h.dx.opened .big).ready (bay_one _)

lemma inkY : p.ay.Inked (arena a y.F) 1 :=
  (h.dy.opens .big).inked (h.dy.opened .big).ready (bay_one _)

abbrev FitScan (f : Enh (depot a x.F y.F).D a.br.C) :=
  (jp a x.F y.F).MapBounded a.br.metal.price f.h

lemma soundS {b : p.HarpS}
    (scan : ∀ i k t, FitScan (x := x) (y := y) (b.scan i k t))
    (curls : b.Curls)
    (tune : b.Tuneful (subStand a x.F) (p.stageS b).design) :
    (p.stageS b).Sound (auditS p) where
  ink := h.inkY
  full := full (h.dy.opened .big)
  zone := Filter.mem_atTop _
  member := mem_mid _
  complete := Audit.detects_vertices
  clear := Stops.clear_probe (.tail _ .rfl)
  scan := scan
  curls := curls
  tune := tune
  design := by
    apply Deck.addressCases
    intro v
    simp only [Deck.addressCases]
    exact h.safeS _


lemma soundT {b : p.HarpT}
    (scan : ∀ i k t, FitScan (x := x) (y := y) (b.scan i k t))
    (curls : b.Curls)
    (tune : b.Tuneful (subStand a x.F) (h.stageT b).design) :
    (h.stageT b).Sound (auditT p) where
  ink := h.inkX
  full := full (h.dx.opened .big)
  zone := Filter.mem_atTop _
  member := mem_mid _
  complete := Audit.detects_single
  clear := Stops.clear_one _
  scan := scan
  curls := curls
  tune := tune
  design := by
    apply Deck.addressCases
    intro v
    exact h.safeT v

end Camp.Good


namespace Camp

/-!
## The S rail decomposed through the inner lantern

Before applying `v.carry`.
-/

variable (p) (v : Address a.bow x.F y.F (joint r))

abbrev focal (m : c.X) (Z : (home a x.F).Obj) :=
  ((p.lantern v).ob Z).ob (corner _ m.1)

abbrev string (m : c.X) {Z Z' : (home a x.F).Obj} (f : Z ⟶ Z') :=
  atV ((p.lantern v).h.map f) (corner _ m.1)

abbrev chime {m n : c.X} (f : c.xline m ⟶ c.xline n)
    (Z : (home a x.F).Obj) :=
  belt ((p.lantern v).ob Z) f

omit [GeneralizedBooleanAlgebra M] [Fuel] [S.Pulls] [a.U.CI]
lemma edge_string (m : c.X) {Z Z' : (home a x.F).Obj} (f : Z ⟶ Z') :
    (p.stopsX.rail.see m).map ((p.designS v).h.map f) =
      v.carry.h.map (p.string v m f) := by
  dsimp only [designS]
  rw [DGCat.Obj.comp_h_map]
  exact atV_post_enh ..

lemma tick_chime {m n : c.X} (f : Monom (x.deg s d) m.1 n.1)
    (Z : (home a x.F).Obj) :
    (p.stopsX.rail.jump (i := m) (j := n) f).app ((p.designS v).ob Z) =
      v.carry.h.map (p.chime v f.edge Z) :=
  Mirror.post_line v.carry _ _

end Camp

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
