module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Tour
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Camp.Troupe
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Strapped

/-!
# Folding

Deflation on a widened label returns the small label.
Comparison word natural in arrows and zipped with year echo.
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


abbrev smallCell (a : Room K r) (F : Face) := a.bow.Cell F (small r)
abbrev smallVert (v : smallCell a F) := (little a F).cell v.y v.X
abbrev largeVert (v : smallCell a F) := (subStand a F).vertex v

namespace Camp.Good

variable (h : p.Good) (v : smallCell a x.F)

abbrev puff : Brand (home a x.F).Obj := sig (h.widening_ok.grip v.y v.X)
omit [Db.Law] in
lemma puff_ok : Fits (h.puff v) ((widening a x.F).ob (smallVert v)) (largeVert v) :=
  Brand.fits _

abbrev fold : Brand (little a x.F).D.Obj :=
  (push p.deflate (h.puff v))⁻¹ * vertex (smallVert v) p.pass

omit [Db.Law]
lemma fold_ok : Fits (h.fold v) (p.deflate.ob (largeVert v)) (smallVert v) :=
  ((h.puff_ok v).push p.deflate).symm.trans (h.fits.vertex _)

lemma fold_turns {v v'} (f : a.bow.Arrow x.F (small r) v v') :
    Across (h.fold v) (h.fold v')
      (p.deflate.h.map ((subStand a x.F).pass f)) ((little a x.F).send f) := by
  have a := vertex_natural h.fits ((little a x.F).send f)
  rw [DGCat.Obj.comp_h_map,DGCat.eta_h_map] at a
  exact ((across _ _ |>.mpr (h.widening_ok.turns f)).push p.deflate).symm.trans a

end Camp.Good


namespace PairCell

@[instance_reducible] def puff {wx : u.Crew F} :
    ∀ {v v'}, PairCell wx.low v v' → PairCell wx.top (larger v) (larger v')
  | _,_,.pair y k => .pair _ k

end PairCell

namespace Tour.Good
variable (h : t.Good δ)
variable {v v'} (p : PairCell t.wx.low v v')

lemma zip_puff :
    Zip t.wx.top.pier (tip t.wx.inflate (smallVert v) p.signal) p.puff.signal
      (h.left.puff v) (h.right.puff v') := by
  obtain ⟨y,k⟩ := p
  exact zip_boost _ _ h.sx.inflate y k

lemma zip_fold :
    Zip t.wx.low.pier (tip t.k.k (largeVert v) p.puff.signal) p.signal
      (h.left.fold v) (h.right.fold v') := by
  have q := zip_tip h.hk.latch p.fits
  rw [tip_comp,tip_refl] at q
  exact ((h.zip_puff p).leg h.hk.fits (h.left.puff_ok v)).symm.trans q

end Tour.Good
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
