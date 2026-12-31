module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Camp.Belt.AltoS
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Camp.Belt.Merchant

/-! S harper's feast -/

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

variable (h : p.Good) (m : c.X) (i : Guests c a)

include h in
lemma even :
    (p.ax.pupil (arena a x.F) (squeeze r) (decode i) (c.xline m)).Clear :=
  h.rootInk.pupil_clear _ _ (h.visibleX _ (core i) m)

abbrev salt := sig (h.even m i).focus
abbrev seasoned := (h.carried p.key.1).cuff (h.even m i)

lemma bite_eq :
    h.bite m i (h.salt m i) = sig (h.seasoned m i) := by
  rw [seasoned,Luff.Tight.cuff,sig_trans,sig_map]
  rfl

lemma cuff_eq (i : c.D.Input a) :
    h.cuffS p.key i m = sig (h.seasoned m (invite i)) := by
  rw [cuffS,margin,show h.crease p.key.1 (decode i) = 1 from rfl,map_one,map_one,one_mul]
  rfl


end Camp.Good

namespace Camp.Belt

open Good
variable (b : p.Belt) (m : c.X)

lemma portions : b.good.Portions m b.harpS (b.good.salt m) where
  snap i := Brand.fits (b.good.even m i).focus
  cuff i := (b.good.cuff_eq m i).trans (b.good.bite_eq m (invite i)).symm
  edge := by
    intro i j f
    let k := b.good.carried p.key.1
    have rise := p.ax.trawls (bay_big r) (boost r) f (c.xline m)
    let g := fare p.key.1.lead.toCell
      (b.good.even m i).short (b.good.even m j).short (rise.limit k.small)
    refine ⟨g,rfl,?_⟩
    rw [bite_eq,bite_eq,soul,snap,screen,DGCat.Obj.comp_h_map,DGCat.Obj.comp_h_map,
      Strict.enh_h_map]
    have s := b.good.rootInk.pupil_send (c.xline m) f
      (b.good.visibleX _ (core i) m) (b.good.visibleX _ (core j) m)
    exact (across _ _).mpr (k.cuff_fare _ _ s rise)


variable (z : Bill.Seat p.trolley)
variable [Dace.IncomeLaw] [Tusk.Law]

include z in
lemma tradedS : b.good.TradedS b.row b.harpS := by
  refine b.good.tradedS z b.soundS (fun m => ⟨_,b.portions m⟩) ?_
  intro m i n
  have w := Reservoir.written b.good.inkY (b.validS p.key i m) n
  have s := b.sellsS z i m n w
  exact ⟨b.rich i m n,s⟩

end Camp.Belt
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
