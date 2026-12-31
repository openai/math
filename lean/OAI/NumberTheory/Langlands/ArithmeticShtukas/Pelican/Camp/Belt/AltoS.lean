module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Camp.Belt.AltoT
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Camp.Inkage

/-! S harp — static fee in X -/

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


namespace Camp.Belt

variable (b : p.Belt) (v : c.D.Addressing a) (i : c.D.Input a) (m : c.X)


abbrev tankS : Reservoir p.buoyY
    (fun n => (b.lens i m n).ob (c.D.part v.tag)) where
  cell := b.good.dynS v i m
  cuff := b.good.cuffS v i m
  target n := target i m n v p
  spot n := b.hit i m n v
  via n := (p.tusk.viaS v.1 (decode i) (c.xline m) (c.yline n)).fire

abbrev harpS : p.HarpS where
  scan i m n := b.lens i m n
  tank := Deck.addressCases fun v => b.tankS v

variable [Tusk.Law]

lemma validS :
    (b.tankS v i m).Valid ((p.stopsX.rail.see m).obj ((p.designS v.1).ob (c.D.actor i))) where
  fits := b.good.cuffS_fits v i m
  sees n := b.good.visibleY v n
  spot n := b.clear i m n v
  iso _ := b.tusk.sound.isoS _ _ _ _


lemma curlS : b.harpS.Curls := by
  intro q q'
  induction q using Deck.addressCases with | _ v =>
  induction q' using Deck.addressCases with | _ w =>
  intro f i m
  simp only [harpS,Harp.cell,Deck.addressCases]
  obtain ⟨u,d⟩ := b.tusk.sound.curlS (decode i) (c.xline m)
    (u := v.1) (u' := w.1) f (b.good.shortS v i m) (b.good.shortS w i m)
  refine ⟨u,fun n => ?_⟩
  refine pass (b.hears i m n v (w := w) f) ?_
  exact d (c.yline n)

lemma soundS :
    (p.stageS b.harpS).Sound (Good.auditS p) := by
  refine b.good.soundS (fun i m n => (b.ok i m n).bounded (mem_mid _)) b.curlS ⟨?_,?_,?_⟩
  · apply Deck.addressCases
    intro v i m
    simp only [harpS, Deck.addressCases]
    exact b.validS v i m
  · intro i j f m n
    obtain ⟨g,v⟩ := b.step_edge f m n
    refine ⟨g, Deck.addressCases fun q => ?_⟩
    simp only [Harp.Wins,Harp.cell,stageS,harpS,Deck.addressCases]
    refine ⟨_,b.good.cuffS_edge q m f,?_⟩
    refine pass (v q) ?_
    exact b.tusk.sound.paysS q.1 f (c.xline m) (c.yline n)
      (b.good.shortS q i m) (b.good.shortS q j m)
  · intro m m' f i n
    change Monom (x.deg s d) m.1 m'.1 at f
    obtain ⟨g,v⟩ := b.step_tick i f.edge n
    refine ⟨g, Deck.addressCases fun q => ?_⟩
    simp only [Harp.Wins,Harp.cell,stageS,harpS,Deck.addressCases]
    refine ⟨_,b.good.cuffS_tick q i f,?_⟩
    refine pass (v q) ?_
    exact b.tusk.sound.ticksS q.1 (decode i) b.good.rootInk.opens.passive f.edge (c.yline n)
      (b.good.shortS q i m) (b.good.shortS q i m')

end Camp.Belt
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
