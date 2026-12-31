module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Quiver
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Camp.Alto

/-! T harp — static fee in Y -/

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


open scoped Ac

namespace Camp.Belt

variable (b : p.Belt) (v : c.D.Addressing a) (i : c.D.Input a)

omit [Fuel] [S.Pulls] [a.U.CI] in
include b in
lemma shortT : p.tusk.ShortT v.1 (c.yline c.y₀) :=
  b.good.static v |>.2

abbrev tankT : Reservoir p.buoyX
    (fun m => (b.lens i m c.y₀).ob (c.D.part v.tag)) where
  cell := b.good.dynT v (decode i)
  cuff := b.good.cuffT v (decode i)
  target m := target i m c.y₀ v p
  spot m := b.hit i m c.y₀ v
  via m := (p.tusk.viaT v.1 (decode i) (c.xline m) (c.yline c.y₀)).fire


open Filter

omit [Fuel] [S.Pulls] [a.U.CI] in
lemma pass {B : Buoy (arena a H)} {A C}
    {x : Reservoir B A} {y : Reservoir B C} {m g}
    {f : a.bow.Arrow H (big r) x.cell y.cell} {w}
    (s : (x.spot m).Seen (y.spot m) g w)
    (v : ∀ᶠ i in a.U.f,
      B.apt.feed 1 f (B.tick m) i ≫ₐ y.via m i = x.via m i ≫ₐ w i) :
    x.Pass y f m g :=
  ⟨_,s,v.mono fun _ p => by rw [Aperture.feed_one] at p; exact p⟩

abbrev harpT : p.HarpT where
  scan i _ m := b.lens i m c.y₀
  tank := Deck.addressCases fun v i _ => b.tankT v i

variable [Tusk.Law]

lemma validT :
    (b.tankT v i).Valid ((b.good.designT v).ob (c.D.actor i)) where
  fits := b.good.cuffT_fits v (decode i)
  sees m := b.good.seesWeave v i m
  spot m := b.clear i m c.y₀ v
  iso _ := b.tusk.sound.isoT _ _ _ _


lemma curlT : b.harpT.Curls := by
  intro q q'
  induction q using Deck.addressCases with | _ v =>
  induction q' using Deck.addressCases with | _ w =>
  intro f i _
  simp only [harpT,Harp.cell,Deck.addressCases]
  obtain ⟨u,d⟩ := b.tusk.sound.curlT (decode i) (c.yline c.y₀)
    (u := v.1) (u' := w.1) f (b.shortT v) (b.shortT w)
  refine ⟨u,fun m => ?_⟩
  refine pass (b.hears i m c.y₀ v (w := w) f) ?_
  exact d (c.xline m)

lemma soundT :
    (b.good.stageT b.harpT).Sound (Good.auditT p) := by
  refine b.good.soundT (fun i _ m => (b.ok i m c.y₀).bounded (mem_mid _)) b.curlT
    ⟨?_,?_, fun f => Empty.elim f⟩
  · apply Deck.addressCases
    intro v i _
    simp only [harpT, Deck.addressCases]
    exact b.validT v i
  intro i j f k m
  obtain ⟨g,v⟩ := b.step_edge f m c.y₀
  refine ⟨g, Deck.addressCases fun q => ?_⟩
  simp only [Harp.Wins,Harp.cell,Good.stageT,harpT,Deck.addressCases]
  refine ⟨_,b.good.cuffT_edge q f,?_⟩
  refine pass (v q) ?_
  exact b.tusk.sound.paysT q.1 f (c.xline m) (c.yline c.y₀) (b.shortT q)

end Camp.Belt

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
