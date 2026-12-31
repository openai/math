module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Toe

/-!
# Badge readings and sales

A sleeve whose edges agree with the badge, with reading payments
on leases, earns.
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


open Cache

namespace Camp.Good

variable (h : p.Good) (z : Bill.Seat p.trolley)

abbrev ins : c.D.Input a → smallCell a x.F := decode

abbrev lodgerT (i : c.D.Input a) :=
  z.rentT (larger (ins i)) _ (h.hotY c.y₀)

abbrev badgeT (i : c.D.Input a) : Brand (home a x.F).Obj :=
  sig (Bill.badgeT (h.lodgerT z i) h.takes)

omit [Db.Law] in
lemma badgeT_fits (i : c.D.Input a) :
    Fits (h.badgeT z i) (h.feeT.src.ob (c.D.actor i))
      (spot (h.dynT p.key (ins i))) :=
  Brand.fits _

omit [Db.Law] in
lemma badgeT_edge {i j : c.D.Input a} (f : a.bow.Arrow x.F (small r) (ins i) (ins j)) :
    Across (h.badgeT z i) (h.badgeT z j)
      (h.feeT.src.h.map ((subStand a x.F).pass f))
      ((arena a x.F).send (h.moveT p.key f)) := by
  obtain ⟨g,k,e⟩ := z.acrossT ((widen r).drift f) h.takes _ (h.hotY c.y₀)
  have : h.moveT p.key f = g := by
    obtain ⟨_,_⟩ := g
    cases k
    rfl
  rw [this]
  exact (across _ _).mpr e


variable {l : p.Log}

abbrev auditT (_p : Camp c a) := Audit.single (home a x.F)

lemma tradedT {b : p.HarpT}
    (sound : (h.stageT b).Sound (auditT p))
    (cuff : ∀ i, (b.tank p.key.tag i ()).cuff = h.cuffT p.key (ins i))
    (sale : ∀ i, (h.stageT b).Sale (h.base l) c.Ω () h.feeT i (h.badgeT z i)) :
    h.TradedT l b := by
  have bd : Row.Both Affordable h.feeT := h.issued.boundedT h.gives h.takes (h.hotY c.y₀)
  obtain ⟨w,f,r⟩ := buckle h.stock (full (h.dx.opened .big) _ (mem_mid _))
    (tiny (h.dx.opened .big)) (h.costT p.key) bd.1 _
    (fun i => h.cuffT p.key (ins i)) (h.badgeT z)
    (fun i => h.cuffT_fits p.key (ins i)) (h.badgeT_fits z)
    (fun e => ⟨_, h.cuffT_edge p.key e, h.badgeT_edge z e⟩)
  refine ⟨w,Stage.earns sound () rfl bd ?_ (fun i => ⟨_,(r i).trans (cuff i).symm,sale i⟩)⟩
  change Fits w ((home a x.F).eta.comp (h.designT p.key)) _
  rwa [DGCat.Obj.eta_comp]


abbrev Guests (c : Course M s d x y) (a : Room K r) :=
  Range a.bow (big r) c.D.B

variable (m : c.X)

abbrev invite (i : c.D.Input a) : Guests c a :=
  encode (larger (ins i)) (core i).2

abbrev lodgerS (i : Guests c a) :=
  z.rentS (decode i) _ (h.hotX _ (core i) m)

abbrev badgeS (i : Guests c a) : Brand (home a y.F).Obj :=
  sig (Bill.badgeS (h.lodgerS z m i))

abbrev meal (i : Guests c a) := h.raw (decode i) (core i) m

open scoped Ac

abbrev fed (i : Guests c a) : Bill.Cell a y.F :=
  ⟨p.key.1.main,p.key.1.V ⊗ₒ h.meal m i⟩

omit [Fuel] [Db.Law] [S.Pulls] [a.U.CI] in
lemma badgeS_fits (i : Guests c a) :
    Fits (h.badgeS z m i) ((h.feeS m).src.ob (spot (decode i))) (spot (h.fed m i)) :=
  Brand.fits _

abbrev bite (i : Guests c a) (w : Brand a.br.C.Obj) : Brand (home a y.F).Obj :=
  push p.key.1.carry w * sig ((h.carried p.key.1).grip (h.meal m i))

structure Portions (b : p.HarpS)
    (w : Guests c a → Brand a.br.C.Obj) : Prop where
  snap (i) : Fits (w i) ((p.snap m).ob (spot (decode i))) (Brine.wearing (h.meal m i))
  cuff (i) : (b.tank p.key.tag i m).cuff = h.bite m (invite i) (w (invite i))

  edge {i j} (f : a.bow.Arrow x.F (big r) (decode i) (decode j)) :
    ∃ g : a.bow.Arrow y.F (big r) (h.fed m i) (h.fed m j),
      g.shoot = Bill.route p.trolley f (h.payX m) ∧
      Across (h.bite m i (w i)) (h.bite m j (w j))
        ((p.soul m).h.map ((arena a x.F).send f)) ((arena a y.F).send g)

abbrev auditS (_p : Camp c a) := probeAudit (x.deg s d) (home a y.F)

omit [GeneralizedBooleanAlgebra M] [Fuel] [S.Pulls] [a.U.CI] in
lemma soul_eq :
    ((p.stopsX.test m).comp (p.designS p.key.1)) = p.soul m :=
  p.stop_lantern p.key.1 m

lemma tradedS {b : p.HarpS}
    (sound : (p.stageS b).Sound (auditS p))
    (parts : ∀ m, ∃ w, h.Portions m b w)
    (sale : ∀ m i, (p.stageS b).Sale (h.base l) c.Ω m (h.feeS m) i (h.badgeS z m (invite i))) :
    h.TradedS l b := by
  intro m
  obtain ⟨w,t⟩ := parts m
  have bd : Row.Both Affordable (h.feeS m) := h.issued.boundedS h.gives _
  have view : (auditS p).view (p.stopsX.test m) := ⟨_,rfl⟩
  have cheap : Affordable (p.soul m) := by
    rw [← soul_eq]
    exact h.safeS _ _ view
  have x := offers (h.dx.opened .big) (h.dx.titled .big)
  obtain ⟨v,f,r⟩ := buckle x (full (h.dy.opened .big) _ (mem_mid _))
    (tiny (h.dy.opened .big)) cheap bd.1 (h.fed m)
    (fun i => h.bite m i (w i)) (h.badgeS z m)
    (fun i => ((t.snap i).push _).trans (Brand.fits _))
    (h.badgeS_fits z m) (by
      intro i j e
      obtain ⟨g,eq,ac⟩ := t.edge e
      obtain ⟨g',eq',p⟩ := z.acrossS e _ (h.hotX _ (core i) m) (h.hotX _ (core j) m)
      have E := eq.trans eq'.symm
      have : g = g' := by
        cases g; cases g'; cases E; rfl
      cases this
      exact ⟨_,ac,(across _ _).mpr p⟩)

  refine ⟨v, ⟨f, ?_⟩, Stage.earns sound m view bd ?_ ?_⟩
  · intro u hu
    let i := encode u hu.2
    exact ⟨h.lodgerS z m i,_,t.snap i,r i⟩
  · simp only [Deck.addressCases]
    change Fits v ((p.stopsX.test m).comp (p.designS p.key.1)) _
    rwa [soul_eq]
  · intro i
    exact ⟨_,(r (invite i)).trans (t.cuff i).symm,sale m i⟩

end Camp.Good
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
