module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Oxygen
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arches
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Passport

/-!
# Riding the D rail

This is a valid Track at each reader; runs carry their passengers
uniformly across readers.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory DG
open scoped Ac


open Filter LatticeModifications Supply Rush Place Emission

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {f : Face}

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}

set_option backward.isDefEq.lazyProjDelta false

open Travel Travel.Plot

namespace Alps.Rise

abbrev Camp (x : Rise l y I) (U : UFrame I) (t : Timbral m) :=
  Point U (x.Forms t)

variable {x : Rise l y I}

abbrev Dock (f : Face) (a : x.Camp U t) :=
  x.Port t f {a.card f} a.data

omit [QLinear B.N] in
lemma Climate.dock (h : x.Climate U f)
    {a} (k : (x.chart U t f).Apt a) : Dock f a :=
  h.port k

omit [QLinear B.N] in
lemma Dock.apt {a : x.Camp U t} (k : Dock f a) :
    (x.chart U t f).Apt a :=
  k.station

omit [QLinear B.N] in
lemma Climate.incl (h : x.Climate U f)
    {d r d' r'} (e : (x.chart U t f).Inc d r d' r') :
    x.Incl t f d r d' r' :=
  ⟨h.port e.src,h.port e.tgt,e.deck,e.agree⟩

end Alps.Rise

namespace Tyrol

open Alps Alps.Rise

variable {M : Model t hp s l y}
variable {T : Rail M f} {n : ℕ} {x : Rise l y I}

structure Expedition (T : Rail M f) (n : ℕ) : Prop where
  rail : T.Valid n
  oxygen : Oxygen t hp s l y f
  paint : Painter M f

namespace Rail

abbrev track (T : Rail M f) (x : Rise l y I) (U : UFrame I) (α : x.Reads) :
    Track (x.Forms t) DGCat.{0} where
  obj r := ((M.pod U x f r).v α).C
  incl r r' := T.hop U x r r' α

abbrev ride (T : Rail M f) (a b : x.Camp U t) (α : x.Reads) :
    ((M.pod U x f a.data).v α).C ⟶ ((M.pod U x f b.data).v α).C :=
  (T.track x U α).run (x.chart U t f) a b

structure Rides (T : Rail M f) (a b : x.Camp U t) : Prop where
  passport (α) : ((M.pod U x f a.data).v α).Passport
    ((M.pod U x f b.data).v α) (.id _) 1 (T.ride a b α)
  pass : Wedge.Picture.Pass (M.pod U x f a.data).pic (M.pod U x f b.data).pic
    (T.ride a b)

end Rail

namespace Expedition

variable (h : Expedition T n) {a b : x.Camp U t}

omit [QLinear B.N] in
open scoped Classical in
theorem tile_cofinal {r}
    (p : (x.chart U t f).Tile a b r) :
    Cofinal {b.card f} {a.card f,b.card f} := by
  refine ⟨_,Finset.mem_singleton_self (b.card f),fun c hc => ?_⟩
  rcases Finset.mem_insert.mp hc with rfl | hc
  · exact p.step.1
  · exact (Finset.mem_singleton.mp hc) ▸ le_rfl


variable [Theme.GrowLaw]

include h

lemma valid (g : x.Climate U f) : (x.chart U t f).Valid :=
  (h.oxygen.fuel g).valid

lemma track (g : x.Climate U f) (α) :
    (T.track x U α).Valid (x.chart U t f) where
  valid := h.valid g
  incl_comp p q := h.rail.comp (g.incl p) (g.incl q)
  incl_iso p c := (h.rail.back (g.incl p) c).iso _

lemma ride_comp {c} (ha : Dock f a) (hb : Dock f b) (hc : Dock f c)
    (p : a.tempo ≤ b.tempo) (q : b.tempo ≤ c.tempo) (α) :
    T.ride a b α ≫ T.ride b c α = T.ride a c α :=
  (h.track ha.snow.climate α).comp ha.apt hb.apt hc.apt p q

lemma tile (g : x.Climate U f)
    {r} (p : (x.chart U t f).Tile a b r) (α) :
    T.ride a b α ≫ T.hop U x b.data r α = T.hop U x a.data r α :=
  (h.track g α).tile p

lemma iso (g : x.Climate U f)
    {r} (p : (x.chart U t f).Tile a b r) (α) :
    IsIso (T.hop U x b.data r α) :=
  (h.track g α).tile_iso p

private lemma ticket (g : x.Climate U f)
    {r} (p : (x.chart U t f).Tile a b r) : T.Rides a b := by
  let := h.iso g p
  have eq : T.ride a b =
      fun α => T.hop U x a.data r α ≫ inv (T.hop U x b.data r α) :=
    funext fun α => (h.track g α).tile_factor p
  have k := h.rail.hop (g.incl p.inc₁)
  have i := g.incl p.inc₂
  constructor
  · intro α
    rw [eq]
    simpa only [inv_one,mul_one] using!
      (k.passport α).comp ((h.rail.hop i).passport α).inv
  · rw [eq]
    exact k.pass.comp (h.rail.back i (tile_cofinal p)).pass

lemma rides_via {c r r'} (ha : Dock f a) (hb : Dock f b)
    (ac : (x.chart U t f).Tile a c r) (cb : (x.chart U t f).Tile c b r') :
    T.Rides a b := by
  have g := ha.snow.climate
  have eq : T.ride a b = fun α => T.ride a c α ≫ T.ride c b α :=
    funext fun α => (h.ride_comp ha (g.dock ac.tgt) hb ac.step.1 cb.step.1 α).symm
  constructor
  · intro α
    rw [eq]
    simpa only [mul_one] using!
      ((h.ticket g ac).passport α).comp ((h.ticket g cb).passport α)
  · rw [eq]
    exact (h.ticket g ac).pass.comp (h.ticket g cb).pass

lemma rides (ha : Dock f a) (hb : Dock f b)
    (p : a.tempo ≤ b.tempo) : T.Rides a b := by
  obtain ⟨_,_,_,ac,cb⟩ := (h.valid ha.snow.climate).via ha.apt hb.apt p
  exact h.rides_via ha hb ac cb

end Expedition
end Tyrol
end OAI.NumberTheory.Langlands.ArithmeticShtukas
