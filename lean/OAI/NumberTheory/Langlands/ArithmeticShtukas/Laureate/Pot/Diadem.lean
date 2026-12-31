module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Pot.Moon
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Easel
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Easel.Runs.Softly
import OAI.NumberTheory.Langlands.Price.Scale

/-!
# Crowning
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG


open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}
variable [Probe.PricingAPI]

variable {p} {h : Helm p r d} {Q : Pot h}
namespace Pot

abbrev Cycle (Q : Pot h) :=
  Stock.Tandem (warehouse p) → Fock.Reel (rainbow p).wired Q.c.C.triCat

@[instance_reducible] def diadem (Q : Pot h) (l : Q.Pendant) (a : Q.Cycle) : Crown p r d :=
  ⟨Q.c, ⟨fun n s => (l.m n s).h, a⟩, Q.γ⟩

variable {R : Press.Tincture (rainbow p) (Db p.Z.C)}
  {e : Easel R Q.t.rep Q.γ.c}

lemma diadem_shines [DirectedStore (warehouse p)] [BUP.Law] (q : Q.Fuel)
    {v : Enamel p Q.c} (dawn : Q.Dawn v)
    {l : Q.Pendant} {a : Q.Cycle}
    (k : Chords.Sparks h.κ) (m : l.Shiny v) (f : Q.Frostly)
    (b : e.Prime Q.c.priceC h.a.onC)
    (w : e.Runs Q.c.priceC a) :
    (Q.diadem l a).Shines := by
  refine ⟨q.clear, fun j => w.scaled j, ?_, ?_, ?_, fun j => w.pair j⟩
  · rintro _ ⟨t,_,hp,θ,rfl⟩ n s
    exact (Speed.one.mp (m.speed n s) t).scale hp θ
  · exact fun c d n s => q.fresh k f (m.speed n s) (Pendant.small q dawn m n s) c d
  · exact fun j => w.good b q.clear.closeC j

end Pot

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
