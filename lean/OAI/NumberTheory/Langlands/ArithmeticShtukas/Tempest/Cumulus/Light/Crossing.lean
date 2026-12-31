module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Light
public import OAI.NumberTheory.Langlands.LatticeModifications.Crossing
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore

/-!
# From both-shore illumination and the ferry fare to crossing any Spark
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Supply Emission
open Filter WireSys
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable [Serre.Available.{0}] [Brew] [Blend]
variable [VelocityKit.{0}] [Reamp.{0}]

variable {W : Hanger g} {S : Finset Nat.Primes}
variable {h : Stage g.d.N} {hs : h.size < g.d.N}
variable (c : Cumulus W S h hs)

variable {I J : Type} {E : UFrame I} {R : UFrame J}
variable {x y : Ship W.store (W.gsys S (h.next hs)).op}
variable {v : I → x.View} {w : J → y.View} {b : E.Branch R} {f : Ferry x v y w b}
variable {c}

theorem Light.crossing (hc : c.Light)
    (hx : c.d.Crew x) (hy : c.d.Crew y) (hf : f.OK)
    {p : Spark g} (hp : p.Short) {A} (ha : p.face ⊆ A) :
    (f.shift W.shop).Crossing ⊤ ⊤ (x.buttons W.shop v) (y.buttons W.shop w)
      g.dimensions ((W.G S (h.next hs)).workPatch p A)
      ((W.G S (h.next hs)).workPatch p A) p.face A (fun _ => 1) := by
  have fare := hc.sail hx hy hf
  exact {
    left := ⟨((hc.lights E hx v).dawn hp ha).sunrise _, p.nonempty, ha⟩
    right := ⟨((hc.lights R hy w).dawn hp ha).sunrise _, p.nonempty, ha⟩
    ignited := fare.ignited
    lets := (fare.goes ⟨A,p.colors,p.nonempty.mono ha,hp.short⟩).lets _ _ }

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus
