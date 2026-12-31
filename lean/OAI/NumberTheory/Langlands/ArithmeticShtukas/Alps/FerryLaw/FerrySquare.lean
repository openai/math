module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.FerryLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Duplicate

/-!
# Inclusion square for EP

Given the duplication property for good invoices, apply the schematic
square: duplicate one entire book of invoices. The target-side direct
motion *itself* guarantees that duplicating preserves invertibility
of the pivots.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.FerryLaw

open _root_.CategoryTheory Filter DG
open scoped Ac
open LatticeModifications Place Supply PIT Lander
open Cart

set_option autoImplicit false
-- Avoid expanding station-dependent DG objects.
set_option backward.isDefEq.lazyProjDelta false

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} {s : g.Shop}
variable {Flt : Fleet B.rates p}
variable {I : Type} {U : UFrame I} {x : Rise l y I}
  {f : Face} {r : x.Forms t} {d : Deck U}

variable [JacketKit] {c : t.DayRights s l y Flt}
variable {r' : x.Forms t} {d' : Deck U}

theorem square [SealLaw] (w : FerryLaw c)
    (h : x.Stay t f d r) (h' : x.Stay t f d' r')
    (k : (h.thin c).Trail) (k' : (h'.thin c).Trail)
    (u : k.pier.hedge.Includes (M := (h.thin c).engine)
       (R := (h'.thin c).engine.R) k'.pier.hedge)
    (v : k.platform.hedge.Includes (M := k.engine) (R := k'.engine.R) k'.platform.hedge)
    {a b} (ga : Direct (k.pier.scene (Lab.orthant f)) (k'.pier.scene (Lab.orthant f))
      (u.graph.box (.id _)) a)
    (gb : Direct (k.platform.scene (Lab.orthant f)) (k'.platform.scene (Lab.orthant f))
      (v.graph.box (.id _)) b)
    (dup : ∀ p : k.portage, Duplicates u v p k.passer k'.passer) :
    a ≫ (h'.thin c).rd.ferry c U f k'.e k'.spin k'.n =
    (h.thin c).rd.ferry c U f k.e k.spin k.n ≫ b := by
  obtain ⟨p,m,t⟩ := w h k
  obtain ⟨p',m',t'⟩ := w h' k'
  obtain ⟨s,j⟩ := m.opens
  have good : (s.duplicate u v p).Good k'.passer :=
    fun g => dup p _ (j.good g)
  exact Lading.square (m := k'.cross p' (.id _)) good t' ga
    (dupSparse_square u k.pier.yaw) (t.push j) gb
    (s.walk_duplicate u v p p' k.pier.yaw) m.left m'.right m.dense

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.FerryLaw
