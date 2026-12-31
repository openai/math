module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Loom.Sash

/-!
# Loom: repeating a textile
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


namespace Loom

variable {rawFog : UFrame ℕ} [RawFree rawFog]
open Arith Measurements Filter Patchwork _root_.MeasureTheory Conservatory
open scoped Ac PF.PrimeCentral _root_.Topology Classical

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {c : Conservatory B} {p : Nat.Primes} {s : ℕ}
open Cuts

variable {X : Type} [Finite X] (I : Type) [Finite I]

@[implicit_reducible] def bundle (x : Textile c p s X Unit) :
    Textile c p s (I → X) Unit :=
  .stack fun i => x.pull (· i)

lemma bundle_tight {x : Textile c p s X Unit} (h : x.Tight (c.ceiling s)) :
    (bundle I x).Tight (c.ceiling s) := Fabric.stack_tight (fun _ => h.pull _)

lemma bundle_raw (x : Textile c p s X Unit) (u) :
    (bundle I x).raw u = crowd (fun _ => x.raw u) := rfl

lemma bundle_price {D : ProbeData} {x : State D X} {v : ℝ} (h : x.val.price = v) :
    (crowd fun _ : I => x).val.price = ((Nat.card I * v : ℝ) : EReal) := by
  let _ := Fintype.ofFinite I
  rw [crowd,State.price_pi]
  simp only [h, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]
  let f : ℝ →+ EReal := ⟨⟨_, EReal.coe_zero⟩, EReal.coe_add⟩
  rw [← nsmul_eq_mul]
  exact (map_nsmul f _ _).symm

namespace Sash

variable (D : Lab finiteKit) (P : Spool)
variable (x : Sash c p (fun _ => D))

@[implicit_reducible] def roll : Sash c p (P.roll D).flat :=
  fun s => (bundle Unit (bundle (P.index s) (x s))).pull ((P.single.plot D).see s)


variable {x}

lemma roll_drapes {m : c.Mist p (fun _ => D)} {v} (h : x.Drapes m v) :
    (x.roll D P).Drapes (m.roll D P) (fun s => Nat.card (P.index s) * v s) where
  raw s u := by simp only [Mist.roll,roll,Fabric.pull,bundle_raw,h.raw]
  price s u := by
    simp only [Mist.roll,State.val_pull, Probe.price_pull_equiv]
    convert bundle_price Unit (bundle_price (P.index s) (h.price s u)) using 1
    simp
  tight := h.tight.mono fun _ hs => (bundle_tight _ (bundle_tight _ hs)).pull _

end Sash
end Loom
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
