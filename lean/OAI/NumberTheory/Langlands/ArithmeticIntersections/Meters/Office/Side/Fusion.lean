module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Office.Hull
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Sight

/-!
# Station fusion
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Entropy.Comparison _root_.Filter
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

variable [Full B.R] {d : Press B}

open Press
variable {p : Nat.Primes}

namespace Office
open Patchwork
variable {o : Office d}

variable {s : ℕ} [VerticalSystem]

namespace Side
variable (t : o.Side)

open Sail
variable (r r' : Reed (Harp.port p o.A)) (j : d.c.space p s)

private lemma mat_air (m : o.Auto) :
    (fun (x y : o.Label s) => (t.block r r' j m).matrix x y) =
    (fun x y => (tRUnit _).hom ≫ₐ
      o.unwound m r.inlet.f r'.outlet.f x y ≫ₐ (tRUnit _).inv) := by
  funext x y
  rw [matrix,unwound,entry,entry]
  simp only [Mor.seq_assoc]
  rfl

abbrev btm (H : ℝ) := (t.band j t.h (-H)).val
abbrev top := (t.band j 0 0).val
abbrev credit := t.rebate t.h j + t.rebate 0 j

variable [TestAPI]
variable (u : Bundle.BoundedSlopes r.inlet.port) (v : Bundle.BoundedSlopes r'.outlet.port)
    {H : ℝ} (hH : 0 ≤ H)

include u v hH

lemma fuse (m : o.Auto) :
    (tariff j).p H (t.block r r' j m) =
      (wave (D j) H (o.unwound m r.inlet.f r'.outlet.f)
        ((t.btm j H).pull (o.jack s)) ((t.top j).pull (o.jack s))).price + ↑(t.credit j) := by
  let law := (D j).law
  have h := priced (D j) (t.block r r' j m)
    (law.good_tensor u law.good_unit) (law.good_tensor v law.good_unit)
    hH _ _ _ _ (t.deep j r t.h (-H)) (t.loud j r' 0).2
  erw [mat_air, runic (D j) u v hH] at h
  exact h

lemma fuse_main :
    (tariff j).p H (t.block r r' j o.e.inv) =
      (wave (D j) H (o.patching o.e.inv r.inlet.f r'.outlet.f)
        (t.btm j H) (t.top j)).price + ↑(t.credit j) := by
  rw [t.fuse r r' j u v hH, o.hull j _ _ _ u v hH]

open Classical in
lemma fuse_ref :
    (tariff j).p H (t.block r r' j (aid _)) =
      (t.btm j H * t.top j).price +
        (D j).through H (r.inlet.f ≫ₐ r'.outlet.f) + ↑(t.credit j) := by
  have dgn : o.unwound (aid _) r.inlet.f r'.outlet.f =
      fun (x y : o.Label s) => if x = y then r.inlet.f ≫ₐ r'.outlet.f else 0 := by
    funext x y
    rw [unwound,silent]
    rfl
  rw [t.fuse r r' j u v hH,dgn,diag (D j) u v hH, ←Probe.pull_mul,Probe.price_pull_equiv]

end Side
end Office
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
