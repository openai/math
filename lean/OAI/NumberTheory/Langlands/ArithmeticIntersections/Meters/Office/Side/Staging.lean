module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Office.Conduit

/-!
# The fan and matrix entries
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

variable (r r' : Reed (Harp.port p o.A)) (j : d.c.space p s)

omit [VerticalSystem] in
private lemma air {C : Ac} [Tensor C] {X Y : C} (f : Mor X Y) :
    f ⊗ₐ aid (tUnit _) = ((tRUnit X).hom ≫ₐ f) ≫ₐ (tRUnit Y).inv := by
  rw [← tRUnit_nat, Mor.seq_assoc,IsoA.hom_inv,Mor.seq_aid]

lemma fan (k) : (t.stage k r j).fan =
    .jump id (((tRUnit _).hom ≫ₐ r.inlet.f) ≫ₐ (o.plug p).inv) := by
  let X := (r.patch (tariff j).K ((o.proj p s).space o.star))
  have h : X.fan = .jump id r.inlet.f := by
    apply Mat.ext
    intro i l
    rw [Mat.jump, ite_eq_left (show (id i : Unit) = l by rfl)]
    rfl
  change X.fan ⊗ₛ Mat.id ((o.proj p s).space o.mic) ≫ₛ Mat.id _ = _
  rw [Mat.seq_id,h,Mat.id,Mat.jump_tensor]
  exact congrArg _ (air _)

lemma collect (k) : (t.stage k r j).collect =
    .jump id ((o.plug p).hom ≫ₐ r.outlet.f ≫ₐ (tRUnit _).inv) := by
  let X := (r.patch (tariff j).K ((o.proj p s).space o.star))
  have h : X.collect = .jump id r.outlet.f := by
    apply Mat.ext
    intro i l
    rw [Mat.jump, ite_eq_left (show (id i : Unit) = l by rfl)]
    rfl

  change Mat.id _ ≫ₛ X.collect ⊗ₛ Mat.id ((o.proj p s).space o.mic) = _
  rw [Mat.id_seq,h,Mat.id,Mat.jump_tensor, ←Mor.seq_assoc]
  exact congrArg _ (air _)

@[instance_reducible] def block (m : o.Auto) :=
  (t.stage t.h r j).connect ((o.proj p s).map _ _ m) (t.stage 0 r' j)

lemma matrix (m : o.Auto) : (t.block r r' j m).matrix =
    o.conduit p s m ((tRUnit _).hom ≫ₐ r.inlet.f) (r'.outlet.f ≫ₐ (tRUnit _).inv) := by
  dsimp only [block, Patch.connect]
  rw [fan, collect]
  rfl

lemma bill_eq (u u' : o.StringSet p) (e : Row.Iso o.row o.row)
    (i : d.c.Sky p) (J : ℝ) (s : ℕ) :
    t.bill u u' e i J s =
      (tariff (i.rep s)).p (scale s * J)
        (t.block (u s) (u' s) (i.rep s) e.inv) := by
  let P := o.proj p s
  let lo := t.stage t.h (u s) (i.rep s)
  let hi := t.stage 0 (u' s) (i.rep s)
  change (tariff (i.rep s)).p (scale s * J)
    ⟨lo.lower, hi.upper, lo.fan ≫ₛ P.map o.row o.row (aid _) ≫ₛ
      P.map o.row o.row e.inv ≫ₛ hi.collect⟩ = _
  rw [Projection.map_aid,Mat.id_seq]
  rfl

lemma caption_eq (u u' : o.StringSet p) (i : d.c.Sky p) (J : ℝ) (s : ℕ) :
    t.caption u u' i J s =
      (tariff (i.rep s)).p (scale s * J)
        (t.block (u s) (u' s) (i.rep s) (aid _)) := rfl

end Side
end Office
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
