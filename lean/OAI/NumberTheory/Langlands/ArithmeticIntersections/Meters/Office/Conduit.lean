module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Office.Cable

/-!
# Threading the wire as a matrix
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
variable (o : Office d)

variable (p : Nat.Primes) (s : ℕ)

@[instance_reducible] def sheath (U : (B.prime p).L) : Space (B.prime p).L :=
  ⟨o.row.lLab.flat.abc s,U⟩

variable {U V : (B.prime p).L}

def conduit (m : o.Auto)
    (u : Mor U (Harp.port p o.A)) (v : Mor (Harp.port p o.A) V) :
    Mat (o.sheath p s U) (o.sheath p s V) :=
  Mat.jump (B := (o.proj p s).space o.row) id (u ≫ₐ (o.plug p).inv) ≫ₛ
    (o.proj p s).map o.row o.row m ≫ₛ
      Mat.jump (A := (o.proj p s).space o.row) id ((o.plug p).hom ≫ₐ v)

lemma entry (m : o.Auto)
    (u : Mor U (Harp.port p o.A)) (v : Mor (Harp.port p o.A) V)
    (x y : o.Label s) :
    o.conduit p s m u v x y =
      u ≫ₐ (B.prime p).atL.map (o.circuit m s (o.jack s x,o.jack s y)) ≫ₐ v := by
  rw [conduit,Mat.jump_seq_apply, circuit_entry]
  conv_lhs => rhs; rhs; change id y
  erw [Mat.seq_jump_apply, id_eq]
  simp only [Mor.seq_assoc]
  exact Function.injective_id

lemma silent (u : Mor U (Harp.port p o.A)) (v : Mor (Harp.port p o.A) V) :
    o.conduit p s (aid _) u v = .jump id (u ≫ₐ v) := by
  rw [conduit, Projection.map_aid, Mat.id_seq, Mat.jump_seq,
    Mor.seq_assoc,IsoA.inv_hom_seq]
  rfl

variable {W : (B.prime p).L}

def Wired (m n : o.Auto) : Prop :=
  (o.proj p s).map o.row o.row (m ≫ₐ n) =
    (o.proj p s).map o.row o.row m ≫ₛ (o.proj p s).map o.row o.row n

lemma wired (m n : o.Auto) : ∀ᶠ s in haze.f, o.Wired p s m n :=
  (Projection.map_seq o.row o.row o.row m n).mono fun _ h => h _

lemma chain (m n : o.Auto) (wire : o.Wired p s m n) (u : Mor U (Harp.port p o.A))
    (v : IsoA (Harp.port p o.A) V) (w : Mor (Harp.port p o.A) W) :
    o.conduit p s m u v.hom ≫ₛ o.conduit p s n v.inv w =
      o.conduit p s (m ≫ₐ n) u w := by
  unfold Wired at wire
  rw [conduit,conduit,conduit,wire]
  simp only [Mat.seq_assoc]
  refine congrArg (fun t => _ ≫ₛ ((o.proj p s).map o.row o.row) m ≫ₛ t) ?_
  rw [← Mat.seq_assoc, Mat.jump_seq,Mor.seq_assoc,IsoA.hom_inv_seq,IsoA.hom_inv]
  exact Mat.id_seq _

end Office
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
