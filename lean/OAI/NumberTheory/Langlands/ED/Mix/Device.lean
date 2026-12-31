module

public import OAI.NumberTheory.Langlands.ED.Mix.Ferry
public import OAI.NumberTheory.Langlands.ED.Mix.Wired

/-!
# Factoring a pipe through a cylinder pair

Formal device providing raw left/right relations. It produces one
cylinder intersection problem. That intersection models the canonical
pipe cut whenever the entries match the two halves.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix

open ArithmeticIntersections Arith
open scoped Ac

variable {W : Ac.{0}} [Tensor W] {R S : Arith}

structure Device (F : TFun W R.B) (G : TFun W S.B) (I : Type) where
  X0 : R.Bundle
  X : R.Bundle
  P : W
  Y : S.Bundle
  Y1 : S.Bundle
  p : RelA (fore F X0 P) (fore F X0 P)
  first : I → Bool → RelA (fore F X0 P) (fore F X P)
  second : Bool → I → RelA (aft G Y P) (aft G Y1 P)
  c : RelA (aft G Y P) (aft G Y P)

variable {F : TFun W R.B} {G : TFun W S.B}

def Device.cylinder {I} [Fintype I] (D : Device F G I) : Cylinder F G where
  X := D.X
  P := coil I D.P
  Y := D.Y
  A := (wireDiag Bool (fore F D.X0) D.p ≫ᵣ
    wireMatrix (fore F D.X0) (fore F D.X) D.first).range
  B := (wireDiag I (aft G D.Y) D.c).ker ⊓
    (wireMatrix (aft G D.Y) (aft G D.Y1) D.second).ker

variable {m : AddMap R S} {M : m.Mover F G}

section
variable {X : R.Bundle} {Y Z : S.Bundle} {P : W} {V : S.B}

@[instance_reducible] def front (h : M.Valid)
    (i : IsoA (deck G (m.bundle X) Y P) V) :
    Port (sail m Y) (fore F X) P V :=
  ⟨_, board h X Y, i⟩

@[instance_reducible] def rear (i : IsoA (deck G Y Z P) V) :
    Port (tLeft Y.gen) (aft G Z) P V :=
  ⟨_, embark G Y Z, i⟩
end

variable [Division] {d e : Type} [Fintype d] [Fintype e] {L : Shape d e} {T : Pattern L}

def Pipe.patch (U : Pipe L S) (T : Pattern L) : Patch S :=
  ⟨U.middle T, U.cut T⟩

namespace Device

open CategoryTheory.Langlands

structure Link (h : M.Valid) (T : Pattern L) (D : Device F G T.N) (U : Pipe L S) where
  a : IsoA (deck G (m.bundle D.X0) D.Y D.P) U.s.inB
  b : IsoA (deck G (m.bundle D.X) D.Y D.P) U.m.inB
  z : IsoA (deck G (m.bundle D.X) D.Y1 D.P) U.t.inB
  left : Sends _ (front h a).iso (front h a).iso D.p U.p
  f (k j) : Sends _ (front h a).iso (front h b).iso (D.first k j)
    ((tRight _).relMap (U.X.rel (T.f k j)))
  right : Sends _ (rear b).iso (rear b).iso D.c U.c
  g (i k) : Sends _ (rear b).iso (rear z).iso (D.second i k)
    ((tLeft _).relMap (U.Y.rel (T.g i k)))

omit [Division] [Tensor W] in
private theorem manyCut {C : Ac} [Abel C] {F : AF C S.G} {A : AF W C}
    {P : W} {Y : S.B} (p : Port F A P Y) (I : Type) [Finite I]
    (s : Sb (A (coil I P))) :
    (S.gen.map (pack I p.C' p.exit).hom).push (sendsCut F (p.edge.app _) s) =
      sendsCut F (p.many I) s := by
  rw [sendsCut, ← Mor.seq_push]
  rfl

theorem Link.connect {h : M.Valid} {D : Device F G T.N} {U : Pipe L S}
    (l : Link h T D U) : (D.cylinder.patch M).Match (U.patch T) := by
  let i := pack T.N _ l.b
  let j := (S.gen.iso i).hom
  refine ⟨i, ?_⟩
  have x : j.push (ahead (carry M D.X _ D.cylinder.A) D.Y.gen) =
      (relDiag Bool U.s U.p ≫ᵣ U.first T).range := by
    erw [← boardAhead h]
    refine (manyCut (front h l.b) T.N _).trans ?_
    have e := sail_exact m D.Y
    exact (((front h l.a).diag e l.left).seq e
      ((front h l.a).matrix (front h l.b) e l.f)).range e
  have y : j.push (behind (m.bundle D.X).gen D.cylinder.B) =
      (relDiag T.N U.m U.c).ker ⊓ (U.second T).ker := by
    refine (manyCut (rear l.b) T.N D.cylinder.B).trans ?_
    have e := tLeft_exact (m.bundle D.X).gen
    exact (Sends.inf e _ _).trans (congrArg₂ (· ⊓ ·)
        (((rear l.b).diag e l.right).ker e) (((rear l.b).matrix (rear l.z) e l.g).ker e))
  exact ((S.gen.iso i).hom_monic.push_inf _ _).trans
    ((congrArg₂ (· ⊓ ·) x y).trans (inf_assoc ..).symm)

end Device
end OAI.NumberTheory.Langlands.ED.Mix
