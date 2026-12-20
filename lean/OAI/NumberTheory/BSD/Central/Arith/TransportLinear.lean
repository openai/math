module

public import OAI.NumberTheory.BSD.Central.Arith.KLin
public import OAI.NumberTheory.BSD.C03.Transport.Defs
public import OAI.NumberTheory.BSD.Cat.Ultra.Linear
import OAI.NumberTheory.BSD.Cat.Ultra.Square.Linear
import OAI.NumberTheory.BSD.C03.Faithful

/-! # Linearity of transports of arithmetic categories

Just as for maps, to test preservation of compatible scalars it is
enough to test on either C or G (and just on the unit).
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD.AC

variable {K : Type*} [Semiring K]

theorem KLin.ext_G {B : AC} [B.Tensor] {k k' : B.KLin K} (h : k.G = k'.G) : k = k' := by
  apply KLin.ext_unit
  apply RingHom.ext
  intro r
  apply B.unit.gen_injective B.unit
  change B.unit.gen B.unit (k.C.map B.unit.obj r) =
    B.unit.gen B.unit (k'.C.map B.unit.obj r)
  rw [k.gen_scalar, k'.gen_scalar, h]

namespace Transport

variable {ι : Type*} {u : Ultrafilter ι} {A : ι → AC} {B : AC}
  [∀ i, (A i).Tensor] [B.Tensor]
  (P : Transport u A B)

structure Linear (k : ∀ i, (A i).KLin K) (k' : B.KLin K) : Prop where
  C : P.C.Linear (fun i => (k i).C.toScalars) k'.C.toScalars
  G : P.G.Linear (fun i => (k i).G.toScalars) k'.G.toScalars

variable {P} {k : ∀ i, (A i).KLin K} {k' : B.KLin K}

theorem Linear.of_C (h : P.C.Linear (fun i => (k i).C.toScalars) k'.C.toScalars) :
    P.Linear k k' :=
  ⟨h, P.square.linear_bottom h k'.linear (fun i => (k i).linear)⟩

section

variable (P k k')

def pushKLin : B.KLin K :=
  KLin.ofC (P.C.pushKLin fun i => (k i).C)

theorem linear_pushKLin : P.Linear k (P.pushKLin k) :=
  .of_C (P.C.linear_pushKLin fun i => (k i).C)

theorem pushKLin_eq (h : P.Linear k k') : P.pushKLin k = k' :=
  KLin.ext (P.C.pushKLin_eq _ _ h.C)

theorem pushKLin_G : (P.pushKLin k).G = P.G.pushKLin (fun i => (k i).G) :=
  (P.G.pushKLin_eq _ _ (P.linear_pushKLin k).G).symm

end

namespace Linear

theorem of_G (h : P.G.Linear (fun i => (k i).G.toScalars) k'.G.toScalars) :
    P.Linear k k' := by
  have e : P.pushKLin k = k' :=
    KLin.ext_G ((P.pushKLin_G k).trans (P.G.pushKLin_eq _ _ h))
  rw [← e]
  exact P.linear_pushKLin k

theorem of_C_unit (h : ∀ r, P.C.unitLink.relHom P.C.unitLink
    (fun i => (k i).C.map (A i).C.unit r) (k'.C.map B.C.unit r)) :
    P.Linear k k' :=
  of_C (P.C.linear_of_unit (fun i => (k i).C) k'.C h)

theorem of_G_unit (h : ∀ r, P.G.unitLink.relHom P.G.unitLink
    (fun i => (k i).G.map (A i).G.unit r) (k'.G.map B.G.unit r)) :
    P.Linear k k' :=
  of_G (P.G.linear_of_unit (fun i => (k i).G) k'.G h)

theorem restrict {R : Type*} [Semiring R] (h : P.Linear k k') (φ : R →+* K) :
    P.Linear (fun i => (k i).restrict φ) (k'.restrict φ) :=
  ⟨h.C.restrict φ, h.G.restrict φ⟩

end Linear
end Transport
end OAI.NumberTheory.BSD.AC
