module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Roll
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Carry.Theory
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Unions

/-! # Carry a roll of a fixed scope along with a companion -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
open Arith Filter

variable [HaveSun] [Carry.Theory]
    {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
    [∀ i, (A i).Regular] [∀ i, Full (A i).R] [B.Regular] [Full B.R]
    {T : PlaceTower} {u : Basis}
    (r : Base.Relay U A B)
    {D : I → Set Nat.Primes} {E : Set Nat.Primes}
    (he : ∀ p ∈ E, ∀ᶠ i in U.f, p ∈ D i)
    (hne : ∀ i, (D i).Nonempty)
include r he hne

theorem PhysProto.carry [Digit.ShellAPI] {P : ∀ i, PhysProto (A i) T u}
    (h : ∀ i, (P i).Ready (D i))
    (hl : (∀ i, (P i).swatch.Level) ∨ Subsingleton I) :
    ∃ Q : PhysProto B T u, Q.Ready E ∧
      ((∀ i, (P i).swatch.Level) → Q.swatch.Level) ∧
      ∀ p ∈ E, Marking.LiftsAt r (fun i => (P i).marking) Q.marking p := by
  obtain ⟨Q, w, lev, tight, lift⟩ := Carry.Theory.carry r he hne
    (fun i => (P i).swatch) (fun i => (h i).swatch)
    hl (.inl fun i => (h i).tight)
  exact ⟨⟨Q⟩, ⟨w, tight (fun i => (h i).tight)⟩, lev,
    lift _ ((Meters.Physical.stencil_valid T).multi _)⟩

theorem Roll.carry [Digit.API] [Marking.TransportAPI] [Countable I]
    {C : GField → ℝ} {s : Scope} {a : ∀ i, Marking (A i)} {b : Marking B}
    (hb : Marking.Lifts r a b)
    {P : ∀ i, Roll (A i) T C u s} (h : ∀ i, (P i).Valid (a i) (D i))
    (ho : (∀ i o, ((P i).ordinary o).Level) ∨ Subsingleton I)
    (hp : (∀ i, (P i).proto.swatch.Level) ∨ Subsingleton I) :
    ∃ Q : Roll B T C u s, Q.Valid b E := by
  obtain ⟨q, wq, -, lq⟩ := PhysProto.carry r he hne (fun i => (h i).proto) hp
  choose z wz _ _ lz using fun o => Carry.Theory.carry r he hne
    (fun i => (P i).ordinary o) (fun i => (h i).ordinary o)
    (ho.imp_left fun k i => k i o) (.inr inferInstance)
  let Q : Roll B T C u s := ⟨z, q⟩
  refine ⟨Q, wz, wq, fun p pe => ?_⟩
  have l : Marking.LiftsAt r (fun i => (P i).ordMarking) Q.ordMarking p :=
    Marking.liftsPlace_iSup (fun o => lz o _
      (Meters.Ordinary.strong_valid o.val _ _) p pe)
  exact (((hb p).sup (lq p pe)).sup l).jointAt
    ((he p pe).mono fun i pi => (h i).joint p pi)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
