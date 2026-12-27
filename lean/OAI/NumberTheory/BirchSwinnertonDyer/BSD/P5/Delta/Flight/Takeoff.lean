module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Ascent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Viewport.Dial

/-!
# Ascent through the length ultralimit

The arithmetic test factors through lattice evaluation and
the length functor on rationalized forms. Matrix reductions are
promoted along the same ultralimit; the test detects coherent
families by the block argument.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
noncomputable section

open _root_.CategoryTheory CategoryTheory Log P2 P3 SharedCat Filter

namespace Flight

variable (p : Nat.Primes) (R : Realization) (q : Flight)

attribute [local instance] Flight.ne

abbrev depths : Viewport :=
  ⟨q.I, Ultrafilter.of q.u, q.n, q.goes.mono_left (Ultrafilter.of_le _)⟩

abbrev z : Viewport := q.depths.power p

abbrev H : Wallet R.W ⥤ ((q.z p).U R.sat).UL :=
  Wallet.see R.W ⋙ (q.z p).eval R.sat

def visa : Visa p q (q.H p R) where
  rank _ := (q.z p).rk_eval _
  lift x := (q.z p).promote x
  const f := ((q.z p).promote_compress f).symm
  congr e := (q.z p).promote_congr (e.filter_mono (Ultrafilter.of_le _))
  plus f g := ((q.z p).promote_add f g).symm
  comp f g := ((q.z p).promote_comp f g).symm
  distinct x h := Viewport.Synced.zero q.depths (Viewport.synced_of_matrix p x h)
  fieldAt X := q.depths.scalar p (R.evalLat.obj X).toQ
  center {X Y} f z := q.depths.scalar_comm (X := (R.evalLat.obj X).toQ)
    (Y := (R.evalLat.obj Y).toQ) p f z
  residue X := q.depths.scalar_transmit p X

/-- A test always exists. -/
public theorem takeoff : TakesOff p R q :=
  ⟨_,_,_,_,q.H p R,inferInstance,inferInstance,⟨q.visa p R⟩⟩

@[expose] public section

/-- Bundle a length test. -/
structure TrialSpace where
  E : Type 1
  [cat : Category.{1} E]
  [abelian : Abelian E]
  [len : Length E]
  H : Wallet R.W ⥤ E
  [add : H.Additive]
  [faith : H.Faithful]
  visa : Visa p q H

attribute [instance] TrialSpace.cat TrialSpace.abelian TrialSpace.len TrialSpace.add TrialSpace.faith

end

def concrete : q.TrialSpace p R := ⟨_, q.H p R, q.visa p R⟩

noncomputable opaque sealed : {d : q.TrialSpace p R // d = q.concrete p R} :=
  ⟨_, rfl⟩

/-- Our tower test. -/
public def chamber : q.TrialSpace p R := (q.sealed p R).val

lemma chamber_eq : q.chamber p R = q.concrete p R :=
  (q.sealed p R).property

end Flight

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
