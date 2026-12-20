module

public import OAI.NumberTheory.EllipticRank.Ambient.Marina.DialPrice

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NumberField WPrism DeskTheory
open Flow (Test)

namespace Production
variable (P : Production) {R S T : P.Shape} {r : Voice R} {s : Voice S} {q : Voice T}

/-- Two calls sound the same through this channel. -/
def Relay (f : R.Hom S) (a : P.frame.Cmd r) (b : P.frame.Cmd s) : Prop :=
  ∀ v, (a v).pull r.code = (b v).pull (s.code ∘ fun u i => f (u i))

lemma Relay.refl (a : P.frame.Cmd r) : P.Relay LinearMap.id a a := fun _ => rfl

variable {P} in
lemma Relay.trans {f : R.Hom S} {g : S.Hom T}
    {a : P.frame.Cmd r} {b : P.frame.Cmd s} {c : P.frame.Cmd q}
    (h : P.Relay f a b) (k : P.Relay g b c) :
    P.Relay (g.comp f) a c := by
  intro v
  rw [h,← Test.pull_pull,k,Test.pull_pull]
  rfl

lemma Relay.fst (a : P.frame.Cmd r) (s : Voice S) :
    P.Relay (LinearMap.fst ..) (P.frame.stereo a (0 : P.frame.Cmd s)) a := by
  intro v
  rw [Frame.stereo,Pi.zero_apply,Test.zero_pull,add_zero,Test.pull_pull]
  rfl

lemma Relay.snd (r : Voice R) (b : P.frame.Cmd s) :
    P.Relay (LinearMap.snd ..) (P.frame.stereo (0 : P.frame.Cmd r) b) b := by
  intro v
  rw [Frame.stereo,Pi.zero_apply,Test.zero_pull,zero_add,Test.pull_pull]
  rfl

variable {P}

lemma Relay.heard {f : R.Hom S} {a : P.frame.Cmd r} {b : P.frame.Cmd s}
    (h : P.Relay f a b) {p : Nat.Primes} (hp : p ∈ P.primes)
    (x : P.Ore R) (v : FinEmb P.K p) :
    P.earshot x a v =
      (((b (P.emb hp v)).shift P.frame.depth).retime (P.n * ·)).pull (s.code ∘ P.hear x f) := by
  simp [earshot, hp]
  rw [← Test.pull_pull,← Test.pull_retime,
    ← Test.pull_shift,h,Test.pull_shift,Test.pull_retime,Test.pull_pull]
  rfl

end Production

end OAI.NumberTheory.EllipticRank.Casting
