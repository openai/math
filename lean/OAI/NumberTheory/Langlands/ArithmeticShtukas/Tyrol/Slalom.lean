module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Dial
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Tour
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Race
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glazing.API

import OAI.NumberTheory.Langlands.PriceBand

/-!
# A cabin race

Combining the ruler comparisons with payment through the splice. The
abstract race supplies endpoint ties; glazing makes these actual equalities.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol

open _root_.CategoryTheory DG _root_.Filter Alps LatticeModifications Supply Wedge Ruler

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

set_option backward.isDefEq.lazyProjDelta false

structure Slalom (x : Channel l y U V) (c : Cabin) where
  {G : Graph}
  X : Picture G
  P : Price X.C.triCat
  {H : J → Graph}
  Y (j) : (stop (x.isle j) c).Reads → Badge (H j)
  r : ℝ
  portal (α : qualified (x.hall c)) :
    Portal V X.C (fun j => (Y j (strandRead x c α.val j)).C)
  {A : J → Ac.{0}}
  v (j) : (stop (x.isle j) c).Reads → Sight (A j)

namespace Slalom

variable {x : Channel l y U V} {c : Cabin} (d : Slalom x c)

def race : Race V where
  R _ := _
  X := d.X
  P := d.P
  Y := d.Y
  T := qualified (x.hall c)
  row α := strandRead x c α.val
  r := d.r
  portal := d.portal
  v := d.v

abbrev claim : qualified (x.hall c) → d.X.C.Obj → ℂ :=
  d.race.claim

structure Good (ends : Bool → d.X.C.Obj → ℂ) (k : ℝ) : Prop where
  good : d.race.Good k
  decisive : Glazing.Decisive d.P d.X.gen
  angles : ∀ᶠ j in V.f, Angles (x.isle j) c (d.v j)
  slower (r : Ruler) :
    ∀ᶠ j in V.f,
      Badge.Below k (d.Y j (r.full (stop (x.isle j) c)))
        (d.Y j (r.thick (stop (x.isle j) c)))
  hinge (r : Ruler) : d.claim (r.wide _) = d.claim (r.ice _)
  pay (e σ) : d.claim ((x.hall c).adeptEp e σ) = ends e

namespace Good

variable [V.CI] [BUP.Law] {d} {ends : Bool → d.X.C.Obj → ℂ} {k}
  (h : d.Good ends k)

include h

lemma untie {a b : qualified (x.hall c)}
    (t : d.race.Tie (d.claim a) (d.claim b)) :
    d.claim a = d.claim b :=
  h.decisive _ _ (h.good.capped a).bdd (h.good.capped b).bdd fun f p q =>
    congrArg Prod.snd (t ⟨p,q⟩ f)

lemma thin (r : Ruler) : d.claim (r.ice _) = ends r.e := by
  have tie : d.race.Tie (d.claim (r.ice _)) (ends r.e) := by
    refine h.good.thin _ (p := fun j => (stop (x.isle j) c).ep r.e)
      (h.angles.mono fun _ g => g.thin r) ?_
    intro f
    let σ : (x.hall c).Orbit := fun ji => f ji.1 ji.2
    refine ⟨(x.hall c).adeptEp _ σ,?_, Eventually.of_forall fun _ => rfl⟩
    rw [← h.pay r.e σ]
    exact Race.tie_refl _

  rw [← h.pay r.e 1] at tie ⊢
  exact h.untie tie

lemma whole (r : Ruler) : d.claim (r.long _) = ends r.e := by
  rw [← h.thin, ← h.hinge]
  exact h.untie (h.good.coarse _ _ (h.slower r))

lemma finish {f : Face} (s : x.Alpine f) : ends false = ends true :=
  (h.whole shallow).symm.trans <| Eq.trans
    (h.untie <| h.good.cross (shallow.long _) (second.long _) (deep.long _) (extra.long _)
      (Ratios.left s) (Ratios.right s) tendsto_const_nhds (Ratios.tail s)
      (h.angles.mono fun _ g => g.cross))
    (h.whole second)

end Good
end Slalom
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol
