module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Plume
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopesIn
public import OAI.NumberTheory.Langlands.StrictSlope

/-!
# Rational cuts usable on old flag ports

All slope cuts pass by the tight-cut argument, cf. `../../Decks/Keys`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith

namespace Plume

variable {R : Arith} {A : R.Bundle}

structure Usable [LengthComplete R.G] (A : R.Bundle) (f : Plume A.Cut) : Prop where
  ge (i) : A.Rational (f.ge i)
  gt (i) : A.Rational (f.gt i)
  high (i) : (ge i).subbundle.BoundedSlopes
  low (i) : (gt i).quotBundle.BoundedSlopes

structure Healthy (A : R.Bundle) (U : A.Cut) : Prop where
  rat : A.Rational U
  high : rat.subbundle.BoundedSlopes
  low : rat.quotBundle.BoundedSlopes

lemma usable [LengthComplete R.G] {f : Plume A.Cut}
    (h : ∀ i, Healthy A (f.ge i)) (k : ∀ i, Healthy A (f.gt i)) :
    f.Usable A :=
  ⟨fun i => (h i).rat, fun i => (k i).rat, fun i => (h i).high, fun i => (k i).low⟩

variable [Coherent R]

private lemma transmits {B : R.Bundle} (ha : A.BoundedSlopes)
    (g : A.Cut → B.Cut) (l : g ⊥ = ⊥) (h : g ⊤ = ⊤)
    (e : ∀ t, B.hn.ge t = g (A.hn.ge t)) :
    B.BoundedSlopes := by
  obtain ⟨a, b, ha⟩ := ha
  refine ⟨a, b, Bundle.slopesIn_iff_inRange.mpr ⟨?_, ?_⟩⟩
  · intro t
    rw [Score.ge_constant, e]
    split
    · rw [ha.hn_ge_top (by assumption), h]
    · exact bot_le
  · intro t
    rw [Score.ge_constant, e]
    split
    · exact le_top
    · rw [ha.hn_ge_bot (lt_of_not_ge (by assumption)), l]

variable (ha : A.BoundedSlopes)
include ha

theorem healthy_of_tight {U : A.Cut} (h : A.degree.Tight U) : Healthy A U := by
  let r := Bundle.d_ne_bot.mp h.ne_bot
  refine ⟨r, transmits ha U.incl.pull ?_ (Mor.pull_top _) ?_,
    transmits ha U.proj.push (Mor.push_bot _) ?_ ?_⟩
  · exact (Mor.pull_bot _).trans U.incl_monic.ker
  · intro t
    erw [← r.subbundle_map]
    exact r.subbundle.hn_of_tight_range A r.satMono_incl (by
      erw [r.subbundle_map, U.range_incl]
      exact h) t
  · exact (Mor.push_top _).trans U.proj_epic.range
  · intro t
    erw [← r.quotBundle_map]
    exact A.hn_of_tight_ker r.quotBundle (A.sat U).proj_epic (by
      erw [r.quotBundle_map, U.ker_proj]
      exact h) t

theorem healthy_ge (t) : Healthy A (A.hn.ge t) :=
  healthy_of_tight ha (A.degree.opt_hn_ge t).tight

theorem healthy_gt (t) : Healthy A (A.hn.gt t) :=
  healthy_of_tight ha (A.degree.opt_hn_gt t).tight

end Plume
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
