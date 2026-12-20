module

public import OAI.NumberTheory.BSD.RADCOM.C04.Join.Basic

/-!
# Iterating a common restriction trial

We allow tests chosen according to the outer index and the *data* index
in the inner trial, not the full inner index. This preserves the
quantifier order.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C04.Join.Trial

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter Topology

variable {ι κ ρ : Type} [FlagTheory.{1}]
variable {l : Filter ι} {k : ι → κ} (T : Trial l k)

/-- Iterate with outer filter `m`. -/
def iterate (m : Filter ρ) :
    Trial (m.curry l) (fun i => (i.1, k i.2)) where
  L z := T.L z.2
  R z := T.R z.2
  G z := T.G z.2
  C i := T.C i.2
  scale i := T.scale i.2

variable {m : Filter ρ}

/-- Slice a test at fixed outer index. -/
def slice (f : (T.iterate m).Test) (r : ρ) : T.Test := fun n => f (r,n)

lemma bounds_iterate (f : (T.iterate m).Test) (a b : ℝ) :
    (T.iterate m).bounds f a b ↔ ∀ᶠ r in m, T.bounds (T.slice f r) a b :=
  eventually_curry_iff

variable {T}

lemma Sound.iterate (S : T.Sound) (m : Filter ρ) : (T.iterate m).Sound where
  mass := eventually_curry_iff.mpr (.of_forall fun _ => S.mass)
  rank := eventually_curry_iff.mpr (.of_forall fun _ => S.rank)
  pos := eventually_curry_iff.mpr (.of_forall fun _ => S.pos)
  lift := eventually_curry_iff.mpr (.of_forall fun _ => S.lift)
  tail hf := by
    rw [bounds_iterate] at hf
    apply tendsto_const_nhds.curry_nhds
    filter_upwards [hf] with r hr
    have h := S.tail hr
    unfold raw at h ⊢
    exact h
  two hf hg ha hb ε hε := by
    rw [bounds_iterate] at hf hg
    refine eventually_curry_iff.mpr ?_
    filter_upwards [hf, hg] with r hr hr'
    have h := S.two hr hr' ha hb ε hε
    unfold roll raw at h ⊢
    exact h

lemma good_iterate {f : (T.iterate m).Test}
    (hb : ∃ a b, (T.iterate m).bounds f a b)
    (h : ∀ᶠ r in m, T.Good (T.slice f r)) :
    (T.iterate m).Good f where
  bounded := hb
  law hf t := by
    rw [bounds_iterate] at hf
    apply tendsto_const_nhds.curry_nhds
    filter_upwards [h, hf] with r hr hr'
    have h := hr.law hr' t
    unfold roll raw at h ⊢
    exact h
  order hf hg hfg := by
    rw [bounds_iterate] at hf hg
    apply tendsto_const_nhds.curry_nhds
    filter_upwards [h, hf, hg, eventually_curry_iff.mp hfg] with r hr hf hg hfg
    have h := hr.order hf hg hfg
    unfold roll raw at h ⊢
    exact h

lemma bounds.congr {f g : T.Test} {a b : ℝ} (hf : T.bounds f a b)
    (h : ∀ᶠ i in l, f (k i) = g (k i)) : T.bounds g a b := by
  filter_upwards [hf, h] with _ hf h
  rwa [← h]

lemma Good.congr {f g : T.Test} (hf : T.Good f)
    (h : ∀ᶠ i in l, f (k i) = g (k i)) : T.Good g where
  bounded := by obtain ⟨a,b,hb⟩ := hf.bounded; exact ⟨_,_,hb.congr h⟩
  law hg t := by
    refine (hf.law (hg.congr (h.mono fun _ he => he.symm)) t).congr' ?_
    filter_upwards [h] with _ he
    unfold roll raw
    rw [he]
  order hg hy hgy := by
    refine (hf.order (hg.congr (h.mono fun _ he => he.symm)) hy
      ((h.and hgy).mono fun _ hi => hi.1.le.trans hi.2)).congr' ?_
    filter_upwards [h] with _ he
    unfold roll raw
    rw [he]

end OAI.NumberTheory.BSD.RADCOM.C04.Join.Trial
