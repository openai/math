module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimBridge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Near-short-exact sequences of bundles pass to short exact sequences

As in `Bridge.CutOps` (and `IsoCut`), allowing small
saturation defect of the first arrow.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac
open Filter Topology

namespace Bundle

variable {R : Arith}

/-- Generic exactness and saturation estimate. -/
public structure NearShort (A B C : R.Bundle) (f : Mor A.obj B.obj) (g : Mor B.obj C.obj)
    (δ : ℝ) : Prop where
  gen : ShortExactA (A.map B f) (B.map C g)
  le : B.d (A.map B f).range ≤ ↑(A.deg + δ)

variable {A B C : R.Bundle} {f : Mor A.obj B.obj} {g : Mor B.obj C.obj} {δ}

lemma NearShort.monic (h : NearShort A B C f g δ) : f.Monic :=
  (A.monic_map_iff B f).mp h.gen.monic

lemma NearShort.bound (h : NearShort A B C f g δ) (U : Sb B.obj) :
    R.deg U.obj ≤ R.deg (f.pull U).obj + R.deg (g.push U).obj + δ := by
  have hk : f.range ≤ g.ker := by
    rw [Mor.range_le_ker_iff, ← A.map_eq_zero (B := C), A.map_seq B]
    exact Mor.range_le_ker_iff.mp h.gen.exact.range.le
  have a := R.deg_sup_add_deg_inf (U ⊓ g.ker) f.range
  have b := B.deg_le_d_fiber (U ⊓ g.ker ⊔ f.range)
  rw [inf_assoc, inf_eq_right.mpr hk, R.deg_range_of_monic h.monic] at a
  rw [fiber_sup, fiber_inf, A.fiber_range, B.fiber_ker, ← h.gen.exact.range,
    sup_eq_right.mpr (show _ ⊓ (A.map B f).range ≤ _ from inf_le_right)] at b
  have c := EReal.coe_le_coe_iff.mp (b.trans h.le)
  rw [Bundle.deg] at c
  rw [R.deg_push, ← R.deg_push_of_monic h.monic (f.pull U), Mor.push_pull]
  linarith

lemma NearShort.cut (h : NearShort A B C f g δ) (X : B.Cut) :
    B.d X - δ ≤ A.d ((A.map B f).pull X) + C.d ((B.map C g).push X) := by
  rw [EReal.sub_le_iff_le_add (Or.inl ?_) (Or.inl ?_)]
  · apply B.d_le
    rintro U rfl
    rw [← A.fiber_pull, ← B.fiber_push]
    refine le_trans ?_ (add_le_add (add_le_add (A.deg_le_d_fiber _) (C.deg_le_d_fiber _)) le_rfl)
    exact_mod_cast h.bound U
  all_goals simp

end Bundle

namespace Bridge


variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  {A C E : ∀ i, (R i).Bundle} {B D F : S.Bundle} {p : Passage U R S}

public theorem mor_nearShort
    (b : Bridge p A B) (d : Bridge p C D) (e : Bridge p E F)
    {f : ∀ i, Mor (A i).obj (C i).obj}
    {g : ∀ i, Mor (C i).obj (E i).obj}
    {δ : I → ℝ}
    (h : ∀ᶠ i in U.f, (A i).NearShort (C i) (E i) (f i) (g i) (δ i))
    (hd : Tendsto δ U.f (𝓝 0)) (le : B.deg + F.deg ≤ D.deg) :
    ShortExactA (b.mor d f) (d.mor e g) := by
  have hf := b.GenMor_mor d f
  have hg := d.GenMor_mor e g
  have hs := hf.short hg (h.mono fun _ hi => hi.gen)
  have mono := b.mor_monic d (h.mono fun _ hi => hi.monic)
  suffices he : ExactA (b.mor d f) (d.mor e g) from
    ⟨mono,he, B.epic_of_exact D F mono he hs.epic le⟩
  refine B.exact_of_d_le D F mono hs.exact ?_
  obtain ⟨X,hX,t⟩ := hf.range.lower
  have tn := (EReal.tendsto_coe.mpr hd.neg)
  simp only [neg_zero,EReal.coe_zero,EReal.coe_neg] at tn
  have tc : Tendsto (fun i => (C i).d (X i) - δ i) U.f
      (𝓝 (D.d (B.map D (b.mor d f)).range + 0)) :=
    Filter.Tendsto.comp (EReal.continuousAt_add (p := (_, _))
      (Or.inr (by simp)) (Or.inr (by simp))) (t.prodMk_nhds tn)
  have v := (hf.pull hX).add_upper (hg.push hX) tc (h.mono fun i hi => hi.cut (X i))
  have h₁ (a : Mor B.gen D.gen) : a.pull a.range = ⊤ :=
    top_unique ((a.gc _ _).mp (by simp))
  have h₂ (a : Mor D.gen F.gen) : a.push a.ker = ⊥ :=
    bot_unique ((a.gc _ _).mpr (by simp))
  rw [add_zero,h₁,hs.exact.range,h₂,← hs.exact.range,F.d_bot,add_zero,B.d_top] at v
  exact v
