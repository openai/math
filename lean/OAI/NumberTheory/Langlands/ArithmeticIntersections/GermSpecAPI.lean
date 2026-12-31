module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermCylinderAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces.PlacesValid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnGerm.GermBasic

/-!
Specialization at good return germs (basic properties; no use of
excess summability). Depth `b` means duration `max b 0`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal
open scoped Ac

namespace ReturnGerm

open Combinatorics.Langlands

variable {R : Arith} {P : PrimePlaces R} (γ : ReturnGerm P)

/-- Germ visits a valid collection of primes. -/
def Good : Prop :=
  ∃ S, P.ValidOn S ∧ ∀ᶠ i in γ.filter, i.2.1 ∈ S

lemma Good.eventually_spec {γ : ReturnGerm P} (h : γ.Good) :
    ∀ᶠ i in γ.filter, (P.spec i.2.1).Good :=
  let ⟨_, hS, hs⟩ := h
  hs.mono fun _ => hS.spec

lemma Selected.good {γ : ReturnGerm P} {G : Type*} {s : Sample P G} (h : γ.Selected s)
    (hs : P.ValidOn s.uses) : γ.Good :=
  ⟨_, hs, h.eventually_uses⟩

variable (A B : R.Bundle) (b : ℝ) (f : Mor A.obj B.obj)

/-- Reduced forward map. -/
def forward : γ.Cut A b → γ.Cut B b :=
  γ.push fun i => (P.reduceDepth i.2.1 b).map f

/-- Reduced backward map. -/
def backward : γ.Cut B b → γ.Cut A b :=
  γ.pull fun i => (P.reduceDepth i.2.1 b).map f

lemma forward_gc [GermRankAPI] :
    GapConnection (γ.forward A B b f) (γ.backward A B b f) :=
  (γ.depthValid A b).gc (γ.depthValid B b) _

section

variable {L : Type*} [Lattice L] [BoundedOrder L] [Ranked L] (X Y : PIndex P → L)

lemma tendsto_rk :
    Tendsto (fun i => rk (X i)) γ.filter (𝓝 (γ.lim fun i => rk (X i))) :=
  γ.tendsto_lim_of_compact isCompact_Icc
    (Eventually.of_forall fun _ => ⟨rk_mono bot_le, rk_mono le_top⟩)

lemma lim_gap : γ.lim (fun i => gap (X i) (Y i)) =
    γ.lim (fun i => rk (X i)) - γ.lim (fun i => rk (X i ⊓ Y i)) :=
  ((γ.tendsto_rk X).sub (γ.tendsto_rk fun i => X i ⊓ Y i)).limUnder_eq

lemma tendsto_gap : Tendsto (fun i => gap (X i) (Y i)) γ.filter
    (𝓝 (γ.lim fun i => gap (X i) (Y i))) := by
  rw [lim_gap]
  exact (γ.tendsto_rk X).sub (γ.tendsto_rk fun i => X i ⊓ Y i)

lemma lim_rdist : γ.lim (fun i => rdist (X i) (Y i)) =
    γ.lim (fun i => gap (X i) (Y i)) + γ.lim (fun i => gap (Y i) (X i)) :=
  ((γ.tendsto_gap X Y).add (γ.tendsto_gap Y X)).limUnder_eq

lemma tendsto_rdist : Tendsto (fun i => rdist (X i) (Y i)) γ.filter
    (𝓝 (γ.lim fun i => rdist (X i) (Y i))) := by
  rw [lim_rdist]
  exact (γ.tendsto_gap X Y).add (γ.tendsto_gap Y X)

end

end ReturnGerm

/-- Interface to pointwise specialization laws. -/
class GermSpecAPI : Prop extends GermCylinderAPI where
  rk_sp {R : Arith} {P : PrimePlaces R} {γ : ReturnGerm P} (hg : γ.Good)
    (A : R.Bundle) (b : ℝ) (X : PIndex P → A.Cut) :
    rk (γ.specialize A b X) = max b 0 * γ.lim fun i => rk (X i)
  specialize_le {R : Arith} {P : PrimePlaces R} {γ : ReturnGerm P} (hg : γ.Good)
    (A : R.Bundle) (b : ℝ) {X Y : PIndex P → A.Cut}
    (h : ∀ᶠ i in γ.filter, X i ≤ Y i) :
    γ.specialize A b X ≤ γ.specialize A b Y
  forward_sp_le {R : Arith} {P : PrimePlaces R} {γ : ReturnGerm P} (hg : γ.Good)
    (A B : R.Bundle) (b : ℝ) (f : Mor A.obj B.obj)
    (X : PIndex P → A.Cut) :
    γ.forward A B b f (γ.specialize A b X) ≤ γ.specialize B b (fun i => (A.map B f).push (X i))
  project_sp {R : Arith} {P : PrimePlaces R} {γ : ReturnGerm P} (hg : γ.Good)
    (A : R.Bundle) {b c : ℝ} (h : c ≤ b) (X : PIndex P → A.Cut) :
    γ.project A b c (γ.specialize A b X) = γ.specialize A c X
  left_sp {R : Arith} {P : PrimePlaces R} {γ : ReturnGerm P} (hg : γ.Good)
    (A B : R.Bundle) (b : ℝ) (X : PIndex P → A.Cut) :
    γ.left A B b (γ.specialize A b X) =
      γ.specialize (A.tensor B) b (fun i => (tRight B.gen).sub (X i))
  right_sp {R : Arith} {P : PrimePlaces R} {γ : ReturnGerm P} (hg : γ.Good)
    (A B : R.Bundle) (b : ℝ) (Y : PIndex P → B.Cut) :
    γ.right A B b (γ.specialize B b Y) =
      γ.specialize (A.tensor B) b (fun i => (tLeft A.gen).sub (Y i))

namespace ReturnGerm

variable {R : Arith} {P : PrimePlaces R} {γ : ReturnGerm P}

lemma lim_const (γ : ReturnGerm P) {X : Type*} [TopologicalSpace X] [T2Space X]
    [Nonempty X] (x : X) : γ.lim (fun _ => x) = x :=
  tendsto_const_nhds.limUnder_eq

namespace Good

export GermSpecAPI (rk_sp specialize_le forward_sp_le project_sp left_sp right_sp)

variable [GermSpecAPI] (hg : γ.Good) (A B : R.Bundle) (b : ℝ)
include hg

lemma rk_sp_const (X : A.Cut) : rk (γ.specialize A b (fun _ => X)) = max b 0 * rk X := by
  rw [hg.rk_sp, γ.lim_const]

lemma sp_bot : γ.specialize A b (fun _ => ⊥) = ⊥ := by
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  rw [hg.rk_sp_const, γ.rk_bot A _, Sb.rk_bot, mul_zero]

lemma sp_top : γ.specialize A b (fun _ => ⊤) = ⊤ := by
  refine eq_of_le_of_rk_ge le_top ?_
  rw [hg.rk_sp_const, γ.rk_top A _, Sb.rk_top]
  exact le_rfl

lemma sp_mono : Monotone (γ.specialize A b) :=
  fun _ _ h => hg.specialize_le A b (Eventually.of_forall h)

lemma gap_sp_le (X Y : PIndex P → A.Cut) :
    gap (γ.specialize A b X) (γ.specialize A b Y) ≤ max b 0 * γ.lim fun i => gap (X i) (Y i) := by
  rw [gap, γ.lim_gap, mul_sub, ← hg.rk_sp A, ← hg.rk_sp A]
  exact sub_le_sub_left (rk_mono (le_inf (hg.sp_mono A b (fun _ => inf_le_left))
    (hg.sp_mono A b (fun _ => inf_le_right)))) _

lemma dist_sp_le (X Y : PIndex P → A.Cut) :
    dist (γ.specialize A b X) (γ.specialize A b Y) ≤ max b 0 * γ.lim fun i => dist (X i) (Y i) := by
  change _ ≤ max b 0 * γ.lim (fun i => rdist (X i) (Y i))
  rw [γ.lim_rdist, mul_add]
  exact add_le_add (hg.gap_sp_le ..) (hg.gap_sp_le ..)

lemma sp_eq_of_dist {X Y : PIndex P → A.Cut}
    (h : Tendsto (fun i => dist (X i) (Y i)) γ.filter (𝓝 0)) :
    γ.specialize A b X = γ.specialize A b Y := by
  apply dist_le_zero.mp
  refine (hg.dist_sp_le ..).trans ?_
  rw [lim, h.limUnder_eq, mul_zero]

lemma sp_le_backward (f : Mor A.obj B.obj) (Y : PIndex P → B.Cut) :
    γ.specialize A b (fun i => (A.map B f).pull (Y i)) ≤
      γ.backward A B b f (γ.specialize B b Y) := by
  rw [← (γ.forward_gc A B b f).galois]
  exact (hg.forward_sp_le ..).trans (hg.sp_mono B b (fun _ => Mor.push_le_iff.mpr le_rfl))

lemma rk_bar (X : ℝ → A.Cut) :
    rk (γ.bar A b X) = max b 0 * γ.lim fun i => rk (X i.1) :=
  hg.rk_sp ..

lemma rk_bar_const (X : A.Cut) : rk (γ.bar A b (fun _ => X)) = max b 0 * rk X :=
  hg.rk_sp_const ..

lemma bar_bot : γ.bar A b (fun _ => ⊥) = ⊥ := hg.sp_bot ..
lemma bar_top : γ.bar A b (fun _ => ⊤) = ⊤ := hg.sp_top ..

lemma bar_mono : Monotone (γ.bar A b) :=
  fun _ _ h => hg.sp_mono A b (fun i => h i.1)

lemma gap_bar_le (X Y : ℝ → A.Cut) :
    gap (γ.bar A b X) (γ.bar A b Y) ≤ max b 0 * γ.lim fun i => gap (X i.1) (Y i.1) :=
  hg.gap_sp_le ..

lemma dist_bar_le (X Y : ℝ → A.Cut) :
    dist (γ.bar A b X) (γ.bar A b Y) ≤ max b 0 * γ.lim fun i => dist (X i.1) (Y i.1) :=
  hg.dist_sp_le ..

lemma left_bar (X : ℝ → A.Cut) :
    γ.left A B b (γ.bar A b X) =
      γ.bar (A.tensor B) b (fun n => (tRight B.gen).sub (X n)) :=
  hg.left_sp ..

lemma right_bar (Y : ℝ → B.Cut) :
    γ.right A B b (γ.bar B b Y) =
      γ.bar (A.tensor B) b (fun n => (tLeft A.gen).sub (Y n)) :=
  hg.right_sp ..

variable {b} {c : ℝ}

lemma project_bar (h : c ≤ b) (X : ℝ → A.Cut) :
    γ.project A b c (γ.bar A b X) = γ.bar A c X :=
  hg.project_sp A h _

lemma inflate_bar (h : c ≤ b) (X : ℝ → A.Cut) :
    γ.inflate A b c (γ.bar A c X) = γ.bar A b X ⊔ γ.mark A b c := by
  rw [← hg.project_bar A h, γ.inflate_project A h]

lemma dist_inflate_bar (h : c ≤ b) (X : ℝ → A.Cut) :
    dist (γ.bar A b X) (γ.inflate A b c (γ.bar A c X)) ≤ (b - c) * A.rank := by
  rw [← hg.project_bar A h]
  exact (γ.dist_inflate_project A h _).trans (γ.rk_mark_le A h)

end Good
end ReturnGerm

end OAI.NumberTheory.Langlands.ArithmeticIntersections
