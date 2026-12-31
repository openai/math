module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermSpecAPI

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.PayBasic

/-!
# Cheapness along a filter

Variant of `Cheap`, along an arbitrary filter of real numbers rather than
`atTop`. Needed in Paper 8 forward echo matching: marker cheapness only
along a particular ultrafilter.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open Filter
open scoped Topology

variable {R : Arith} {A : R.Bundle} {F : Filter ℝ} {X Y : ℝ → A.Cut}

/-- Like `A.Cheap X`, but along `F`. -/
def Floats (A : R.Bundle) (F : Filter ℝ) (X : ℝ → A.Cut) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n in F, ∃ Z, dist (X n) Z ≤ ε ∧ (↑(-ε) : EReal) ≤ A.d Z

lemma Cheap.floats (h : A.Cheap X) (hF : F ≤ atTop) : A.Floats F X :=
  fun ε he => by simpa only [zero_sub] using (h ε he).filter_mono hF

lemma Clear.floats {x : A.Cut} (h : A.Clear x) (F : Filter ℝ) : A.Floats F (fun _ => x) :=
  fun ε he => .of_forall fun _ => ⟨x, by simpa using he.le, (EReal.coe_nonpos.mpr (neg_nonpos.mpr he.le)).trans h.ge⟩

namespace Floats


lemma closed (h : ∀ ε > (0 : ℝ), ∃ Y, A.Floats F Y ∧ ∀ᶠ n in F, dist (X n) (Y n) ≤ ε) :
    A.Floats F X := by
  intro ε he
  obtain ⟨Y,hY,h⟩ := h _ (half_pos he)
  filter_upwards [hY _ (half_pos he),h] with n hn hd
  obtain ⟨Z,hz,dz⟩ := hn
  exact ⟨Z, (dist_triangle _ _ _).trans ((add_le_add hd hz).trans_eq (add_halves ε)),
    (EReal.coe_le_coe_iff.mpr (neg_le_neg (half_le_self he.le))).trans dz⟩

lemma clear [Coherent R] [F.NeBot] {x : A.Cut} (h : A.Floats F (fun _ => x)) (hA : A.Neutral) :
    A.Clear x := by
  have cheap : A.Cheap (fun _ => x) := fun ε he => .of_forall fun _ => by
    obtain ⟨_, hh⟩ := (h ε he).exists
    simpa only [zero_sub] using hh
  exact cheap.clear hA tendsto_id tendsto_const_nhds

lemma sup_inf (hx : A.Floats F X) (hy : A.Floats F Y) (hA : A.Neutral) :
    A.Floats F (fun n => X n ⊔ Y n) ∧ A.Floats F (fun n => X n ⊓ Y n) := by
  unfold Floats
  simp only [← forall_and, ← eventually_and]
  intro ε he
  filter_upwards [hx _ (half_pos he),hy _ (half_pos he)] with n h k
  obtain ⟨u,hu,du⟩ := h
  obtain ⟨v,hv,dv⟩ := k
  have deg := (add_le_add du dv).trans (A.d_add_d_le ..)
  rw [← EReal.coe_add, ← neg_add, add_halves] at deg
  have dist : dist (X n ⊔ Y n) (u ⊔ v) + dist (X n ⊓ Y n) (u ⊓ v) ≤ ε :=
    (rdist_sup_add_rdist_inf ..).trans ((add_le_add hu hv).trans_eq (add_halves ε))
  exact ⟨⟨u ⊔ v, (le_add_of_nonneg_right dist_nonneg).trans dist,
    deg.trans (add_le_of_nonpos_right (hA.nonpos _))⟩,
    ⟨u ⊓ v, (le_add_of_nonneg_left dist_nonneg).trans dist,
    deg.trans (add_le_of_nonpos_left (hA.nonpos _))⟩⟩

lemma sup (hx : A.Floats F X) (hy : A.Floats F Y) (hA : A.Neutral) :
    A.Floats F (fun n => X n ⊔ Y n) := (hx.sup_inf hy hA).1

lemma inf (hx : A.Floats F X) (hy : A.Floats F Y) (hA : A.Neutral) :
    A.Floats F (fun n => X n ⊓ Y n) := (hx.sup_inf hy hA).2

end Floats
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

/-- Specialization at a germ preserves floating meets. -/
class FloatingAPI : Prop where
  floats_inf {R : Arith} {P : PrimePlaces R} {γ : ReturnGerm P} (hg : γ.Good)
    (b : ℝ) {A : R.Bundle} (hA : A.Neutral)
    {X Y : ℝ → A.Cut} (hx : A.Floats γ.base X) (hy : A.Floats γ.base Y) :
    γ.bar A b (fun n => X n ⊓ Y n) = γ.bar A b X ⊓ γ.bar A b Y

namespace ReturnGerm.Good

export FloatingAPI (floats_inf)

variable [GermSpecAPI] [FloatingAPI] {R : Arith} {P : PrimePlaces R} {γ : ReturnGerm P}
variable (hg : γ.Good) (b : ℝ) {A : R.Bundle}
include hg

theorem gap_floats (hA : A.Neutral)
    {X Y : ℝ → A.Cut} (hx : A.Floats γ.base X) (hy : A.Floats γ.base Y) :
    gap (γ.bar A b X) (γ.bar A b Y) = max b 0 * γ.lim fun i => gap (X i.1) (Y i.1) := by
  rw [gap, ← hg.floats_inf b hA hx hy, hg.rk_bar, hg.rk_bar, γ.lim_gap, mul_sub]

theorem dist_floats (hA : A.Neutral)
    {X Y : ℝ → A.Cut} (hx : A.Floats γ.base X) (hy : A.Floats γ.base Y) :
    dist (γ.bar A b X) (γ.bar A b Y) = max b 0 * γ.lim fun i => dist (X i.1) (Y i.1) := by
  change rdist _ _ = _ * γ.lim fun i => rdist (X i.1) (Y i.1)
  rw [rdist, hg.gap_floats b hA hx hy, hg.gap_floats b hA hy hx, γ.lim_rdist, mul_add]

theorem floats_sup (hA : A.Neutral)
    {X Y : ℝ → A.Cut} (hx : A.Floats γ.base X) (hy : A.Floats γ.base Y) :
    γ.bar A b (fun n => X n ⊔ Y n) = γ.bar A b X ⊔ γ.bar A b Y := by
  let U n := X n ⊔ Y n
  refine (eq_of_le_of_rk_ge (sup_le (hg.bar_mono A b fun n => le_sup_left)
    (hg.bar_mono A b fun n => le_sup_right)) ?_).symm
  have g := hg.gap_floats b hA hx hy
  have eq : γ.lim (fun i => gap (X i.1) (Y i.1)) =
      γ.lim (fun i => rk (U i.1)) - γ.lim (fun i => rk (Y i.1)) := by
    simp only [gap_eq]
    exact ((γ.tendsto_rk (fun i => U i.1)).sub (γ.tendsto_rk _)).limUnder_eq
  rw [eq,mul_sub,← hg.rk_bar A,← hg.rk_bar A,gap_eq] at g
  exact (sub_left_inj.mp g).ge

end ReturnGerm.Good
end OAI.NumberTheory.Langlands.ArithmeticIntersections
