module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Chorus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Oculus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Gamma
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Measure


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2.Tape
open SharedCat H

variable {A : Arith} {F : Level} {X Y Z : A.C}

open MeasureTheory in
private lemma abs_call (X : A.C) [Bundle X] (hx : mass X = 1) (a c : ℝ) :
    |H0 X a - (c+a)⁺| ≤ deviation X c := by
  have e : (c+a)⁺ = ∫ _ : ℝ, (c+a)⁺ ∂sigma X := by
    rw [integral_const, sigma_univ, hx, one_smul]
  rw [deviation_eq_integral, H0_eq_integral, e,
    ← integral_sub (integrable_sigma_call ..) (integrable_const _)]
  refine (abs_integral_le_integral_abs).trans (integral_mono
    ((integrable_sigma_call ..).sub (integrable_const _)).abs (integrable_sigma_abs X c) ?_)
  intro x
  change |max (x+a) 0 - max (c+a) 0| ≤ _
  grind

variable [Shifts A]

private lemma unit (T : Tape A) [T.Good] : mass (T.obj 1) = 1 := by simp [T.mass_obj]

variable {T : Tape A} [T.Good]

private lemma sharp {I : Subobject (T.obj 1)} {d : Depth A} {e : ℝ}
    (h : DNear I (d.down _) e) (a : ℝ) :
    |H0 (I : A.C) a - (a-d.cost)⁺| ≤ 2*e := by
  have m : mass (I : A.C) = 1 := by
    rw [← size_liftCut, h.lift, Depth.liftCut_down, size_cut_top, unit]
  rw [sub_eq_neg_add a]
  refine (abs_call _ m ..).trans ?_
  have hp := (dgap_le h.fwd.lift).H0_le d.cost
  rw [Depth.H0_down, sub_self, H0_neutral (T.obj 1), max_self, zero_mul, zero_add] at hp
  have z := subdeg_sub I (d.down _)
  rw [d.subdeg_down, deg_eq_zero, unit] at z
  rw [deviation, neg_neg, H1, chi, m]
  unfold subdeg at z
  linarith only [z, hp, h.fwd.le, h.bwd.le]

variable [H.Good A]

private lemma link [Neutral X] {P Q : T.Shuttle F X} (h : P.Link Q) (w : ℝ) :
    P.strand w ≤ Q.strand w := by
  obtain ⟨f, e, h⟩ := h
  rw [Shuttle.strand, Shuttle.strand, ← e, whiskerLeft_comp, pushCut_comp]
  refine pushCut_mono _ (pushCut_le_iff.mpr ?_)
  rw [← Q.core.Γ_pull]
  exact P.core.Γ_mono (Q.core.pull f) h w

private lemma close_pair {P Q : T.Shuttle F (T.obj 1)} {d : Depth A} {e f : ℝ}
    (h : DNear P.web (d.down _) e) (j : DNear Q.web (d.down _) f) (w : ℝ) :
    dist (P.strand w) (Q.strand w) ≤ 6 * (e + f) := by
  let R := P.meet Q
  have u := h.inf j
  rw [inf_idem, ← Shuttle.web_meet] at u
  have l : R.strand w ≤ P.strand w ⊓ Q.strand w :=
    le_inf (link (P.links Q).1 w) (link (P.links Q).2 w)
  have sz := size_mono l
  rw [R.size_strand] at sz
  rw [dist_eq_dirDist_add, dirDist, dirDist, P.size_strand, Q.size_strand]
  change DNear R.web _ _ at u
  rw [inf_comm (Q.strand w)]
  linarith only [sz, abs_le.mp (sharp h w), abs_le.mp (sharp j w), abs_le.mp (sharp u w)]

/-- Amplified pin approximation (fixed width). -/
structure Anchored (F : Level) (d : Depth A) {w : ℝ} (l : Cut (T.obj w ⊗ T.obj 1)) : Prop where
  clear : Clear l
  rank {p : Profile} (h : Safe F w p) :
    size (l ⊓ T.wall w p (T.obj 1)) = (w-p.mu-d.cost)⁺
  probe (P : T.Shuttle F (T.obj 1)) {e : ℝ} (h : DNear P.web (d.down _) e) :
    dist l (P.strand w) ≤ 6*e

variable (T) [T.Detection]

lemma exists_pair (v : Place F) {s e : ℝ} (hs : 0 < s) (he : 0 < e) :
    ∃ P : T.Shuttle F (T.obj 1), DNear P.web ((A.shiftAt F v s).down _) e := by
  obtain ⟨P, _, h⟩ := T.amphitheater v hs {1} he
  exact ⟨P, by simpa only [Shuttle.thread_one, wind_one] using h 1 (by simp)⟩

lemma exists_anchor (v : Place F) {s : ℝ} (hs : 0 < s) (w : ℝ) :
    ∃ l : Cut (T.obj w ⊗ T.obj 1), Anchored F (A.shiftAt F v s) l := by
  let e (n : ℕ) := (1/2 : ℝ)^n
  have t : Tendsto e atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  choose P h using fun n => T.exists_pair v hs (by unfold e; positivity : 0 < e n)
  have c : CauchySeq (fun n => (P n).strand w) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => close_pair (h _) (h _) w) ?_
    rw [← prod_atTop_atTop_eq]
    simpa using ((t.comp tendsto_fst).add (t.comp tendsto_snd)).const_mul 6
  obtain ⟨l, k⟩ := cauchySeq_tendsto_of_complete c
  refine ⟨l, clear_of_tendsto k (Eventually.of_forall fun _ => Shuttle.clear_strand ..),
    ?_, ?_⟩
  · intro p hp
    refine tendsto_nhds_unique (continuous_size.continuousAt.tendsto.comp
      (k.inf_nhds tendsto_const_nhds)) ?_
    rw [tendsto_iff_dist_tendsto_zero]
    have t' := t.const_mul 2
    rw [mul_zero] at t'
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) t'
    rw [Function.comp_apply, Real.dist_eq, (P n).size_prior hp]
    exact sharp (h n) _
  · intro Q e' h'
    have t' := (t.add_const e').const_mul 6
    rw [zero_add] at t'
    exact le_of_tendsto_of_tendsto' (k.dist tendsto_const_nhds) t'
      (fun n => close_pair (h n) h' _)

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
