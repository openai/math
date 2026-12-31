module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Capture

import OAI.NumberTheory.Langlands.BlochKato.Cal.Saturation
import OAI.NumberTheory.Langlands.BlochKato.Cal.Exposure.ExposureLaw
import OAI.NumberTheory.Langlands.BlochKato.Eye.Readings
import OAI.Probability.Langlands.Cov.Lever
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic

/-!
# From primitive hot readings to saturation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open Probability.Langlands

open _root_.Matrix EN Lab Cov Filter
open scoped Topology

variable {I κ m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  {E : κ → Type} {W : I → Type} [∀ i, CommRing (W i)] [∀ i, Finite (W i)]
  {X : I → Geo finiteKit} {Ω : I → Type}
  {U : UFrame I} {r : ℝ} {c : Tapestry E W X}
  {e : ∀ i, Eye (X i) (Ω i)} {w : ∀ i, Ω i}
  (h : Capture U r c e w)
  {S : Stack E m} {T : Stack E n}
  {A : ∀ i, Matrix n m (W i)} {M : Matrix n m ℂ}

private theorem bridge_hot (t) : hot (bridge M 0) (graph M) t = bridge M t := by
  have hg : graph M * (lower M).val = fromCols 0 1 := by
    change graph M * fromBlocks 1 0 M 1 = _
    simp [graph, fromCols_mul_fromBlocks]
  unfold bridge
  rw [neg_zero, scale_zero, hot_smul, hg, hot_prod_right]

include h in
theorem Capture.wire (hh : RingsAt U.f r c e w S T A M) :
    (photo U r c e w).Wire S T A M := by
  have hon : ∀ᶠ i in U.f, On (graph (A i)) := .of_forall fun _ => on_graph _
  refine SatHot.of_point (h.sound.law _) h.word hon (bridge M 0) ?_
  intro a ha s hs
  rw [bridge_hot]
  rcases ha.eq_or_lt with rfl|ha'
  · have hz : (fun i => heat Port.std (graph (A i)) 0) =
        (0 : Probes (Words W (m ⊕ n))) := by
      classical
      funext i x y; simp [heat, Tone.single]
    simp [hz,(h.sound.law _).zero]
  apply (mul_le_mul_iff_right₀ h.weighs.pos).mp
  refine le_of_eq (Eq.trans (b := s * a * (r * Fintype.card n)) (by ring)
    (tendsto_nhds_unique ?_
      ((h.exposure _).tendsto_sub (h.word.moderate_heat _ hon ha) _ _)))
  exact hh hs ha' tendsto_const_nhds

variable {R : Type} [CommRing R] [Finite R]

def graphTone (A : Matrix n m R) (a : ℝ) : Tone (Strip R (m ⊕ n)) :=
  heat Port.std (graph A) a

section

variable {Y : Geo finiteKit} {B : Type} {e : Eye Y B} (he : Resolves e)

omit [DecidableEq m] in
lemma graphTone_good (Y : Geo finiteKit) (A : Matrix n m R) {a} (ha : 0 ≤ a) :
    (graphTone A a).Good :=
  ((on_graph A).beam (G := Y) (L := Strip R (m ⊕ n)) Port.std ha ha).1

include he

omit [DecidableEq m] in
lemma Resolves.target (x : State Y (Strip R m)) (y : State Y (Strip R n))
    {a} (ha : 0 ≤ a) (w : B) :
    e.J (push (Strip.sew R m n) (x ⊗ₑ y)) (graphTone 0 a) w = a * lon y := by
  let g := (Strip.sew R m n).symm
  have hp (x) : (g x).2 = graph 0 *ᵥ (Port.std.read x) := by
    simp only [graph,neg_zero,fromCols_mulVec, zero_mulVec,one_mulVec,zero_add]
    rfl
  rw [graphTone, heat_as (X := Strip R m) _ g.toEquiv ha hp]
  refine (he.extend g Tone.good_zero a _ w x y (push_symm_push ..)).trans ?_
  have := he.cone
  obtain ⟨_,_,he⟩ := he.law
  rw [he.J_zero_right, zero_add]

set_option backward.isDefEq.respectTransparency.types false in
omit [DecidableEq m] in
lemma Resolves.graph_shear (x : State Y (Strip R (m ⊕ n))) (A C : Matrix n m R)
    {a} (ha : 0 ≤ a) (w : B) :
    e.J (push (Strip.shear A) x) (graphTone C a) w =
      e.J x (graphTone (C-A) a) w := by
  have hm (x : (m ⊕ n) → R) :
      graph C *ᵥ Strip.shear A x = graph (C-A) *ᵥ x := by
    rw [Strip.shear_apply]
    simp only [graph, fromCols_mulVec, one_mulVec, neg_mulVec, sub_mulVec]
    change -(C *ᵥ x ∘ Sum.inl) + (x ∘ Sum.inr + A *ᵥ x ∘ Sum.inl) = _
    abel
  rw [← he.pull _ (graphTone_good Y C ha)]
  have h : Tone.pull (Strip.shear A) (graphTone C a) = graphTone (C-A) a := by
    classical
    funext x y; simp [Tone.pull,graphTone,heat,Port.std,Tone.single,hm]
  rw [h]

end

omit [DecidableEq m] in
theorem Weighs.norm_graph (hw : Weighs U.f r c) (A : ∀ i, Matrix n m (W i))
    {a : I → ℝ} {a₀ : ℝ} (ha : 0 < a₀) (ha' : Tendsto a U.f (𝓝 a₀)) :
    Tendsto (fun i => dist ((graphTone (A i) (a i)).state (X i)) 0) U.f
      (𝓝 (a₀ * √(r * Fintype.card n))) := by
  apply (ha'.mul_const _).congr'
  filter_upwards [hw.rate, ha'.eventually (lt_mem_nhds ha)] with i hr hi
  have hi : 0 ≤ a i := hi.le
  apply (sq_eq_sq₀ (by positivity) dist_nonneg).mp
  unfold graphTone
  rw [((on_graph _).beam (L := Strip (W i) (m ⊕ n)) Port.std hi hi).self, rate_reg, hr,
    mul_pow, Real.sq_sqrt (mul_nonneg hw.pos.le (by positivity))]
  ring

include h in
theorem Capture.rings (hb : Binds U.f c S T A M) :
    RingsAt U.f r c e w S T A M := by
  intro t _ a a₀ ha ha'
  let J s i := (e i).J (c i (S.sum T) (bridge M s)) (graphTone (A i) (a i)) (w i)
  change Tendsto (fun i => J t i - J 0 i) _ _
  let y (s : ℝ) : Point n := Cov.scale (-s) 1
  have hj (s : ℝ) : Tendsto (fun i => a i * lon (c i T (y s)) - J s i) U.f (𝓝 0) := by
    have H := (hb ((1 : Point m).prod (y s))).mul (h.weighs.norm_graph A ha ha')
    rw [zero_mul] at H
    refine squeeze_zero_norm' ?_ H
    filter_upwards [h.resolves, ha'.eventually (lt_mem_nhds ha)] with i he hi
    have := he.cone
    obtain ⟨_,_,hl⟩ := he.law
    rw [Real.norm_eq_abs]
    refine le_trans (le_of_eq ?_) (hl.J_lip _ _ _ (w i))
    rw [he.graph_shear _ _ _ hi.le, sub_self, Shuttle.split, he.target _ _ hi.le]
    rfl
  have H := (ha'.mul (h.weighs.longitude T (y 0) (y t))).sub ((hj t).sub (hj 0))
  simp only [y, logVol_scale] at H
  convert H using 1
  · funext i; ring
  · congr 1; ring

end OAI.NumberTheory.Langlands.BlochKato.Cal
