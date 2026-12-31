module

public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.UniformSpace.HeineCantor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cubical

/-!
# Staged fixed points

A tool for degree arguments on a product of boxes, solving one equation (or block)
at a time, where each equation need be defined and continuous only when the previous
ones are satisfied. We use a simple continuation invariant `Force` on the current space
of partial solutions.

Includes a crossing rule for discontinuous signs, for access by crossing degree (Xf2.2).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Metric
open scoped Topology

variable {X X' : Type*} [PseudoMetricSpace X] [PseudoMetricSpace X']
  {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-! ## Approximation -/

/-- Approximate extension taking values in a finite convex hull. Simultaneously
record a fixed point property, using Brouwer on the space of coefficients. -/
private theorem extension {s : Set X} {B : Set Y} {f : X → Y}
    (hs : IsCompact s) (hne : s.Nonempty) (hf : ContinuousOn f s) (hfB : MapsTo f s B)
    (hB : Convex ℝ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X → Y, Continuous g ∧ (∀ x, g x ∈ B) ∧ (∀ x ∈ s, dist (g x) (f x) < ε) ∧
      (∃ (t : Set X) (_ : Fintype t) (a : X → t → ℝ) (L : (t → ℝ) → Y),
        Continuous a ∧ Continuous L ∧ g = L ∘ a) ∧
      ∀ h : Y → X, Continuous h → ∃ y, g (h y) = y := by
  obtain ⟨δ, hδ, hc⟩ := uniformContinuousOn_iff.mp
    (hs.uniformContinuousOn_of_continuous hf) ε hε
  obtain ⟨t, hts, ht, hcov⟩ := hs.finite_cover_balls hδ
  let := ht.fintype
  let w (x : X) (i : t) := max 0 (infDist x s + δ - dist x i)
  have hw (x : X) (i : t) : 0 ≤ w x i := le_max_left ..
  have hp (x : X) : 0 < ∑ i, w x i := by
    obtain ⟨y, hy, heq⟩ := hs.exists_infDist_eq_dist hne x
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (hcov hy)
    refine Finset.sum_pos' (fun _ _ => hw ..) ⟨⟨z, hz⟩, Finset.mem_univ _, ?_⟩
    refine lt_max_of_lt_right (sub_pos.mpr ?_)
    rw [heq]
    exact (dist_triangle x y z).trans_lt (add_lt_add_right (mem_ball.mp hyz) _)
  let a x i := w x i / ∑ j, w x j
  have ha x i : 0 ≤ a x i := div_nonneg (hw ..) (hp x).le
  have has x : ∑ i, a x i = 1 := by
    simp only [a, div_eq_mul_inv, ← Finset.sum_mul, mul_inv_cancel₀ (hp x).ne']
  have ca : Continuous a := by
    have cw i : Continuous (fun x => w x i) :=
      continuous_const.max (((continuous_infDist_pt s).add continuous_const).sub
        (continuous_id.dist continuous_const))
    exact continuous_pi fun i => (cw i).div (continuous_finsetSum _ fun j _ => cw j)
      (fun x => (hp x).ne')
  let L (b : t → ℝ) := ∑ i, b i • f i
  have cL : Continuous L :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  refine ⟨_, cL.comp ca, fun x => hB.sum_mem (fun i _ => ha x i) (has x)
    (fun i _ => hfB (hts i.property)), ?_, ⟨t, inferInstance, _, _, ca, cL, rfl⟩, ?_⟩
  · intro x hx
    change (∑ i, a x i • f i) ∈ ball (f x) ε
    rw [← Finset.sum_filter_of_ne (p := fun i => a x i ≠ 0)]
    · refine (convex_ball _ _).sum_mem (fun i _ => ha x i)
        ((Finset.sum_filter_of_ne (fun _ _ h => h)).trans (has x)) ?_
      intro i hi
      apply hc i (hts i.property) x hx
      rw [dist_comm]
      by_contra! h
      have hz : w x i = 0 := max_eq_left (sub_nonpos.mpr (by
        rw [infDist_zero_of_mem hx, zero_add]
        exact h))
      exact (Finset.mem_filter.mp hi).2 (by unfold a; rw [hz, zero_div])
    · intro i _ hi h
      exact hi (by rw [h, zero_smul])
  · intro h ch
    have bound x : ‖a x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
      rw [Real.norm_of_nonneg (ha _ _)]
      exact (Finset.single_le_sum (f := a x) (fun j _ => ha x j)
        (Finset.mem_univ i)).trans_eq (has x)
    obtain ⟨b, hb⟩ := Cubical.exists_fixed_of_isBounded_range (ca.comp (ch.comp cL))
      (isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨_, rfl⟩; exact bound _⟩)
    exact ⟨L b, congrArg L hb⟩

/-- Uniform approximation on compacta, factoring through a finite-dimensional space. -/
theorem factor_approx {s : Set X} {f : X → Y}
    (hs : IsCompact s) (hne : s.Nonempty) (hf : ContinuousOn f s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : Set X) (_ : Fintype t) (a : X → t → ℝ) (L : (t → ℝ) → Y),
      Continuous a ∧ Continuous L ∧ ∀ x ∈ s, dist (L (a x)) (f x) < ε := by
  obtain ⟨_, _, _, hg, ⟨t, ht, a, L, ca, cL, rfl⟩, _⟩ :=
    extension hs hne hf (mapsTo_univ ..) (convex_univ) hε
  exact ⟨t, ht, a, L, ca, cL, hg⟩

/-! ## Continuation invariant -/

/-- Every continuous map from `s` into `B` coincides somewhere with `p`. -/
structure Force (s : Set X) (B : Set Y) (p : X → Y) : Prop where
  compact : IsCompact s
  nonempty : s.Nonempty
  convex : Convex ℝ B
  continuousOn : ContinuousOn p s
  mapsTo : MapsTo p s B
  hit {f : X → Y} : ContinuousOn f s → MapsTo f s B → ∃ x ∈ s, p x = f x

namespace Force

variable {s : Set X} {B : Set Y} {p : X → Y}

theorem target_nonempty (h : Force s B p) : B.Nonempty := ⟨_, h.mapsTo h.nonempty.some_mem⟩

theorem surjOn (h : Force s B p) : SurjOn p s B :=
  fun _ hy => h.hit continuousOn_const (fun _ _ => hy)

theorem image (h : Force s B p) : p '' s = B :=
  Subset.antisymm h.mapsTo.image_subset h.surjOn

theorem target_compact (h : Force s B p) : IsCompact B :=
  h.image ▸ h.compact.image_of_continuousOn h.continuousOn

private theorem build (hs : IsCompact s) (hne : s.Nonempty) (hB : Convex ℝ B)
    (cp : ContinuousOn p s) (mp : MapsTo p s B)
    (h : ∀ g : X → Y, Continuous g → (∀ x, g x ∈ B) →
      (∀ h : Y → X, Continuous h → ∃ y, g (h y) = y) → ∃ x ∈ s, p x = g x) :
    Force s B p := by
  refine ⟨hs, hne, hB, cp, mp, ?_⟩
  intro f cf mf
  obtain ⟨x, hx, hmin⟩ := hs.exists_isMinOn hne (continuous_dist.comp_continuousOn (cp.prodMk cf))
  refine ⟨x, hx, ?_⟩
  by_contra hne'
  obtain ⟨g, cg, mg, hg, _, hfix⟩ := extension hs hne cf mf hB (dist_pos.mpr hne')
  obtain ⟨y, hy, he⟩ := h g cg mg hfix
  exact (hg y hy).not_ge (he ▸ hmin hy)

/-- Basic example: Schauder fixed point theorem for compact convex sets. -/
theorem start (hB : IsCompact B) (hne : B.Nonempty) (hconv : Convex ℝ B) :
    Force B B id := by
  refine build hB hne hconv continuousOn_id (mapsTo_id _) ?_
  intro g _ mg hf
  obtain ⟨x, hx⟩ := hf id continuous_id
  exact ⟨x, hx ▸ mg _, hx.symm⟩

theorem of_global (hs : IsCompact s) (hne : B.Nonempty) (hB : Convex ℝ B)
    (cp : ContinuousOn p s) (mp : MapsTo p s B)
    (h : ∀ g : X → Y, Continuous g → (∀ x, g x ∈ B) → ∃ x ∈ s, p x = g x) :
    Force s B p := by
  obtain ⟨x, hx, _⟩ := h _ continuous_const (fun _ => hne.some_mem)
  exact build hs ⟨x, hx⟩ hB cp mp fun g cg mg _ => h g cg mg

theorem compact_eq {T : Type*} [TopologicalSpace T] [T2Space T] {f g : X → T}
    (hs : IsCompact s) (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    IsCompact {x ∈ s | f x = g x} := by
  obtain ⟨u, hu, h⟩ := continuousOn_iff_isClosed.mp (hf.prodMk hg) _ isClosed_diagonal
  change IsCompact (s ∩ _)
  erw [inter_comm]
  exact h.symm ▸ hs.inter_left hu

/-- Retain the invariant in a (possibly larger) compact space. -/
theorem push {s' : Set X'} {p' : X' → Y} {i : X → X'}
    (h : Force s B p)
    (hs' : IsCompact s') (cp' : ContinuousOn p' s') (mp' : MapsTo p' s' B)
    (ci : ContinuousOn i s) (mi : MapsTo i s s') (he : ∀ x ∈ s, p' (i x) = p x) :
    Force s' B p' := by
  refine ⟨hs', ⟨_, mi h.nonempty.some_mem⟩, h.convex, cp', mp', ?_⟩
  intro f cf mf
  obtain ⟨x, hx, hf⟩ := h.hit (cf.comp ci mi) (mf.comp mi)
  exact ⟨_, mi hx, (he x hx).trans hf⟩

theorem mono {s' : Set X} (h : Force s B p) (hsub : s ⊆ s')
    (hs' : IsCompact s') (cp : ContinuousOn p s') (mp : MapsTo p s' B) :
    Force s' B p :=
  h.push hs' cp mp continuousOn_id hsub fun _ _ => rfl

/-- Change target by a retraction to another convex set. -/
theorem retract {C : Set Z} {r : Y → Z} {i : Z → Y}
    (h : Force s B p) (hC : Convex ℝ C)
    (cr : ContinuousOn r B) (mr : MapsTo r B C)
    (ci : ContinuousOn i C) (mi : MapsTo i C B) (he : LeftInvOn r i C) :
    Force s C (fun x => r (p x)) := by
  refine ⟨h.compact, h.nonempty, hC, cr.comp h.continuousOn h.mapsTo, mr.comp h.mapsTo, ?_⟩
  intro f cf mf
  obtain ⟨x, hx, hf⟩ := h.hit (ci.comp cf mf) (mi.comp mf)
  exact ⟨x, hx, (congrArg r hf).trans (he (mf hx))⟩

section
variable {A : Set Y} {B : Set Z} {p : X → Y × Z}

theorem snd (h : Force s (A ×ˢ B) p) : Force s B (fun x => (p x).2) := by
  obtain ⟨y, hy⟩ := h.target_nonempty.fst
  refine h.retract ?_ continuousOn_snd (fun _ hx => hx.2)
    ((continuousOn_const (c := y)).prodMk continuousOn_id)
    (fun _ hz => ⟨hy, hz⟩) (fun _ _ => rfl)
  intro z hz z' hz' a b ha hb hab
  exact (h.convex (show (y, z) ∈ A ×ˢ B from ⟨hy, hz⟩)
    (show (y, z') ∈ A ×ˢ B from ⟨hy, hz'⟩) ha hb hab).2

/-- Solve one equation (first factor of target), retaining the invariant. -/
theorem step {y : X → Y} (h : Force s (A ×ˢ B) p)
    (cy : ContinuousOn y s) (my : MapsTo y s A) :
    Force {x ∈ s | (p x).1 = y x} B (fun x => (p x).2) := by
  refine of_global (compact_eq h.compact h.continuousOn.fst cy)
    h.snd.target_nonempty h.snd.convex (h.snd.continuousOn.mono fun _ hx => hx.1)
    (fun _ hx => h.snd.mapsTo hx.1) ?_
  intro g cg mg
  obtain ⟨x, hx, hg⟩ := h.hit (cy.prodMk cg.continuousOn) (my.prodMk fun _ _ => mg _)
  exact ⟨x, ⟨hx, congrArg Prod.fst hg⟩, congrArg Prod.snd hg⟩

theorem step_of {y : X → Y} {t : Set X} (h : Force s (A ×ˢ B) p)
    (ht : IsCompact t) (hts : t ⊆ s)
    (cy : ContinuousOn y s) (my : MapsTo y s A)
    (good : ∀ x ∈ s, (p x).1 = y x → x ∈ t) :
    Force t B (fun x => (p x).2) :=
  (h.step cy my).mono (fun _ hx => good _ hx.1 hx.2) ht
    (h.snd.continuousOn.mono hts) (fun _ hx => h.snd.mapsTo (hts hx))

end

/-! ## Sign discrepancies

Use clamping for an interval-valued coordinate with a scalar discrepancy `d`
(nonnegative on left face and nonpositive on right). These clamped updates
can also be used coordinatewise for boxes.
-/

/-- Update `x` toward a zero of a sign discrepancy (left sign ≥0). -/
def nudge (a b x d : ℝ) : ℝ := min b (max a (x + d))

theorem continuousOn_nudge {x d : X → ℝ} (a b : ℝ)
    (cx : ContinuousOn x s) (cd : ContinuousOn d s) :
    ContinuousOn (fun u => nudge a b (x u) (d u)) s :=
  fun u hu => continuousWithinAt_const.min
    (continuousWithinAt_const.max ((cx u hu).add (cd u hu)))

theorem nudge_mem {a b : ℝ} (hab : a ≤ b) (x d : ℝ) :
    nudge a b x d ∈ Icc a b :=
  ⟨le_min hab (le_max_left ..), min_le_left ..⟩

theorem nudge_zero {a b x d : ℝ}
    (hl : x = a → 0 ≤ d) (hr : x = b → d ≤ 0)
    (hab : a ≤ b)
    (h : x = nudge a b x d) : d = 0 := by
  have hx : x ∈ Icc a b := by rw [h]; exact nudge_mem hab ..
  rcases lt_trichotomy d 0 with hd|hd|hd
  · have ha : a < x := lt_of_le_of_ne hx.1 fun he => hd.not_ge (hl he.symm)
    exact (ne_of_gt (lt_of_le_of_lt (min_le_right ..) (max_lt ha (add_lt_of_neg_right _ hd)))
      h).elim
  · exact hd
  · have hb : x < b := lt_of_le_of_ne hx.2 fun he => hd.not_ge (hr he)
    exact (ne_of_lt (lt_min hb (lt_max_of_lt_right (lt_add_of_pos_right _ hd))) h).elim

theorem sign {p : X → ℝ × Y} {a b : ℝ} {d : X → ℝ}
    (h : Force s (Icc a b ×ˢ B) p) (cd : ContinuousOn d s)
    (hl : ∀ x ∈ s, (p x).1 = a → 0 ≤ d x)
    (hr : ∀ x ∈ s, (p x).1 = b → d x ≤ 0) :
    Force {x ∈ s | d x = 0} B (fun x => (p x).2) := by
  have hab := nonempty_Icc.mp h.target_nonempty.fst
  exact h.step_of (compact_eq h.compact cd continuousOn_const)
    (fun _ hx => hx.1) (continuousOn_nudge a b h.continuousOn.fst cd)
    (fun _ _ => nudge_mem hab ..)
    (fun x hx hx' => ⟨hx, nudge_zero (hl x hx) (hr x hx) hab hx'⟩)

/-- Even discontinuous signs are allowed: take both closures. -/
theorem crossing {p : X → ℝ × Y} {a b : ℝ} {l r : Set X}
    (h : Force s (Icc a b ×ˢ B) p) (cover : s ⊆ l ∪ r)
    (hl : ∀ x ∈ s, (p x).1 = a → x ∈ l)
    (hr : ∀ x ∈ s, (p x).1 = b → x ∈ r) :
    Force (s ∩ (closure l ∩ closure r)) B (fun x => (p x).2) := by
  have hab := nonempty_Icc.mp h.target_nonempty.fst
  obtain ⟨y, hy⟩ := h.snd.target_nonempty
  obtain ⟨u, hu, he⟩ := h.surjOn (a := (a, y)) ⟨left_mem_Icc.mpr hab, hy⟩
  obtain ⟨v, hv, hf⟩ := h.surjOn (a := (b, y)) ⟨right_mem_Icc.mpr hab, hy⟩
  have hln : l.Nonempty := ⟨_, hl u hu (congrArg Prod.fst he)⟩
  have hrn : r.Nonempty := ⟨_, hr v hv (congrArg Prod.fst hf)⟩
  let d x := infDist x r - infDist x l
  have heq : s ∩ (closure l ∩ closure r) = {x ∈ s | d x = 0} := by
    apply ext
    intro x
    refine and_congr_right fun hx => ?_
    unfold d
    rw [mem_inter_iff, mem_closure_iff_infDist_zero hln,
      mem_closure_iff_infDist_zero hrn, sub_eq_zero]
    rcases cover hx with hx|hx <;> simp [infDist_zero_of_mem hx, eq_comm]
  rw [heq]
  exact h.sign ((continuous_infDist_pt r).sub (continuous_infDist_pt l)).continuousOn
    (fun x hx hx' => sub_nonneg.mpr (by
      rw [infDist_zero_of_mem (hl x hx hx')]; exact infDist_nonneg))
    (fun x hx hx' => sub_nonpos.mpr (by
      rw [infDist_zero_of_mem (hr x hx hx')]; exact infDist_nonneg))

end Force

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
