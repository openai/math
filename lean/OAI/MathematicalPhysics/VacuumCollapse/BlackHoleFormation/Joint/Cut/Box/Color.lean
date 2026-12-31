module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Fan.Support
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Two colors force a genuine gap

On a simultaneous-arrival locus we can have active slopes of both colors, but
not necessarily with a gap in any projection. We use the fact that there is
a *non-isolated* tie. Suppose `z_n → z` tied, with approach direction `v`.
Any limit of actives is active and is extremal against `v` by the secant
support inequality. Hence all the limits lie on one line; in this limiting
picture the two colors project disjointly along an axis (choose one not
normal to the line), which then holds already at some `z_n`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box

set_option autoImplicit false
noncomputable section

open SmoothBranching
open scoped Extensions.Matrix
open Set Filter Topology Physical.Fan
open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix
variable {φ : Ang → ℝ} {D : Ang → Set Ang} {foot : Ang → Ang → V 3} {L R : Set (V 3)}

private lemma same_projection (d : CutData φ D)
    (ct : ∀ z, ∀ p ∈ D z, ContinuousAt (Function.uncurry foot) (z,p))
    {z : Ang} (cov : ∀ p ∈ D z, foot z p ∈ L ∪ R)
    (hl : IsClosed L) (hr : IsClosed R)
    (xl : ∃ p ∈ D z, foot z p ∈ L) (xr : ∃ p ∈ D z, foot z p ∈ R)
    (w : Ang) (ng : ∀ t, ¬ Gap (D z) w t) :
    ∃ p q, p ∈ D z ∧ q ∈ D z ∧ foot z p ∈ L ∧ foot z q ∈ R ∧ p ⬝ᵥ w = q ⬝ᵥ w := by
  let S (A : Set (V 3)) := {t | ∃ p ∈ D z, foot z p ∈ A ∧ p ⬝ᵥ w = t}
  have cl (A : Set (V 3)) (ha : IsClosed A) : IsClosed (S A) := by
    refine isOpen_compl_iff.mp ?_
    refine isOpen_iff_mem_nhds.mpr fun t ht => ?_
    suffices h : ∀ᶠ u in 𝓝 t, ∀ p ∈ D z, ¬ (foot z p ∈ A ∧ p ⬝ᵥ w = u) from
      h.mono fun _ h ⟨p, hp, e⟩ => h p hp e
    refine ev_all_ultra fun l hl p => Ultrafilter.eventually_imp.mpr fun hp =>
      Ultrafilter.eventually_not.mpr fun bad => ?_
    obtain ⟨q, hq, h⟩ := d.usc tendsto_const_nhds hp
    exact ht ⟨q, hq, ha.mem_of_tendsto ((ct z q hq).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds h)) (bad.mono fun _ h => h.1),
      tendsto_nhds_unique_of_eventuallyEq (tendsto_dot h tendsto_const_nhds)
      (tendsto_id'.mpr hl) (bad.mono fun _ h => h.2)⟩
  let T := (fun p => p ⬝ᵥ w) '' D z
  have ht : T.OrdConnected := by
    constructor
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ t ⟨a, b⟩
    by_contra h
    have h' : ∀ p ∈ D z, p ⬝ᵥ w ≠ t := fun p hp e => h ⟨p, hp, e⟩
    exact ng t ⟨⟨p, hp, a.lt_of_ne (h' p hp)⟩, ⟨q, hq, b.lt_of_ne (h' q hq).symm⟩, h'⟩
  obtain ⟨p, hp, pl⟩ := xl
  obtain ⟨q, hq, qr⟩ := xr
  have co : T ⊆ S L ∪ S R := by
    rintro _ ⟨p, hp, rfl⟩
    exact (cov p hp).imp (fun h => ⟨p, hp, h, rfl⟩) (fun h => ⟨p, hp, h, rfl⟩)
  obtain ⟨_, -, ⟨u, hu, ul, eu⟩, v, hv, vr, ev⟩ :=
    isPreconnected_closed_iff.mp ht.isPreconnected _ _ (cl L hl) (cl R hr) co
      ⟨_, ⟨p, hp, rfl⟩, p, hp, pl, rfl⟩ ⟨_, ⟨q, hq, rfl⟩, q, hq, qr, rfl⟩
  exact ⟨u, v, hu, hv, ul, vr, eu.trans ev.symm⟩

private lemma axis (v : Ang) (hv : v ≠ 0) :
    ∃ w, ∀ p q : Ang, p ⬝ᵥ v = q ⬝ᵥ v → p ⬝ᵥ w = q ⬝ᵥ w → p = q := by
  refine ⟨![-v 1, v 0], fun p q h g => funext fun i => mul_left_cancel₀ (dot_pos hv).ne' ?_⟩
  simp only [dotProduct, Fin.sum_univ_two] at *
  change p 0 * -v 1 + p 1 * v 0 = q 0 * -v 1 + q 1 * v 0 at g
  fin_cases i
  · change _ * p 0 = _ * q 0
    linear_combination v 0 * h - v 1 * g
  · change _ * p 1 = _ * q 1
    linear_combination v 1 * h + v 0 * g
private lemma exposed {z : Ang} (d : CutData φ D)
    {l : Filter Ang} [l.NeBot] (hl : l ≤ 𝓝 z) {v : Ang}
    (hd : Tendsto (fun i => ‖i-z‖⁻¹ • (i-z)) l (𝓝 v))
    {P : Ang → Ang} (hP : ∀ᶠ i in l, P i ∈ D i)
    {p : Ang} (hp : Tendsto P l (𝓝 p)) (q : Ang) (hq : q ∈ D z) :
    p ⬝ᵥ v ≤ q ⬝ᵥ v := by
  obtain ⟨C, U, hU, h⟩ := d.cost_bound z
  have hz : z ∈ U := mem_of_mem_nhds hU
  have dz : Tendsto (fun i => i-z) l (𝓝 0) := by
    simpa using (tendsto_id'.mpr hl).sub (tendsto_const_nhds (x := z))
  rw [← sub_nonpos, ← sub_dotProduct]
  have lim : Tendsto (fun i => 2 * (C * ((i-z) ⬝ᵥ (‖i-z‖⁻¹ • (i-z))))) l (𝓝 0) := by
    simpa using ((tendsto_dot dz hd).const_mul C).const_mul 2
  refine le_of_tendsto_of_tendsto (tendsto_dot (hp.sub tendsto_const_nhds) hd) lim ?_
  filter_upwards [hP, hl hU] with i hP hi
  have h1 := h i hi z hz _ hP
  rw [← neg_sub (φ i), ← neg_sub i] at h1
  have h2 := monotone_pair (h z hz i hi q hq) h1
  simp only [dotProduct_smul, smul_eq_mul]
  dsimp only [rem] at h2
  linear_combination ‖i-z‖⁻¹ * h2

/-- A tie of colors, nearby non-isolated ties and the projection argument. -/
public lemma color_gap (d : CutData φ D) {A B : Set Ang}
    (cA : IsClosed A) (cB : IsClosed B)
    (cover : ∀ z, z ∈ A ∪ B) (a : Aᶜ.Nonempty) (b : Bᶜ.Nonempty)
    (ct : ∀ z, ∀ p ∈ D z, ContinuousAt (Function.uncurry foot) (z,p))
    (cov : ∀ z, ∀ p ∈ D z, foot z p ∈ L ∪ R)
    (hl : IsClosed L) (hr : IsClosed R) (dis : Disjoint L R)
    (xl : ∀ z ∈ A, ∃ p ∈ D z, foot z p ∈ L) (xr : ∀ z ∈ B, ∃ p ∈ D z, foot z p ∈ R) :
    ∃ z v r, Gap (D z) v r := by
  by_contra! ng
  let T := A ∩ B
  -- Without gap each tie would be isolated.
  suffices h : ∀ z ∈ T, {z} ∈ 𝓝[T] z by
    obtain ⟨S, -, hc, hc'⟩ := TopologicalSpace.countable_cover_nhdsWithin h
    simp only [biUnion_of_singleton] at hc'
    have hrk : 1 < Module.rank ℝ Ang :=
      Module.one_lt_rank_of_one_lt_finrank (by simp [Ang, V])
    have hconn := (hc.mono hc').isConnected_compl_of_one_lt_rank hrk
    obtain ⟨x, hx⟩ := a
    obtain ⟨y, hy⟩ := b
    obtain ⟨u, hu, hu'⟩ := isPreconnected_closed_iff.mp hconn.2 _ _ cA cB
      (fun _ _ => cover _)
      ⟨y, fun h => hy h.2, (cover y).resolve_right hy⟩
      ⟨x, fun h => hx h.1, (cover x).resolve_left hx⟩
    exact hu hu'
  intro z _
  change ∀ᶠ i in 𝓝[T] z, i = z
  refine ev_ultra fun l lh => Classical.byContradiction fun h => ?_
  have hne := Ultrafilter.eventually_not.mpr h
  have hd : ∀ᶠ i in l, ‖i-z‖⁻¹ • (i-z) ∈ Metric.sphere (0 : Ang) 1 := by
    filter_upwards [hne] with i hi
    simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hi))]
  obtain ⟨v, hv, hd⟩ := compact_lim (isCompact_sphere _ _) hd
  obtain ⟨w, hw⟩ := axis v (by rintro rfl; simp at hv)
  choose! P Q h using fun i (hi : i ∈ T) =>
    same_projection d ct (cov i) hl hr (xl i hi.1) (xr i hi.2) w (ng i w)
  have hm := (show ∀ᶠ i in l, i ∈ T from lh self_mem_nhdsWithin).mono h
  have ep := hm.mono fun _ hi => hi.1
  have eq := hm.mono fun _ hi => hi.2.1
  have hi := lh.trans nhdsWithin_le_nhds
  have hi' := tendsto_id'.mpr hi
  obtain ⟨p, hp, lp⟩ := d.usc hi' ep
  obtain ⟨q, hq, lq⟩ := d.usc hi' eq
  have e : p = q := hw p q
    (le_antisymm (exposed d hi hd ep lp q hq) (exposed d hi hd eq lq p hp))
    (tendsto_nhds_unique_of_eventuallyEq
      (tendsto_dot lp tendsto_const_nhds) (tendsto_dot lq tendsto_const_nhds)
      (hm.mono fun _ hi => hi.2.2.2.2))
  subst q
  exact Set.disjoint_left.mp dis
    (hl.mem_of_tendsto ((ct z p hp).tendsto.comp (hi'.prodMk_nhds lp))
      (hm.mono fun _ hi => hi.2.2.1))
    (hr.mem_of_tendsto ((ct z p hp).tendsto.comp (hi'.prodMk_nhds lq))
      (hm.mono fun _ hi => hi.2.2.2.1))

public lemma many_labels (d : CutData φ D) (gaps : ∃ z v r, Gap (D z) v r) :
    ¬ {a | ∃ C U p, ((φ a, a), p) ∈ labels φ D C U}.Countable := by
  intro hc
  obtain ⟨_, v, _, h⟩ := gaps
  obtain ⟨C, U, w, _, _, hw⟩ := d.fan h
  obtain ⟨K, _, hk, hv⟩ := hw univ univ_mem
  let T := Prod.snd '' interior (readout v w '' K)
  have ht : IsOpen T := isOpenMap_snd _ isOpen_interior
  have tc : T.Countable := by
    apply (hc.image (w ⬝ᵥ ·)).mono
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨l, hl, rfl⟩ := interior_subset hx
    have hl := (hk hl).2
    refine ⟨l.1.2, ⟨C, U, l.2, ?_⟩, rfl⟩
    rwa [← hl.2.2.1]
  obtain ⟨x,hx⟩ : T.Nonempty := hv.image _
  exact (show x ∈ Tᶜ from ht.isClosed_compl.closure_subset (tc.dense_compl ℝ x)) hx

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box
