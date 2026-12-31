module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Tube
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthChron
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCalculus -- internal
import Mathlib.Analysis.Calculus.Deriv.Prod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalFaces -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoSTRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthBarrier -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# No null cut before the short time

Auxiliary local geometry lemma in the Passage formalization:
`Short.not_ch`.

In the inner cylinder, consider all future null rays from a point
in the 0.4-ball. Under `Short` they make it to the short time
without exiting, and their positions distinguish directions
quantitatively (the sky inequality). We prove they're achronal
up to then. It suffices to rule out chronology up to any earlier
positive time, by openness. Here's a direct argument (not developing exponential-map
cut locus theory); the front Jacobian test is not used:

1. In the open slab U of interior points strictly between the
   times, let O, P be the chronological future and the complement
   of the causal future respectively (open by chronology and causal
   closedness). P contains points near other interior points at the starting
   time. The remainder -- boundary points -- are hit by the ray
   family (`GoodSide.chord`). Moreover, the open-time ray image stays
   in U: hitting the rim would disallow continuation.
2. Near any boundary hit, choose timelike v not in the differential
   image. For small positive s, shifting by −sv:
   * takes that point into P by push-up;
   * takes images of nearby parameter values off the ray image uniformly by
     transversality and sky separation. Otherwise, for hits on converging
     parameters shifted onto competing rays, sky implies the parameter
     difference is O(s). So the image secant identity at first
     order would put v in the differential image.
3. Thus the ray image near that parameter avoids O: to get from O
   to P along a shift would require meeting a boundary. The rest is
   connectedness of parameters and of U.

Internal organization: `precut` (abstract connectedness step),
`fly` (endpoint map), `pullback` and `transverse` (secants),
`open_cut` (apply to `runs`, the parameter cylinder).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage

set_option autoImplicit false

open scoped Accelerate FastAdditive

public section
noncomputable section

open Set Filter Topology

open Ray Cyl

-- begin internal

namespace Cut

section topology

variable {E Y : Type*} [TopologicalSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable {D : Set E} {U : Set Y} {F : E → Y} {a : E}

/-- Idea in the application: If `F` ever hits chronological future `O`, it also hits the boundary set
(by connectedness of the slab `U` and the range property from causality).
But a boundary hit is open-stable on parameters: use a transverse shift
into the open complement `P` of the causal future. At positive shift,
nearby shifted images cannot meet the boundary, hence remain in `P` all
the way down to zero (exclusive). -/
private lemma precut {O P : Set Y}
    (connD : IsPreconnected D) (connU : IsPreconnected U) (openU : IsOpen U)
    (cont : ContinuousOn F D) (maps : MapsTo F D U)
    (ho : IsOpen O) (hp : IsOpen P) (disj : Disjoint O P)
    (reach : U \ (O ∪ P) ⊆ F '' D)
    (outside : (U ∩ P).Nonempty)
    (shift : ∀ b ∈ D, F b ∉ O → ∃ v : Y,
      (∀ᶠ s in 𝓝[>] (0 : ℝ), F b - s • v ∈ P) ∧
      (∀ᶠ z in 𝓝[D] b ×ˢ 𝓝[>] (0 : ℝ), F z.1 - z.2 • v ∉ F '' D))
    (ha : a ∈ D) :
    F a ∉ O := by
  intro ao
  have ev (b) (hb : b ∈ D) (n : F b ∉ O) : ∀ᶠ x in 𝓝[D] b, F x ∉ O := by
    obtain ⟨v, yes, no⟩ := shift b hb n
    have lim : Tendsto (fun z => F z.1 - z.2 • v) (𝓝[D] b ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (F b)) := by
      have t : Tendsto Prod.snd (𝓝[D] b ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_snd.mono_right nhdsWithin_le_nhds
      simpa using ((cont b hb).tendsto.comp tendsto_fst).sub
        (t.smul (tendsto_const_nhds (x := v)))
    obtain ⟨N, hN, S, hS, w⟩ := mem_prod_iff.mp
      (no.and (lim.eventually (openU.mem_nhds (maps hb))))
    obtain ⟨δ, dpos, hδ⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (inter_mem hS yes)
    change 0 < δ at dpos
    have last := right_mem_Ioc.mpr dpos
    have lims := (cont b hb).tendsto.sub_const (δ • v)
    filter_upwards [hN, lims.eventually (hp.mem_nhds (hδ last).2)] with x nx px
    intro ox
    let G := fun t : ℝ => F x - t • v
    have og : G 0 ∈ O := by simpa [G]
    have c : Continuous G := continuous_const.sub (continuous_id.smul continuous_const)
    -- Short positive shifts avoid all boundary points. So assuming
    -- G 0 ∈ O we'd have a path from O to P inside O ∪ P.
    have sub : G '' Icc 0 δ ⊆ O ∪ P := by
      rintro _ ⟨t, ⟨lt, up⟩, rfl⟩
      rcases lt.eq_or_lt with rfl | lt
      · exact .inl og
      obtain ⟨k, m⟩ := w (show (x, t) ∈ _ from ⟨nx, (hδ ⟨lt, up⟩).1⟩)
      by_contra e
      exact k (reach ⟨m, e⟩)
    obtain ⟨_, _, m⟩ := (isPreconnected_Icc.image G c.continuousOn) O P ho hp sub
      ⟨_, ⟨_, ⟨le_rfl, dpos.le⟩, rfl⟩, og⟩
      ⟨_, ⟨_, ⟨dpos.le, le_rfl⟩, rfl⟩, px⟩
    exact Set.disjoint_left.mp disj m.1 m.2
  have loc : ∀ x ∈ D, ∀ᶠ y in 𝓝[D] x, F x ∈ O ↔ F y ∈ O := by
    intro x hx
    by_cases m : F x ∈ O
    · exact ((cont x hx).eventually (ho.mem_nhds m)).mono fun _ h => iff_of_true m h
    · exact (ev x hx m).mono fun _ h => iff_of_false m h
  have all {y} (hy : y ∈ D) := connD.induction₂ (fun x y => F x ∈ O ↔ F y ∈ O) loc
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) ha hy
  have cover : U ⊆ O ∪ P := by
    intro y hy
    by_contra n
    obtain ⟨x, hx, rfl⟩ := reach ⟨hy, n⟩
    exact n (.inl ((all hx).mp ao))
  obtain ⟨_, _, m⟩ := connU O P ho hp cover ⟨_, maps ha, ao⟩ outside
  exact Set.disjoint_left.mp disj m.1 m.2

end topology

variable {g : GField} {d : Design} {u : ℝ} {x : X 3}

private def fly (g : GField) (u : ℝ) (x : X 3) (z : ℝ × X 3) : X 4 :=
  event z.1 (flow g 0 u z.1 (x, z.2))

private def runs (d : Design) (u : ℝ) : Set (ℝ × X 3) :=
  Ioo u (u + d.τ) ×ˢ shell 3

private lemma span {t : ℝ} (ht : t ∈ Icc u (u + d.τ)) : |t-u| ≤ d.τ := by
  rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
  exact sub_le_iff_le_add'.mpr ht.2

private lemma fly_time (z : ℝ × X 3) : fly g u x z 0 = z.1 := by
  rw [fly, event, X.cons_zero]

private lemma fly_dist (z w : ℝ × X 3) :
    dist (fly g u x z) (fly g u x w) =
    max (dist z.1 w.1) (dist (flow g 0 u z.1 (x, z.2)).1 (flow g 0 u w.1 (x, w.2)).1) := by
  simp only [fly, event, dist_eq_norm, ← X.cons_sub, X.norm_cons]

section
variable (h : Short g d) (hx : len x ≤ 0.4)
include h hx

private lemma flies {t : ℝ} (ht : t ∈ Icc u (u + d.τ)) {p : X 3} (hp : p ∈ shell 3) :
    Segment g u t (x, p) (tube 1) :=
  (h.good u t (span ht) (x, p) hx hp).1

private lemma regular {a} (ha : a ∈ Icc u (u+d.τ) ×ˢ shell 3) :
    ContDiffAt ℝ 1 (fly g u x) a := by
  have f := (flies h hx ha.1 ha.2).flows.reg
  have pos : ContDiffAt ℝ 1 (fun z : ℝ × X 3 => (flow g 0 u z.1 (x, z.2)).1) a :=
    (f.comp a (contDiffAt_const.prodMk
      (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd)))).fst
  exact (X.consEquiv 3).contDiff.contDiffAt.comp a (contDiffAt_fst.prodMk pos)

private lemma strict {a} (ha : a ∈ runs d u) :
    HasStrictFDerivAt (fly g u x) (fderiv ℝ (fly g u x) a) a :=
  (regular h hx ⟨Ioo_subset_Icc_self ha.1, ha.2⟩).hasStrictFDerivAt (by norm_num)

open Asymptotics

-- Endpoint separation of order O(s) ⇒ parameter separation O(s),
-- near any given parameter; no assumption the other one starts close.

private lemma pullback {a} (ha : a ∈ runs d u) {ι : Type*} {l : Filter ι} {s : ι → ℝ}
    {p q : ι → ℝ × X 3} (ca : Tendsto p l (𝓝 a)) (cs : Tendsto s l (𝓝 0))
    (m : ∀ᶠ i in l, p i ∈ runs d u ∧ q i ∈ runs d u)
    (small : (fun i => fly g u x (p i) - fly g u x (q i)) =O[l] s) :
    (fun i => p i - q i) =O[l] s := by
  let F := fly g u x
  have time : (fun i => (p i).1 - (q i).1) =O[l] s := by
    refine .trans (IsBigO.of_bound' (Eventually.of_forall fun i => ?_)) small
    rw [← dist_eq_norm, ← dist_eq_norm, fly_dist]
    exact le_max_left _ _
  have c₁ := (continuous_fst.tendsto a).comp ca
  have c₂ := (continuous_snd.tendsto a).comp ca
  have cq : Tendsto (fun i => (q i).1) l (𝓝 a.1) := by
    simpa using c₁.sub (time.trans_tendsto cs)
  -- Insert an intermediate point on p's ray at q's time.
  let r i := ((q i).1, (p i).2)
  have cr : Tendsto r l (𝓝 a) := cq.prodMk_nhds c₂
  have off : (fun i => p i - r i) =O[l] s :=
    time.prod_left (IsBigO.of_bound' (Eventually.of_forall fun _ => by simp [r]))
  have df := strict h hx ha
  have dif : (fun i => F (p i) - F (r i)) =O[l] s :=
    (df.isBigO_sub.comp_tendsto (ca.prodMk_nhds cr)).trans off
  have same : (fun i => F (r i) - F (q i)) =O[l] s := by
    simpa [F] using small.sub dif
  refine time.prod_left (.trans ?_ same)
  obtain ⟨δ, hδ, hi⟩ := exists_between (sub_pos.mpr ha.1.1)
  refine IsBigO.of_bound (|d.B| / δ) ?_
  filter_upwards [m, (cq.sub_const u).eventually (le_mem_nhds hi)] with i hm hd
  rw [← dist_eq_norm, ← dist_eq_norm, fly_dist, div_mul_eq_mul_div, le_div_iff₀ hδ,
    mul_comm _ δ]
  apply (mul_le_mul_of_nonneg_right (hd.trans (le_abs_self _)) dist_nonneg).trans
  apply (h.sky u _ (span (Ioo_subset_Icc_self hm.2.1)) x _ _ hx hm.1.2 hm.2.2).trans
  exact mul_le_mul (le_abs_self _) (le_max_right _ _) dist_nonneg (abs_nonneg _)

-- Small transverse shifts avoid the whole image.

private lemma transverse {a} (ha : a ∈ runs d u)
    {v} (hv : v ∉ LinearMap.range (fderiv ℝ (fly g u x) a).toLinearMap) :
    ∀ᶠ z in 𝓝[runs d u] a ×ˢ 𝓝[>] (0 : ℝ),
      fly g u x z.1 - z.2 • v ∉ fly g u x '' runs d u := by
  let F := fly g u x
  refine mem_iff_ultrafilter.mpr fun l hl => ?_
  change ∀ᶠ z in l.toFilter, F z.1 - z.2 • v ∉ F '' runs d u
  by_contra! bad
  let q (z : (ℝ × X 3) × ℝ) :=
    Classical.epsilon fun b => b ∈ runs d u ∧ F b = F z.1 - z.2 • v
  have hit : ∀ᶠ z in l.toFilter, q z ∈ runs d u ∧ F (q z) = F z.1 - z.2 • v :=
    bad.mono fun _ h => Classical.epsilon_spec h
  obtain ⟨cp, mp⟩ := tendsto_nhdsWithin_iff.mp (tendsto_fst.mono_left hl)
  obtain ⟨cs, pos⟩ := tendsto_nhdsWithin_iff.mp (tendsto_snd.mono_left hl)
  -- Shift is hit by competing parameter q. Apply the secant estimate.
  have o := pullback h hx ha cp cs (mp.and (hit.mono fun _ => And.left))
    (IsBigO.of_bound ‖v‖ (hit.mono fun z hz => by
      change ‖F z.1 - F (q z)‖ ≤ ‖v‖ * ‖z.2‖
      rw [hz.2, sub_sub_cancel, norm_smul, mul_comm]))
  have cq : Tendsto q l.toFilter (𝓝 a) := by simpa using cp.sub (o.trans_tendsto cs)
  have der := strict h hx ha
  have rem := (der.isLittleO.comp_tendsto (cp.prodMk_nhds cq)).trans_isBigO o
  have lim := (tendsto_const_nhds (x := v)).sub rem.tendsto_inv_smul_nhds_zero
  rw [sub_zero] at lim
  apply hv
  -- v approximated by differential applied to (parameter difference / shift time).
  refine (LinearMap.range _).closed_of_finiteDimensional.mem_of_tendsto lim ?_
  filter_upwards [hit, pos] with z hz hp
  let D := fderiv ℝ F a
  change v - z.2⁻¹ • (F z.1 - F (q z) - D (z.1 - q z)) ∈ _
  rw [hz.2, sub_sub_cancel, smul_sub, inv_smul_smul₀ (show 0 < z.2 from hp).ne',
    sub_sub_cancel, ← map_smul]
  exact ⟨_, rfl⟩

-- The differential kills the radial direction.

private lemma rank {a} (ha : a ∈ runs d u) :
    ¬ Function.Surjective (fderiv ℝ (fly g u x) a) := by
  let f := fly g u x
  have ta := Ioo_subset_Icc_self ha.1
  have seg := (flies h hx ta ha.2).flows
  let path (r : ℝ) := (a.1, r • a.2)
  have der : HasDerivAt path (0, a.2) 1 := by
    refine (hasDerivAt_const _ a.1).prodMk ?_
    simpa only [one_smul] using (hasDerivAt_id' (1 : ℝ)).smul_const a.2
  have at1 : HasFDerivAt f (fderiv ℝ f a) (path 1) := by
    simpa only [path, one_smul] using (strict h hx ha).hasFDerivAt
  have eq : f ∘ path =ᶠ[𝓝 1] fun _ => f a := by
    filter_upwards [lt_mem_nhds zero_lt_one] with r hr
    change event _ (flow _ _ _ _ (dil r (x, a.2))) = _
    rw [seg.flow_dil hr]
    rfl
  have z := ((at1.comp_hasDerivAt _ der).congr_of_eventuallyEq eq.symm).unique
    (hasDerivAt_const _ _)
  intro surj
  have j := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ f a).toLinearMap) (X.consEquiv 3).toLinearEquiv.finrank_eq).mpr surj
  have zero : ((0, a.2) : ℝ × X 3) = 0 := j (z.trans (map_zero (fderiv ℝ f a)).symm)
  exact ne_zero_of_mem_shell ha.2 (congrArg Prod.snd zero)

end

private def slabOpen (d : Design) (u : ℝ) :=
  interior (tube 1) ∩ ((fun y : X 4 => y 0) ⁻¹' Ioo u (u+d.τ))

private lemma slab_open : IsOpen (slabOpen d u) :=
  isOpen_interior.inter (isOpen_Ioo.preimage (continuous_apply 0))

private lemma slab_conn : IsPreconnected (slabOpen d u) := by
  have c : Convex ℝ ((fun y : X 4 => y 0) ⁻¹' Ioo u (u+d.τ)) :=
    fun _ hx _ hy _ _ a b e => convex_Ioo _ _ hx hy a b e
  exact ((tube_convex 1).interior.inter c).isPreconnected

private lemma source_int (hx : len x ≤ 0.4) : X.cons u x ∈ interior (tube 1) := by
  rw [tube_interior]
  change rad (X.cons u x) < 1
  rw [rad_cons]
  exact hx.trans_lt (by norm_num)

private lemma timelike_outside (R : Submodule ℝ (X 4)) (hne : R ≠ ⊤)
    {G : Mat 4} (o : Temporal G) :
    ∃ v, Timelike G dtCov v ∧ v ∉ R := by
  by_contra! no
  have : (𝓝[{x : ℝ | IsUnit x}] 0).NeBot := by
    rw [show {x : ℝ | IsUnit x} = {0}ᶜ by ext; simp]
    infer_instance
  apply hne
  apply R.eq_top_of_nonempty_interior'
  have freq := (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
    tendsto_id)).eventually o.timelike_dual.eventually
  exact ⟨_, mem_interior_iff_mem_nhds.mpr (freq.mono fun v => no v)⟩

private lemma reaches_closed (r : (spacetime g).Regular 1) (p : X 4) :
    IsClosed {y | (spacetime g).Le p y} := by
  let S := spacetime g
  have h : IsClosed {z : X 4 × X 4 | S.Le z.1 z.2} := by
    have cl := (gh_spacetime r).closed
    exact isClosed_of_closure_subset fun _ hz => cl.2
      ⟨hz, closure_minimal cl.1 ((tube_closed 1).prod (tube_closed 1)) hz⟩
  exact h.preimage (continuous_const.prodMk continuous_id)

private lemma ch_eventually (r : (spacetime g).Regular 1) {p y : X 4}
    (h : Ch g p y) :
    ∀ᶠ z in 𝓝[tube 1] y, Ch g p z := by
  obtain ⟨U, hU, V, hV, k⟩ := h.near (ST.Regular.near r).continuousOn
  filter_upwards [hV] with z hz using k p (mem_of_mem_nhdsWithin h.start hU) z hz

private lemma outside (r : (spacetime g).Regular 1) (hx : len x ≤ 0.4) (hu : u < u+d.τ) :
    ∃ y ∈ slabOpen d u, ¬ (spacetime g).Le (X.cons u x) y := by
  have c : Tendsto (X.cons u) (𝓝[≠] x) (𝓝 (X.cons u x)) :=
    ((X.continuous_cons.tendsto (u, x)).comp
      (tendsto_const_nhds.prodMk_nhds tendsto_id)).mono_left nhdsWithin_le_nhds
  obtain ⟨z, i, ne⟩ := ((c.eventually (isOpen_interior.mem_nhds (source_int hx))).and
    (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  have no : ¬ (spacetime g).Le (X.cons u x) (X.cons u z) := by
    intro le
    have e := strict_spacetime r le (fun h => ne (by simpa using congrArg X.tail h.symm))
    simp at e
  have cv : Tendsto (fun t => X.cons t z) (𝓝[>] u) (𝓝 (X.cons u z)) :=
    ((X.continuous_cons.tendsto (u, z)).comp
      (tendsto_id.prodMk_nhds tendsto_const_nhds)).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, it, n⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hu)).and
    ((cv.eventually (isOpen_interior.mem_nhds i)).and
      (cv.eventually ((reaches_closed r _).isOpen_compl.mem_nhds no)))).exists
  exact ⟨X.cons t z, ⟨it, show X.cons t z 0 ∈ _ from by rwa [X.cons_zero]⟩, n⟩

private lemma past_shift (r : (spacetime g).Regular 1) {y v : X 4}
    (hy : y ∈ interior (tube 1)) (tm : Timelike (g y) dtCov v) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), Ch g (y-s • v) y := by
  let f (t : ℝ) := y + t • v
  have c : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have z : f 0 = y := by simp [f]
  have cv : Tendsto f (𝓝 0) (𝓝 y) := z ▸ c.tendsto 0
  have mem := cv.eventually (mem_interior_iff_mem_nhds.mp hy)
  have gcv := ((ST.Regular.near r).continuousOn y (interior_subset hy)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨cv, mem⟩)
  have ev := (gcv.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds)).eventually
    tm.eventually
  obtain ⟨a, b, ⟨an, bp⟩, near⟩ := mem_nhds_iff_exists_Ioo_subset.mp (mem.and ev)
  filter_upwards [Ioo_mem_nhdsGT (neg_pos.mpr an)] with s hs
  rw [show y-s • v = f (-s) by simp [f, sub_eq_add_neg]]
  suffices Ch g (f (-s)) (f 0) by rwa [z] at this
  have sub := (Icc_subset_Ioo (show a < -s from by simpa using neg_lt_neg hs.2) bp).trans near
  refine Ch.of_curve (v := fun _ => v) r (neg_lt_zero.mpr hs.1)
    (fun _ ht => (sub ht).1) (fun t _ => ?_) (fun _ ht => (sub ht).2)
  exact (show HasDerivAt f v t from by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add y).hasDerivWithinAt

private lemma maps (h : Short g d) (hx : len x ≤ 0.4) (hg : GoodSide 2 .inner g) :
    MapsTo (fly g u x) (runs d u) (slabOpen d u) := by
  have hk : (1 : ℕ∞) ≤ 2 := by norm_num
  have r := hg.regular.of_le hk
  rintro ⟨t, p⟩ ⟨⟨l, r'⟩, hp⟩
  have seg := flies h hx ⟨show u ≤ _ from (l.trans r').le, le_rfl⟩ hp
  let f (t : ℝ) := fly g u x (t, p)
  have le : (spacetime g).Le (f t) (f (u+d.τ)) :=
    (causal_segment r seg).le r'.le (by
      rw [uIcc_of_le (l.trans r').le]
      exact Icc_subset_Icc l.le le_rfl)
  refine ⟨?_, ?_⟩
  · rw [tube_interior]
    refine lt_of_le_of_ne (show rad (f t) ≤ 1 from le.left) ?_
    intro e
    have eq := ((hg.base_inner hk).face (f t) e).minimal r.rev ((ST.rev_le r).mpr le)
    have : f (u+d.τ) 0 = (f t) 0 := by rw [eq]
    unfold f at this
    rw [fly_time, fly_time] at this
    exact r'.ne this.symm
  · change fly g u x (t, p) 0 ∈ Ioo u (u+d.τ)
    rw [fly_time]
    exact ⟨l, r'⟩

private lemma open_cut (h : Short g d) (hx : len x ≤ 0.4) (hg : GoodSide 2 .inner g)
    {a} (ha : a ∈ runs d u) :
    ¬ Ch g (X.cons u x) (fly g u x a) := by
  let S := spacetime g
  let z := X.cons u x
  let O := interior {y | Ch g z y}
  let P := {y | S.Le z y}ᶜ
  have hk : (1 : ℕ∞) ≤ 2 := by norm_num
  have r := hg.regular.of_le hk
  have io {y} (m : y ∈ slabOpen d u) (hy : Ch g z y) : y ∈ O := by
    refine mem_interior_iff_mem_nhds.mpr ?_
    exact (ch_eventually r hy).filter_mono
      (le_inf le_rfl (le_principal_iff.mpr (mem_interior_iff_mem_nhds.mp m.1)))
  intro hit
  refine precut (O := O) (P := P)
    (isPreconnected_Ioo.prod (isPathConnected_shell (by decide : 2 ≤ 3)).isConnected.isPreconnected)
    slab_conn slab_open
    (fun _ hb => (regular h hx ⟨Ioo_subset_Icc_self hb.1, hb.2⟩).continuousAt.continuousWithinAt)
    (maps h hx hg) isOpen_interior (reaches_closed r z).isOpen_compl
    (Set.disjoint_left.mpr fun _ ho hp => hp (Ch.le (interior_subset ho) r)) ?_
    (outside r hx (ha.1.1.trans ha.1.2)) ?_ ha (io (maps h hx hg ha) hit)
  · rintro y ⟨m, no⟩
    have le : S.Le z y := by
      by_contra n
      exact no (.inr n)
    have e : z 0 = u := X.cons_zero _ _
    have ne : z ≠ y := fun h => m.2.1.ne (e.symm.trans (by rw [h]))
    have zi := source_int (u := u) hx
    have yi := m.1
    rw [tube_interior] at zi yi
    obtain ⟨p, hp, _, ey⟩ := hg.chord zi yi ne le (fun c => no (.inl (io m c)))
    rw [X.cons_zero, X.tail_cons] at ey
    exact ⟨(y 0, p), ⟨m.2, hp⟩, ey⟩
  · intro b hb no
    have m := maps h hx hg hb
    let R := LinearMap.range (fderiv ℝ (fly g u x) b).toLinearMap
    have ne : R ≠ ⊤ := fun e => rank h hx hb (LinearMap.range_eq_top.mp e)
    obtain ⟨v, tm, n⟩ := timelike_outside R ne (show Temporal _ from
      r.oriented _ (interior_subset m.1))
    refine ⟨v, ?_,
      transverse h hx hb n⟩
    filter_upwards [past_shift r m.1 tm] with s ch
    exact fun le => no (io m (le_trans_ch hg hk le ch))

end Cut

-- end internal

/-- Short flight is achronal in the cylinder. Uses sky separation. -/
lemma Short.not_ch {g : GField} {d : Design} {u t : ℝ} {z : Phase 3}
    (h : Short g d) (hg : GoodSide 10 .inner g)
    (ht : t ∈ Icc u (u + d.τ)) (hz : len z.1 ≤ 0.4) (hp : freq z = 1) :
    ¬ Ch g (event u z) (event t (flow g 0 u t z)) := /-impl-/ by
  rcases z with ⟨x, p⟩
  intro ch
  change Ch g (X.cons u x) (Cut.fly g u x (t, p)) at ch
  have ut : u < t := by
    simpa only [X.cons_zero, Cut.fly_time] using ch.time
  have span := eventually_mem_set.mpr (Ioo_mem_nhdsLT ut)
  have c := (Cut.regular h (x := x) hz (a := (t, p)) ⟨ht, hp⟩).continuousAt
  have cv : Tendsto (fun s => Cut.fly g u x (s, p)) (𝓝[<] t) (𝓝[tube 1] (Cut.fly g u x (t, p))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(c.tendsto.comp
      (tendsto_id.prodMk_nhds tendsto_const_nhds)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [span] with s hs using
      (Cut.flies h hz ⟨hs.1.le, hs.2.le.trans ht.2⟩ hp).mem
  have r := hg.regular.of_le (by norm_num : (1 : ℕ∞) ≤ 10)
  obtain ⟨s, hs, cut⟩ := (span.and (cv.eventually (Cut.ch_eventually r ch))).exists
  exact Cut.open_cut h hz (hg.of_le (by norm_num)) (a := (s, p))
    ⟨⟨hs.1, hs.2.trans_le ht.2⟩, hp⟩ cut

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage
