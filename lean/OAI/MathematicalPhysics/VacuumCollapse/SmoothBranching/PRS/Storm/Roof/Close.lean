module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardExactShapeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.RoofAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.CanyonIn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabRegUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Roof.Seam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.CliffAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.FloorAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorBall
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Closing up high estimates

How to close a high estimate obtained by differentiating on smooth
fields. The coefficient is allowed to have only the final desired
regularity (one extra order for the principal part), so we mollify
that too. Existence for the unmollified equation at a rough level
lets us avoid a distributional passage to the limit.

* `Quality`: costing (or perturbing) the coefficients. Smooth
  approximation while preserving the qualitative geometry and
  a requested ray growth bound.
* `Gain`: price of the inverse in the shape gauge at a single
  level, on fields with some spare derivatives.
* `Closing`: criterion for `Win` (all the way to the final
  regularity, using `shaped` gauges). Includes some `Gain`
  hypotheses on approximate as well as original coefficients.
  Uses density and compactness plus low-level estimates.
* `Scaffold`: the data for proving `Gain` through a target order.
  Key is `prolong`: close these hypotheses under differentiation,
  including tuning a fresh feedback for the prolonged system.
* Low level: using stabilization to get qualitative solves and
  Morawetz. This starts the estimates for Scaffold.
* Then prolongation and closure give `RoofAPI`.

PRS III.G1, III.I.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Roof

set_option autoImplicit false

@[expose] public section

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open Set Filter Topology WJ Ha Micro Ground Ultra Outward.Exact
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

-- Shortcuts for repeated typeclass searches.

namespace Fast

variable (I : Type) [Fintype I]

@[reducible] scoped instance (priority := 1002) : NormedAddCommGroup (I → ℂ) := by infer_instance
@[reducible] scoped instance (priority := 1002) : NormedSpace ℝ (I → ℂ) := by infer_instance
@[reducible] scoped instance (priority := 1002) : NormedSpace ℂ (I → ℂ) := by infer_instance
scoped instance (priority := 1002) : FiniteDimensional ℝ (I → ℂ) := by infer_instance
scoped instance (priority := 1002) : IsScalarTower ℝ ℂ (I → ℂ) := by infer_instance
@[reducible] scoped instance (priority := 1002) : NormedAddCommGroup (LC I ℝ) := by infer_instance
@[reducible] scoped instance (priority := 1002) : NormedSpace ℝ (LC I ℝ) := by infer_instance
scoped instance (priority := 1002) : FiniteDimensional ℝ (LC I ℝ) := by infer_instance

variable (E F : Type) [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℂ E] [NormedSpace ℂ F]

@[reducible] scoped instance (priority := 1001) : NormedSpace ℂ (I → E) := by infer_instance
@[reducible] scoped instance (priority := 1001) : NormedSpace ℂ (E × F) := by infer_instance

end Fast

open scoped Fast

variable {I : Type} [Fintype I]

section

variable {L : Hy (Ground (LC I ℝ))}
variable {b : Budget} {P r : Hy ℝ} {z : Hy ℂ} {s : ℕ}
section Criteria

variable {d : Hy (Delay I)}

section Shapes
open SmoothBranching.Extensions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {a : Hy ℝ} {u : Hy (Ground E)} {v : Hy (Ground F)}

theorem shapeR_prod (hu : u ≲g[b, shapeR P s] a) (hv : v ≲g[b, shapeR P s] a) :
    (fun t x => (u t x, v t x)) ≲g[b, shapeR P s] a := by
  apply (shapeR_evValid.add (hu.shapeR_clm (.inl _ E F)) (hv.shapeR_clm (.inr _ E F))).congr
  exact .of_forall (by intro; ext <;> simp)

theorem shapeR_pi {w : Hy (Ground (I → E))}
    (hw : ∀ i, (fun t x => w t x i) ≲g[b, shapeR P s] a) :
    w ≲g[b, shapeR P s] a := by
  classical
  apply (shapeR_evValid.sum (t := Finset.univ)
    (z := fun i t x => (Pi.single i (w t x i) : I → E))
    (fun i _ => (hw i).shapeR_clm (.single ℝ (fun _ : I => E) i))).congr
  exact .of_forall (by intro; ext; simp [Pi.single_apply])

theorem shapeR_j1 [FiniteDimensional ℝ E] [ShapeAPI] (h : Purse b P)
    (hu : u ≲g[b, shapeR P (s+1)] a) (hc : Ev (u.Class 1 univ)) :
    u.j1 ≲g[b, shapeR P s] a :=
  shapeR_prod (hu.shapeR_lower (Nat.le_succ s))
    (shapeR_pi (w := fun t x => grad u.uncurry (tx t x)) (h.cost.deriv hu hc))

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
variable [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

theorem shape_prod (hu : u ≲g[b, shape P z s] a) (hv : v ≲g[b, shape P z s] a) :
    (fun t x => (u t x, v t x)) ≲g[b, shape P z s] a := by
  apply (shape_evValid.add (hu.shape_clm (.inl _ E F)) (hv.shape_clm (.inr _ E F))).congr
  exact .of_forall (by intro; ext <;> simp)

theorem shape_pi {w : Hy (Ground (I → E))}
    (hw : ∀ i, (fun t x => w t x i) ≲g[b, shape P z s] a) :
    w ≲g[b, shape P z s] a := by
  classical
  apply (shape_evValid.sum (t := Finset.univ)
    (z := fun i t x => (Pi.single i (w t x i) : I → E))
    (fun i _ => (hw i).shape_clm (.single ℂ (fun _ : I => E) i))).congr
  exact .of_forall (by intro; ext; simp [Pi.single_apply])

variable [FiniteDimensional ℝ E] [ShapeAPI]

theorem shape_j1 (h : Fund b P z) (hu : u ≲g[b, shape P z (s+1)] a)
    (hc : Ev (u.Class 1 univ)) :
    u.j1 ≲g[b, shape P z s] a := by
  exact shape_prod (hu.shape_lower (Nat.le_succ s))
    (shape_pi (w := fun t x => grad u.uncurry (tx t x)) (h.cost.deriv hu hc))

theorem shape_j2 (h : Fund b P z) (hu : u ≲g[b, shape P z (s+2)] a)
    (hc : Ev (u.Class 2 univ)) :
    u.j2 ≲g[b, shape P z s] a := by
  have hc' : Ev (u.Class 1 univ) := hc.mono fun h => h.of_le (by decide)
  refine shape_prod (shape_j1 h (hu.shape_lower (Nat.le_succ _)) hc')
    (shape_pi (w := fun t x => hess u.uncurry (tx t x)) fun i => shape_pi fun j => ?_)
  have hc'' : Ev ((curry (pd j u.uncurry)).Class 1 univ) := hc.mono fun h t ht x => by
    rw [uncurry_curry]
    exact (h t ht x).pd j (by decide)
  simpa only [uncurry_curry] using! h.cost.deriv (h.cost.deriv hu hc' j) hc'' i

end Shapes

section Coeff

/-- Cost of a coefficient perturbation; only the principal part needs an
extra order. -/
structure Quality (b : Budget) (P : Hy ℝ) (s : ℕ)
    (L : Hy (Ground (LC I ℝ))) (a : Hy ℝ) : Prop where
  field : L ≲g[b, shapeR P (s - 1)] a
  top : topA L ≲g[b, shapeR P s] a

variable {M : Hy (Ground (LC I ℝ))} {a a' : Hy ℝ}

theorem Quality.trans (h : Quality b P s L a) (ha : a ≲[b] a') :
    Quality b P s L a' :=
  ⟨h.field.trans ha, h.top.trans ha⟩

theorem Quality.close (h : Quality b P s L a) (hm : Quality b P s (M - L) a) :
    Quality b P s M a := by
  have ht : topA M - topA L ≲g[b, shapeR P s] a := hm.top
  exact ⟨by simpa using shapeR_evValid.add hm.field h.field,
    by simpa using shapeR_evValid.add ht h.top⟩

private def fold : Mat 4 4 →L[ℝ] Mat 4 4 :=
  LinearMap.toContinuousLinearMap {
    toFun X := Matrix.of fun i j =>
      if i = 0 ∧ j = 0 then 0 else X (min i j) (max i j)
    map_add' _ _ := by ext; simp; split <;> simp
    map_smul' _ _ := by ext; simp
  }

private theorem fold_val (X : Mat 4 4) (i j) :
    fold X i j = if i = 0 ∧ j = 0 then 0 else X (min i j) (max i j) := rfl

private theorem fold_sym (X : Mat 4 4) : (fold X).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, fold_val]
  simp only [min_comm, max_comm, and_comm]

/-- Stabilize a perturbation so as to stay in the normalized affine
subspace. -/
private theorem fold_fix {X Y : Mat 4 4} (hx : GoodA X) (hy : GoodA Y) :
    fold (X - Y) = X - Y := by
  ext i j
  rw [fold_val]
  split
  · rename_i h; obtain ⟨rfl, rfl⟩ := h; simp [hx.2, hy.2]
  · rcases le_total i j with h|h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]
      exact (hx.1.1.sub hy.1.1).apply _ _

variable [ShapeAPI]

private theorem mollify {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {u : Hy (Ground E)} (hp : Ev (0 < P))
    (hs : 3 ≤ s) (hu : Ev ((shapeR P s).mem u)) (ha : Ev (0 < a)) (b : Budget) :
    ∃ v : Hy (Ground E), Ev (ContDiff ℝ ∞ v.uncurry) ∧
      v - u ≲g[b, shapeR P s] a := by
  have h : Ev (∃ v : Ground E, ContDiff ℝ ∞ v.uncurry ∧ shapeR P s (v-u) a) := by
    filter_upwards [hp, hu, ha] with i hp hu ha
    obtain ⟨v, hv, hv'⟩ := (shapeR_rules hp).approx hs hu
    obtain ⟨n, hn⟩ := (hv _ ha).exists
    exact ⟨_, (hv' n).2, hn⟩
  obtain ⟨v, hv⟩ := ev_exists.mp h
  exact ⟨_, hv.mono And.left, .of_ball (hv.mono And.right)⟩

theorem Quality.approx (hp : Ev (0 < P)) (hs : 4 ≤ s) (hq : Quality b P s L 1)
    (hg : Ev (∀ t x, GoodA (L t x).a)) (ha : Ev (0 < a)) :
    ∃ M : Hy (Ground (LC I ℝ)), Ev (ContDiff ℝ ∞ M.uncurry) ∧
      Ev (∀ t x, (M t x).a.IsSymm ∧ (M t x).a 0 0 = -1) ∧ Quality b P s (M - L) a := by
  obtain ⟨A, hA, hA'⟩ := mollify hp (by omega) hq.top.mem ha b
  obtain ⟨B, hB, hB'⟩ := mollify hp (by omega) hq.field.mem ha b
  let O : Hy (Mat 4 4) := (L 0 0).a
  let M : Hy (Ground (LC I ℝ)) := fun t x => (fold (A t x - O) + O, (B t x).2)
  refine ⟨M, ?_, hg.mono (fun hg t x => ?_), ?_⟩
  · exact filter_all _ =>
      ((fold.contDiff.comp ((¡hA).sub contDiff_const)).add contDiff_const).prodMk (¡hB).snd
  · refine ⟨(fold_sym _).add (hg 0 0).1.1, ?_⟩
    change (fold _ + O) 0 0 = _
    simpa [fold_val] using (hg 0 0).2
  · have hm : topA (M - L) ≲g[b, shapeR P s] a := by
      apply (hA'.shapeR_clm fold).congr
      refine hg.mono (fun hg => funext fun t => funext fun x => ?_)
      change fold (A t x - (L t x).a) = fold (A t x - O) + O - (L t x).a
      rw [← sub_add_sub_cancel (A t x) O, map_add, fold_fix (hg 0 0) (hg t x), add_sub_assoc]
    exact ⟨shapeR_prod (hm.shapeR_lower (Nat.sub_le _ 1)) (hB'.shapeR_clm (.snd ..)), hm⟩

section

omit [ShapeAPI]

variable {p ε ε' : ℝ} {l m : Ground (LC I ℝ)}

/-- Topology for propagation geometry: principal part in C¹, lower terms
in C⁰. -/
def NearField (l m : Ground (LC I ℝ)) (ε : ℝ) : Prop :=
  (∀ t x, ‖m t x - l t x‖ ≤ ε) ∧
  (∀ t x, ‖(topA m).j1 t x - (topA l).j1 t x‖ ≤ ε)

theorem NearField.mono (h : NearField l m ε) (he : ε ≤ ε') : NearField l m ε' :=
  ⟨fun t x => (h.1 t x).trans he, fun t x => (h.2 t x).trans he⟩

theorem NearField.aDiff (h : NearField l m ε) (t x) : ‖(m t x).a - (l t x).a‖ ≤ ε :=
  (le_max_left _ _).trans (h.1 t x)

theorem NearField.bDiff (h : NearField l m ε) (t x) : ‖(m t x).b - (l t x).b‖ ≤ ε :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (h.1 t x))

theorem maintain [GeometryAPI] [DecidableEq I] {q j : ℝ}
    (hc : Coast false q p l) (hi : Icicle false q p l j 0) :
    ∃ ε > 0, ∀ {m}, NearField l m ε → m.Per univ → Function.Periodic m p →
      ContDiff ℝ ∞ m.uncurry → (∀ t x, (m t x).a.IsSymm ∧ (m t x).a 0 0 = -1) →
      Coast false q p m ∧ Icicle false q p m j 0 := by
  obtain ⟨a, ap, ha⟩ := GeometryAPI.good_open hc.toSea
  obtain ⟨b, bp, hb⟩ := hc.persist
  obtain ⟨c, cp, h⟩ := GeometryAPI.ice_open hc hi
  refine ⟨_, lt_min (lt_min ap bp) cp, ?_⟩
  intro m hnear hm ht hd hn
  have g t x : GoodA (m t x).a := ha t x _ (hn t x).1 (hn t x).2
    ((hnear.aDiff t x).trans ((min_le_left ..).trans (min_le_left ..)))
  have hs : Sea p m := by
    refine ⟨hc.period, fun _ _ _ => hd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top),
      hm, ht, ?_, g⟩
    exact fun _ _ _ => hd.fst.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  have hc' := hb hs (hnear.mono ((min_le_left ..).trans (min_le_right ..))).aDiff
  have h' := hnear.mono (min_le_right ..)
  exact ⟨hc', h hc' h'.2 h'.bDiff⟩

end

variable {ε : Hy ℝ}

private theorem shapeR_small {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hp : Purse b P) (he : Ev (0 < ε)) (ha : a ≺[b] ε)
    {u : Hy (Ground E)} (hu : u ≲g[b, shapeR P 3] a) :
    Ev (∀ t x, ‖u t x‖ ≤ ε) := by
  obtain ⟨c, hc, hc'⟩ := hp.cost.iso (j := 0) hu le_rfl
  have he' : Ev (c ≤ ε) := by ugrow [he, ha, hc']
  filter_upwards [hp.pos, hc, hu.mem, he'] with i hp hc hm he
  intro t x
  obtain ⟨y, hy, hy'⟩ := ((shapeR_rules hp).turn hm).exists_mem_Ico hp t 0
  rw [zero_add] at hy
  rw [hy']
  exact (Iso_eval hc (Ico_subset_Icc_self hy) x).trans he

private theorem near (hp : Purse b P) (hs : 4 ≤ s)
    (hq : Quality b P s (M-L) a) (hl : Ev ((topA L).Class 1 univ))
    (he : Ev (0 < ε)) (ha : a ≺[b] ε) :
    Ev (NearField L M ε) := by
  have htop : (topA M - topA L) ≲g[b, shapeR P 4] a := hq.top.shapeR_lower hs
  have hc : Ev ((topA M - topA L).Class 1 univ) :=
    filter_all _ => (shapeR_rules ¡(hp.pos)).cd ¡(htop.mem)
  have hg : (topA M - topA L).j1 ≲g[b, shapeR P 3] a :=
    shapeR_j1 hp htop hc
  have hg' : (topA M).j1 - (topA L).j1 ≲g[b, shapeR P 3] a := by
    apply hg.congr
    filter_upwards [hc, hl] with i hc hl
    rw [eq_sub_iff_add_eq]
    have h := funext (fun t => hc.j1_add hl (mem_univ t))
    simpa only [sub_add_cancel] using h.symm
  exact filter_all _ =>
    ⟨¡(shapeR_small hp he ha (hq.field.shapeR_lower (by omega))), ¡(shapeR_small hp he ha hg')⟩

omit [ShapeAPI] in
theorem smaller (b : Budget) (he : Ev (0 < ε)) :
    ∃ δ : Hy ℝ, Ev (0 < δ) ∧ δ ≺[b] ε := by
  obtain ⟨c, hc, h⟩ := b.proper'
  exact ⟨ε / c, by ugrow [he, hc], by ugrow [he, h]⟩

/-- Smooth the coefficients preserving a prescribed ice test. -/
theorem Quality.approximate [GeometryAPI] [DecidableEq I] (hp : Purse b P)
    (hs : 4 ≤ s) (hq : Quality b P s L 1) (hc : Ev (Coast false r P L))
    {j : Hy ℝ} (hi : Ev (Icicle false r P L j 0)) (he : Ev (0 < ε)) :
    ∃ M : Hy (Ground (LC I ℝ)), Ev (ContDiff ℝ ∞ M.uncurry) ∧ Quality b P s M 1 ∧
      Quality b P s (M - L) ε ∧ Ev (NearField L M ε) ∧
      Ev (Coast false r P M ∧ Icicle false r P M j 0) := by
  obtain ⟨c, hc'⟩ := ev_exists.mp (filter_all _ => maintain ¡hc ¡hi)
  let t : Hy ℝ := min (min c ε) 1
  have ht : Ev (0 < t) := filter_all _ => lt_min (lt_min (¡hc').1 ¡he) one_pos
  obtain ⟨δ, hd, hd'⟩ := smaller b ht
  obtain ⟨M, hm, hm', hm''⟩ := hq.approx hp.pos hs (hc.mono fun h => h.good) hd
  have hn := near hp hs hm'' (hc.mono fun h => h.high.of_le (Nat.succ_pos _)) ht hd'
  have ht₀ : Ev (t ≤ ε) := .of_forall ((min_le_left ..).trans (min_le_right ..))
  have ht₁ : Ev (t ≤ 1) := .of_forall (min_le_right ..)
  have ht₂ : Ev (t ≤ c) := .of_forall ((min_le_left ..).trans (min_le_left ..))
  have hq' := hq.close (hm''.trans (by ugrow [ht, ht₁, hd']))
  refine ⟨M, hm, hq', hm''.trans (by ugrow [ht, ht₀, hd']),
    filter_all _ => (¡hn).mono ¡ht₀, ?_⟩
  filter_upwards [hn, ht₂, hp.pos, hq'.field.mem, hm, hm', hc'] with i hn ht₂ hp hq hm hm' hc'
  exact hc'.2 (hn.mono ht₂) ((shapeR_rules hp).per hq) ((shapeR_rules hp).turn hq) hm hm'

end Coeff

section Closure

variable [ShapeAPI]

private theorem closed {p R : ℝ} {ζ : ℂ} {u : Ground (I → ℂ)}
    (hp : 0 < p) (hz : ζ ≠ 0) (ht : Twist p ζ u) (hs : 3 ≤ s)
    (h : ∀ ε > 0, ∃ v, shape p ζ s v R ∧ Iso 0 (Icc 0 p) (u-v) ε) :
    shape p ζ s u R := by
  choose v hv hv' using fun n : ℕ => h (1 / (n+1 : ℝ)) (by positivity)
  change u ∈ {w | shape p ζ s w R}
  suffices hv'' : Tendsto v atTop (𝓝 u) from
    ((shape_rules hp hz).compact hs).isClosed.mem_of_tendsto hv'' (.of_forall hv)
  refine tendsto_pi_nhds.mpr fun t => tendsto_pi_nhds.mpr fun x => ?_
  obtain ⟨m, hm⟩ := existsUnique_sub_zsmul_mem_Ico hp t 0 |>.exists
  let y := t - m*p
  have hy : y ∈ Icc 0 p := by
    apply Ico_subset_Icc_self
    simpa [y, zsmul_eq_mul] using hm
  have hvy : Tendsto (fun n => v n y x) atTop (𝓝 (u y x)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [dist_comm, dist_eq_norm]
    exact Iso_eval (hv' n) hy x
  have hvt n := ((shape_rules hp hz).turn ⟨_, hv n⟩).int hz m y
  rw [show t = y+m*p by dsimp [y]; ring]
  simp only [hvt, ht.int hz, Pi.smul_apply]
  exact hvy.const_smul _

omit [ShapeAPI] in
private theorem by_above {E : Type} [AddCommGroup E] [Module ℝ E]
    {g : Hy (Gauge E)} (hg : EvValid g) {x : Hy E} {a : Hy ℝ}
    (h : ∀ R : Hy ℝ, Ev (0 < R) → a ≺[b] R → Ev (g x R)) :
    x ≲g[b, g] a := by
  obtain ⟨c, hc, hc'⟩ := b.proper'
  have h' := h (c * (1 + |a|)) (by ugrow [hc]) (by ugrow [hc'])
  refine hg.iff.mpr ⟨h'.mono fun h => ⟨_, h⟩, ?_⟩
  by_contra ha
  have hm : Ev (0 ≤ g.norm x) := hg.mono fun hg => hg.norm_nonneg _
  have hp : Ev (0 < g.norm x) := by ugrow [ha, hm]
  have hu := h (g.norm x / 2) (by ugrow [hp]) (by ugrow [ha])
  have : Ev (g.norm x ≤ g.norm x / 2) :=
    filter_all _ => (¡hg).norm_le ¡hu
  obtain ⟨_, h1, h2⟩ := (hp.and this).exists
  linarith

theorem by_density {u : Hy (Ground (I → ℂ))} {a : Hy ℝ} (hs : 3 ≤ s)
    (hb : Fund b P z) (ht : Ev (Twist P z u))
    (h : ∀ A δ : Hy ℝ, Ev (0 < A) → a ≲[b] A → Ev (0 < δ) →
      ∃ v : Hy (Ground (I → ℂ)), v ≲g[b, shape P z s] A ∧
        u - v ≲g[b, Iso 0 (Icc 0 P)] δ) :
    u ≲g[b, shape P z s] a := by
  refine by_above shape_evValid fun R hR ha => ?_
  obtain ⟨t, ht₁, ht₂⟩ := smaller b hR
  have h' : Ev (∀ ε > 0, ∃ v, shape P z s v R ∧ Iso 0 (Icc 0 P) (u-v) ε) := by
    refine ev_forall'.mpr fun ε => ev_imp.mpr fun he => ?_
    obtain ⟨δ, hd, hd'⟩ := smaller b he
    obtain ⟨v, ⟨c, hc, hc'⟩, d, hdv, hdv'⟩ :=
      h (|a| + t) δ (by ugrow [ht₁]) (by ugrow [ht₁]) hd
    have hc'' : Ev (c ≤ R) := by ugrow [hR, ha, ht₂, hc']
    have hd'' : Ev (d ≤ ε) := by ugrow [he, hd', hdv']
    exact filter_all _ => ⟨v, shape_valid.mono ¡hc ¡hc'', Iso_valid.mono ¡hdv ¡hd''⟩
  exact filter_all _ => closed ¡(hb.pos) ¡(hb.ne) ¡ht hs ¡h'

end Closure

/-! ## Closing criterion -/

/-- Regular test fields, wound, supported, basic last differentiability. -/
structure Test (P : Hy ℝ) (z : Hy ℂ) (r : Hy ℝ) (k : ℕ)
    (u : Hy (Ground (I → ℂ))) : Prop where
  cd : Ev (u.Class k univ)
  per : Ev (u.Per univ)
  twist : Ev (Twist P z u)
  ball : Ev (InBall r u)

variable {j : ℕ} {u v : Hy (Ground (I → ℂ))}

theorem Test.lower (h : Test P z r s u) (hj : j ≤ s) : Test P z r j u :=
  { h with cd := h.cd.mono fun h => h.of_le hj }

theorem Test.sub (h : Test P z r s u) (g : Test P z r s v) :
    Test P z r s (u-v) where
  cd := filter_all _ => (¡(h.cd)).sub ¡(g.cd)
  per := filter_all _ => fun t ht x k =>
    congrArg₂ (· - ·) ((¡(h.per)) t ht x k) ((¡(g.per)) t ht x k)
  twist := filter_all _ => (¡(h.twist)).sub ¡(g.twist)
  ball := filter_all _ => (¡(h.ball)).sub ¡(g.ball)

theorem Test.of_mem [ShapeAPI] (h : Fund b P z)
    (hu : Ev ((shaped P z r s).mem u)) (hj : j + 3 ≤ s) :
    Test P z r j u := by
  have hu' := hu.mono fun t => (shaped_mem.mp t).2
  exact ⟨(h.shape_cd hu').mono (fun h => h.of_le (by omega)),
    h.shape_per hu', h.shape_turn hu', hu.mono fun h => (shaped_mem.mp h).1⟩

/-- Single-level high estimate with spare qualitative differentiability. -/
def Gain (b : Budget) (P : Hy ℝ) (z : Hy ℂ) (r : Hy ℝ)
    (L : Hy (Ground (LC I ℝ))) (d : Hy (Delay I)) (j : ℕ) : Prop :=
  ∀ {u : Hy (Ground (I → ℂ))} {a : Hy ℝ}, Test P z r (j+40) u →
    op L d u ≲g[b, shape P z j] a → u ≲g[b, shape P z (j+1)] a

/-- Inputs, at a target regularity `s`, for closing the high estimates.
Synthesizes `Win` at that regularity. -/
structure Closing (b : Budget) (P : Hy ℝ) (z : Hy ℂ) (r : Hy ℝ) (s : ℕ)
    (L : Hy (Ground (LC I ℝ))) (d : Hy (Delay I)) : Prop where
  fund : Fund b P z
  radius : Ev (r ∈ Icc 0.11 0.14)
  high : 100 ≤ s
  solve {f : Hy (Ground (I → ℂ))} : Test P z r 80 f →
    ∃ u : Hy (Ground (I → ℂ)), Test P z r 50 u ∧ Ev (op L d u = f)
  low (j : ℕ) : j ≤ 2 → Gain b P z r L d j
  moll {ε : Hy ℝ} : Ev (0 < ε) → ∃ M : Hy (Ground (LC I ℝ)),
    (M - L ≲g[b, shapeR P 3] ε) ∧
    (∀ j < s, Gain b P z r M d j) ∧
    ∀ {f : Hy (Ground (I → ℂ))}, Test P z r (s+100) f →
      ∃ u : Hy (Ground (I → ℂ)), Test P z r (s+40) u ∧ Ev (op M d u = f)

/-- Bilinear local residual. -/
def ws : LC I ℝ →L[ℝ] Jet2 (I → ℂ) →L[ℝ] (I → ℂ) :=
  (LC.residL I ℂ).comp toComplexL

theorem ws_smul (z : ℂ) (x : LC I ℝ) (y : Jet2 (I → ℂ)) :
    ws x (z • y) = z • ws x y :=
  complex_smul_resid _ _ _

theorem op_sub {u : Ground (I → ℂ)} (h : u.Class 2 univ)
    (l m : Ground (LC I ℝ)) (d : Delay I) :
    op m d u - op l d u = wcC (m-l) u := by
  rw [op_delay, op_delay l, LinearMap.add_apply, LinearMap.add_apply,
    add_sub_add_right_eq_sub, op_off m h, op_off l h]
  funext t x
  change ws (m t x) _ - ws (l t x) _ = ws (m t x - l t x) _
  rw [map_sub]
  rfl

namespace Closing

variable [ShapeAPI] (h : Closing b P z r s L d) {A δ : Hy ℝ}
include h

private theorem force_approx {f : Hy (Ground (I → ℂ))}
    (hf : Ev ((shaped P z r (s-1)).mem f)) (hd : Ev (0 < δ)) (k : ℕ) :
    ∃ g : Hy (Ground (I → ℂ)), Test P z r k g ∧
      g - f ≲g[b, shape P z (s-1)] δ := by
  have hs := h.high
  have hv : Ev (∃ v : Ground (I → ℂ), v.Class k univ ∧
      (shaped P z r (s-1)).mem v ∧ shape P z (s-1) (v-f) δ) := by
    filter_upwards [h.fund.pos, h.fund.ne, h.radius, hf, hd] with i hp hz hr hf hd
    obtain ⟨v, hv, hv'⟩ := shaped_approx hp hz hr (by omega) hf
    obtain ⟨n, hn⟩ := (hv δ hd).exists
    exact ⟨_, (fun _ _ _ => (hv' n).2.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
      (hv' n).1, hn.2⟩
  obtain ⟨g, hg⟩ := ev_exists.mp hv
  have ht : Test P z r 0 g :=
    Test.of_mem h.fund (hg.mono (fun h => h.2.1)) (by omega)
  exact ⟨g, { ht with cd := hg.mono And.left }, .of_ball (hg.mono fun h => h.2.2)⟩

variable [TorBoxAPI]

/-- Compare in low norm at the original regularity. -/
private theorem compare {M : Hy (Ground (LC I ℝ))} {ε : Hy ℝ}
    (hu : Test P z r 50 u) (hv : Test P z r 50 v)
    (hm : M-L ≲g[b, shapeR P 3] ε)
    (he : op M d v - op L d u ≲g[b, shape P z 2] δ)
    (ha : v ≲g[b, shape P z 4] A) (hδ : ε * A ≲[b] δ) :
    u - v ≲g[b, Iso 0 (Icc 0 P)] δ := by
  have hc := (hv.lower (by decide : 2 ≤ 50)).cd
  have hw : wcC (M-L) v ≲g[b, shape P z 2] δ :=
    (hm.shape_bilin (shape_j2 (s := 2) h.fund ha hc) le_rfl (by decide) ws ws_smul).trans hδ
  have he' : op L d (u-v) ≲g[b, shape P z 2] δ := by
    refine (shape_evValid.sub hw he).congr (hc.mono fun hc => ?_)
    rw [map_sub, ← op_sub hc L M d, sub_sub_sub_cancel_left]
  exact h.fund.cost.iso (h.low 2 le_rfl ((hu.sub hv).lower (by decide)) he') le_rfl

/-- Upgrade any rough solution. -/
theorem estimate (hu : Test P z r 50 u)
    (hf : Ev ((shaped P z r (s-1)).mem (op L d u))) (hj : j < s)
    (ha : op L d u ≲g[b, shape P z j] A) :
    u ≲g[b, shaped P z r (j+1)] A := by
  refine GBound.to_shaped ?_ hu.ball
  by_cases hj' : j ≤ 2
  · exact h.low j hj' (hu.lower (by omega)) ha
  have hs := h.high
  refine by_density (by omega) h.fund hu.twist ?_
  intro C δ hC hA hd
  obtain ⟨g, hg, hg'⟩ := h.force_approx hf (δ := min C δ)
    (filter_all _ => lt_min ¡hC ¡hd) (s+100)
  have hp : Ev (0 ≤ min C δ) := filter_all _ => (lt_min ¡hC ¡hd).le
  have hgc := (hg'.shape_lower (t := j) (by omega)).trans_base
    (.of_le hp (.of_forall (min_le_left ..)))
  have hgC : g ≲g[b, shape P z j] C := by
    simpa using shape_evValid.add hgc (ha.trans hA)
  obtain ⟨M, hm, hm', hm''⟩ := h.moll (ε := δ/C) (filter_all _ => div_pos ¡hd ¡hC)
  obtain ⟨v, hv, he⟩ := hm'' hg
  have hvC := hm' j hj (hv.lower (by omega)) (hgC.congr (he.mono Eq.symm))
  refine ⟨v, hvC, h.compare hu (hv.lower (by omega)) hm ?_
    (hvC.shape_lower (by omega)) (by ugrow [hC])⟩
  have hgd := (hg'.shape_lower (t := 2) (by omega)).trans_base
    (.of_le hp (.of_forall (min_le_right ..)))
  exact hgd.congr (he.mono fun he => by rw [he])

theorem solution {f : Hy (Ground (I → ℂ))}
    (hf : Ev ((shaped P z r (s-1)).mem f)) :
    Ev (∃ u, (shaped P z r s).mem u ∧ op L d u = f) := by
  have hs := h.high
  obtain ⟨u, hu, he⟩ := h.solve (Test.of_mem h.fund hf (by omega))
  have hm : Ev ((shaped P z r (s-1)).mem (op L d u)) :=
    filter_all _ => (¡he).symm ▸ ¡hf
  obtain ⟨c, hc⟩ := ev_exists.mp hm
  have hbound := h.estimate hu hm (j := s-1) (by omega) (.of_ball (hc.mono fun t => t.2))
  rw [Nat.sub_add_cancel (by omega)] at hbound
  exact filter_all _ => ⟨_, ¡(hbound.mem), ¡he⟩

theorem win :
    ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (0 < C) ∧ Ev (Win P z r s (op L d) C) := by
  have hs := h.high
  let inputs : Hy (Ground (I → ℂ) × ℕ × ℝ → Prop) := fun y =>
    (shaped P z r s).mem y.1 ∧ (shaped P z r (s-1)).mem (op L d y.1) ∧
      y.2.1 < s ∧ shaped P z r y.2.1 (op L d y.1) y.2.2
  have bound (y : Hy (Ground (I → ℂ) × ℕ × ℝ)) (hy : Ev (inputs y)) :
      y.1 ≲g[b, shaped P z r (y.2.1+1)] y.2.2 := by
    have ht : Ev (y.2.1 ∈ Iio s) := hy.mono fun h => h.2.2.1
    obtain ⟨j, hj⟩ := std_zero_iff.mp (Std.of_mem_finite (.const _) (.of_forall (finite_Iio s)) ht)
    have hj' : j < s := ev_const.mp (filter_all _ => ¡hj ▸ ¡ht)
    have ha : Ev (shape P z j (op L d y.1) y.2.2) :=
      filter_all _ => ¡hj ▸ (¡hy).2.2.2.2
    have hy' := h.estimate
      (Test.of_mem h.fund (hy.mono fun h => h.1) (by omega))
      (hy.mono fun h => h.2.1) hj' (.of_ball ha)
    exact hy'.map (hj.mono fun hj _ h => hj.symm ▸ h)
  obtain ⟨C, hC, hp, hg⟩ := gbound_uniform inputs (fun y => shaped P z r (y.2.1+1))
    (fun y => y.1) (fun y => y.2.2) (.of_forall fun _ _ => shaped_valid) bound
  have ex : Ev (∀ f, (shaped P z r (s-1)).mem f → ∃ u, (shaped P z r s).mem u ∧ op L d u = f) :=
    ev_forall'.mpr fun _ => ev_imp.mpr h.solution
  refine ⟨_, hC, hp, ?_⟩
  filter_upwards [hg, ex] with i hg ex
  refine ⟨ex, fun u hu hf j hj a ha => ?_⟩
  rw [← abs_of_nonneg (shaped_valid.nonneg ha)]
  exact hg (u, j, a) ⟨hu, hf, hj, ha⟩

end Closing

end Criteria

/-! ## Scaffolding -/

section

variable [DecidableEq I]

/-- Inputs for the estimates by prolongation; we don't need *any* Ice for
the actual medium. The orders controlled are ordinary, not hypernatural. -/
structure Scaffold (n : ℕ) (K r P : Hy ℝ)
    (L₀ L : Hy (Ground (LC I ℝ))) (R : Hy (V 4 → ℝ))
    (d₀ d : Hy (FIR I)) (α : Hy ℝ)
    (b : Budget) (z : Hy ℂ) (s : ℕ) : Prop extends Rig n K false r P L₀ L R d₀ d α where
  raw (j : ℕ) : 1 ≤ j → Ev (Icicle false r P L₀ j 0)
  nice (j : ℕ) : Ev (d.Nice P j)
  radius : Ev (Real.exp (α*P) ≤ ‖z‖)
  size : 100 ≤ s
  sub : Budget.subpow n K ≤ b
  upper : ‖z‖ ≲[b] 1
  quality : Quality b P s L 1
  sends : Sends b P d (s-1)

end

variable {n : ℕ} {K α : Hy ℝ} {R : Hy (V 4 → ℝ)}
variable {L₀ : Hy (Ground (LC I ℝ))} {d₀ d : Hy (FIR I)}

section Fund

theorem cost_std (hb : Budget.level n ≤ b) {a : Hy ℝ} (ha : Std n a) : a ≲[b] 1 :=
  b.bound_one.mpr (hb (Budget.ok_level ha))

theorem make_fund (hb : Budget.level n ≤ b) (hp : Std n P) (hp' : Ev (1 ≤ P))
    (hz : Ev (1 ≤ ‖z‖)) (hz' : ‖z‖ ≲[b] 1) :
    Fund b P z where
  pos := hp'.mono (zero_lt_one.trans_le ·)
  upper := cost_std hb hp
  lower := by ugrow [hp']
  ne := hz.mono fun h => norm_pos_iff.mp (zero_lt_one.trans_le h)
  zupper := hz'
  zlower := by ugrow [hz]

theorem period {back : Bool} (h : Harbor n K back r P L₀ L R) :
    Ev (1 ≤ P) := h.raw.mono fun h => h.period

variable [DecidableEq I]

theorem twist_size {back : Bool} (h : Rig n K back r P L₀ L R d₀ d α)
    (hz : Ev (Real.exp (α*P) ≤ ‖z‖)) :
    Ev (1 ≤ ‖z‖) :=
  filter_all _ => (Real.one_le_exp (mul_nonneg (¡(h.nonneg))
    (zero_le_one.trans ¡(period h.harbor)))).trans ¡hz

theorem rig_fund (h : Rig n K false r P L₀ L R d₀ d α)
    (hz : Ev (Real.exp (α*P) ≤ ‖z‖))
    (hb : Budget.subpow n K ≤ b) (hz' : ‖z‖ ≲[b] 1) :
    Fund b P z :=
  make_fund ((canyon_level ..).trans hb) h.harbor.std_P (period h.harbor)
    (twist_size h hz) hz'

theorem Scaffold.fund (h : Scaffold n K r P L₀ L R d₀ d α b z s) : Fund b P z :=
  rig_fund h.toRig h.radius h.sub h.upper

end Fund

end

section Low

section Delay

/-! ## Feedback prices -/

section

variable {j : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Ground E}

theorem profile_class (hu : Profile j u) (T : Set ℝ) : u.Class j T :=
  fun _ _ _ => hu.cd.contDiffAt

theorem ws_budget {B : ℝ} (hu : Profile j u) (hb : ∀ t x, ‖u t x‖ ≤ B)
    (T : Set ℝ) :
    WS 0 0 T u B := by
  have hn := (norm_nonneg _).trans (hb 0 0)
  refine WS_zero_iff.mpr ⟨hn, fun t ht => ?_⟩
  rw [sob_zero]
  exact torBall_of_bound (hu.per t) ((profile_class hu T).space ht).continuous (hb t)

theorem profile_iso_mem (hu : Profile j u) {P : ℝ} (hp : 0 < P) :
    (Iso j (Icc 0 P)).mem u :=
  iso_mem hp (profile_class hu _) fun t _ => hu.per t

end

theorem delay_budget {d : FIR I} {B P r : ℝ} (hd : d.Firm r P)
    (hb : d.Bounded B) :
    (d.toDelay P).Cost 0 (Icc 0 P) B where
  count := hb.count
  sender i _ := ws_budget (hd.nice.profileSender i) (hb.sender i) _
  sensor i _ := ws_budget (hd.nice.profileDelay i) (fun t x =>
    (max_le (hb.sensor i t x) (by simpa [FIR.toDelay] using! hb.nonneg))) _

section

variable {b : Budget} {n : ℕ} {r P : Hy ℝ} {d₀ d : Hy (FIR I)}

theorem wire_budget (hb : Budget.level n ≤ b) (hp : Ev (0 < P)) (h : Wire n r P d₀ d) :
    ∃ B : Hy ℝ, B ≲[b] 1 ∧ Ev (d.Bounded B) := by
  have : Std n d₀.Bounded := by ustd [h.std]
  obtain ⟨C, hs, hc⟩ := this.ev_exists.mp
    (filter_all _ => (¡(h.raw)).nice.bounded ¡hp)
  obtain ⟨ε, he, he'⟩ := h.close
  exact ⟨ε + C, .add (by ugrow [he, hb]) (cost_std hb hs),
    filter_all _ => (¡hc).close ¡he'⟩

theorem sendStd (hp : Std n P) (hp' : Ev (1 ≤ P))
    (hd : Std n d) (hn : ∀ k : ℕ, Ev (d.Nice P k))
    (hb : Budget.level n ≤ b) (j : ℕ) : Sends b P d j := by
  intro i
  rcases ev_or.mp (show Ev (i < d.count ∨ d.count ≤ i) from .of_forall (lt_or_ge _ _))
    with hi | hi
  · have si : Std n i :=
      Std.of_mem_finite (s := Iio d.count) (by ustd [hd]) (.of_forall (finite_Iio _)) hi
    have : Std n (Iso j (Icc 0 P) (d.sender i)) := by ustd [hd, si, hp]
    obtain ⟨C, hs, hc⟩ := this.ev_exists.mp
      (filter_all _ => profile_iso_mem ((¡(hn j)).profileSender i) (one_pos.trans_le ¡hp'))
    exact ⟨C, hc, cost_std hb hs⟩
  · refine ⟨0, ?_, Budget.Bound.const 0⟩
    change Ev (Iso j (Icc 0 P) (d.sender i) 0)
    exact filter_all _ => ((¡(hn j)).zero i ¡hi).2.symm ▸ Iso_valid.zero

end
end Delay

section

structure Mark (P : ℝ) (z : ℂ) (r : ℝ) (j : ℕ) (u : Ground (I → ℂ)) : Prop where
  cd : u.Class j univ
  per : u.Per univ
  twist : Twist P z u
  ball : InBall r u

variable {P : ℝ} {z : ℂ} {r : ℝ} {j k : ℕ} {u v : Ground (I → ℂ)}

theorem Mark.lower (h : Mark P z r j u) (hk : k ≤ j) :
    Mark P z r k u :=
  { h with cd := h.cd.of_le hk }

theorem Mark.add (h : Mark P z r j u) (g : Mark P z r j v) :
    Mark P z r j (u + v) :=
  ⟨h.cd.add g.cd, fun t ht x i => congrArg₂ (· + ·) (h.per t ht x i) (g.per t ht x i),
    h.twist.add g.twist, h.ball.add g.ball⟩

end

theorem test_mark {P : Hy ℝ} {z : Hy ℂ} {r : Hy ℝ} {j : ℕ} {u : Hy (Ground (I → ℂ))} :
    Test P z r j u ↔ Ev (Mark P z r j u) :=
  ⟨fun h => filter_all _ => ⟨¡(h.cd), ¡(h.per), ¡(h.twist), ¡(h.ball)⟩,
    fun h => ⟨h.mono Mark.cd, h.mono Mark.per, h.mono Mark.twist, h.mono Mark.ball⟩⟩

section

variable [FloorAPI] {d : FIR I} {r P B D : ℝ} {j : ℕ} {z : ℂ} {u : Ground (I → ℂ)}

theorem action (hp : 0 < P) (hd : d.Firm r P) (hn : d.Nice P j) (hu : Mark P z r 2 u) :
    Mark P z r j (pairConj (d.toDelay P).actL u) := by
  rw [FloorAPI.pair_act hd.nice_one hp hu.cd]
  have hf := FloorAPI.profile hn hp u
  exact ⟨fun _ _ _ => hf.cd.contDiffAt, fun t _ => hf.per t,
    FloorAPI.twist hn hp hu.twist, FloorAPI.in_ball hd _⟩

theorem fee (hp : 0 < P) (hd : d.Firm r P) (hn : d.Nice P j) (hb : d.Bounded B)
    (hs : ∀ i, Iso j (Icc 0 P) (d.sender i) D) (hu : u.Class 2 univ) :
    Iso j (Icc 0 P) (pairConj (d.toDelay P).actL u)
      ((Fintype.card I * √P * B^2 * D) * dn (cell P) 1 u.uncurry) := by
  rw [FloorAPI.pair_act hd.nice_one hp hu]
  exact FloorAPI.iso hn hp hb hs ((hu.of_le (by decide)).mono (subset_univ _))

theorem enoughPost {L : Ground (LC I ℝ)}
    (hl : Coast false r P L) (hd : d.Firm r P)
    (hn : d.Nice P (j+20)) (hc : L.Class (j+10) univ) :
    ∃ s, (mach L (d.toDelay P)).Post (fshop r) P s ∧ j ≤ s+1 := by
  rcases le_total (j : ℝ) Machine.threshold with hj | hj
  · exact ⟨_, FloorAPI.post hl hd, hj.trans (le_add_of_nonneg_right zero_le_one)⟩
  · exact ⟨_, FloorAPI.post_high hl hd hj (by norm_cast; omega) hc (hn.of_le (by norm_cast; omega)),
      le_add_of_nonneg_right zero_le_one⟩

end

section Act

variable [FloorAPI] [ShapeAPI]
variable {n : ℕ} {r P : Hy ℝ} {d₀ d : Hy (FIR I)}
      {z : Hy ℂ} {b : Budget} {j : ℕ} {a : Hy ℝ} {u : Hy (Ground (I → ℂ))}

theorem act
    (h : Wire n r P d₀ d) (hp : Std n P) (hp' : Ev (1 ≤ P))
    (hb : Budget.level n ≤ b) (hz : Ev (1 ≤ ‖z‖)) (hz' : ‖z‖ ≲[b] 1)
    (hn : ∀ k : ℕ, Ev (d.Nice P k)) (hs : Sends b P d j)
    (hc : Ev (u.Class 2 univ)) (ha : u ≲g[b, shaped P z r 0] a) :
    pairConj (d.toDelay P).actL u ≲g[b, shaped P z r j] a := by
  have hf := make_fund hb hp hp' hz hz'
  have hm := ha.from_shaped.mem
  have hu : Test P z r 2 u := ⟨hc, hf.shape_per hm, hf.shape_turn hm, ha.shaped_ball⟩
  have hv : Test P z r j (pairConj (d.toDelay P).actL u) :=
    test_mark.mpr (filter_all _ => action ¡(hf.pos) ¡(h.firm) ¡(hn j) ¡(test_mark.mp hu))
  have hd := (hf.dn_iff hm).mpr ha.from_shaped
  refine (hf.cost.of_iso ?_ hv.twist hv.per hv.cd).to_shaped hv.ball
  obtain ⟨B, hb₁, hb₂⟩ := wire_budget hb hf.pos h
  obtain ⟨D, hd₁, _, hd₂⟩ := Iso_evValid.uniform_const (fun _ => True) d.sender 1 (fun i _ => hs i)
  refine ⟨_, filter_all _ => fee ¡(hf.pos) ¡(h.firm) ¡(hn j) ¡hb₂ (fun i => (¡hd₂) i trivial) ¡hc, ?_⟩
  exact (((cost_std hb (by ustd [hp])).mul_left (Budget.PowClosed.const 2 hb₁)).mul_left hd₁).mul_left hd

end Act

section
variable {n : ℕ} {b : Budget} {K r P α : Hy ℝ} {back : Bool}
variable {L₀ L : Hy (Ground (LC I ℝ))} {d₀ d : Hy (FIR I)}
variable {R : Hy (V 4 → ℝ)} {z : Hy ℂ} {s : ℕ}

theorem Scaffold.delay [DecidableEq I] [FloorAPI] [ShapeAPI]
    (h : Scaffold n K r P L₀ L R d₀ d α b z s)
    {u : Hy (Ground (I → ℂ))} {a : Hy ℝ} (hu : Test P z r 2 u) (ha : u ≲g[b, shape P z 0] a) :
    pairConj (d.toDelay P).actL u ≲g[b, shape P z (s-1)] a :=
  (act h.wire h.harbor.std_P (period h.harbor)
    ((canyon_level ..).trans h.sub) (twist_size h.toRig h.radius) h.upper
    h.nice h.sends hu.cd (ha.to_shaped hu.ball)).from_shaped

theorem tune [DecidableEq I] [FloorAPI]
    (hb : Budget.level n ≤ b) (hr : Std n r) (hp : Std n P) (hl : Std n L)
    (hc : Ev (Coast false r P L)) (hi : ∀ j : ℕ, 1 ≤ j → Ev (Icicle false r P L j 0)) :
    ∃ d : Hy (FIR I), Wire n r P d d ∧ Ev (freeze false r P L d 0) ∧
      (∀ j : ℕ, Ev (d.Nice P j)) ∧ (∀ j, Sends b P d j) := by
  have : Std n (fun d : FIR I => d.Firm r P ∧ d.Nice P ⊤ ∧ freeze false r P L d 0) := by ustd [hr, hp, hl]
  obtain ⟨d, hd, he⟩ := this.ev_exists.mp (filter_all _ => FloorAPI.tune ¡hc
    (by simpa using ¡(hi 1 le_rfl))
    (by simpa using ¡(hi 32 (by decide)))
    (by simpa using ¡(hi 40 (by decide))))
  have hn (j : ℕ) : Ev (d.Nice P j) := he.mono fun h => h.2.1.of_le le_top
  exact ⟨d, .refl hd (he.mono And.left), he.mono (fun h => h.2.2), hn,
    sendStd hp (hc.mono fun h => h.period) hd hn hb⟩

/-! ## Low-level cycle -/

section

def Outer (back : Bool) (n : ℕ) (K r : Hy ℝ) (R : Hy (V 4 → ℝ)) : Prop :=
  ∀ x : Hy (V 4), Ev (sp x ∉ (shop back r).out) → 1 ≲[Budget.subpow n K] R x

theorem outer_false : Outer false n K r R :=
  fun _ hx => hx.exists.choose_spec (mem_univ _) |>.elim

theorem limit (h : Harbor n K back r P L₀ L R) (ho : Outer back n K r R) :
    ∃ N : Hy ℝ, N ≲[Budget.subpow n K] 1 ∧ Ev (WeightLimit (shop back r) P R N) := by
  obtain ⟨_, B, _, hs, _, hb, _⟩ := h.across.a.frames
  obtain ⟨C, hc, _, hc'⟩ := Budget.uniform _ (fun x => sp x ∉ (shop back r).out) (fun _ => 1) R ho
  refine ⟨max B C, (cost_std (canyon_level ..) hs).max ((Budget.bound_one _).mpr hc), ?_⟩
  filter_upwards [hb, hc', h.weight] with i hb hc' hw
  refine ⟨hw, le_max_of_le_left hb.1.one, fun x _ => le_max_of_le_left (hb.1.bound x),
    fun x _ hx => le_max_of_le_right ?_⟩
  exact (inv_le_iff_one_le_mul₀ (hw.pos x)).mpr (by simpa [abs_of_pos (hw.pos x)] using hc' x hx)

variable [DecidableEq I]
variable (h : Rig n K back r P L₀ L R d₀ d α)
include h
variable [FloorAPI] [ShelterAPI]

theorem post :
    Ev ((mach L (d.toDelay P)).Post (shop back r) P Machine.threshold) :=
  filter_all _ => FloorAPI.post ¡(h.harbor.shelter.coast) ¡(h.wire.firm)

omit [FloorAPI] in
theorem blocks :
    ∃ β G : Hy ℝ, Std n β ∧ Std n G ∧ Ev (β < α) ∧ Ev (0 < G) ∧
      Ev ((mach L (d.toDelay P)).Grid (shop back r) P 1 univ β G) :=
  (h.harbor.shelter.grid h.wire h.rate h.one h.high h.frozen).2

theorem locked : Ev (Locked (mach L (d.toDelay P)) (shop back r) P α) :=
  let ⟨_, _, _, _, hr, _, hg⟩ := blocks h
  filter_all _ => ⟨¡(post h), _, ¡hr, _, ¡hg⟩

theorem knife [StateAPI] :
    ∃ J : Hy ℝ, Std n J ∧ Ev (Knife I (shop back r) J) := by
  have hs : Std n (Knife I (shop back r)) := by ustd [h.harbor.std_r]
  refine hs.ev_exists.mp ((post h).mono fun hp => ?_)
  obtain ⟨_, hc, hc'⟩ := StateAPI.cut_bound I (shop back r).st 1
  exact ⟨_, hc.le, hc' hp.ready.shop rfl⟩

variable [CliffAPI]

omit [FloorAPI] [ShelterAPI] in
theorem trace :
    ∃ H : Hy ℝ, Std n H ∧ Ev (CellTrace I P H) := by
  obtain ⟨C, hc, hc'⟩ := CliffAPI.traces (I → ℝ)
  refine ⟨C*√P, by ustd [h.harbor.std_P], (period h.harbor).mono fun hp => ?_⟩
  have g := hc' (one_pos.trans_le hp)
  exact ⟨by positivity, (g _ _).1, fun hu => ((g _ _).2 hu).1⟩

variable [QualAPI] [RunAPI] [StateAPI] [DelayAPI] [ParaPhysAPI]

theorem price_cycle (ho : Outer back n K r R) :
    ∃ C : Hy ℝ, C ≲[Budget.subpow n K] 1 ∧
      Ev (Cycle (mach L (d.toDelay P)) (shop back r) P α R C) := by
  obtain ⟨β, G, sβ, sg, hr, _, hg⟩ := blocks h
  obtain ⟨_, bn, hn⟩ := limit h.harbor ho
  obtain ⟨_, sj, hj⟩ := knife h
  obtain ⟨_, st, ht⟩ := trace h
  obtain ⟨_, bc, _, hc⟩ := h.harbor.shelter.bulk
  obtain ⟨D, _, hd⟩ := DelayAPI.bounds I
  have hb := canyon_level n K
  have hp : Ev (0 < P) := (period h.harbor).mono (one_pos.trans_le ·)
  obtain ⟨_, bb, he⟩ := wire_budget hb hp h.wire
  have sp : Std n (phaseCost P α β G) := by ustd [h.harbor.std_P, h.rate, sβ, sg]
  refine ⟨_, total_bound I (cost_std hb h.harbor.std_P) (cost_std hb sp) bn
    (cost_std hb st) (cost_std hb sj) bc (cost_std hb sg) (.const D) bb, ?_⟩
  exact filter_all _ => cycle_of (¡(post h)).stationary
    (((¡(h.harbor.sea)).smooth.mono (subset_univ _)).of_le (Nat.zero_le _))
    ¡hn ¡ht ¡hj
    (local_full fun u A hu hp => (¡hc) u hu hp A)
    ¡hg ¡hr hd (delay_budget ¡(h.wire.firm) ¡he)

end

end

section

/-! ## Consequences at one chamber -/

variable {r P α C : ℝ} {z : ℂ} {j : ℕ} {L : Ground (LC I ℝ)} {d : FIR I}
variable {u f : Ground (I → ℂ)} {R : V 4 → ℝ}

theorem Mark.run [FloorAPI] (hu : Mark P z r (j+2) u)
    (hl : Sea P L) (hd : d.Firm r P) (hj : j ≤ base) :
    Mark P z r j (op L (d.toDelay P) u) := by
  have hu₂ := hu.lower (by omega : 2 ≤ j+2)
  rw [op_delay, LinearMap.add_apply, op_off _ hu₂.cd]
  exact Mark.add
    ⟨Class_wcC (hl.smooth.of_le hj) hu.cd, per_wcC hl.per hu.per,
      hu.twist.wcC hl.time, hu.ball.wcC L⟩
    (action (one_pos.trans_le hl.period) hd (hd.nice.of_le (by exact_mod_cast hj)) hu₂)

variable [QualAPI]

theorem Cycle.forward [FloorAPI]
    (h : Cycle (mach L (d.toDelay P)) (fshop r) P α R C)
    (hl : Sea P L) (hd : d.Firm r P) (hz : Real.exp (α*P) ≤ ‖z‖)
    (hu : Mark P z r 32 u) (hf : f.Class 32 univ) (he : op L (d.toDelay P) u = f) :
    zn (cell P) R u.uncurry ≤ C * dn (cell P) R f.uncurry := by
  subst f
  have m := hu.run (j := 30) hl hd (by decide)
  exact h hz hf m.per m.ball
    (spun_of (one_pos.trans_le hl.period) hu.twist hu.cd hu.per hu.ball m.twist rfl)

variable [DecidableEq I] [RunAPI] [StateAPI] [GridAPI] [StabilityAPI] [He.RenewalAPI]

theorem Cycle.backward
    (h : Cycle (mach L (d.toDelay P)) (bshop r) P α R C)
    (lock : Locked (mach L (d.toDelay P)) (bshop r) P α)
    (hi : Icicle true r P L 32 α) (hz : Real.exp (α*P) ≤ ‖z‖)
    (hf : f.Class 32 univ) (hp : f.Per univ) (ht : Twist P z f) :
    ∃ u : Ground (I → ℂ), u.Class 2 univ ∧ u.Per univ ∧ Twist P z u ∧
      (∀ t, EqOn (op L (d.toDelay P) u t) (f t) (ball r)) ∧
      zn (cell P) R u.uncurry ≤ C * dn (cell P) R f.uncurry := by
  have safe (t) : (bshop r).Safe t (f t) := fun _ hx => hx.elim
  have ne := norm_pos_iff.mp ((Real.exp_pos _).trans_le hz)
  obtain ⟨u, hu⟩ := lock.pick hz hi hf hp ht safe
  obtain ⟨hc, hp', ht', _, he⟩ := hu.outcome lock.post.stationary ne
  exact ⟨u, hc, hp', ht', he, h hz hf hp safe hu⟩

theorem Locked.build [FloorAPI]
    (h : Locked (mach L (d.toDelay P)) (fshop r) P α)
    (hl : Coast false r P L) (hd : d.Firm r P) (hn : d.Nice P (j+20))
    (hz : Real.exp (α*P) ≤ ‖z‖)
    (hj : 50 ≤ j) (high : L.Class (j+10) univ) (hi : Icicle false r P L j α)
    (hf : Mark P z r (j+10) f) :
    ∃ u, Mark P z r (j-10) u ∧ op L (d.toDelay P) u = f := by
  obtain ⟨_, post, hs⟩ := enoughPost hl hd hn high
  have ne := norm_pos_iff.mp ((Real.exp_pos _).trans_le hz)
  have hk : 22 ≤ j := by omega
  have hc := hf.cd.of_le (by omega : j ≤ j+10)
  obtain ⟨u, hu⟩ := h.pick_high hz post hk hs hi hc hf.per hf.twist hf.ball
  obtain ⟨ha, hp, ht, hb, he⟩ := hu.outcome_forward h.post.stationary ne
  have hm : Mark P z r 2 u := ⟨ha, hp, ht, hb⟩
  have hn' : d.Nice P ↑(j+1) := hn.of_le (by norm_cast; omega)
  have hw : (wcC L u).Class (j+1) univ := by
    rw [op_delay, LinearMap.add_apply, op_off L ha, ← eq_sub_iff_add_eq] at he
    rw [he]
    exact (hf.cd.of_le (by omega)).sub (action h.post.stationary.pos hd hn' hm).cd
  have hi' : (20 : ℝ) ≤ j := by exact_mod_cast (by omega : 20 ≤ j)
  have hc' := h.lift hz post hk hs hi hc hf.per hf.twist hf.ball (hu.of_le hi')
    hw (high.of_le (by omega)) hl.per (fun t x => (hl.good t x).2)
  exact ⟨u, { hm with cd := hc'.of_le (by omega) }, he⟩

end

/-! ## Low level API -/

variable {n : ℕ} {b : Budget} {K r P α : Hy ℝ}
variable {L₀ L : Hy (Ground (LC I ℝ))} {d₀ d : Hy (FIR I)}
variable {R : Hy (V 4 → ℝ)} {z : Hy ℂ}
variable {u f : Hy (Ground (I → ℂ))}

section

variable [DecidableEq I]
variable [FloorAPI] [ShelterAPI] [RunAPI] [StateAPI] [QualAPI]

theorem inj (h : Rig n K false r P L₀ L R d₀ d α) :
    Ev (∀ {z : ℂ}, Real.exp (α*P) ≤ ‖z‖ →
      ∀ {u : Ground (I → ℂ)}, u.Class 32 univ → u.Per univ → Twist P z u → InBall r u →
        op L (d.toDelay P) u = 0 → u = 0) :=
  (locked h).mono fun h _ hz => h.inj hz

theorem unique {v : Hy (Ground (I → ℂ))}
    (h : Rig n K false r P L₀ L R d₀ d α) (hz : Ev (Real.exp (α*P) ≤ ‖z‖))
    (hu : Test P z r 32 u) (hv : Test P z r 32 v)
    (he : Ev (op L (d.toDelay P) u = f)) (he' : Ev (op L (d.toDelay P) v = f)) :
    Ev (u = v) := by
  filter_upwards [inj h, test_mark.mp (hu.sub hv), hz, he, he'] with i h m hz he he'
  exact sub_eq_zero.mp (h hz m.cd m.per m.twist m.ball (by rw [map_sub, he, he', sub_self]))

section

variable [GridAPI] [StabilityAPI] [He.RenewalAPI]

theorem lift
    (h : Rig n K false r P L₀ L R d₀ d α) (hn : ∀ j : ℕ, Ev (d.Nice P j))
    (hz : Ev (Real.exp (α*P) ≤ ‖z‖)) {k : ℕ}
    (hk : 50 ≤ k) (hc : Ev (L.Class (k+10) univ)) (hi : Ev (Icicle false r P L k 0))
    (hf : Test P z r (k+10) f) :
    ∃ u : Hy (Ground (I → ℂ)), Test P z r (k-10) u ∧ Ev (op L (d.toDelay P) u = f) := by
  have hn' : Ev (d.Nice P (k+20)) := by simpa using hn (k+20)
  have : Ev (∃ u, Mark P z r (k-10) u ∧ op L (d.toDelay P) u = f) :=
    filter_all _ => (¡(locked h)).build ¡(h.harbor.shelter.coast)
      ¡(h.wire.firm) ¡hn' ¡hz hk ¡hc ((¡hi).mono ¡(h.nonneg)) ¡(test_mark.mp hf)
  obtain ⟨u, hu⟩ := ev_exists.mp this
  exact ⟨u, test_mark.mpr (hu.mono And.left), hu.mono And.right⟩

theorem solve
    (h : Fort n K r P L₀ L R d₀ d α) (hz : Ev (Real.exp (α*P) ≤ ‖z‖))
    (hc : ∀ j : ℕ, Ev (L.Class j univ)) (hf : Player r P z f) :
    ∃ u : Hy (Ground (I → ℂ)), Player r P z u ∧ Ev (op L (d.toDelay P) u = f) := by
  have ex (j : ℕ) : ∃ u : Hy (Ground (I → ℂ)), Test P z r (j+40) u ∧ Ev (op L (d.toDelay P) u = f) :=
    lift (k := j+50) h.toRig h.nice hz (by omega) (hc _) (h.ice _ (by omega))
      ⟨hf.cd _, hf.per, hf.twist, hf.ball⟩
  obtain ⟨u, hu, he⟩ := ex 0
  refine ⟨u, { cd := ?_, per := hu.per, twist := hu.twist, ball := hu.ball }, he⟩
  intro j
  obtain ⟨v, hv, he'⟩ := ex j
  have heq := unique h.toRig hz (hu.lower (by omega)) (hv.lower (by omega)) he he'
  change Ev (u.Class j univ)
  exact filter_all _ => (¡heq).symm ▸ (¡(hv.cd)).of_le (by omega)

end

variable [DelayAPI] [ParaPhysAPI] [CliffAPI]

theorem mor
    (h : Rig n K false r P L₀ L R d₀ d α) (hz : Ev (Real.exp (α*P) ≤ ‖z‖))
    (hu : Test P z r 32 u) (hf : Ev (f.Class 32 univ))
    (he : Ev (op L (d.toDelay P) u = f)) :
    zn (cell P) R u.uncurry ≲[Budget.subpow n K] dn (cell P) R f.uncurry := by
  obtain ⟨C, hc, hy⟩ := price_cycle h outer_false
  have hz' : Ev (zn (cell P) R u.uncurry ≤ C * dn (cell P) R f.uncurry) :=
    filter_all _ => (¡hy).forward ¡(h.harbor.sea) ¡(h.wire.firm) ¡hz ¡(test_mark.mp hu) ¡hf ¡he
  have hn : Ev (0 ≤ zn (cell P) R u.uncurry) := .of_forall (zn_nonneg ..)
  ugrow [hz', hc, hn]

theorem backSolve [GridAPI] [StabilityAPI] [He.RenewalAPI]
    (h : Rig n K true r P L₀ L R d₀ d α) (hz : Ev (Real.exp (α*P) ≤ ‖z‖))
    (ho : Outer true n K r R) (hi : Ev (Icicle true r P L 32 α))
    (hf : Ev (f.Class 32 univ)) (hp : Ev (f.Per univ)) (ht : Ev (Twist P z f)) :
    ∃ u : Hy (Ground (I → ℂ)), Ev (u.Class 2 univ) ∧ Ev (u.Per univ) ∧ Ev (Twist P z u) ∧
      Ev (∀ t, EqOn (op L (d.toDelay P) u t) (f t) (ball r)) ∧
      zn (cell P) R u.uncurry ≲[Budget.subpow n K] dn (cell P) R f.uncurry := by
  obtain ⟨C, hc, hy⟩ := price_cycle h ho
  have : Ev (∃ u : Ground (I → ℂ), u.Class 2 univ ∧ u.Per univ ∧ Twist P z u ∧
      (∀ t, EqOn (op L (d.toDelay P) u t) (f t) (ball r)) ∧
      zn (cell P) R u.uncurry ≤ C * dn (cell P) R f.uncurry) :=
    filter_all _ => (¡hy).backward ¡(locked h) ¡hi ¡hz ¡hf ¡hp ¡ht
  simp only [ev_exists, ev_and] at this
  obtain ⟨u, ha, hp, ht, he, hz'⟩ := this
  have hn : Ev (0 ≤ zn (cell P) R u.uncurry) := .of_forall (zn_nonneg ..)
  exact ⟨u, ha, hp, ht, he, by ugrow [hz', hc, hn]⟩

end

section

/-! ## Starting gain -/

variable [ShapeAPI] {a : Hy ℝ}

theorem shape_trace (h : Fund b P z) (hu : Test P z r 1 u)
    (hd : dn (cell P) 1 (WJ.j1 u.uncurry) ≲[b] a) :
    u ≲g[b, shape P z 1] a := by
  have eq (u : Ground (I → ℂ)) : u.j1.uncurry = WJ.j1 u.uncurry := by
    funext x
    rw [Ground.uncurry_apply, Ground.j1, tx_sp]
    rfl
  have hjet : shapeL2 P 0 u.j1 ≲[b] a := by
    simpa only [shapeL2_zero, eq] using hd
  have hj := h.cost.of_jet hjet (hu.twist.mono Twist.j1) (hu.per.mono per_j1)
    (hu.cd.mono Class.j1)
  exact h.cost.of_deriv (hj.shape_clm (.fst ..)) hu.cd
    (fun i => hj.shape_clm ((ContinuousLinearMap.proj i).comp (.snd ..)))

theorem shape_low (h : Fund b P z) (hu : Test P z r 1 u)
    {c : Hy Shop} {N : Hy ℝ}
    (hn : N ≲[b] 1) (hl : Ev (WeightLimit c P R N))
    (hc : Ev (f.Class 32 univ)) (hf : f ≲g[b, shape P z 0] a)
    (hz : zn (cell P) R u.uncurry ≲[b] dn (cell P) R f.uncurry) :
    u ≲g[b, shape P z 1] a := by
  have hd : Ev (dn (cell P) R f.uncurry ≤ N * dn (cell P) 1 f.uncurry) :=
    filter_all _ => dn_ceiling (¡hl).weight.cont (cell_cont ((¡hc).mono (subset_univ _)))
      (¡hl).one (¡hl).max
  have ha : dn (cell P) R f.uncurry ≲[b] a := by
    have hn' : Ev (0 ≤ dn (cell P) R f.uncurry) := .of_forall (dn_nonneg ..)
    ugrow [hn', hd, hn, (h.dn_iff hf.mem).mpr hf]
  have hj : Ev (dn (cell P) 1 (WJ.j1 u.uncurry) ≤ N^2 * zn (cell P) R u.uncurry) :=
    filter_all _ => lower_zn ((¡(hu.cd)).mono (subset_univ _))
      (¡hl).weight (¡hl).one (¡hl).max
  have hn' : Ev (0 ≤ dn (cell P) 1 (WJ.j1 u.uncurry)) := .of_forall (dn_nonneg ..)
  apply shape_trace h hu
  ugrow [hn', hj, hn, hz.trans ha]

end

variable [FloorAPI] [ShelterAPI] [RunAPI] [StateAPI] [QualAPI] [ShapeAPI]
variable [DelayAPI] [ParaPhysAPI] [CliffAPI]

theorem Scaffold.low [DecidableEq I] {s : ℕ}
    (h : Scaffold n K r P L₀ L R d₀ d α b z s) :
    Gain b P z r L (d.toDelay P) 0 := by
  obtain ⟨_, hn, hl⟩ := limit h.harbor outer_false
  intro u a hu hf
  have hm := test_mark.mp (hu.lower (by decide : 32+2 ≤ _))
  have hc : Ev ((op L (d.toDelay P) u).Class 32 univ) :=
    filter_all _ => ((¡hm).run ¡(h.harbor.sea) ¡(h.wire.firm) (by decide)).cd
  have hz := mor h.toRig h.radius (hu.lower (by decide)) hc (.of_forall rfl)
  exact shape_low h.fund (hu.lower (by decide)) (hn.mono h.sub) hl hc hf (hz.mono h.sub)

end Low

/-! ## Prolongation -/

variable {L : Hy (Ground (LC I ℝ))}
variable {b : Budget} {P r : Hy ℝ} {z : Hy ℂ} {s : ℕ}
variable {n : ℕ} {K α : Hy ℝ} {R : Hy (V 4 → ℝ)}
variable {L₀ : Hy (Ground (LC I ℝ))} {d₀ d : Hy (FIR I)}
variable {j : ℕ} {a m : Hy ℝ} {u : Hy (Ground (I → ℂ))}

theorem Test.rod (hu : Test P z r (j+1) u) :
    Test P z r j (rod u) where
  cd := hu.cd.mono class_rod
  per := hu.per.mono per_rod
  twist := hu.twist.mono Twist.rod
  ball := hu.ball.mono InBall.rod

theorem shape_rod [ShapeAPI] (h : Fund b P z)
    (hu : u ≲g[b, shape P z (j+1)] a) (hc : Ev (u.Class 1 univ)) :
    rod u ≲g[b, shape P z j] a :=
  (shape_j1 h hu hc).shape_clm rodMap

def rodPart (i : Fin 4) : (Fin 4 × I → ℂ) →L[ℂ] (I → ℂ) :=
  LinearMap.toContinuousLinearMap {
    toFun v a := v (i, a)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }

theorem shape_of_rod [ShapeAPI] (h : Fund b P z)
    (hu : u ≲g[b, shape P z j] a) (hc : Ev (u.Class 1 univ))
    (hr : rod u ≲g[b, shape P z j] a) :
    u ≲g[b, shape P z (j+1)] a :=
  h.cost.of_deriv hu hc fun i => hr.shape_clm (rodPart i)

namespace Scaffold

variable [DecidableEq I]
variable (h : Scaffold n K r P L₀ L R d₀ d α b z s)
include h

theorem cd : Ev (L.Class 1 univ) :=
  h.harbor.sea.mono fun h => h.smooth.of_le (by decide)

variable [ShapeAPI]

theorem cd_cost : L.j1 ≲g[b, shapeR P (s-2)] 1 := by
  have hs := h.size
  exact shapeR_j1 h.fund.toPurse (h.quality.field.shapeR_lower (by omega)) h.cd

theorem bolt_quality (hm : m ≲[b] 1) :
    Quality b P s (bolt m L) 1 := by
  have hs := h.size
  have ha : (topA L).j1 ≲g[b, shapeR P (s-1)] 1 :=
    shapeR_j1 h.fund.toPurse (h.quality.top.shapeR_lower (by omega))
      (h.harbor.sea.mono fun h => h.high.of_le (by decide))
  have hx (x : ℝ) : bolt x L ≲g[b, shapeR P (s-1)] 1 :=
    (shapeR_prod h.quality.field ha).shapeR_clm (boltMap x)
  have hd := shapeR_evValid.smul hm (shapeR_evValid.sub (hx 1) (hx 0))
  simp only [mul_one] at hd
  refine ⟨(shapeR_evValid.add (hx 0) hd).congr (.of_forall (bolt_affine m L).symm), ?_⟩
  exact h.quality.top

theorem prolong [FloorAPI] [BoltAPI] [ShelterAPI] :
    ∃ (m : Hy ℝ) (d' : Hy (FIR (Fin 4 × I))),
      Scaffold n K r P (bolt m L₀) (bolt m L) R d' d' 0 b z s := by
  have hr := h.harbor.std_r
  have hp := h.harbor.std_P
  have hl := h.harbor.std_L
  let good : Hy (ℝ → Prop) := fun m => ∀ j α : ℝ,
    Icicle false r P L₀ (j+1) α → Icicle false r P (bolt m L₀) j α
  have sg : Std n good := by unfold good; ustd [hr, hp, hl]
  obtain ⟨m, hm, hg⟩ := sg.ev_exists.mp (h.harbor.raw.mono BoltAPI.ice)
  have hi (j : ℕ) (hj : 1 ≤ j) : Ev (Icicle false r P (bolt m L₀) j 0) := by
    filter_upwards [h.raw (j+1) (by omega), hg] with i hi hg
    exact hg _ _ (by simpa using hi)
  have hb := (canyon_level n K).trans h.sub
  have harbor := h.harbor.shelter.bolt hm
  obtain ⟨d', hw, hf, hn, hs⟩ :=
    tune hb hr hp harbor.std_L harbor.raw hi
  have hz : Ev (Real.exp (0*P) ≤ ‖z‖) := by simpa using twist_size h.toRig h.radius
  refine ⟨m, d', ⟨⟨harbor, hw, .const _, .of_forall le_rfl, hf, ?_, ?_⟩, hi, hn, hz,
    h.size, h.sub, h.upper, h.bolt_quality (cost_std hb hm), hs _⟩⟩
  · simpa using hi 1 le_rfl
  · simpa using hi 32 (by decide)

variable [FloorAPI]

theorem local_iff (hu : Test P z r 2 u) (hj : j < s)
    (ha : u ≲g[b, shape P z 0] a) :
    op L (d.toDelay P) u ≲g[b, shape P z j] a ↔ wcC L u ≲g[b, shape P z j] a := by
  have hd := (h.delay hu ha).shape_lower (t := j) (by omega)
  constructor
  · intro hf
    refine (shape_evValid.sub hf hd).congr (hu.cd.mono fun hu => ?_)
    rw [op_delay, LinearMap.add_apply, add_sub_cancel_right, op_off L hu]
  · intro hf
    refine (shape_evValid.add hf hd).congr (hu.cd.mono fun hu => ?_)
    rw [op_delay, LinearMap.add_apply, op_off L hu]

variable [BoltAPI] [TorBoxAPI]

/-- Estimate the RHS in the prolonged *local* equation, given the lower
estimate already on `u`. -/
theorem prolonged_local (hu : Test P z r 3 u) (hj : j+1 < s)
    (hf : op L (d.toDelay P) u ≲g[b, shape P z (j+1)] a)
    (ha : u ≲g[b, shape P z (j+1)] a) :
    wcC (bolt m L) (rod u) ≲g[b, shape P z j] a := by
  have hs := h.size
  have hc := (hu.lower (by decide : 1 ≤ 3)).cd
  have hw := (h.local_iff (hu.lower (by decide)) hj (ha.shape_lower (Nat.zero_le _))).mp hf
  have hwc : Ev ((wcC L u).Class 1 univ) :=
    filter_all _ => Class_wcC ¡(h.cd) ¡(hu.cd)
  have ht := h.cd_cost.shape_bilin (shape_j1 h.fund ha hc) (by omega) (by omega) spar
    (fun _ _ _ => spar_csmul ..)
  simp only [one_mul] at ht
  apply (shape_evValid.add (shape_rod h.fund hw hwc) ht).congr
  exact filter_all _ => (BoltAPI.wc m ¡(h.cd) ¡(hu.cd)).symm

variable [ShelterAPI]
variable [RunAPI] [StateAPI] [QualAPI] [DelayAPI] [ParaPhysAPI] [CliffAPI]

/-- High prices for sufficiently regular fields. -/
theorem gain (hj : j < s) : Gain b P z r L (d.toDelay P) j := by
  induction j generalizing I α with
  | zero => exact h.low
  | succ j ih =>
    obtain ⟨m, _, g⟩ := h.prolong
    intro u a hu hf
    have hj' : j < s := by omega
    have ha := ih h hj' (hu.lower (by omega)) (hf.shape_lower (Nat.le_succ _))
    have hc := (hu.lower (by omega : 1 ≤ j+1+40)).cd
    have hr := shape_rod h.fund ha hc
    have hp : Test P z r (j+40) (rod u) := hu.rod
    refine shape_of_rod h.fund ha hc (ih g hj' hp ?_)
    exact (g.local_iff (hp.lower (by omega)) hj' (hr.shape_lower (Nat.zero_le _))).mpr
      (h.prolonged_local (hu.lower (by omega)) hj hf ha)

end Scaffold

/-! ## Putting it together -/

theorem NearField.harbor {ε : Hy ℝ} {M : Hy (Ground (LC I ℝ))}
    (h : Harbor n K false r P L₀ L R)
    (he : ε ≺[Budget.subpow n K] 1) (hn : Ev (NearField L M ε)) (hs : Ev (Sea P M)) :
    Harbor n K false r P L₀ M R := by
  refine { h with sea := hs, across := h.across.perturb ?_ ?_ }
  · intro x
    have : Ev (‖M.uncurry x - L.uncurry x‖ ≤ ε) := hn.mono fun h => h.1 ..
    ugrow [this, he]
  · intro x
    have : Ev (‖grad (canyonA M) x - grad (canyonA L) x‖ ≤ ε) := by
      refine hn.mono fun h => ?_
      have i := h.2 (x 0) (sp x)
      unfold Ground.j1 at i
      rw [tx_sp] at i
      exact (le_max_right ..).trans i
    ugrow [this, he]

variable [DecidableEq I]

theorem Scaffold.smooth [ShelterAPI] [GeometryAPI] [ShapeAPI]
    (h : Scaffold n K r P L₀ L R d₀ d α b z s) {ε : Hy ℝ}
    (hi : Ev (Icicle false r P L j 0)) (he : Ev (0 < ε)) :
    ∃ M : Hy (Ground (LC I ℝ)), Ev (ContDiff ℝ ∞ M.uncurry) ∧
      Ev (Icicle false r P M j 0) ∧
      (M - L ≲g[b, shapeR P 3] ε) ∧
      Scaffold n K r P L₀ M R d₀ d α b z s := by
  let δ : Hy ℝ := min ε 1
  have hd : Ev (0 < δ) := he.mono fun h => lt_min h one_pos
  have hd₁ : Ev (δ ≤ ε) := .of_forall (min_le_left ..)
  have hd₂ : Ev (δ ≤ 1) := .of_forall (min_le_right ..)
  obtain ⟨t, ht, ht'⟩ := smaller b hd
  have hs := h.size
  obtain ⟨M, hm, hq, hq', hn, hc⟩ :=
    h.quality.approximate h.fund.toPurse (by omega) h.harbor.shelter.coast hi ht
  have ht₁ : t ≲[b] ε := by ugrow [hd₁, hd, ht']
  have ht₂ : t ≺[Budget.subpow n K] 1 := by ugrow [hd₂, hd, ht', h.sub]
  have hb := NearField.harbor h.harbor ht₂ hn (hc.mono fun h => h.1.toSea)
  exact ⟨M, hm, hc.mono And.right, (hq'.trans ht₁).field.shapeR_lower (by omega),
    { h with harbor := hb, quality := hq }⟩

variable [ShapeAPI] [ShelterAPI] [BoltAPI] [FloorAPI] [TorBoxAPI]
variable [RunAPI] [StateAPI] [QualAPI] [DelayAPI] [ParaPhysAPI] [CliffAPI]

theorem price
    (h : Fort n K r P L₀ L R d₀ d α) (hz : Ev (Real.exp (α*P) ≤ ‖z‖))
    (hb : Budget.subpow n K ≤ b) (hz' : ‖z‖ ≲[b] 1)
    (hc : ∀ j : ℕ, Ev (L.Class j univ)) (hq : ∀ j, L ≲g[b, Iso j (Icc 0 P)] 1)
    (hd : ∀ j, Sends b P d j)
    {f : Hy (Ground (I → ℂ))}
    (hu : Player r P z u) (hf : Player r P z f) (he : Ev (op L (d.toDelay P) u = f))
    (j : ℕ) (ha : f ≲g[b, Iso (j+2) (Icc 0 P)] a) :
    u ≲g[b, Iso j (Icc 0 P)] a := by
  have hp := rig_fund h.toRig hz hb hz'
  have cost (k : ℕ) : L ≲g[b, shapeR P k] 1 := hp.toPurse.cost.of_iso (hq k)
    (h.harbor.sea.mono fun h => h.time) (h.harbor.sea.mono fun h => h.per) (hc k)
  have g : Scaffold n K r P L₀ L R d₀ d α b z (j+100) :=
    ⟨h.toRig, h.raw, h.nice, hz, by omega, hb, hz',
      ⟨cost _, (cost _).shapeR_clm (.fst ..)⟩, hd _⟩
  have hfa := hp.cost.of_iso ha hf.twist hf.per (hf.cd _)
  exact hp.cost.iso
    (g.gain (j := j+2) (by omega) ⟨hu.cd _, hu.per, hu.twist, hu.ball⟩
      (hfa.congr (he.mono Eq.symm))) le_rfl

variable [GridAPI] [StabilityAPI] [He.RenewalAPI]

theorem Scaffold.closing [GeometryAPI] (h : Scaffold n K r P L₀ L R d₀ d α b z s)
    (hi : ∀ k : ℕ, 1 ≤ k → Ev (Icicle false r P L k 0)) :
    Closing b P z r s L (d.toDelay P) where
  fund := h.fund
  radius := h.harbor.raw.mono fun h => h.radius
  high := h.size
  low _ hj := h.gain (lt_of_le_of_lt hj (lt_of_lt_of_le (by decide) h.size))
  solve hf := lift (k := 60) h.toRig h.nice h.radius (by decide)
    (h.harbor.sea.mono fun h => h.smooth.of_le (by decide))
    (hi 60 (by decide)) (hf.lower (by decide))
  moll he := by
    obtain ⟨M, hm, hi, he, g⟩ := h.smooth (hi (s+50) (by omega)) he
    refine ⟨_, he, fun _ => g.gain, ?_⟩
    intro f hf
    rw [show s+40 = s+50-10 by omega]
    exact lift g.toRig g.nice g.radius (by omega)
      (hm.mono fun h _ _ _ => h.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
      hi (hf.lower (by omega))

theorem win [GeometryAPI]
    (h : Fort n K r P L₀ L R d₀ d α) (hz : Ev (Real.exp (α*P) ≤ ‖z‖))
    (hb : Budget.subpow n K ≤ b) (hz' : ‖z‖ ≲[b] 1) (hs : 100 ≤ s)
    (hq : topA L ≲g[b, shapeR P s] 1) (hq' : L ≲g[b, shapeR P (s-1)] 1)
    (hd : Sends b P d (s-1)) :
    ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (0 < C) ∧ Ev (Win P z r s (op L (d.toDelay P)) C) := by
  have g : Scaffold n K r P L₀ L R d₀ d α b z s :=
    ⟨h.toRig, h.raw, h.nice, hz, hs, hb, hz', ⟨hq', hq⟩, hd⟩
  exact (g.closing h.ice).win

theorem roof [GeometryAPI] : RoofAPI where
  inj := inj
  mor h hz hc hp ht hb := mor h hz ⟨hc, hp, ht, hb⟩
  backSolve := backSolve
  solve := solve
  win := win
  price h hz hb hz' hc hq hd := price h hz hb hz' hc hq hd
  act := act
  sendStd := sendStd

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Storm.Roof.roof

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Roof
