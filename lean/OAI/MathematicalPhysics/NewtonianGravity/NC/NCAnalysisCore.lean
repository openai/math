module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.Field
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith
import OAI.MathematicalPhysics.NewtonianGravity.Est
import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.NC
open Filter
open scoped Topology

universe u v

variable {α : Type u} {C : Ctx α} {m : Mode}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Coord X]
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Coord Y]
variable {E : α → Type} [∀ a, NormedAddCommGroup (E a)]
  [∀ a, NormedSpace ℝ (E a)] [∀ a, Coord (E a)]
variable {F : α → Type} [∀ a, NormedAddCommGroup (F a)]
  [∀ a, NormedSpace ℝ (F a)] [∀ a, Coord (F a)]

/-- Use stability to upgrade an NC evaluation routine to inputs evaluated in any mode.
Here even a non-uniform modulus with suitable polynomial guards suffices. -/
theorem RunsVOn.eval {f : ∀ a, E a → F a} {s : ∀ a, Set (E a)}
    (hf : RunsVOn .nc C f s)
    {x : ∀ a, E a} (hx : RunsV m C x)
    (h : ∀ k, ∃ j, ∀ᶠ a in C.l, ∀ y, dist (x a) y ≤ C.eps j a →
      y ∈ s a ∧ dist (f a (x a)) (f a y) ≤ C.eps k a) :
    RunsV m C (fun a => f a (x a)) := by
  apply RunsV.of_approx
  intro k
  obtain ⟨j, hj⟩ := h k
  obtain ⟨w, hw, he⟩ := hx j
  refine ⟨fun a => f a (unword _ (w a)), RunsV.supply hw ?_,
    (he.and hj).mono fun _ h => (h.2 _ h.1).2⟩
  exact hf (.more hw.small) (.unword .extra) ((he.and hj).mono fun _ h => (h.2 _ h.1).1)

theorem RunsROn.eval {f : α → X → Y} {s : α → Set X} (hf : RunsROn .nc C f s)
    {x : α → X} (hx : RunsR m C x)
    (h : ∀ k, ∃ j, ∀ᶠ a in C.l, ∀ y, dist (x a) y ≤ C.eps j a →
      y ∈ s a ∧ dist (f a (x a)) (f a y) ≤ C.eps k a) :
    RunsR m C (fun a => f a (x a)) :=
  hf.v.eval hx.v h

/-- NC constants are dense. -/
theorem dense_ncConst (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [Coord X] :
    Dense {x : X | NCConst x} := by
  let e := (Coord.e X).symm
  have hd : DenseRange (Pi.map (fun _ : Fin (Coord.d X) => (Rat.cast : ℚ → ℝ))) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  refine Dense.mono ?_ (e.surjective.denseRange.comp hd e.continuous)
  rintro _ ⟨q, rfl⟩
  intro β C
  exact RunsR.coord_symm (RunsR.pi fun i => RunsR.ratCast (q i))

/-- Test whether the input is near a point, with a gap. -/
theorem RunsR.test_nhds {x : α → X} (hx : RunsR m C x)
    {a : X} {s : Set X} (hs : s ∈ 𝓝 a) :
    ∃ p : α → Prop, Runs m C p ∧
      ∃ t ∈ 𝓝 a, ∀ᶠ b in C.l, (x b ∈ t → p b) ∧ (p b → x b ∈ s) := by
  let e := Coord.e X
  have he : Tendsto e.symm (𝓝 (e a)) (𝓝 a) := by
    simpa only [e.symm_apply_apply] using e.symm.continuous.tendsto (e a)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (he hs)
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (by est [hr] : r/2 < r*5/8)
  have hr' : 0 < r/8 := by positivity
  have ht : {y | dist (e y) (e a) < r/8} ∈ 𝓝 a :=
    e.continuous.tendsto a (Metric.ball_mem_nhds _ hr')
  obtain ⟨c, hc, hca⟩ := (dense_ncConst X).inter_nhds_nonempty ht
  change NCConst c at hc
  change dist (e c) (e a) < r/8 at hca
  have hd : RunsR m C (fun b => dist (e (x b)) (e c)) := by
    simp only [dist_eq_norm, ← map_sub]
    exact (hx.sub hc.runsR).norm_coord
  obtain ⟨p, hp, he⟩ := hd.test (ratCast q) (.const hr')
  refine ⟨p, hp, _, ht, he.mono fun b h => ⟨?_, ?_⟩⟩
  · intro (hb : dist (e (x b)) (e a) < r/8)
    by_contra hn
    est [hb, h.2 hn, hq, hca, dist_triangle_right (e (x b)) (e c) (e a)]
  · intro hp
    have h' : e (x b) ∈ Metric.ball (e a) r := Metric.mem_ball.mpr (by
      est [h.1 hp, hq', hca, dist_triangle (e (x b)) (e c) (e a)])
    exact e.symm_apply_apply (x b) ▸ hsub h'

variable {K : Set X} {x : α → X}

private theorem guards (hx : RunsR m C x) (hK : IsCompact K)
    (ht : Tendsto x C.l (𝓝ˢ K))
    {s : K → Set X} (hs : ∀ z : K, s z ∈ 𝓝 (z : X)) :
    ∃ (t : Finset K) (p : t → α → Prop),
      (∀ z, Runs m C (p z)) ∧ (∀ᶠ a in C.l, ∃ z, p z a) ∧
        ∀ z, Ext (C.on {a | x a ∈ s z.val}) (C.on {a | p z a}) id := by
  choose p hp U hU he using fun z => hx.test_nhds (hs z)
  obtain ⟨t, hcov⟩ := hK.elim_finite_subcover (fun z => interior (U z))
    (fun _ => isOpen_interior)
    (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, mem_interior_iff_mem_nhds.mpr (hU ⟨z, hz⟩)⟩)
  refine ⟨t, fun z => p z, fun z => hp z, ?_, ?_⟩
  · have ht' : ∀ᶠ a in C.l, x a ∈ ⋃ z ∈ t, interior (U z) :=
      ht ((isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_interior).mem_nhdsSet.mpr hcov)
    refine (ht'.and (eventually_all.mpr fun z : t => he z)).mono fun a h => ?_
    obtain ⟨z, hz, hu⟩ := Set.mem_iUnion₂.mp h.1
    exact ⟨⟨z, hz⟩, (h.2 ⟨z, hz⟩).1 (interior_subset hu)⟩
  · exact fun z => (Ext.on C _).of_on
      (C.eventually_on.mpr ((he z).mono fun _ h => h.2))

theorem Runs.of_locally {δ : Type v} [Encode δ] {y : α → δ}
    (hx : RunsR m C x) (hK : IsCompact K) (ht : Tendsto x C.l (𝓝ˢ K))
    (h : ∀ z ∈ K, ∃ s ∈ 𝓝 z, Runs m (C.on {a | x a ∈ s}) y) :
    Runs m C y := by
  choose s hs hy using fun z : K => h z z.property
  obtain ⟨t, p, hp, hc, he⟩ := guards hx hK ht hs
  exact Runs.cover hp hc fun z => (hy z).lift (he z)

/-- Glue finitely many local algorithms near a compact set. -/
theorem RunsV.of_locally {y : ∀ a, E a}
    (hx : RunsR m C x) (hK : IsCompact K) (ht : Tendsto x C.l (𝓝ˢ K))
    (h : ∀ z ∈ K, ∃ s ∈ 𝓝 z, RunsV m (C.on {a | x a ∈ s}) y) :
    RunsV m C y := by
  choose s hs hy using fun z : K => h z z.property
  obtain ⟨t, p, hp, hc, he⟩ := guards hx hK ht hs
  exact RunsV.cover hp hc fun z => (hy z).lift (he z)

theorem RunsR.of_locally {y : α → Y}
    (hx : RunsR m C x) (hK : IsCompact K) (ht : Tendsto x C.l (𝓝ˢ K))
    (h : ∀ z ∈ K, ∃ s ∈ 𝓝 z, RunsR m (C.on {a | x a ∈ s}) y) :
    RunsR m C y :=
  RunsV.of_locally hx hK ht h

variable {f : X → Y}

theorem NCOn.of_locally (hK : IsCompact K)
    (h : ∀ z ∈ K, ∃ s ∈ 𝓝 z, NCOn f s) :
    ∃ s ∈ 𝓝ˢ K, NCOn f s := by
  have := Coord.finiteDimensional X
  have ho : IsOpen {z | ∃ s ∈ 𝓝 z, NCOn f s} := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨s, hs, hf⟩
    exact (eventually_eventually_nhds.mpr hs).mono fun _ hz => ⟨s, hz, hf⟩
  obtain ⟨L, hL, hK, h⟩ := exists_compact_between hK ho h
  refine ⟨L, mem_of_superset (isOpen_interior.mem_nhdsSet.mpr hK) interior_subset, ?_⟩
  intro _ C x hx he
  have ht : Tendsto x C.l (𝓝ˢ L) := fun _ hs =>
    he.mono fun _ ha => subset_of_mem_nhdsSet hs ha
  apply RunsR.of_locally hx hL ht
  intro z hz
  obtain ⟨s, hs, hf⟩ := h hz
  exact ⟨s, hs, hf (hx.on _) C.mem_on⟩

theorem NCAt.nc_compact (hK : IsCompact K) (hf : ∀ z ∈ K, NCAt f z) :
    ∃ s ∈ 𝓝ˢ K, NCOn f s :=
  NCOn.of_locally hK fun z hz => (hf z hz).nc

theorem NCAt.ncOn (hK : IsCompact K) (hf : ∀ z ∈ K, NCAt f z) :
    NCOn f K := by
  obtain ⟨s, hs, hn⟩ := NCAt.nc_compact hK hf
  exact hn.mono (subset_of_mem_nhdsSet hs)

omit [Coord X] [Coord Y] in
private theorem stable {z : X} {s : Set X}
    (ha : AnalyticAt ℝ f z) (hs : s ∈ 𝓝 z) :
    ∃ t ∈ 𝓝 z, ∀ {β : Type u} {C : Ctx β} {x : β → X},
      (∀ᶠ a in C.l, x a ∈ t) →
      ∀ k, ∃ j, ∀ᶠ a in C.l, ∀ y, dist (x a) y ≤ C.eps j a →
        y ∈ s ∧ dist (f (x a)) (f y) ≤ C.eps k a := by
  obtain ⟨L, U, hU, hl⟩ := ha.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hs hU)
  refine ⟨Metric.ball z (r/2), Metric.ball_mem_nhds _ (half_pos hr), ?_⟩
  intro β C x hx k
  obtain ⟨p, hp⟩ := Guarded.const (C := C) (half_pos hr)
  obtain ⟨q, hq⟩ := (Moderate.const (C := C) L).guard k
  refine ⟨max p q, ?_⟩
  filter_upwards [hx, hp, hq] with a hx hp hq
  intro y hy
  have ha := hsub (Metric.mem_ball.mpr ((Metric.mem_ball.mp hx).trans (half_lt_self hr)))
  have hb := hsub (Metric.mem_ball.mpr (show dist y z < r from by
    est [Metric.mem_ball.mp hx, hy, hp, C.eps_anti (le_max_left p q) a,
      dist_triangle_left y z (x a)]))
  exact ⟨hb.1, (hl.dist_le_mul _ ha.2 _ hb.2).trans <| (mul_le_mul_of_nonneg_left
    (hy.trans (C.eps_anti (le_max_right p q) a)) L.coe_nonneg).trans hq⟩

theorem NCAt.runsR_compact (hK : IsCompact K) (hf : ∀ z ∈ K, NCAt f z)
    (hx : RunsR m C x) (ht : Tendsto x C.l (𝓝ˢ K)) :
    RunsR m C (fun a => f (x a)) := by
  apply RunsR.of_locally hx hK ht
  intro z hz
  obtain ⟨s, hs, hn⟩ := (hf z hz).nc
  obtain ⟨t, ht, h⟩ := stable (hf z hz).analyticAt hs
  refine ⟨t, ht, RunsROn.eval (f := fun _ => f) ?_ (hx.on _) (h C.mem_on)⟩
  intro _ _ _ _ _ hy he
  exact hn.runsR hy he

theorem NCAt.runsR {z : X} (hf : NCAt f z)
    (hx : RunsR m C x) (ht : Tendsto x C.l (𝓝 z)) :
    RunsR m C (fun a => f (x a)) := by
  exact NCAt.runsR_compact (K := {z}) isCompact_singleton
    (by rintro y (rfl : y = z); exact hf) hx (by simpa only [nhdsSet_singleton])

/-- Universal context supplying rational vectors at padded sizes. -/
private def padded (l : Filter (ℕ × RWord)) : Ctx (ℕ × RWord) where
  n a := a.1 + (code a.2).size
  l := l
  inp a := code a.2
  small := IsPoly.self.mono (Eventually.of_forall fun _ => Nat.le_add_left _ _)

private theorem pad_eval {z : X}
    (h : ∀ ⦃β : Type⦄ ⦃D : Ctx β⦄ ⦃y : β → X⦄, RunsR .nc D y →
      Tendsto y D.l (𝓝 z) → RunsR .nc D (fun b => f (y b))) :
    ∃ s ∈ 𝓝 z, ∀ ⦃β : Type⦄ ⦃C : Ctx β⦄ ⦃w : β → RWord⦄, Runs .nc C w →
      (∀ᶠ b in C.l, unword X (w b) ∈ s) → RunsR .nc C (fun b => f (unword X (w b))) := by
  let y := fun a : ℕ × RWord => unword X a.2
  let D := padded (comap y (𝓝 z))
  have hw : Runs .nc D Prod.snd := Runs.inp
  obtain ⟨v, hv, ha⟩ := h (.unword hw) tendsto_comap 1

  -- Circuit correctness and the error bound hold together on a whole neighborhood.
  rw [Runs, Computes] at hv
  obtain ⟨F, hF, he⟩ := hv
  obtain ⟨s, hs, e⟩ := (he.and ha)
  let D' := padded (𝓟 (y ⁻¹' s))
  have hv : Runs .nc D' v := by
    rw [Runs, Computes]
    exact ⟨F, hF, eventually_principal.mpr (fun _ hh => (e hh).1)⟩
  refine ⟨s, hs, ?_⟩

  -- Pad to the desired precision.
  intro β C w hw hs k
  let p := fun b => ((C.n b + 2)^k, w b)
  have hp : Tendsto p C.l D'.l := tendsto_principal.mpr hs
  have hn : Runs .nc C (fun b => D'.n (p b)) :=
    ((Runs.n.add (.const 2)).pow (.const k) (.const _)).add hw.encode.size
  refine ⟨_, hv.feed hp ((IsPoly.base k).add hw.small) hn hw.encode, ?_⟩
  refine hs.mono fun b hb => (e (show p b ∈ y ⁻¹' s from hb)).2.trans ?_
  apply inv_anti₀ (C.mag_pos k b)
  apply pow_le_pow_right₀ one_le_two
  rw [pow_one]
  exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

/-- For an analytic germ it suffices to prove computability on converging inputs.
Sketch: apply to the universal context of a supplied rational word near `z`.
Take one precision (say `n+2` bits); we get an algorithm good on a whole neighborhood.
By padding `n` and using Lipschitz control, we can feed in approximations and get
any needed precision on a smaller neighborhood. -/
theorem NCAt.of_runsR {z : X} (ha : AnalyticAt ℝ f z)
    (h : ∀ ⦃β : Type⦄ ⦃D : Ctx β⦄ ⦃y : β → X⦄, RunsR .nc D y →
      Tendsto y D.l (𝓝 z) → RunsR .nc D (fun b => f (y b))) :
    NCAt f z := by
  obtain ⟨s, hs, h⟩ := pad_eval h
  obtain ⟨t, ht, hs⟩ := stable ha hs
  refine ⟨ha, t, ht, ?_⟩
  intro _ C x hx he
  apply RunsR.of_approx
  intro k
  obtain ⟨j, hj⟩ := hs he k
  obtain ⟨w, hw, ha⟩ := hx j
  exact ⟨_, h hw ((hj.and ha).mono fun _ h => (h.1 _ h.2).1),
    (hj.and ha).mono fun _ h => (h.1 _ h.2).2⟩

end OAI.MathematicalPhysics.NewtonianGravity.NC
