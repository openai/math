module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Return.Chart
public import OAI.Analysis.AsymptoticField.Flow.Chart
import OAI.Analysis.AsymptoticField.Flow.Peano
import OAI.Analysis.AsymptoticField.VectorIdentities
import OAI.Analysis.AsymptoticField.Flow.Quantitative
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.MatrixCD

/-!
# Using return paths

After some elementary operations to combine trajectory estimates,
we give two key consequences of a `Rides` estimate:
Jacobian determinant conservation and, given a lower bound on that
determinant's norm, linear stability.
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Return

open Analysis.AsymptoticField TwoRegionControl Set Metric
open scoped FastCol

/-! ## Combining estimates -/

section
variable [Scale] {a b c : 𝓡}
  {I I' : Set 𝓡} {d d' : 𝓡 → Set AsymptoticVector3} {r r' M M' : ℝ}
  {v w F : Wind}

theorem Sound.mono (h : Sound I d r M v) (hI : I' ⊆ I) (hd : ∀ t ∈ I', d' t ⊆ d t)
    (hr : r' ≤ r) (hM : M ≤ M') : Sound I' d' r' M' v where
  ni := h.ni.mono fun _ hx => ⟨hI hx.1, hd _ hx.1 hx.2⟩
  reg t ht := (h.reg _ (hI ht)).mono (hd t ht)
  div t ht _ hx := h.div _ (hI ht) _ (hd t ht hx)
  jet t ht _ hx := ((h.jet _ (hI ht) _ (hd t ht hx)).mono hM).mono_set
    (closedBall_subset_closedBall hr)

theorem Sound.zero (h : 0 ≤ M) : Sound I d r M 0 where
  ni := NearlyInternalOn.const _
  reg _ _ := RegularOn.const _
  div _ _ _ _ := cdiv_const _ _ _
  jet _ _ _ _ := (JetBound.const 0).mono (by simpa using h)

theorem Sound.add (h : Sound I d r M v) (k : Sound I d r M' w) :
    Sound I d r (max M M') (v + w) where
  ni := h.ni.add k.ni
  reg _ ht := (h.reg _ ht).add (k.reg _ ht)
  div _ ht _ hx := by
    exact ((h.jet _ ht _ hx).reg.cdiv_add (k.jet _ ht _ hx).reg).trans
      (by rw [h.div _ ht _ hx, k.div _ ht _ hx, add_zero])
  jet _ ht _ hx := (h.jet _ ht _ hx).add (k.jet _ ht _ hx)

theorem Sound.add_same (h : Sound I d r M v) (k : Sound I d r M w) :
    Sound I d r M (v + w) :=
  max_self M ▸ h.add k

theorem Sound.congr (h : Sound I d r M v)
    (e : ∀ t ∈ I, EqOn (w t) (v t) (d t))
    (ho : ∀ t ∈ I, IsOpen (d t)) : Sound I d r M w where
  ni := h.ni.congr fun _ p => e _ p.1 p.2
  reg _ ht := (h.reg _ ht).congr (e _ ht)
  div _ ht _ hx :=
    (cdiv_congr ((e _ ht).eventuallyEq_of_mem ((ho _ ht).mem_nhds hx))).trans
      (h.div _ ht _ hx)
  jet _ ht _ hx :=
    (h.jet _ ht _ hx).congr ((e _ ht).eventuallyEq_of_mem ((ho _ ht).mem_nhds hx))

/-- Eliminate two adjacent-interval hypotheses. -/
theorem adjacent {P : 𝓡 → Prop} (h : ∀ t ∈ Icc a b, P t) (k : ∀ t ∈ Icc b c, P t) :
    ∀ t ∈ Icc a c, P t :=
  fun t ht => (Icc_subset_Icc_union_Icc ht).elim (h t) (k t)

/-- Joining velocity estimates in the *same* field.
The domains may be moving even in passing from one phase to the next. -/
theorem Sound.join (h : Sound (Icc a b) d r M v) (k : Sound (Icc b c) d r M v) :
    Sound (Icc a c) d r M v where
  ni := NearlyInternalOn.Icc_family h.ni k.ni Icc_subset_Icc_union_Icc
  reg := adjacent h.reg k.reg
  div := adjacent h.div k.div
  jet := adjacent h.jet k.jet

variable {L : Set AsymptoticVector3}

theorem Rides.join (h : Rides (Icc a b) L M v F) (k : Rides (Icc b c) L M v F) :
    Rides (Icc a c) L M v F where
  ni := NearlyInternalOn.Icc_prod_union h.ni k.ni
  reg := adjacent h.reg k.reg
  jet := adjacent h.jet k.jet
  sound := h.sound.join k.sound
  traj _ hx := (h.traj _ hx).Icc_union (k.traj _ hx)

theorem Rides.switch (h : Rides I L M v F) (pos : 0 < M)
    (e : ∀ t ∈ I, EqOn (w t) (v t) (tube L M⁻¹ (F t))) :
    Rides I L M w F where
  ni := h.ni
  reg := h.reg
  jet := h.jet
  sound := h.sound.congr e (fun _ _ => tube_open (by positivity))
  traj _ hx := (h.traj _ hx).congr_field fun _ ht => e _ ht (mem_tube (by positivity) hx)

end

/-!
## Volume and stability from return paths

On label balls, spatial Jacobians of map and velocity are jointly NI
(the latter by looking at velocity at the moving position plus an
independent spatial offset within the tube). Thus the label map
provides a flow chart locally on each label ball. The chart Jacobian
solves the variational equation with constant determinant. When the
latter is not too small the fundamental matrix criterion gives
particle stability; we track the cost quantitatively.
-/

open scoped Matrix Matrix.Norms.Elementwise Topology

variable [Scale]

namespace Rides

variable {I L A v F} (h : Rides I L A v F) (ha : 0 < A)
include h ha

/-- Spatial Jacobian of the velocity at the moving position, jointly NI. -/
theorem ni_vel :
    NearlyInternalOn (fun p => jacobianWithin univ (v p.1) (F p.1 p.2)) (I ×ˢ L) := by
  -- Use joint NI and spatial jets on the fixed offset disk.
  let S := closedBall (0 : AsymptoticVector3) A⁻¹
  let g (p : 𝓡 × AsymptoticVector3) y := v p.1 (F p.1 p.2 + y)
  have m {p} (hp : p ∈ I ×ˢ L) {y} (hy : y ∈ S) : F p.1 p.2 + y ∈ tube L A⁻¹ (F p.1) :=
    ⟨_, hp.2, by simpa [mem_closedBall, dist_eq_norm, S] using hy⟩
  have n : NearlyInternalOn (Function.uncurry g) ((I ×ˢ L) ×ˢ S) :=
    h.sound.ni.comp
      (NearlyInternalOn.id.fst.fst.prod
        ((h.ni.comp NearlyInternalOn.id.fst fun _ h => h.1).add NearlyInternalOn.id.snd))
      (fun _ h => ⟨h.1.1, m h.1 h.2⟩)
  have pos := inv_pos.mpr ha
  have q := NearlyInternalOn.jacobianWithin_cjet (f := g) (A := A) n
    (fun p hp => (h.sound.reg _ hp.1).comp ((RegularOn.const _).add .id) (fun _ => m hp))
    (closedBall_mem_nhds _ pos) (JetThick.cball _ le_rfl)
    (fun p hp _ hy => JetBound.comp_affine _ (.id ..)
      (h.sound.jet p.1 hp.1 _ (m hp hy)) (fun _ h => h))
  refine (q.comp (NearlyInternalOn.id.prod (.const 0))
    (fun _ h => ⟨h, mem_closedBall_self pos.le⟩)).congr (fun p _ => ?_)
  simp only [g, jacobianWithin_comp_add_left, add_zero]

private theorem chartOn {U : Set AsymptoticVector3} (hs : U ⊆ L) {r : ℝ} (hr : 0 < r)
    (pad : ∀ x ∈ U, ball x r ⊆ U) : CFlowChart v F I U := by
  have n := closedBall_mem_nhds (0 : AsymptoticVector3) (lt_min hr (inv_pos.mpr ha))
  have thick : JetThick U (closedBall 0 (min r A⁻¹)) := by
    intro x hx v hv t ht
    exact pad x hx (JetThick.ball x r _ (mem_ball_self hr) v
      ((mem_closedBall_zero_iff.mp hv).trans (min_le_left ..)) t ht)
  have i := prod_mono (Subset.refl I) hs
  have b : CNIDiff F I U :=
    CNIDiff.of_cjet (h.ni.mono i) (fun t ht => (h.reg t ht).mono hs) n thick
      (fun t ht _ hy => (h.jet t ht _ (hs hy)).mono_set
        (closedBall_subset_closedBall (min_le_right ..)))
  have pos := inv_pos.mpr ha
  have diff t ht y (hy : y ∈ U) :=
    (h.sound.jet t ht _ (mem_tube pos.le (hs hy))).reg.diff
  refine ⟨thick.isOpen n, b, ?_, diff, fun y hy => (h.traj y (hs hy)).deriv⟩
  refine ⟨h.sound.ni.comp (NearlyInternalOn.id.fst.prod b.ni)
    (fun _ hp => ⟨hp.1, mem_tube pos.le (hs hp.2)⟩),
    (fun t ht y hy => (diff t ht y hy).comp _ (b.diff t ht y hy)), fun d => ?_⟩
  refine (((h.ni_vel ha).mono i).mulVec (b.ni_d d)).congr (fun p hp => ?_)
  dsimp only
  rw [jacobianWithin_mulVec, dirDerivWithin, fderivWithin_univ]
  exact DFunLike.congr_fun (fderiv_comp _ (diff _ hp.1 _ hp.2) (b.diff _ hp.1 _ hp.2)) d

/-- Germ of flow chart around any interior label. -/
theorem chart {x} (hx : L ∈ nhds x) :
    ∃ U, x ∈ U ∧ U ⊆ L ∧ CFlowChart v F I U := by
  obtain ⟨r, hr, s⟩ := Metric.mem_nhds_iff.mp hx
  exact ⟨_, mem_ball_self hr, s, h.chartOn ha s hr
    (fun _ hy => (IsUltrametricDist.ball_eq_of_mem hy).symm.subset)⟩

theorem whole_chart {r : ℝ} (hr : 0 < r) (pad : ∀ x ∈ L, ball x r ⊆ L) :
    CFlowChart v F I L :=
  h.chartOn ha (Subset.refl L) hr pad

variable (hi : I.OrdConnected) (ho : IsOpen L) {x} (hx : x ∈ L)
include hi ho hx

/-- Jacobian conservation during the ride. -/
theorem det_eq (a) (l : a ∈ I) (b) (r : b ∈ I) :
    (jacobianWithin univ (F a) x).det = (jacobianWithin univ (F b) x).det := by
  obtain ⟨_, hu, _, g⟩ := h.chart ha (ho.mem_nhds hx)
  exact g.det_eq hi hu (fun t ht => h.sound.div t ht _ (mem_tube (inv_pos.mpr ha).le hx)) r l

/-- Linearized stability on any part (forwards or backwards), from a lower
bound on the position Jacobian determinant at start. Stability cost is
just a power of the fee. -/
theorem stable {a b} (l : a ∈ I) (r : b ∈ I) (low : A⁻¹ ≤ ‖(jacobianWithin univ (F a) x).det‖) :
    LinStable (clin v (fun t => F t x)) a b (A ^ 7) := by
  obtain ⟨_, hu, _, g⟩ := h.chart ha (ho.mem_nhds hx)
  let J t := jacobianWithin univ (F t) x
  have sub := hi.uIcc_subset l r
  have pos := inv_pos.mpr ha
  have det t (ht : t ∈ uIcc a b) : A⁻¹ ≤ ‖(J t).det‖ := by
    unfold J
    rwa [h.det_eq ha hi ho hx _ (sub ht) _ l]
  have nb t (ht : t ∈ uIcc a b) : ‖J t‖ ≤ A ^ 2 := by
    simpa [sq] using ((h.jet t (sub ht) x hx).cjac pos (Subset.refl _)).norm
  rw [show A ^ 7 = A ^ 2 * (A * (A ^ 2) ^ 2) by ring]
  -- Use the position Jacobian as fundamental matrix;
  -- bound its inverse by the adjugate formula.
  apply g.linStable hi hu sub
  · refine (((h.ni_vel ha).comp (NearlyInternalOn.id.fst.prod (NearlyInternalOn.const x))
      (fun _ hp => ⟨sub hp.1, hx⟩)).mulVec NearlyInternalOn.id.snd).congr ?_
    intro p _
    simp only [Function.uncurry, clin, jacobianWithin_mulVec, dirDerivWithin, fderivWithin_univ]
  intro t ht
  refine ⟨norm_pos_iff.mp (pos.trans_le (det t ht)), nb t ht, ?_⟩
  exact norm_inv_matrix_bound' ha (det t ht) (nb t ht)

end Rides

/-! ## Determinants at a frame switch -/

/-- Spatial Jacobian determinant conserved along each path.
Used to propagate determinant identities even through switches of velocity. -/
def Preserved (L : Set AsymptoticVector3) (a b : 𝓡) (F : Wind) : Prop :=
  ∀ x ∈ L, ∀ t ∈ Icc a b,
    (jacobianWithin univ (F t) x).det = (jacobianWithin univ (F b) x).det

variable {a b c : 𝓡} {L : Set AsymptoticVector3} {F : Wind}

theorem Rides.preserved {A v} (h : Rides (Icc a b) L A v F)
    (hA : 0 < A) (ho : IsOpen L) : Preserved L a b F :=
  fun _ hx _ ht =>
    h.det_eq hA ordConnected_Icc ho hx _ ht _ (right_mem_Icc.mpr (ht.1.trans ht.2))

theorem Preserved.join (h : Preserved L a b F) (k : Preserved L b c F)
    (bc : b ≤ c) : Preserved L a c F :=
  fun x hx => adjacent (fun _ ht => (h x hx _ ht).trans (k x hx b (left_mem_Icc.mpr bc)))
    (k x hx)

variable [Params]

/-- Carry known determinant backwards through a frame switch; also used on
other intervals ending at a side disk, with translation in the switch. -/
theorem det_pair {u v : 𝓡} {G : Wind}
    (ho : IsOpen L)
    (p : Preserved L a b F) (c : Preserved L u v G) (uv : u ≤ v)
    {z : AsymptoticVector3}
    (join : ∀ x ∈ L, F b x = z + Nscl⁻¹ • G u x)
    (finish : ∀ x ∈ L, G v x = rSide • x) :
    (∀ t ∈ Icc a b, ∀ x ∈ L, (jacobianWithin univ (F t) x).det = (rSide / Nscl) ^ 3) ∧
    (∀ t ∈ Icc u v, ∀ x ∈ L, (jacobianWithin univ (G t) x).det = rSide ^ 3) := by
  have child t (ht : t ∈ Icc u v) x (hx : x ∈ L) :
      (jacobianWithin univ (G t) x).det = rSide ^ 3 := by
    have e : G v =ᶠ[𝓝 x] (fun y => rSide • y) := (ho.eventually_mem hx).mono finish
    rw [c x hx t ht, jacobianWithin_congr e, det_jacobianWithin_scale]
  refine ⟨fun t ht x hx => ?_, child⟩
  have e : F b =ᶠ[𝓝 x] (fun y => z + Nscl⁻¹ • G u y) := (ho.eventually_mem hx).mono join
  rw [p x hx t ht, jacobianWithin_congr e, jacobianWithin_const_add, det_jacobianWithin_smul_left,
    child _ (left_mem_Icc.mpr uv) x hx, ← mul_pow, mul_comm, div_eq_mul_inv]

/-- Determinants in the two frames and in return coordinates. -/
structure Volumes (c : Chart) : Prop where
  parent : ∀ t ∈ parentTimes, ∀ x ∈ coveBall,
    (jacobianWithin univ (c.parent t) x).det = (rSide / Nscl) ^ 3
  child : ∀ t ∈ childTimes, ∀ x ∈ coveBall,
    (jacobianWithin univ (c.child t) x).det = rSide ^ 3
  inverse : ∀ x ∈ coveBall, (jacobianWithin univ c.inverse x).det = (Nscl ^ 3)⁻¹

/-- Propagate the determinant formulas through both frames. Does not
require a single velocity field for the whole interval. -/
theorem Chart.volumes {c : Chart}
    (p : Preserved coveBall tBack 1 c.parent)
    (h : Preserved coveBall 0 tEnter c.child)
    (i : ∀ x ∈ coveBall, c.parent 1 x = Nscl⁻¹ • c.child 0 x)
    (a : ∀ x ∈ coveBall, c.child tEnter x = rSide • x) : Volumes c := by
  obtain ⟨parent, child⟩ := det_pair isOpen_coveBall p h enter_pos.le (z := 0)
    (by simpa only [zero_add] using i) a
  refine ⟨parent, child, fun x hx => ?_⟩
  have nz : rSide ≠ 0 := (cpowN_pos _).ne'
  unfold Chart.inverse toSide
  rw [det_jacobianWithin_smul_left, jacobianWithin_sub_const,
    parent _ back_mem x hx, ← mul_pow, div_eq_mul_inv,
    inv_mul_cancel_left₀ nz, inv_pow]

theorem Diagnoses.volumes {A l v w c} (h : Diagnoses A l v w c) (hA : 0 < A) :
    Volumes c :=
  Chart.volumes (h.parent.preserved hA isOpen_coveBall)
    (h.child.preserved hA isOpen_coveBall) h.issue h.arrival

end HarmonicTransfer.Return

end

end OAI.MathematicalPhysics.NavierStokes
