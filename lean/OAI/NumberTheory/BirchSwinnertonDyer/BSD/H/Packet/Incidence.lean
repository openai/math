module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Frames
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Sector.Sector
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section
noncomputable section

/-!
A finite distribution of transverse directions. Incidence of any
frequency in the broad slope slab is small. Proof by discretizing the
sphere in dimension three; elementary volume estimate in a thin shell.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet
open scoped RealInnerProductSpace
open Real Module Metric Set MeasureTheory WithLp

namespace Slice

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev D := EuclideanSpace ℝ (Fin 2)
abbrev V := WithLp 2 (ℝ × D)

private lemma coord {u : E} (hu : ‖u‖ = 1) :
    ∃ f : E → ℝ × D, MeasurePreserving f volume (volume.prod volume) ∧
      ∀ x, (f x).1 = ⟪x,u⟫ ∧ ‖x‖^2 = (f x).1^2 + ‖(f x).2‖^2 := by
  have dim : finrank ℝ V = 3 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × D)).finrank_eq]
    simp [D,finrank_prod]
  let g := (((stdOrthonormalBasis ℝ V).reindex (finCongr dim)).repr).symm
  let e : V := toLp 2 (1,0)
  have eq : ‖g u‖ = ‖e‖ := by
    rw [g.norm_map,hu,prod_norm_eq_of_L2]
    simp [e]
  let h := g.trans (ℝ ∙ (g u - e))ᗮ.reflection
  have hu : h u = e := Submodule.reflection_sub eq
  refine ⟨ofLp ∘ h, (volume_preserving_ofLp _ _).comp h.measurePreserving, ?_⟩
  intro x
  refine ⟨?_,?_⟩
  · rw [← h.inner_map_map,hu, prod_inner_apply]
    simp [e]
  · rw [← h.norm_map x,prod_norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs]
    rfl

def shell (η : ℝ) := closedBall (0:E) (1+η) \ ball 0 1

lemma mem {η x} : x ∈ shell η ↔ ‖x‖ ∈ Icc 1 (1+η) := by simp [shell,and_comm]

lemma compact (η) : IsCompact (shell η) := (isCompact_closedBall ..).diff isOpen_ball

lemma shell_volume {η} (h : 0 < η) : η ≤ volume.real (shell η) := by
  rw [shell,measureReal_sdiff (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by linarith))) measurableSet_ball
    (isCompact_closedBall ..).measure_ne_top]
  simp [Measure.real,E,ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 1+η),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ π*4/3)]
  have c : 1 ≤ π*4/3 := by linarith [two_le_pi]
  linear_combination η * c + π * (8/3) * h.le +
    (4 * π) * sq_nonneg η + (π * (4/3)) * pow_nonneg h.le 3

private lemma annulus {a b : ℝ} (h : a ≤ b) :
    ∃ s : Set D, IsCompact s ∧ volume.real s ≤ (b-a)*4 ∧
      ∀ x, ‖x‖^2 ∈ Icc a b → x ∈ s := by
  refine ⟨closedBall 0 (√b) \ ball 0 (√a), (isCompact_closedBall ..).diff isOpen_ball, ?_, ?_⟩
  · rw [measureReal_sdiff (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (sqrt_le_sqrt h))) measurableSet_ball
      (isCompact_closedBall ..).measure_ne_top]
    simp [Measure.real,D,ENNReal.toReal_ofReal (sqrt_nonneg _),sq_sqrt',
      ENNReal.toReal_ofReal pi_pos.le]
    rw [← sub_le_iff_le_add, ← sub_mul]
    apply mul_le_mul _ pi_le_four pi_pos.le (sub_nonneg.mpr h)
    rw [sub_le_iff_le_add]
    exact max_le (by linarith [le_max_left a 0]) (by linarith [le_max_right a 0])
  · intro x hx
    simpa using And.intro (le_sqrt_of_sq_le hx.2) ((sqrt_le_iff).mpr ⟨norm_nonneg _,hx.1⟩)

lemma slice {η} (h : 0 < η) (h1 : η ≤ 1) {a} (ha : |a| ≤ 1)
    {u : E} (hu : ‖u‖ = 1) (s : Set E)
    (sub : ∀ x ∈ s, x ∈ shell η ∧ |⟪x,u⟫ - a| ≤ 3*η) :
    volume.real s ≤ 1000 * η^2 := by
  obtain ⟨f,mp,hf⟩ := coord hu
  let I := Icc (a-3*η) (a+3*η)
  obtain ⟨t,ct,vt,st⟩ := annulus (show 1-a^2-15*η ≤ 1-a^2+18*η by linarith)
  have inc : s ⊆ f ⁻¹' (I ×ˢ t) := by
    intro x hx
    obtain ⟨m,d⟩ := sub x hx
    rw [← (hf x).1] at d
    rw [mem] at m
    have bound : |(f x).1 + a| ≤ 5 := by
      rw [abs_le] at d ha ⊢
      constructor <;> linarith
    have sq : |(f x).1^2 - a^2| ≤ 5 * (3*η) := by
      rw [sq_sub_sq, abs_mul]
      exact mul_le_mul bound d (abs_nonneg _) (by norm_num)
    refine ⟨?_,st _ ?_⟩
    · rw [abs_le] at d
      constructor <;> linarith
    · have sqx : 1 ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ 1+3*η := by
        constructor <;> nlinarith only [m.1,m.2,h,h1]
      constructor <;> linarith only [abs_le.mp sq, sqx, (hf x).2]
  have c : IsCompact (I ×ˢ t) := isCompact_Icc.prod ct
  refine (measureReal_mono inc (by
    rw [mp.measure_preimage c.measurableSet.nullMeasurableSet]
    exact c.measure_ne_top)).trans ?_
  rw [mp.measureReal_preimage c.measurableSet.nullMeasurableSet, measureReal_prod_prod,
    volume_real_Icc_of_le (by linarith)]
  linear_combination 6 * η * vt + 208 * sq_nonneg η

lemma cover {η} (h : 0 < η) :
    ∃ k, ∃ n : Fin k → E, (∀ i, ‖n i‖ = 1) ∧ shell η ⊆ ⋃ i, ball (n i) (2*η) := by
  let f (u : {u : E // ‖u‖ = 1}) := ball u.val (2*η)
  have sub : shell η ⊆ ⋃ u, f u := by
    intro x hx
    obtain ⟨l,r⟩ := mem.mp hx
    have p : 0 < ‖x‖ := by linarith
    let n := ‖x‖⁻¹ • x
    have eq : ‖n‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ p.ne']
    refine mem_iUnion.mpr ⟨⟨n,eq⟩,?_⟩
    change dist x n < 2*η
    have e : (‖x‖-1) • n = x - n := by
      rw [sub_smul,one_smul,smul_inv_smul₀ p.ne']
    rw [dist_eq_norm, ← e,norm_smul,eq,Real.norm_of_nonneg (sub_nonneg.mpr l)]
    linarith
  obtain ⟨t,ct⟩ := (compact η).elim_finite_subcover f (fun _ => isOpen_ball) sub
  let e := Fintype.equivFin t
  refine ⟨_,fun i => (e.symm i).val.val,fun i => (e.symm i).val.prop,?_⟩
  intro x hx
  obtain ⟨u,hu,b⟩ := mem_iUnion₂.mp (ct hx)
  exact mem_iUnion.mpr ⟨e ⟨u,hu⟩, by simpa [f] using b⟩

lemma weights {η} (h : 0 < η) (h1 : η ≤ 1) :
    ∃ k, ∃ n : Fin k → E, ∃ w : Fin k → ℝ, (∀ i, ‖n i‖ = 1) ∧
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ∀ (S : Finset (Fin k)) (u : E), ‖u‖ = 1 →
        (∀ i ∈ S, ∀ j ∈ S, ⟪n i,u⟫ - ⟪n j,u⟫ ≤ η) →
        ∑ i ∈ S, w i ≤ 1000 * η := by
  obtain ⟨k,n,unit,cov⟩ := cover h
  let f i := shell η ∩ ball (n i) (2*η)
  let g := disjointed f
  have gm (i) : MeasurableSet (g i) := by
    have fm (j) : MeasurableSet (f j) := (compact η).measurableSet.inter measurableSet_ball
    unfold g
    rw [disjointed_eq_inter_compl]
    exact (fm i).inter (.iInter fun j => .iInter fun _ => (fm j).compl)
  have sub (i) : g i ⊆ f i := disjointed_le f i
  have fin (i) : volume (g i) ≠ ⊤ := measure_ne_top_of_subset
    ((sub i).trans inter_subset_left) (compact η).measure_ne_top
  have vol := shell_volume h
  have pos := h.trans_le vol
  refine ⟨k,n, fun i => volume.real (g i) / volume.real (shell η), unit, fun _ =>
    div_nonneg measureReal_nonneg pos.le, ?_, ?_⟩
  · rw [← Finset.sum_div, ← measureReal_iUnion_fintype (disjoint_disjointed f) gm fin,
      iUnion_disjointed, ← inter_iUnion, inter_eq_self_of_subset_left cov, div_self pos.ne']
  · intro S u hu narrow
    rcases S.eq_empty_or_nonempty with rfl|⟨j,hj⟩
    · rw [Finset.sum_empty]; positivity
    dsimp only
    rw [← Finset.sum_div, div_le_iff₀ pos, ← measureReal_biUnion_finset
      (fun _ _ _ _ ne => disjoint_disjointed f ne) (fun i _ => gm i) (fun i _ => fin i)]
    have cs (x) : |⟪x,u⟫| ≤ ‖x‖ := by simpa [hu] using abs_real_inner_le_norm x u
    refine (slice h h1 ((cs (n j)).trans_eq (unit j)) hu _ ?_).trans ?_
    · intro x hx
      obtain ⟨i,hi,b⟩ := mem_iUnion₂.mp hx
      obtain ⟨m,l⟩ := sub i b
      rw [mem_ball,dist_eq_norm] at l
      have d := (cs _).trans l.le
      rw [inner_sub_left,abs_le] at d
      exact ⟨m,abs_le.mpr (by
        constructor <;> linarith only [d,narrow i hi j hj,narrow j hj i hi])⟩
    · linear_combination (1000 * η) * vol

end Slice

open scoped Classical in
structure Spread (e : Axis) (η : ℝ) where
  k : ℕ
  n : Fin k → Axis
  perp (i) : ⟪e.val,(n i).val⟫ = 0
  w : Fin k → ℝ
  nn : ∀ i, 0 ≤ w i
  one : ∑ i, w i = 1
  incidence (u : Frame) {t : ℝ} (ht : 1 ≤ t) (q : Plane) :
    (∑ i, if q ∈ (Sector.slab (u.turn e) (u.turn (n i)) t (t+η)).region then w i else 0)
      ≤ 1000 * η

theorem spread (e : Axis) {η : ℝ} (h : 0 < η) (h1 : η ≤ 1) :
    Nonempty (Spread e η) := by
  classical
  obtain ⟨k,n,w,unit,nn,one,spread⟩ := Slice.weights h h1
  have ne : e.val ≠ 0 := norm_ne_zero_iff.mp (by rw [e.prop]; norm_num)
  let P := (ℝ ∙ e.val)ᗮ
  have : Fact (finrank ℝ Base = 3+1) := ⟨finrank_euclideanSpace_fin⟩
  let f : Slice.E ≃ₗᵢ[ℝ] P :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton _ ne).repr.symm
  let g := P.subtypeₗᵢ.comp f.toLinearIsometry
  let N (i) : Axis := ⟨g (n i), (g.norm_map _).trans (unit i)⟩
  have perp (i) : ⟪e.val,(N i).val⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (f (n i)).prop
  refine ⟨⟨k,N,perp,w,nn,one,?_⟩⟩
  intro u t ht q
  rw [← Finset.sum_filter]
  let S := Finset.univ.filter fun i =>
    q ∈ (Sector.slab (u.turn e) (u.turn (N i)) t (t+η)).region
  change ∑ i ∈ S, w i ≤ _
  let v := (horizontal (u.turn e) q)⁻¹ • adj
    (Base.plane.comp (u.toLinearIsometry.comp g)) q
  have bound i (hi : i ∈ S) : ⟪n i,v⟫ ∈ Icc t (t+η) := by
    rw [real_inner_smul_right,inner_adj, mul_comm, ← div_eq_mul_inv]
    exact (Sector.mem_slab.mp (Finset.mem_filter.mp hi).2).2
  rcases S.eq_empty_or_nonempty with empty|⟨k,hk⟩
  · rw [empty,Finset.sum_empty]; positivity
  have large : 1 ≤ ‖v‖ := calc
    1 ≤ ⟪n k,v⟫ := ht.trans (bound k hk).1
    _ ≤ ‖v‖ := by simpa [unit] using real_inner_le_norm (n k) v
  have pos := one_pos.trans_le large
  refine spread S (‖v‖⁻¹ • v) (by
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ pos.ne']) ?_
  intro i hi j hj
  simp only [real_inner_smul_right]
  rw [← mul_sub,inv_mul_le_iff₀ pos]
  linear_combination (bound i hi).2 + (bound j hj).1 + η * large

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet
