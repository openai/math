module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import OAI.AlgebraicGeometry.Langlands.Betti.KData.HTransfer

@[expose] public section
noncomputable section

/-!
Harmonic projection. Pairing of cycles descends.
-/

namespace OAI.AlgebraicGeometry.Langlands.Betti

namespace KData
open Form Filter Topology _root_.MeasureTheory
open scoped ComplexConjugate

variable {X : Type} [TopologicalSpace X] [PlotSpace X] {n : ℕ} [PureDim X n]
  [Nice X] [MeasurableSpace X] [BorelSpace X] (s : KData X n)


variable {u v : s.H} {a b : Form X}

def boundaries : Submodule ℂ s.H :=
  ((compact X).map (s.inc.comp d)).topologicalClosure

lemma boundaries_closed : IsClosed (s.boundaries : Set s.H) := isClosed_closure

instance : CompleteSpace s.boundaries := s.boundaries_closed.completeSpace_coe

lemma boundary_test (ha : a.Compactly) : s.inc (d a) ∈ s.boundaries :=
  Submodule.le_topologicalClosure _ (Submodule.mem_map.mpr ⟨a,ha,rfl⟩)

lemma orth_boundaries :
    u ∈ s.boundariesᗮ ↔ ∀ a : Form X, a.Compactly → inner ℂ u (s.inc (d a)) = 0 := by
  rw [Submodule.mem_orthogonal']
  refine ⟨fun h _ ha => h _ (s.boundary_test ha), fun h => ?_⟩
  intro v hv
  refine closure_minimal (t := {v | inner ℂ u v = 0}) ?_
    (isClosed_eq (by fun_prop) continuous_const) hv
  rintro _ ⟨a,ha,rfl⟩
  exact h _ ha

def cycles := s.boundariesᗮ.comap s.j.toLinearMap

lemma cycles_closed : IsClosed (s.cycles : Set s.H) :=
  s.boundaries.isClosed_orthogonal.preimage s.j.continuous

lemma cycles_iff : u ∈ s.cycles ↔ s.Weak u 0 := by
  change s.j u ∈ s.boundariesᗮ ↔ _
  rw [orth_boundaries]
  simp [Weak, eq_comm (a := (0 : ℂ))]

lemma cycle_form (ha : s.Sq a) (hd : d a = 0) : s.inc a ∈ s.cycles := by
  rw [cycles_iff, ← map_zero s.inc, ← hd]
  exact s.weak_form ha (by rw [hd]; exact s.sq_zero)

lemma boundaries_cycles : s.boundaries ≤ s.cycles := by
  intro u hu
  refine closure_minimal ?_ s.cycles_closed hu
  rintro _ ⟨a,ha,rfl⟩
  have : a.Compactly := ha
  exact s.cycle_form (s.test this.d) (d_d a)

def harmonic := s.boundariesᗮ ⊓ s.cycles

lemma harmonic_closed : IsClosed (s.harmonic : Set s.H) :=
  s.boundaries.isClosed_orthogonal.inter s.cycles_closed

instance : CompleteSpace s.harmonic := s.harmonic_closed.completeSpace_coe

lemma harmonic_iff : u ∈ s.harmonic ↔ u ∈ s.boundariesᗮ ∧ s.j u ∈ s.boundariesᗮ := Iff.rfl

lemma harmonic_j (h : u ∈ s.harmonic) : s.j u ∈ s.harmonic := by
  rw [harmonic_iff, j_j]
  exact ⟨h.2,s.boundariesᗮ.smul_mem _ h.1⟩

lemma orth_j (h : u ∈ s.harmonicᗮ) : s.j u ∈ s.harmonicᗮ := by
  intro v hv
  rw [← ji_adjoint, ji_eq]
  exact h _ (s.harmonic.smul_mem _ (s.harmonic_j hv))

lemma boundary_orth (h : u ∈ s.boundaries) : u ∈ s.harmonicᗮ := by
  intro v hv
  exact (s.boundaries.mem_orthogonal' _).mp hv.1 _ h

def P := s.harmonic.starProjection

lemma P_mem (u) : s.P u ∈ s.harmonic := Submodule.starProjection_apply_mem ..

lemma residual (u) : u - s.P u ∈ s.harmonicᗮ := Submodule.sub_starProjection_mem_orthogonal u

lemma P_j (u) : s.P (s.j u) = s.j (s.P u) :=
  Submodule.eq_starProjection_of_mem_orthogonal (s.harmonic_j (s.P_mem u))
    (by rw [← map_sub]; exact s.orth_j (s.residual u))

lemma decompose (h : u ∈ s.cycles) : u - s.P u ∈ s.boundaries := by
  let v := s.boundaries.starProjection u
  have hv := s.boundaries.starProjection_apply_mem u
  have eqn : s.P u = u - v :=
    Submodule.eq_starProjection_of_mem_orthogonal'
      ⟨Submodule.sub_starProjection_mem_orthogonal u,
        s.cycles.sub_mem h (s.boundaries_cycles hv)⟩ (s.boundary_orth hv) (sub_add_cancel ..).symm
  rwa [eqn, sub_sub_cancel]

lemma pair_cycle (hu : u ∈ s.cycles) (hv : v ∈ s.cycles) :
    inner ℂ (s.j u) v = inner ℂ (s.j (s.P u)) (s.P v) := by
  have h₁ := (s.boundaries.mem_orthogonal' (s.j u)).mp hu _ (s.decompose hv)
  have h₂ := (s.harmonic.mem_orthogonal' _).mp (s.orth_j (s.residual u)) _ (s.P_mem v)
  rw [inner_sub_right, sub_eq_zero] at h₁
  rw [map_sub, inner_sub_left, sub_eq_zero] at h₂
  exact h₁.trans h₂

lemma orth_generated (S : Submodule ℂ s.H) (hS : IsClosed (S : Set s.H))
    (hd : ∀ a : Form X, a.Compactly → s.inc (d a) ∈ S)
    (hj : ∀ a : Form X, a.Compactly → s.ji (s.inc (d a)) ∈ S) :
    s.harmonicᗮ ≤ S := by
  have : CompleteSpace S := hS.completeSpace_coe
  suffices Sᗮ ≤ s.harmonic by
    rw [← S.orthogonal_orthogonal]
    exact Submodule.orthogonal_le this
  intro u hu
  have h := (S.mem_orthogonal' u).mp hu
  rw [harmonic_iff, orth_boundaries, orth_boundaries]
  exact ⟨fun _ ha => h _ (hd _ ha), fun _ ha => by rw [j_adjoint]; exact h _ (hj _ ha)⟩

def project := s.P.toLinearMap.comp s.inc

lemma pair_project (ha : s.Sq a) (hd : d a = 0) (hb : s.Sq b) (hd' : d b = 0) :
    total n (rev (cc a) * b) = inner ℂ (s.j (s.project a)) (s.project b) :=
  (s.mukai ha hb).symm.trans (s.pair_cycle (s.cycle_form ha hd) (s.cycle_form hb hd'))

lemma project_J (ha : s.Sq a) : s.project (s.J a) = s.j (s.project a) := by
  change s.P (s.inc _) = _
  rw [← s.j_inc ha, P_j]
  rfl

/-- Square-integrable forms projecting to zero. -/
def nullSq := s.sq ⊓ s.harmonicᗮ.comap s.inc

lemma mem_nullSq : a ∈ s.nullSq ↔ s.Sq a ∧ s.project a = 0 := by
  change (_ ∧ _) ↔ _ ∧ s.harmonic.starProjection _ = 0
  rw [Submodule.starProjection_apply_eq_zero_iff]
  rfl

lemma project_eq (h : a - b ∈ s.nullSq) : s.project a = s.project b := by
  rw [← sub_eq_zero, ← map_sub]
  exact (s.mem_nullSq.mp h).2

lemma null_J (ha : a ∈ s.nullSq) : s.J a ∈ s.nullSq := by
  obtain ⟨ha,h⟩ := s.mem_nullSq.mp ha
  rw [mem_nullSq, s.project_J ha, h, map_zero]
  exact ⟨s.fiber_J.sq ha,rfl⟩

lemma null_Ji (ha : a ∈ s.nullSq) : s.Ji a ∈ s.nullSq := by
  rw [Ji_eq]
  exact s.nullSq.smul_mem _ (s.null_J ha)

lemma null_test (ha : a.Compactly) : d a ∈ s.nullSq :=
  ⟨s.test ha.d,s.boundary_orth (s.boundary_test ha)⟩

lemma null_stable {F : Module.End ℂ (Form X)} (hF : s.Fiber F)
    (hd : ∀ a : Form X, a.Compactly → F (d a) ∈ s.nullSq)
    (hj : ∀ a : Form X, a.Compactly → F (s.Ji (d a)) ∈ s.nullSq)
    (ha : a ∈ s.nullSq) : F a ∈ s.nullSq := by
  let T := s.lift s F
  let S := s.harmonicᗮ.comap T.toLinearMap
  have mem (u) : u ∈ S ↔ s.lift s F u ∈ s.harmonicᗮ := Iff.rfl
  have le : s.harmonicᗮ ≤ S := by
    refine s.orth_generated S (s.harmonic.isClosed_orthogonal.preimage T.continuous) ?_ ?_
    · intro b hb
      rw [mem, hF.inc (s.test hb.d)]
      exact (hd b hb).2
    · intro b hb
      rw [mem, s.ji_inc (s.test hb.d), hF.inc (s.fiber_Ji.sq (s.test hb.d))]
      exact (hj b hb).2
  have h := (mem (s.inc a)).mp (le ha.2)
  rw [hF.inc ha.1] at h
  exact ⟨hF.sq ha.1,h⟩

lemma null_exact (c : Cutoffs n s.Ω) (ha : s.Sq a) (hd : s.Sq (d a)) : d a ∈ s.nullSq := by
  refine ⟨hd,s.boundary_orth ?_⟩
  have lim := (s.grad_lim c (s.inc a)).add (s.cut_lim c (s.inc (d a)))
  rw [zero_add] at lim
  refine s.boundaries_closed.mem_of_tendsto lim (Eventually.of_forall fun i => ?_)
  have hc := c.compactly i
  have h0 : c.p i ∈ grade X 0 := cR_mem_grade _
  change s.wedge _ _ + _ ∈ s.boundaries
  rw [s.wedge_test hc.d ha, s.wedge_test hc hd, ← map_add]
  simpa [d_mul_grade h0] using s.boundary_test (hc.mul_right a)

end KData
end OAI.AlgebraicGeometry.Langlands.Betti

/-!
Laplace energy on test forms.
-/

namespace OAI.AlgebraicGeometry.Langlands.Betti

namespace KData
open Form Filter Topology _root_.MeasureTheory
open scoped ComplexConjugate

variable {X : Type} [TopologicalSpace X] [PlotSpace X] {n : ℕ} [PureDim X n]
  [Nice X] [MeasurableSpace X] [BorelSpace X] (s : KData X n)


section
omit [MeasurableSpace X] [BorelSpace X]

lemma fiber_slot {F : Form X → Form X} (M : Blade n →ₗ[ℂ] Blade n)
    (h : ∀ (e : Patch X n) z, Normal s.Ω e z → ∀ a, (F a).ev e z = M (a.ev e z)) : s.Fiber F :=
  s.fiber_of_normal (norm_nonneg M.toContinuousLinearMap) fun e z hz a => by
    rw [h _ _ hz]; exact M.toContinuousLinearMap.le_opNorm _

lemma fiber_paint (f : ℕ → ℕ → ℂ) : s.Fiber (paint f) :=
  s.fiber_slot (Blade.paint f) (fun _ _ _ _ => ev_paint ..)

lemma fiber_C : s.Fiber C := s.fiber_paint _
lemma fiber_Ci : s.Fiber Ci := s.fiber_paint _

lemma fiber_L : s.Fiber s.L :=
  s.fiber_slot Blade.L fun _ _ hz _ => s.ev_L hz _

variable {a : Form X}

lemma sd_test (ha : a.Compactly) : (s.sd a).Compactly := by
  rw [sd_apply]
  exact (compact X).neg_mem (s.fiber_Ji.compact (s.fiber_J.compact ha).d)

include s in
lemma dc_test (ha : a.Compactly) : (dc a).Compactly :=
  s.fiber_C.compact (s.fiber_Ci.compact ha).d

lemma sdc_test (ha : a.Compactly) : (s.sdc a).Compactly :=
  s.fiber_C.compact (s.sd_test (s.fiber_Ci.compact ha))

end

variable {a b : Form X}

lemma inc_sd (ha : a.Compactly) : s.inc (s.sd a) = -s.ji (s.inc (d (s.J a))) := by
  rw [sd_apply, map_neg, s.ji_inc (s.test (s.fiber_J.compact ha).d)]

lemma adj_d {u v} (h : s.Weak u v) (ha : a.Compactly) :
    inner ℂ v (s.inc a) = inner ℂ u (s.inc (s.sd a)) := by
  rw [← s.inner_j, s.j_inc (s.test ha), h _ (s.fiber_J.compact ha), j_adjoint, s.inc_sd ha,
    inner_neg_right]

lemma adj_sd (ha : a.Compactly) (hb : b.Compactly) :
    inner ℂ (s.inc (s.sd a)) (s.inc b) = inner ℂ (s.inc a) (s.inc (d b)) := by
  rw [← inner_conj_symm, ← s.adj_d (s.weak_test hb) ha, inner_conj_symm]

lemma adj_C (ha : a.Compactly) (hb : b.Compactly) :
    inner ℂ (s.inc (C a)) (s.inc b) = inner ℂ (s.inc a) (s.inc (Ci b)) :=
  s.inner_congr (s.fiber_C.sq (s.test ha)) (s.test hb) (s.test ha)
    (s.fiber_Ci.sq (s.test hb)) (fun _ _ _ => by rw [ev_C, ev_Ci, Blade.inner_C])

lemma adj_dc (ha : a.Compactly) (hb : b.Compactly) :
    inner ℂ (s.inc (dc a)) (s.inc b) = inner ℂ (s.inc a) (s.inc (s.sdc b)) := by
  have ha' := s.fiber_Ci.compact ha
  have hb' := s.fiber_Ci.compact hb
  rw [dc_apply, s.adj_C ha'.d hb, s.adj_d (s.weak_test ha') hb', ← inner_conj_symm,
    ← s.adj_C (s.sd_test hb') ha, inner_conj_symm, sdc_apply]

lemma adj_sdc (ha : a.Compactly) (hb : b.Compactly) :
    inner ℂ (s.inc (s.sdc a)) (s.inc b) = inner ℂ (s.inc a) (s.inc (dc b)) := by
  rw [← inner_conj_symm, ← s.adj_dc hb ha, inner_conj_symm]

lemma energy (ha : a.Compactly) :
    ‖s.inc (s.sdc a)‖^2 + ‖s.inc (dc a)‖^2 = ‖s.inc (d (s.J a))‖^2 + ‖s.inc (d a)‖^2 := by
  have h := congrArg (fun t => inner ℂ (s.inc t) (s.inc a)) (s.lap a).symm
  rw [map_add, map_add, inner_add_left, inner_add_left, s.adj_dc (s.sdc_test ha) ha,
    s.adj_sdc (s.dc_test ha) ha, s.adj_d (s.weak_test (s.sd_test ha)) ha,
    s.adj_sd ha.d ha] at h
  simp_rw [inner_self_eq_norm_sq_to_K] at h
  rw [s.inc_sd ha, norm_neg, s.norm_ji] at h
  exact_mod_cast h

/-- In the joint minimal domain with energy zero, also orthogonal to both dc images. -/
lemma orth_dc {u} (h : s.Min s.J u 0 0) (hb : b.Compactly) :
    inner ℂ u (s.inc (dc b)) = 0 ∧ inner ℂ u (s.inc (s.sdc b)) = 0 := by
  have bound (u v w) (hm : s.Min s.J u v w) :
      ‖inner ℂ u (s.inc (dc b))‖^2 + ‖inner ℂ u (s.inc (s.sdc b))‖^2 ≤
        (‖w‖^2 + ‖v‖^2) * ‖s.inc b‖^2 := by
    refine hm.induction (isClosed_le (by fun_prop) (by fun_prop)) fun a ha => ?_
    rw [← s.adj_sdc ha hb, ← s.adj_dc ha hb, ← s.energy ha, add_mul, ← mul_pow, ← mul_pow]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm ..) _)
      (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm ..) _)
  have le := bound u 0 0 h
  rw [norm_zero, zero_pow (by decide), add_zero, zero_mul] at le
  simpa only [sq_eq_zero_iff, norm_eq_zero] using
    (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp
      (le.antisymm (add_nonneg (sq_nonneg _) (sq_nonneg _)))

end KData
end OAI.AlgebraicGeometry.Langlands.Betti

/-!
Stability of the projection kernel under Kähler operators.
-/

namespace OAI.AlgebraicGeometry.Langlands.Betti

namespace KData
open Form Filter Topology _root_.MeasureTheory
open scoped ComplexConjugate

variable {X : Type} [TopologicalSpace X] [PlotSpace X] {n : ℕ} [PureDim X n]
  [Nice X] [MeasurableSpace X] [BorelSpace X] (s : KData X n)


variable (c : Cutoffs n s.Ω) {a : Form X}
include c

lemma core_harmonic {u} (h : u ∈ s.harmonic) : s.Min s.J u 0 0 :=
  s.core c (s.cycles_iff.mp h.2) (s.cycles_iff.mp (s.harmonic_j h).2)

lemma null_dc (ha : a.Compactly) : dc a ∈ s.nullSq :=
  ⟨s.test (s.dc_test ha), fun _ h => (s.orth_dc (s.core_harmonic c h) ha).1⟩

lemma null_sdc (ha : a.Compactly) : s.sdc a ∈ s.nullSq :=
  ⟨s.test (s.sdc_test ha), fun _ h => (s.orth_dc (s.core_harmonic c h) ha).2⟩

lemma null_dp (ha : a.Compactly) : dp a ∈ s.nullSq := by
  open Complex in
    have e : dp a = (2 : ℂ)⁻¹ • (d a - I • dc a) := by
      rw [d_split, dc_split, smul_add I, smul_smul, smul_smul, mul_neg, I_mul_I]
      module
  exact e.symm ▸ s.nullSq.smul_mem _ (s.nullSq.sub_mem (s.null_test ha)
    (s.nullSq.smul_mem Complex.I (s.null_dc c ha)))

lemma null_dq (ha : a.Compactly) : dq a ∈ s.nullSq := by
  rw [show dq a = d a - dp a by rw [d_split]; abel]
  exact s.nullSq.sub_mem (s.null_test ha) (s.null_dp c ha)

omit c in
lemma null_of_J (ha : s.J a ∈ s.nullSq) : a ∈ s.nullSq := by
  rw [← s.Ji_J a]; exact s.null_Ji ha

lemma null_paint (f : ℕ → ℕ → ℂ) (ha : a ∈ s.nullSq) : paint f a ∈ s.nullSq := by
  have hd g (b : Form X) (hb : b.Compactly) : paint g (d b) ∈ s.nullSq := by
    rw [d_split, map_add, paint_dp, paint_dq]
    exact s.nullSq.add_mem (s.null_dp c ((s.fiber_paint _).compact hb))
      (s.null_dq c ((s.fiber_paint _).compact hb))
  refine s.null_stable (s.fiber_paint f) (hd _) ?_ ha
  intro b hb
  apply s.null_of_J
  rw [J_paint, J_Ji]
  exact hd _ _ hb

omit c [MeasurableSpace X] [BorelSpace X] in
lemma down_test (ha : a.Compactly) : (s.down a).Compactly := by
  rw [← s.Ji_J (s.down a), J_down, map_neg]
  exact (compact X).neg_mem
    (s.fiber_Ji.compact (s.fiber_L.compact (s.fiber_J.compact ha)))

lemma null_L (ha : a ∈ s.nullSq) : s.L a ∈ s.nullSq := by
  refine s.null_stable s.fiber_L ?_ ?_ ha
  · intro b hb
    rw [L_d]
    exact s.null_test (s.fiber_L.compact hb)
  · intro b hb
    apply s.null_of_J
    rw [J_L, J_Ji, ← sub_add_cancel (s.down (d b)) (d (s.down b)), ← sdc_eq]
    exact s.nullSq.neg_mem (s.nullSq.add_mem (s.null_sdc c hb) (s.null_test (s.down_test hb)))

lemma null_down (ha : a ∈ s.nullSq) : s.down a ∈ s.nullSq := by
  apply s.null_of_J
  rw [J_down]
  exact s.nullSq.neg_mem (s.null_L c (s.null_J ha))

lemma null_omega_pow (r : ℕ) (ha : a ∈ s.nullSq) : s.Ω^r * a ∈ s.nullSq := by
  induction r with
  | zero => simpa
  | succ r ih =>
    rw [pow_succ', mul_assoc]
    exact s.null_L c ih

lemma null_Ci (ha : a ∈ s.nullSq) : Ci a ∈ s.nullSq := s.null_paint c _ ha

omit c [Nice X] [MeasurableSpace X] [BorelSpace X] in
lemma Ci_pow (r : ℕ) (a) : Ci (s.Ω^r * a) = s.Ω^r * Ci a := by
  induction r with
  | zero => simp
  | succ r ih =>
    have : Ci s.Ω = s.Ω := by conv_lhs => rw [← s.C_omega, Ci_C]
    rw [pow_succ', mul_assoc, mul_assoc, Ci_mul, this, ih]

lemma project_primitive {k r : ℕ} (hk : k+r=n) (ha : s.Sq a) (hg : a ∈ grade X k)
    (hp : s.Ω^(r+1) * a ∈ s.nullSq) :
    s.project (s.Ω^r * Ci a) = (r.factorial : ℂ) • s.j (s.project a) := by
  have h := s.primitive s.nullSq (fun _ => s.null_L c) (fun _ => s.null_down c) hk hg hp
  rw [← s.project_J ha, ← map_smul]
  apply s.project_eq
  rw [J_apply, ← Ci_pow, ← map_smul, ← map_sub]
  exact s.null_Ci c h

lemma project_zero_of_lefschetz {k r : ℕ} (hk : k+r=n) (ha : s.Sq a) (hg : a ∈ grade X k)
    (hp : s.Ω^r * a ∈ s.nullSq) : s.project a = 0 := by
  have hp' : s.Ω^(r+1) * a ∈ s.nullSq := by
    rw [pow_succ', mul_assoc]; exact s.null_L c hp
  have h := (s.mem_nullSq.mp (s.null_Ci c hp)).2
  rw [Ci_pow, s.project_primitive c hk ha hg hp', smul_eq_zero] at h
  have ne : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [← s.ji_j (s.project a), h.resolve_left ne, map_zero]

end KData
end OAI.AlgebraicGeometry.Langlands.Betti
