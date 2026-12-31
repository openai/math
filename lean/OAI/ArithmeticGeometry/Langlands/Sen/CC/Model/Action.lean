module

public import OAI.ArithmeticGeometry.Langlands.Sen.CC.Flow
public import OAI.ArithmeticGeometry.Langlands.Sen.CC.Model

/-!
# Interpolated action on a model
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Sen.CC.Model

open Analysis.Langlands NumberTheory.Langlands

open FF Filter Topology Matrix
open scoped MNA

variable [Theory] {p : ℕ} [Fact p.Prime] {b : Band p}
  {d : Type} [Fintype d] [DecidableEq d] {v : Rep p d} (m : Model b v)

abbrev level : ℕ := m.base + m.k
abbrev R := stage p b.I m.level
abbrev S := stage p b.J m.level
abbrev M := d → m.R

def i (x : m.M) : d → b.R := fun j ↦ (x j).val

abbrev c : Cocy (Gp p) d b.R := (v.cyc b.I).gauge m.x

lemma highI : High p b.I m.level := m.high.mono (Nat.le_add_right ..)
lemma highJ : High p b.J m.level := m.highI.of_le b.le

lemma continuous_i : Continuous m.i := by unfold i; fun_prop

lemma norm_i (x : m.M) : ‖m.i x‖ = ‖x‖ := rfl

variable [Estimates]

lemma mem (x : m.M) (j : d) : (m.c.vec m.g (m.i x)) j ∈ m.R := by
  rw [Cocy.vec_apply]
  exact m.R.sum_mem (fun k _ ↦ m.R.mul_mem (m.stable j k)
    (m.step.stable m.high (x k).property))

abbrev EndB (p : ℕ) [Fact p.Prime] (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℚ_[p] V] := V →L[ℚ_[p]] V

def op : EndB p m.M where
  toFun x j := ⟨_, mem m x j⟩
  map_add' x y := funext fun j ↦ Subtype.ext
    (congrFun (map_add (m.c.vec m.g) (m.i x) (m.i y)) j)
  map_smul' a x := by
    refine funext fun j ↦ Subtype.ext ?_
    change (m.c.vec m.g (a • m.i x)) j = (a • (m.c.vec m.g (m.i x))) j
    rw [Cocy.vec_apply, smul_comm, mulVec_smul, Cocy.vec_apply]
  cont := by
    refine continuous_pi fun j ↦ Continuous.subtype_mk ?_ _
    simp only [Cocy.vec_apply]
    have := m.continuous_i
    fun_prop

lemma i_op (x : m.M) : m.i (m.op x) = m.c.vec m.g (m.i x) := rfl

lemma small_op : ‖m.op - 1‖ < 1 := by
  obtain ⟨r, hr, hr', h⟩ := m.step.contracts m.high
  refine lt_of_le_of_lt ?_ (max_lt hr' m.small)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [← norm_i]
  change ‖m.c.mat m.g *ᵥ (m.g • m.i x) - m.i x‖ ≤ _
  rw [← sub_add_sub_cancel _ (m.g • m.i x)]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
  · have e := MNA.mulVec_le (m.c.mat m.g - 1) (m.g • m.i x)
    rw [sub_mulVec, one_mulVec, Tate.norm_act, norm_i] at e
    exact e.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
    refine (h _ (x j).property).trans (mul_le_mul (le_max_left ..) ?_
      (norm_nonneg _) (by positivity))
    exact norm_le_pi_norm x j

def orbitData : Taylor p m.M := Taylor.ofStep m.g m.op

lemma orbit :
    ∀ᶠ z : ℚ_[p] in 𝓝 0, ∀ g, param g = z → ∀ x : m.M,
      m.i (m.orbitData.val z x) = m.c.vec g (m.i x) := by
  refine Taylor.flow m.i (fun g ↦ m.c.vec g) m.step m.small_op ?_ ?_ ?_ m.continuous_i
  · intro n x
    induction n with
    | zero => simp [Cocy.one_vec]
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, i_op, ih, pow_succ', Cocy.mul_vec]
  · intro g g' h x
    rw [Cocy.vec_apply, Cocy.vec_apply]
    exact congrArg₂ _ (m.trivial.same h)
      (funext fun j ↦ smul_same (m.highI.le_fixed (x j).property) h)
  · intro x
    simp only [Cocy.vec_apply]
    have : Continuous m.c.mat := (v.cyc b.I).cont_gauge (v.cont_cyc b.I) m.x
    fun_prop

/-- On lower boundary. -/
def sop : EndB p m.S where
  toFun x := ⟨m.g • x.val, m.step.stable (m.high.of_le b.le) x.property⟩
  map_add' x y := Subtype.ext (smul_add _ x.val y.val)
  map_smul' a x := Subtype.ext (smul_comm m.g a x.val)
  cont := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

def scalar : Taylor p m.S := Taylor.ofStep m.g m.sop

lemma scalar_orbit :
    ∀ᶠ z : ℚ_[p] in 𝓝 0, ∀ g, param g = z → ∀ x : m.S,
      (m.scalar.val z x).val = g • x.val := by
  refine Taylor.flow Subtype.val (· • ·) m.step (T := m.sop) ?_ ?_ ?_
    (fun x ↦ continuous_id'.smul continuous_const) continuous_subtype_val
  · obtain ⟨r, hr, hr', h⟩ := m.step.contracts (m.high.of_le b.le)
    refine lt_of_le_of_lt ?_ hr'
    exact ContinuousLinearMap.opNorm_le_bound _ hr.le fun x ↦ h _ x.property
  · intro n x
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_smul, ← ih]
      rfl
  · exact fun _ _ h x ↦ smul_same (m.highJ.le_fixed x.property) h

def unitVec (j : d) : m.M := Pi.single j 1

omit [Estimates] in
lemma i_unitVec (j : d) : m.i (m.unitVec j) = Pi.single j 1 := by
  funext k
  by_cases h : k = j <;> simp [i, unitVec, h]

/-- Coefficients of the action in the new basis. -/
def W (n : ℕ) : Matrix d d b.R := of fun k j ↦
  m.i (m.orbitData.coeff n (m.unitVec j)) k

lemma W_zero : m.W 0 = 1 := by
  ext k j
  change m.i (m.unitVec j) k = _
  rw [i_unitVec, Pi.single_apply, one_apply]

abbrev radius : ℝ := m.orbitData.rad

lemma W_control : Controlled m.radius m.W := by
  obtain ⟨C, hC⟩ := (Set.finite_range (fun j ↦ ‖m.unitVec j‖)).bddAbove
  obtain ⟨B, hb, h⟩ := m.orbitData.bound
  have hr := m.orbitData.pos
  apply Controlled.of_bound hr (C := B * max C 0)
  intro n
  rw [← le_div_iff₀ (pow_pos hr _)]
  refine (Matrix.norm_le_iff (by positivity)).mpr fun k j ↦ ?_
  refine (norm_le_pi_norm (m.i (m.orbitData.coeff n (m.unitVec j))) k).trans ?_
  rw [norm_i, le_div_iff₀ (pow_pos hr _)]
  exact (h n _).trans (mul_le_mul_of_nonneg_left
    ((hC (Set.mem_range_self j)).trans (le_max_left ..)) hb.le)

lemma ev_W :
    ∀ᶠ z : ℚ_[p] in 𝓝 0, ∀ g, param g = z → ev m.W z = m.c.mat g := by
  filter_upwards [m.orbit, (continuous_norm.tendsto _).eventually
    (gt_mem_nhds (by rw [norm_zero]; exact m.orbitData.pos))] with z h hz
  intro g hg
  ext k j
  have e : ev m.W z k j = m.i (m.orbitData.val z (m.unitVec j)) k := by
    let f : Matrix d d b.R →+ b.R := ⟨⟨fun x ↦ x k j, rfl⟩, fun _ _ ↦ rfl⟩
    let g' : m.M →+ b.R := ⟨⟨fun x ↦ m.i x k, rfl⟩, fun _ _ ↦ rfl⟩
    refine ((m.W_control.hasSum hz).map f ?_).unique
      ((m.orbitData.hasSum hz (m.unitVec j)).map g' ?_)
    · change Continuous (fun x : Matrix d d b.R ↦ x k j)
      fun_prop
    · change Continuous (fun x : m.M ↦ m.i x k)
      exact (continuous_apply k).comp m.continuous_i
  rw [e]
  rw [h g hg, Cocy.vec_apply, i_unitVec]
  have eq : g • (Pi.single j 1 : d → b.R) = Pi.single j 1 := by
    funext l
    by_cases hl : l = j <;> simp [hl]
  rw [eq]
  simp


def frame : Frame b d where
  B := m.x
  Binv := (m.x⁻¹).val
  B_mul := m.x.mul_inv
  Binv_mul := m.x.inv_mul
  U n := m.x.val * m.W n
  U_zero := by rw [W_zero, mul_one]

lemma control : Controlled m.radius m.frame.U :=
  m.W_control.image (norm_nonneg m.x.val) fun _ ↦ norm_mul_le _ _

lemma ev_frame :
    ∀ᶠ z : ℚ_[p] in 𝓝 0, ∀ g, param g = z →
      ev m.frame.U z = (v.cyc b.I).act g m.x := by
  filter_upwards [m.ev_W, (continuous_norm.tendsto _).eventually
    (gt_mem_nhds (by rw [norm_zero]; exact m.control.1))] with z h hz
  intro g hg
  have he := (m.W_control.hasSum hz).mul_left m.x.val
  rw [h g hg, c, Cocy.mul_gauge] at he
  exact (he.congr_fun (fun n ↦ (mul_smul_comm ..).symm)).tsum_eq

lemma galois (N : ℕ) : ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 0 < r ∧ ∀ g : Gp p, ‖param g‖ ≤ r →
    ‖(v.cyc b.I).act g m.x -
      ∑ i ∈ Finset.range N, param g ^ i • m.frame.U i‖ ≤ C * ‖param g‖ ^ N := by
  obtain ⟨C, hc, h⟩ := m.control.error (R := ℚ_[p]) N
  obtain ⟨δ, hd, hδ⟩ := Metric.eventually_nhds_iff.mp m.ev_frame
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min hd m.control.1)
  refine ⟨C, hc, r, hr, fun g hg ↦ ?_⟩
  obtain ⟨hd', hs⟩ := lt_min_iff.mp (hg.trans_lt hr')
  rw [← hδ (by simpa using hd') g rfl]
  exact h _ hs

end OAI.ArithmeticGeometry.Langlands.Sen.CC.Model
