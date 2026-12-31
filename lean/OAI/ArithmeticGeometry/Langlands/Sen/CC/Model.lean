module

public import OAI.ArithmeticGeometry.Langlands.Sen.CC.Gauge
public import OAI.ArithmeticGeometry.Langlands.Sen.CC.Rep.HFrame

/-!
# A decompletion model on one annulus

Choose a frame reducing both the action matrix (for a small generator)
and the Frobenius transition matrix to finite stage.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Sen.CC

open NumberTheory.Langlands

open FF Filter Topology
open scoped Analysis.Langlands.MNA

variable [Theory] {p : ℕ} [hp : Fact p.Prime] {d : Type} [Fintype d] [DecidableEq d]

section
variable {I : Region}

lemma fixed_mats (x : Matrix d d (A p I)) :
    x ∈ mats d (fixed p I) ↔ ∀ h : H p, incl p h • x = x :=
  ⟨fun hx h ↦ Matrix.ext fun i j ↦ hx i j h,
    fun hx i j h ↦ congrArg (fun x : Matrix d d _ ↦ x i j) (hx h)⟩

namespace Cocy

variable (c : Cocy (Gp p) d (A p I))

def Trivial : Prop := ∀ h : H p, c.mat (incl p h) = 1

lemma trivial_gauge (x : (Matrix d d (A p I))ˣ) :
    (c.gauge x).Trivial ↔ ∀ h : H p, c.act (incl p h) x = x := by
  simp only [Trivial, ← c.mul_gauge]
  exact forall_congr' fun _ ↦ ⟨fun e ↦ by rw [e, mul_one], fun e ↦
    x.isUnit.mul_right_inj.mp (e.trans (mul_one _).symm)⟩

variable {c}

lemma Trivial.same (hc : c.Trivial) {g g' : Gp p}
    (e : cycloQ ℚ_[p] p g = cycloQ ℚ_[p] p g') :
    c.mat g = c.mat g' := by
  obtain ⟨a, rfl⟩ := same_cyclo e
  rw [c.mul, hc, smul_one, mul_one]

lemma Trivial.fixed (hc : c.Trivial) (g : Gp p) : c.mat g ∈ mats d (fixed p I) := by
  refine (fixed_mats _).mpr fun h ↦ ?_
  have := c.mul (incl p h) g
  rw [hc, one_mul] at this
  exact this.symm.trans (hc.same (by rw [map_mul, cyclo_incl, one_mul]))

end Cocy
end

variable (b : Band p)

namespace Band

open Analysis.Langlands

lemma phi_Y (n) : b.phi (Y p b.I (n+1)) = Y p b.J n := by
  refine (B.phi_teich _ (vac b.I)).trans (congrArg (te p b.J) ?_)
  rw [zpow_one]
  exact E_succ p n

lemma phi_stage [Estimates] {n} (hn : High p b.I n)
    {x} (hx : x ∈ stage p b.I (n+1)) :
    b.phi x ∈ stage p b.J (n+1) :=
  (hn.of_le b.le).le_succ (hn.succ.maps_stage _ B.continuous_phi (b.phi_Y n) hx)

def transition (x : (Matrix d d b.R)ˣ) : Matrix d d b.S :=
  b.res.mapMatrix (x⁻¹).val * b.phi.mapMatrix x

lemma transition_eq (x : (Matrix d d b.R)ˣ) :
    b.res.mapMatrix x * b.transition x = b.phi.mapMatrix x := by
  rw [transition, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

lemma res_norm (x : Matrix d d b.R) : ‖b.res.mapMatrix x‖ ≤ ‖x‖ :=
  MNA.norm_map_le x (fun z ↦ B.norm_res_le z _)

lemma phi_norm (x : Matrix d d b.R) : ‖b.phi.mapMatrix x‖ ≤ ‖x‖ :=
  MNA.norm_map_le x (fun z ↦ B.norm_phi_le z _ _)

end Band

namespace Rep

variable (v : Rep p d) (x : (Matrix d d b.R)ˣ)

private lemma base_change (g : Gp p) (f : b.R →ₐ[ℚ_[p]] b.S)
    (hf : ∀ z, f (g • z) = g • f z) :
    f.mapMatrix x * f.mapMatrix (((v.cyc b.I).gauge x).mat g) =
      (v.cyc b.J).act g (f.mapMatrix x) := by
  rw [← map_mul, Cocy.mul_gauge, Cocy.act_apply, Cocy.act_apply, map_mul]
  exact congrArg₂ (· * ·) (Matrix.ext fun _ _ ↦ f.commutes _) (Matrix.ext fun _ _ ↦ hf _)

lemma transition_action (g : Gp p) :
    b.res.mapMatrix (((v.cyc b.I).gauge x).mat g) * g • b.transition x =
      b.transition x * b.phi.mapMatrix (((v.cyc b.I).gauge x).mat g) := by
  apply (x.isUnit.map b.res.mapMatrix).mul_right_inj.mp
  rw [← mul_assoc, ← mul_assoc _ (b.transition x), b.transition_eq,
    base_change, base_change, ← Cocy.act_mul, b.transition_eq]
  · exact fun z ↦ B.phi_smul g z _ _
  · exact fun z ↦ B.res_smul g z _

end Rep

variable (v : Rep p d)

/-- A finite-stage model of the action and Frobenius transition. -/
structure Model where
  base : ℕ
  k : ℕ
  g : Gp p
  x : (Matrix d d b.R)ˣ
  high : High p b.I base
  step : Step g k
  trivial : ((v.cyc b.I).gauge x).Trivial
  stable : ((v.cyc b.I).gauge x).mat g ∈ mats d (stage p b.I (base+k))
  small : ‖((v.cyc b.I).gauge x).mat g - 1‖ < 1
  trans : b.transition x ∈ mats d (stage p b.J (base+k))

omit [Theory] in
lemma exists_step {s : Set (Gp p)} (hs : s ∈ 𝓝 1) : ∃ k g, Step g k ∧ g ∈ s := by
  have h : cycloQ ℚ_[p] p '' s ∈ 𝓝 (1 : ℚ_[p]) := by
    simpa using (isOpenMap_cycloQ p).image_mem_nhds hs
  have ht : Tendsto (fun n : ℕ ↦ 1 + (p : ℚ_[p]) ^ n) atTop (𝓝 1) := by
    have hp' : ‖(p : ℚ_[p])‖ < 1 := by
      rw [Padic.norm_p]
      exact inv_lt_one_of_one_lt₀ (pone p)
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp').const_add 1
  obtain ⟨k, hk, g, hg, e⟩ := ((eventually_ge_atTop 2).and (ht.eventually h)).exists
  exact ⟨k, g, ⟨hk, e⟩, hg⟩

variable [Estimates] [AxAPI] [TiltDense]

theorem exists_model : Nonempty (Model b v) := by
  let C := (p : ℝ)^2
  have Cge : 1 ≤ C := one_le_pow₀ (pone p).le
  have Cpos : 0 < C := zero_lt_one.trans_le Cge
  obtain ⟨δ, hd, hd'⟩ := exists_between (inv_pos.mpr Cpos)
  have lt : C * δ < 1 := (lt_div_iff₀' Cpos).mp (by rwa [one_div])
  obtain ⟨n, hn⟩ := (eventually_high p b.I).exists
  let c := v.cyc b.I
  obtain ⟨x₀, h₀⟩ := v.h_frame b.I
  have hx₀ : (c.gauge x₀).Trivial := (c.trivial_gauge x₀).mpr h₀
  have hc := c.cont_gauge (v.cont_cyc b.I) x₀
  obtain ⟨k, g, hg, hsmall⟩ := exists_step
    (((hc.sub continuous_const).norm).continuousAt (ge_mem_nhds
      (show ‖(c.gauge x₀).mat 1 - 1‖ < δ/C by rw [Cocy.one, sub_self, norm_zero]; positivity)))
  obtain ⟨y, hy, z, hz, nz, he⟩ :=
    (hg.setup d hn hd lt).gauge (hx₀.fixed g) hsmall
  let x := x₀ * y
  have hx : (c.gauge x).Trivial := by
    refine (c.trivial_gauge x).mpr fun a ↦ ?_
    change c.act _ (x₀.val * y.val) = _
    rw [c.act_mul, h₀, (fixed_mats _).mp hy a]
    rfl
  have ez : (c.gauge x).mat g = z := by
    apply x.isUnit.mul_right_inj.mp
    rw [c.mul_gauge]
    change c.act g (x₀.val * y.val) = (x₀.val * y.val) * z
    rw [c.act_mul, ← c.mul_gauge, mul_assoc, he, mul_assoc]
  rw [← ez] at hz nz
  refine ⟨⟨n, k, g, x, hn, hg, hx, hz, nz.trans_lt
    ((le_mul_of_one_le_left hd.le Cge).trans_lt lt), ?_⟩⟩
  refine (hg.setup d (hn.of_le b.le) hd lt).descend ?_ ?_ ?_ ?_ ?_
    (v.transition_action b x g)
  · exact fun i j ↦ (hn.mono (Nat.le_add_right n k)).res_stage b.le (hz i j)
  · have hk := hg.large
    have hh {w} (hw : w ∈ stage p b.I (n+k)) :
        b.phi w ∈ stage p b.J (n+k) := by
      rw [show n+k = (n+k-1)+1 by omega] at hw ⊢
      exact b.phi_stage (hn.mono (by omega)) hw
    exact fun i j ↦ hh (hz i j)
  · rw [← map_one b.res.mapMatrix, ← map_sub]
    exact (b.res_norm _).trans nz
  · rw [← map_one b.phi.mapMatrix, ← map_sub]
    exact (b.phi_norm _).trans nz
  · refine (fixed_mats _).mpr fun a ↦ ?_
    have h := v.transition_action b x (incl p a)
    change ((v.cyc b.I).gauge x).Trivial at hx
    rwa [hx, map_one, one_mul, map_one, mul_one] at h

end OAI.ArithmeticGeometry.Langlands.Sen.CC
