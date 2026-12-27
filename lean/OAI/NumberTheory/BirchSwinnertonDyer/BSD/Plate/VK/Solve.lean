module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Impl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Curvature

/-!
# Construction of holomorphic forms via positive curvature
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK

open Filter Module
open scoped Topology

variable {X : Type} [TopologicalSpace X] {C : Scene X}

/-- Completeness-type hypothesis: cutoffs with small derivative. -/
@[expose] def Full (g : Kahler C) : Prop :=
  ∀ K : Set X, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ w : Weight C.toStage, w.Cut ∧ (∀ x ∈ K, w x = 1) ∧
      ∀ x, g.length (C.redD w) x ≤ ε

namespace Scale

variable (s : Scale C)

/-- L² bound specified by testing on cutoffs. -/
@[expose] def Bounded (u : C.dR) (B : ℝ) : Prop :=
  ∀ w : Weight C.toStage, w.Cut → s.nrm (w.c.act u) ≤ B

lemma bounded_test {u} (hu : Test u) : s.Bounded u (s.nrm u) :=
  fun w hw ↦ s.bound_act_one hu w.c hw.norm

variable {s} {u v : C.dR} {B B' : ℝ}

lemma Bounded.add (h : s.Bounded u B) (h' : s.Bounded v B') :
    s.Bounded (u+v) (B+B') := by
  intro w hw
  rw [map_add]
  exact (s.inner.size_add (hw.test _) (hw.test _)).trans
    (add_le_add (h _ hw) (h' _ hw))

lemma Bounded.part (h : s.Bounded u B) (i) :
    s.Bounded (C.dR.part i u) B := by
  intro w hw
  apply le_trans _ (h _ hw)
  apply s.inner.le_of_ip (hw.test _) (hw.test _)
  rw [← Scalar.part_act,p_part,C.dR.deg_part]

lemma Bounded.left (h : s.Bounded u B) (i) :
    s.Bounded (C.dRL.part i u) B := by
  intro w hw
  apply le_trans _ (h _ hw)
  apply s.inner.le_of_ip (hw.test _) (hw.test _)
  rw [← Scalar.left_act,p_leftPart,C.dRL.deg_part]

variable (s)

lemma bounded_of_dist (hb : 0 ≤ B)
    (h : ∀ v, Test v → ‖s.p v u‖ ≤ B * s.nrm v) :
    s.Bounded u B := by
  intro w hw
  refine s.inner.le_of_test (hw.test _) hb ?_
  rw [← s.bal]
  exact (h _ (hw.test _)).trans
    (mul_le_mul_of_nonneg_left (s.bound_act_one (hw.test _) _ hw.norm) hb)

private lemma small (w : Weight C.toStage) {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ x, s.g.length (C.redD w) x ≤ ε)
    (u : C.dR) (hu : Test u) :
    s.nrm (s.dirac (w.c.act u) - w.c.act (s.dirac u)) ≤ ε * s.nrm u := by
  refine s.bound ((s.short_dirac.test (w.c.test hu)).sub
    (w.c.test (s.short_dirac.test hu))) hu he (fun x ↦ ?_)
  rw [s.length_principal]
  rw [C.redD_def] at h
  exact mul_le_mul_of_nonneg_right (h x) (s.g.length_nonneg ..)

lemma solve (hfull : Full s.g)
    {f} (hf : Test f) (hc : C.dRDelbar f = 0)
    (h : ∀ u, Test u → ‖s.p u f‖ ≤ s.nrm f * s.nrm (s.dirac u)) :
    ∃ u, C.dRDelbar u = f ∧ s.Bounded u (s.nrm f) := by
  obtain ⟨u,hu,hb⟩ := s.inner.solve s.dirac s.duo.mem s.duo.sym s.unique
    (s.global s.regular) hf h
  refine ⟨u,s.duo.cutoff s.unique ?_ hf hc hu hb,
    s.bounded_of_dist (s.nonneg _) hb⟩
  intro a ha b hb ε he
  obtain ⟨w,hw,hi,hs⟩ := hfull _ (IsCompact.union ha hb) ε he
  exact ⟨_,hw.test,s.bal w,w.act_id (fun x hx ↦ hi x (.inl hx)),
    w.act_id (fun x hx ↦ hi x (.inr hx)), s.small _ he.le hs⟩

lemma gap {d : ℤ} (hd : ∀ x, (C.cdim x : ℤ) = d)
    {k : ℝ} (hk : 1 ≤ k)
    (curv : C.curvature s.wt = (k:ℂ) • s.g.ω)
    {f} (hf : Test f) (hf' : C.dR.Deg (d+1) f)
    (u) (hu : Test u) :
    ‖s.p u f‖ ≤ s.nrm f * s.nrm (s.dirac u) := by
  refine s.duo.gap (C.tint.part (d+1)) (fun _ ↦ (Short.part _).test)
    (C.tint.deg_part _) (s.p_part _) (s.lap_part _) s.duoA k hk ?_ hf hf' u hu
  intro v hv
  change C.dR.Deg (d+1) v at hv
  have e : s.g.level v = v := by
    apply C.dR_ext; funext x
    rw [s.g.level_deg hv,← hd x,Int.cast_add,Int.cast_one,Int.cast_natCast,
      add_sub_cancel_left,one_smul]
  rw [C.curvature_def,C.redD_def] at curv
  rw [← lap, s.curved (k := k) (C.dR_ext curv),
    LinearMap.add_apply,LinearMap.smul_apply,e]

theorem solve_top (hfull : Full s.g)
    {d : ℤ} (hd : ∀ x, (C.cdim x : ℤ) = d)
    {k : ℝ} (hk : 1 ≤ k)
    (curv : C.curvature s.wt = (k:ℂ) • s.g.ω)
    {f} (hf : Test f) (hf' : C.dRBi.Both d 1 f) (hc : C.dRDelbar f = 0) :
    ∃ u, C.dRBi.Both d 0 u ∧ C.dRDelbar u = f ∧ s.Bounded u (s.nrm f) := by
  have deg : C.dR.Deg (d+1) f := hf'.degree
  obtain ⟨w,he,hb⟩ := s.solve hfull hf hc (s.gap hd hk curv hf deg)
  refine ⟨_,?_,?_, (hb.part d).left d⟩
  · refine C.dRBi.both_of_left (C.dRL.deg_part ..) ?_
    rw [add_zero,C.dRL_part]
    exact C.dR.deg_part ..
  · rw [C.dRDelbar_dRL,C.dRDelbar_part,he,deg,hf'.left]

lemma half_sq (x) : ‖s.sigma.c x‖^2 = (s.wt.exp x)⁻¹ := by
  have h : s.mass x = (s.wt.exp x)⁻¹ := by simp [mass,Real.exp_neg]
  rw [Weight.c_apply,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    ← h, s.mass_eq,Weight.mul_apply,pow_two]

lemma nrm_lower (hu : Test u) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ C.supp u.val, s.wt.exp x ≤ c) :
    s.g.L2 u.val ^ 2 ≤ s.nrm u ^ 2 * c := by
  suffices s.g.L2 u.val ≤ √c * s.nrm u by
    simpa only [mul_pow,Real.sq_sqrt hc,mul_comm c] using
      (pow_le_pow_left₀ (s.g.L2_nonneg _) this 2)
  rw [nrm_half]
  refine s.g.L2_bound hu.on (s.sigma.c.test hu).on (Real.sqrt_nonneg _) (fun x ↦ ?_)
  rw [s.length_act, ← mul_assoc]
  by_cases hx : x ∈ C.supp u.val
  · apply le_mul_of_one_le_left (s.g.length_nonneg ..)
    apply le_of_sq_le_sq _ (by positivity)
    rw [one_pow,mul_pow,Real.sq_sqrt hc,s.half_sq, ← div_eq_mul_inv]
    exact (one_le_div (Real.exp_pos _)).mpr (h x hx)
  · rw [(s.g.length_zero_iff ..).mpr (C.eq_zero_of_notMem_supp hx), mul_zero]

lemma nrm_upper (hu : Test u) {c : ℝ} (hc : 0 < c)
    (h : ∀ x ∈ C.supp u.val, c ≤ s.wt.exp x) :
    s.nrm u ^ 2 ≤ s.g.L2 u.val ^ 2 / c := by
  suffices s.nrm u ≤ √(c⁻¹) * s.g.L2 u.val by
    simpa only [mul_pow,Real.sq_sqrt (inv_nonneg.mpr hc.le),
      mul_comm (c⁻¹), div_eq_mul_inv] using (pow_le_pow_left₀ (s.nonneg _) this 2)
  rw [nrm_half]
  refine s.g.L2_bound (s.sigma.c.test hu).on hu.on (Real.sqrt_nonneg _) (fun x ↦ ?_)
  rw [s.length_act]
  by_cases hx : x ∈ C.supp u.val
  · apply mul_le_mul_of_nonneg_right _ (s.g.length_nonneg ..)
    apply Real.le_sqrt_of_sq_le
    rw [s.half_sq]
    simpa using one_div_le_one_div_of_le hc (h x hx)
  · rw [(s.g.length_zero_iff ..).mpr (C.eq_zero_of_notMem_supp hx), mul_zero,mul_zero]

end Scale

structure Potential (C : Scene X) where
  g : Kahler C
  full : Full g
  φ : Weight C.toStage
  curv : C.curvature φ = g.ω

namespace Potential

variable (p : Potential C)

@[expose] def scale (k : ℕ) : Scale C := ⟨p.g,(k:ℝ) • p.φ⟩

lemma curv_k (k) :
    C.curvature (p.scale k).wt = ((k:ℝ):ℂ) • p.g.ω := by
  change C.curvature ((k:ℝ) • p.φ.val) = _
  rw [map_smul,p.curv,Complex.coe_smul]

lemma exp_k (k x) : (p.scale k).wt.exp x = p.φ.exp x ^ k :=
  Real.exp_nat_mul _ _

/-- Local unweighted estimates available from squared L² ≤ B with weight. -/
@[expose] def Bound (k : ℕ) (u : C.dR) (B : ℝ) : Prop :=
  ∀ (w : Weight C.toStage), w.Cut → ∀ U : ℝ, 0 ≤ U →
    (∀ x ∈ tsupport w, p.φ.exp x ≤ U) →
    p.g.L2 (w.c.act u).val ^ 2 ≤ B * U^k

lemma bound {k u} {b B} (h : (p.scale k).Bounded u b) (hb : b ^ 2 ≤ B) :
    p.Bound k u B := by
  intro w hw U hU e
  refine ((p.scale k).nrm_lower (hw.test _) (pow_nonneg hU k) ?_).trans ?_
  · intro x hx
    rw [exp_k]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (e x (w.supp_act u hx)) _
  · exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ ((p.scale k).nonneg _) (h w hw) 2).trans hb)
      (pow_nonneg hU _)

lemma seed {d : ℤ} (hd : ∀ x, (C.cdim x : ℤ) = d)
    {v} (hv : Test v) (hv' : C.dRBi.Both d 0 v)
    {L} (hL : 0 < L)
    (small : ∀ x ∈ C.supp (C.dRDelbar v).val, L ≤ p.φ.exp x) :
    ∃ A, ∀ k : ℕ, 0 < k → ∃ u : C.dR, C.dRBi.Both d 0 u ∧
      (∀ x, C.Holo u.val x) ∧ (∃ B, 0 ≤ B ∧ p.Bound k u B) ∧
      p.Bound k (u-v) (A / L^k) := by
  let f := -(C.dRDelbar v)
  have hf : Test f := (C.short_delbar.test hv).neg
  refine ⟨p.g.L2 f.val ^ 2,fun k hk ↦ ?_⟩
  obtain ⟨w,hw',e,b⟩ := (p.scale k).solve_top p.full hd
    (by exact_mod_cast hk) (p.curv_k k)
    hf (C.dR_both_delbar hv').neg (by simp [f])
  have t := hw'.add hv'
  refine ⟨w+v,t,?_,⟨_,sq_nonneg _,p.bound (b.add ((p.scale k).bounded_test hv)) le_rfl⟩, ?_⟩
  · intro x
    have r := C.both_iff_forall.mp (C.dR_both_iff.mp t)
    have z : C.dRDelbar (w+v) = 0 := by rw [map_add,e]; exact neg_add_cancel _
    exact ⟨C.dR_good _ _,Eventually.of_forall fun y ↦ (r y).right,
      Eventually.of_forall (congrFun (congrArg Subtype.val z))⟩
  · rw [add_sub_cancel_right]
    refine p.bound b ((p.scale k).nrm_upper hf (pow_pos hL k) ?_)
    intro x hx
    rw [exp_k]
    exact pow_le_pow_left₀ hL.le (small x ((C.supp_neg _).subset hx)) _

end Potential

/-! ## Full metric construction -/

lemma full (g : Kahler C)
    {ρ : X → ℝ} (h : C.Smooth (Room ℝ) ρ)
    (exhaust : ∀ b, IsCompact {x | ρ x ≤ b})
    {B : ℝ} (hB : 0 < B)
    (bound : ∀ x, g.length (C.redD ρ) x ≤ B) :
    Full g := by
  intro K hK ε he
  obtain ⟨a,ha⟩ := (hK.image h.continuous).bddAbove
  obtain ⟨u,b,hu,r,i,o,d⟩ := slow_cutoff a (div_pos he hB)
  have su := Stage.smooth_room_iff.mpr hu
  let w : Weight C.toStage := ⟨_,h.trans su⟩
  refine ⟨w,⟨fun _ ↦ r _, ?_⟩,fun x hx ↦ i _ (ha ⟨x,hx,rfl⟩),fun x ↦ ?_⟩
  · let := C.t2
    exact HasCompactSupport.of_support_subset_isCompact (exhaust b)
      (fun _ hx ↦ le_of_not_gt (fun gt ↦ hx (o _ gt)))
  · have du := (hu.differentiable (by simp) (ρ x)).hasDerivAt
    change (g.herm _).length (C.redD (fun y ↦ u (ρ y)) x) ≤ _
    rw [C.redD_comp (h x) (su _) du,Herm.length_smul,Complex.norm_real]
    exact (mul_le_mul (d _) (bound _) (g.length_nonneg ..) (div_pos he hB).le).trans_eq
      (div_mul_cancel₀ ε hB.ne')

lemma potential {t : X → ℝ} (ht : ∀ x, C.StrictPSH t x)
    (h1 : ∀ x, 1 < t x) (exhaust : ∀ b, IsCompact {x | Real.log (t x) ≤ b}) :
    ∃ p : Potential C, ∀ x, p.φ x = t x - Real.log (t x) := by
  let ρ := fun x ↦ Real.log (t x)
  have hn x := (zero_lt_one.trans (h1 x)).ne'
  have sm : C.Smooth (Room ℝ) t := fun x ↦ (ht x).smooth
  have sr := sm.log hn
  have type := C.both_iff_forall.mp (C.both_blueD ρ)
  have e x : C.curvature (t - ρ) x =
      (((1 - (t x)⁻¹:ℝ):ℂ)) • C.curvature t x + leviSq (C.blueD ρ x) := by
    rw [map_sub,Pi.sub_apply,C.curvature_log (sm x) (hn x),
      C.blueD_log (sm x) (hn x), leviSq_smul,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,Complex.ofReal_neg,neg_smul,
      Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]
    abel
  have h x v hv := mul_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ (h1 x))) ((ht x).pos v hv)
  have strict x : C.StrictPSH (t - ρ) x := by
    refine ⟨(sm.sub sr) x, fun v hv ↦ ?_⟩
    change 0 < levi _ v _
    rw [e,map_add,levi_smul_real,levi_sq (type x)]
    exact add_pos_of_pos_of_nonneg (h x v hv) (by positivity)
  obtain ⟨n,hd⟩ := C.dim_bound
  let g := Kahler.ofPotential _ strict
  refine ⟨⟨g,full g sr exhaust (B := n+1) (by positivity) ?_,⟨_,sm.sub sr⟩,rfl⟩,
    fun _ ↦ rfl⟩
  intro x
  change g.length (C.redD ρ) x ≤ _
  rw [← C.bar_blueD,g.length_bar]
  refine (length_le (g.herm x) (type x) ?_).trans
    (add_le_add (Nat.cast_le.mpr (hd x)) le_rfl)
  intro v
  by_cases hv : v = 0
  · simp [hv,levi_apply]
  change _ ≤ levi _ _ (C.curvature (t - ρ) x)
  rw [e,map_add,levi_smul_real]
  exact le_add_of_nonneg_left (h x v hv).le

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK
