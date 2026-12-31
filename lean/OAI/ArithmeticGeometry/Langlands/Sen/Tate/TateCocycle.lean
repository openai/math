module

public import OAI.ArithmeticGeometry.Langlands.Sen.Tate.TateDifference
public import OAI.ArithmeticGeometry.Langlands.Sen.LogCyclo

/-!
# Tate cohomology deduction

Using acyclicity on the cyclotomic kernel (separate argument).
-/

namespace OAI.ArithmeticGeometry.Langlands.Sen.Tate

open NumberTheory.Langlands RingTheory.Langlands

open Filter Topology

variable {p : ℕ} [hp : Fact p.Prime] {H : Subgroup (Gp p)}

local notation "χ" => cycloQ ℚ_[p] p

public lemma closure_powers {x : ℚ_[p]} (h0 : 0 < ‖x - 1‖) (hx : ‖x - 1‖ < pExpRadius p)
    {y : ℚ_[p]} (hy : ‖y - 1‖ ≤ ‖x - 1‖) :
    y ∈ closure (Set.range fun n : ℕ ↦ x ^ n) := by
  have hx' := hx.trans (pExpRadius_lt_one p)
  have hy' := hy.trans_lt hx
  have hn : 0 < ‖pLog x‖ := by rwa [norm_pLog p hx]
  let z : ℤ_[p] := ⟨pLog y / pLog x, by
    rwa [norm_div, div_le_one hn, norm_pLog p hx, norm_pLog p hy']⟩
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n, h⟩ := PadicInt.denseRange_natCast.exists_dist_lt z (div_pos hε hn)
  change dist (pLog y / pLog x)
    ((n : ℤ_[p]) : ℚ_[p]) < _ at h
  refine ⟨_, ⟨n, rfl⟩, ?_⟩
  rw [dist_eq_norm, ← norm_pLog_sub_pLog p hy'
      ((norm_pow_sub_one_le hx'.le n).trans_lt hx), pLog_pow p hx', nsmul_eq_mul]
  rwa [PadicInt.coe_natCast, dist_eq_norm, div_sub' (norm_pos_iff.mp hn),
      mul_comm (pLog x),
      norm_div, div_lt_div_iff_of_pos_right hn] at h

private lemma log_zero {g : Gp p} (h : χ g = 1) : logCyclo g = 0 := by
  rw [logCyclo_of_near (by simp [h]), h, pLog_one]

private lemma pick [AxAPI] (ho : IsOpen (H : Set (Gp p))) (n : ℤ) :
    ∃ (g : H) (B : ℝ), Gap g B ∧ 1 ≤ B ∧
      ‖χ g ^ n - 1‖ * (p^2 * B) ≤ 1/2 ∧
      0 < ‖χ g - 1‖ ∧ ‖χ g - 1‖ < pExpRadius p ∧ logCyclo (g : Gp p) ≠ 0 ∧
      (n ≠ 0 → χ g ^ n ≠ 1) := by
  obtain ⟨B, hB, h⟩ := gap ho
  have hc : Continuous (fun g : H ↦ χ g) :=
    (χ).continuous.comp continuous_subtype_val
  have h1 : ∀ᶠ g : H in 𝓝 1, ‖χ g - 1‖ < pExpRadius p :=
    (hc.sub continuous_const).norm.continuousAt.eventually
      (gt_mem_nhds (by simpa using pExpRadius_pos p))
  have hc' := (hc.zpow₀ n (fun _ ↦ Or.inl (cycloQ_ne_zero _ _)))
  have h2 : ∀ᶠ g : H in 𝓝 1, ‖χ g ^ n - 1‖ * (p^2 * B) ≤ 1/2 :=
    (((hc'.sub continuous_const).norm).mul continuous_const).continuousAt.eventually
      (ge_mem_nhds (by simp))
  have hopen : IsOpenMap (fun g : H ↦ χ g) :=
    (isOpenMap_cycloQ p).comp ho.isOpenMap_subtype_val
  have hm := hopen.image_mem_nhds (h.and (h1.and h2))
  simp only [Subgroup.coe_one, map_one] at hm
  obtain ⟨_, ⟨g, ⟨hg, hx, ha⟩, rfl⟩, hne⟩ :=
    Filter.nonempty_of_mem (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds hm)
      (self_mem_nhdsWithin (s := {(1 : ℚ_[p])}ᶜ)))
  have h0 := norm_pos_iff.mpr (sub_ne_zero.mpr (show χ g ≠ 1 from hne))
  have hx' := hx.trans (pExpRadius_lt_one p)
  have hl : pLog (χ g) ≠ 0 := norm_pos_iff.mp (by rwa [norm_pLog p hx])
  refine ⟨g, B, hg, hB, ha, h0, hx, (by rwa [logCyclo_of_near hx']), fun hn e ↦ ?_⟩
  have hw : χ g ^ n.natAbs = 1 := by
    rcases n with k | k
    · simpa using e
    · simpa using e
  have ht := pLog_pow p hx' n.natAbs
  rw [hw, pLog_one, nsmul_eq_mul] at ht
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn)) hl ht.symm

public theorem h0 [AxAPI] : TateH0 where
  invariant ho _ hx := fixed_of_open ho hx
  twist {p} hp {H} ho {n} hn {x} hx := by
    obtain ⟨g, _, hg, hB, ha, -, -, -, hne⟩ := pick ho n
    refine hg.twist_kernel hB ha (hne hn) (mem_fixed.mpr ?_) (hx g)
    intro k e
    simpa [e] using hx k

/-! Cocycles. -/

/-- Acyclicity on the cyclotomic kernel, to be proved by almost trace. -/
@[expose] public def Acyclic : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {H : Subgroup (Gp p)}, IsOpen (H : Set (Gp p)) →
    ∀ {f : ker H → Cp p}, Continuous f → (∀ g h, f (g * h) = f g + g • f h) →
      ∃ x : Cp p, ∀ g, f g = g • x - x

private def Cocy (n : ℤ) (f : H → Cp p) : Prop :=
  ∀ g h, f (g*h) = f g + χ g ^ n • g • f h

private def Reduced (f : H → Cp p) : Prop :=
  ∀ g : H, χ g = 1 → f g = 0

private noncomputable def d (n : ℤ) (x : Cp p) (g : H) :=
  χ g ^ n • g • x - x

variable {n : ℤ} {f f' : H → Cp p}

private lemma Cocy.sub (hf : Cocy n f) (hf' : Cocy n f') : Cocy n (f-f') := by
  intro g h
  simp only [Pi.sub_apply, hf g h, hf' g h, smul_sub]
  abel

private lemma cocy_d (n : ℤ) (x : Cp p) : Cocy n (d (H := H) n x) := by
  intro g h
  simp only [d, Subgroup.coe_mul, map_mul, mul_zpow, mul_smul, smul_sub]
  rw [smul_comm g (χ h ^ n)]
  abel

private lemma d_add (n : ℤ) (x y : Cp p) :
    d (H := H) n (x+y) = d n x + d n y := by
  ext g
  simp only [d, Pi.add_apply, smul_add]
  abel

private lemma Reduced.adjust (hr : Reduced f) (n : ℤ)
    {x : Cp p} (hx : x ∈ fixed H) : Reduced (f - d n x) := by
  intro g hg
  rw [Pi.sub_apply, d, hr g hg, hg, one_zpow, one_smul,
      mem_fixed.mp hx g hg, sub_self, sub_self]

private lemma Cocy.eq (hf : Cocy n f) (hr : Reduced f)
    {g h : H} (e : χ g = χ h) : f g = f h := by
  have he : χ (h⁻¹*g : H) = 1 := by
    rw [Subgroup.coe_mul, map_mul, e, ← map_mul]; simp
  rw [← mul_inv_cancel_left h g, hf, hr _ he, smul_zero, smul_zero, add_zero]

private lemma Cocy.fixed (hf : Cocy n f) (hr : Reduced f) (h : H) :
    f h ∈ fixed H := by
  refine mem_fixed.mpr fun g e ↦ ?_
  have hh : f (g*h) = f h := hf.eq hr (by rw [Subgroup.coe_mul, map_mul, e, one_mul])
  rwa [hf, hr g e, e, one_zpow, one_smul, zero_add] at hh

private lemma Cocy.comm (hf : Cocy n f) (hr : Reduced f) (g h : H) :
    χ g ^ n • g • f h - f h = χ h ^ n • h • f g - f g := by
  have e : f (g*h) = f (h*g) := hf.eq hr (by simp [mul_comm])
  rw [hf, hf] at e
  rw [sub_eq_sub_iff_add_eq_add, add_comm, e, add_comm]

private lemma reduce (ha : Acyclic) (ho : IsOpen (H : Set (Gp p)))
    (hc : Continuous f) (hf : Cocy n f) :
    ∃ x : Cp p, Reduced (f - d n x) := by
  let F (g : ker H) := f g
  have hF (g h : ker H) : F (g*h) = F g + g • F h := by
    change f (g.val * h.val) = _
    rw [hf, (mem_ker _).mp g.property, one_zpow, one_smul]
    rfl
  obtain ⟨x, hx⟩ := ha ho (hc.comp continuous_subtype_val) hF
  refine ⟨x, fun g hg ↦ ?_⟩
  rw [Pi.sub_apply, d, hg, one_zpow, one_smul, sub_eq_zero]
  exact hx ⟨g, (mem_ker _).mpr hg⟩

private lemma twist [AxAPI] (hacy : Acyclic) (ho : IsOpen (H : Set (Gp p))) (hn : n ≠ 0)
    (hc : Continuous f) (hf : Cocy n f) :
    ∃ x : Cp p, ∀ g, f g = d n x g := by
  obtain ⟨g, _, hg, hB, ha, -, -, -, hne⟩ := pick ho n
  obtain ⟨x, hr⟩ := reduce hacy ho hc hf
  obtain ⟨y, hy, he⟩ :=
    hg.twist_solve hB ha (hne hn) ((hf.sub (cocy_d n x)).fixed hr g)
  let F := f - d n (x+y)
  have hFeq : F = f - d n x - d n y := by rw [sub_sub, ← d_add]
  have hzero : F g = 0 := by rw [hFeq, Pi.sub_apply, sub_eq_zero]; exact he
  have hF : Cocy n F := hf.sub (cocy_d _ _)
  have hred : Reduced F := by rw [hFeq]; exact hr.adjust n hy
  refine ⟨x+y, fun h ↦ sub_eq_zero.mp ?_⟩
  change F h = 0
  apply hg.twist_kernel hB ha (hne hn) (hF.fixed hred _)
  rw [← sub_eq_zero, hF.comm hred, hzero, smul_zero, smul_zero, sub_self]

private lemma Cocy.zero (hf : Cocy 0 f) (a b : H) :
    f (a*b) = f a + a • f b := by rw [hf a b, zpow_zero, one_smul]

/-- Residual untwisted cocycle vanishing at `g`: kernel open, so use finite averaging. -/
private lemma residual (ho : IsOpen (H : Set (Gp p)))
    (hc : Continuous f) (hf : Cocy 0 f) (hr : Reduced f)
    (g : H) (h0 : 0 < ‖χ g - 1‖) (hx : ‖χ g - 1‖ < pExpRadius p)
    (hg : f g = 0) :
    ∃ x : Cp p, ∀ h : H, f h = h • x - x := by
  have : CompactSpace H :=
    isCompact_iff_compactSpace.mp (H.isClosed_of_isOpen ho).isCompact
  have h1 : f 1 = 0 := hr _ (by simp)
  let U : Subgroup H := {
    carrier := {a | f a = 0}
    one_mem' := h1
    mul_mem' := by
      intro a b ha hb
      change f a = 0 at ha
      change f b = 0 at hb
      change f _ = _
      rw [hf.zero, ha, hb, smul_zero, add_zero]
    inv_mem' := by
      intro a ha
      change f a = 0 at ha
      change f _ = _
      simpa [h1, ha] using (hf.zero a⁻¹ a).symm
  }
  have hχ : Continuous (fun g : H ↦ χ g) :=
    (χ).continuous.comp continuous_subtype_val
  have him : IsClosed ((fun g : H ↦ χ g) '' (U : Set H)) :=
    hχ.isClosedMap _ (isClosed_eq hc continuous_const)
  have hopen : IsOpen (U : Set H) := by
    apply U.isOpen_of_mem_nhds
    filter_upwards [hχ.continuousAt
      (show Metric.ball 1 ‖χ g - 1‖ ∈ 𝓝 (χ (1 : H)) by
        simpa using Metric.ball_mem_nhds (1 : ℚ_[p]) h0)] with k hk
    have hle : ‖χ k - 1‖ ≤ ‖χ g - 1‖ := by
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.mp hk).le
    have hp : Set.range (fun n : ℕ ↦ χ g ^ n) ⊆ (fun g : H ↦ χ g) '' (U : Set H) := by
      rintro _ ⟨n, rfl⟩
      exact ⟨g^n, U.pow_mem hg n, by simp⟩
    obtain ⟨a, ha, he⟩ := him.closure_subset_iff.mpr hp (closure_powers h0 hx hle)
    exact (hf.eq hr he.symm).trans ha
  let I := H ⧸ U
  have : Finite I := U.quotient_finite_of_isOpen hopen
  let : Fintype I := Fintype.ofFinite I
  let z := ∑ i : I, f i.out
  have he (h : H) : Fintype.card I • f h + h • z = z := by
    unfold z
    rw [← Finset.card_univ, ← Finset.sum_const,
        Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Fintype.sum_equiv (MulAction.toPerm h) _ _ (fun i ↦ ?_)
    obtain ⟨a, ha, ea⟩ := coset_shift U h i
    change f a = 0 at ha
    change _ = f (h • i).out
    rw [← hf.zero, ea, hf.zero, ha, smul_zero, add_zero]
  refine ⟨(Fintype.card I : ℚ_[p])⁻¹ • (-z), fun h ↦ ?_⟩
  have e : h • (-z) - -z = (Fintype.card I : ℚ_[p]) • f h := by
    rw [Nat.cast_smul_eq_nsmul, eq_sub_iff_add_eq.mpr (he h), smul_neg]
    abel
  rw [smul_comm, ← smul_sub, e, inv_smul_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

private lemma gap_zero {g : H} {B : ℝ} (hg : Gap g B)
    {x : Cp p} (hx : x ∈ fixed H) {c : Cp p} (he : g • x - x = c)
    (hc : g • c = c) : c = 0 := by
  subst c
  have h := hg x hx _ (sub_mem (fixed_action hx _) hx) hc
  rwa [sub_self, norm_zero, mul_zero, norm_le_zero_iff] at h

private lemma central {g : H} {B : ℝ} (hg : Gap g B) (hf : Cocy 0 f) (hr : Reduced f)
    (hfix : g • f g = f g) (k : H) : k • f g = f g := by
  have e := hf.comm hr g k
  rw [zpow_zero, zpow_zero, one_smul, one_smul] at e
  apply sub_eq_zero.mp (gap_zero hg (hf.fixed hr _) e ?_)
  have he : g • k • f g = k • g • f g := by
    rw [← mul_smul, ← mul_smul]
    exact fixed_eq (hf.fixed hr g) (by rw [Subgroup.coe_mul, map_mul,
      Subgroup.coe_mul, map_mul, mul_comm])
  rw [smul_sub, he, hfix]

private lemma split [AxAPI] (hacy : Acyclic) (ho : IsOpen (H : Set (Gp p)))
    (hc : Continuous f) (hf : Cocy 0 f) :
    ∃ c x : Cp p, (∀ g : H, g • c = c) ∧
      ∀ g : H, f g = logCyclo (g : Gp p) • c + (g • x - x) := by
  obtain ⟨g, _, hg, hB, ha, h0, hx, hlog, -⟩ := pick ho 0
  obtain ⟨x, hr⟩ := reduce hacy ho hc hf
  rw [zpow_zero] at ha
  obtain ⟨y, hy, c, -, hgc, he⟩ :=
    hg.decomp hB ha ((hf.sub (cocy_d 0 x)).fixed hr g)
  let F := f - d 0 (x+y)
  have hFeq : F = f - d 0 x - d 0 y := by rw [sub_sub, ← d_add]
  have hF : Cocy 0 F := hf.sub (cocy_d _ _)
  have hred : Reduced F := by rw [hFeq]; exact hr.adjust 0 hy
  have he' : F g = -c := by
    rw [hFeq, Pi.sub_apply, he, d, zpow_zero, sub_right_comm, sub_self, zero_sub]
  let b := (logCyclo (g : Gp p))⁻¹ • F g
  have hb (k : H) : k • b = b := by
    unfold b
    rw [smul_comm, central hg hF hred (by rw [he', smul_neg, hgc])]
  let L (k : H) := logCyclo (k : Gp p) • b
  have hL : Cocy 0 L := by
    intro j k
    unfold L
    rw [Subgroup.coe_mul, logCyclo_mul, add_smul, zpow_zero, one_smul, smul_comm j, hb]
  have hc' : Continuous (F-L) := by
    have hd : Continuous (d (H := H) 0 (x+y)) := by
      unfold d
      simp only [zpow_zero, one_smul]
      fun_prop
    exact (hc.sub hd).sub ((continuous_logCyclo.comp continuous_subtype_val).smul continuous_const)
  have hr' : Reduced (F-L) := by
    intro k hk
    rw [Pi.sub_apply, hred k hk]
    unfold L
    rw [log_zero hk, zero_smul, sub_self]
  have hz : (F-L) g = 0 := by rw [Pi.sub_apply]; unfold L b; rw [smul_inv_smul₀ hlog, sub_self]
  obtain ⟨u, hu⟩ := residual ho hc' (hF.sub hL) hr' g h0 hx hz
  refine ⟨b, u+(x+y), hb, fun k ↦ ?_⟩
  have e := hu k
  unfold F at e
  rw [Pi.sub_apply, Pi.sub_apply, d, zpow_zero, one_smul, sub_eq_iff_eq_add,
      sub_eq_iff_eq_add] at e
  rw [e, smul_add k u]
  unfold L
  abel

private lemma nonsplit [AxAPI] (ho : IsOpen (H : Set (Gp p))) :
    ¬ ∃ x : Cp p, ∀ g : H, g • x - x = algebraMap ℚ_[p] (Cp p) (logCyclo (g : Gp p)) := by
  rintro ⟨x, hx⟩
  have hm : x ∈ fixed H := by
    refine mem_fixed.mpr fun k h ↦ sub_eq_zero.mp ?_
    rw [hx, log_zero h, map_zero]
  obtain ⟨g, _, hg, -, -, -, -, hl, -⟩ := pick ho 0
  have h := gap_zero hg hm (hx g) (Cp.smul_algebraMap_base p g.val _)
  exact hl ((map_eq_zero _).mp h)

public theorem h1 [AxAPI] (hacy : Acyclic) : TateH1 where
  nontrivial ho := nonsplit ho
  untwisted ho _ hc hf := split hacy ho hc (fun j k ↦ by simpa using hf j k)
  twist ho _ hn _ hc hf := twist hacy ho hn hc hf

end OAI.ArithmeticGeometry.Langlands.Sen.Tate
