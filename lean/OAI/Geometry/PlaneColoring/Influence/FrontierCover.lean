module

public import OAI.Geometry.PlaneColoring.LimitingFrontier

/-!
# A product covering

Facts on lifting pairs of angles to (half-angle, real angle), with a weighted
sup distance so both coordinates measure turns. Includes the highest lift lemma.
-/

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Influence

open Set Filter _root_.Topology Pants

abbrev Angles := UnitAddCircle × UnitAddCircle
abbrev Sheet := UnitAddCircle × ℝ

def angles (a : Sheet) : Angles := (a.1 + a.1, a.2)
def mate (a : Sheet) : Sheet := (a.1 + ((1/2 : ℝ) : UnitAddCircle), a.2)
def gap (a b : Sheet) : ℝ := max (2 * dist a.1 b.1) (dist a.2 b.2)

theorem angles_mate (a : Sheet) : angles (mate a) = angles a := by
  refine Prod.ext ?_ rfl
  dsimp [angles, mate]
  rw [add_add_add_comm, ← AddCircle.coe_add, add_halves, AddCircle.coe_period, add_zero]

theorem mate_mate (a : Sheet) : mate (mate a) = a := by
  refine Prod.ext ?_ rfl
  dsimp [mate]
  rw [add_assoc, ← AddCircle.coe_add, add_halves, AddCircle.coe_period, add_zero]

theorem gap_self (a : Sheet) : gap a a = 0 := by simp [gap]
theorem gap_symm (a b : Sheet) : gap a b = gap b a := by simp [gap, dist_comm]

theorem gap_mate (a b : Sheet) : gap (mate a) (mate b) = gap a b := by
  simp only [gap, mate, dist_add_right]

theorem mate_distance (a : Sheet) : gap (mate a) a = 1 := by
  simp only [gap, mate, dist_eq_norm, add_sub_cancel_left, AddCircle.norm_half_period_eq,
    sub_self, norm_zero]
  norm_num

theorem dist_le_gap (a b : Sheet) : dist a b ≤ gap a b := by
  rw [Prod.dist_eq]
  exact max_le_max (by linarith [dist_nonneg (x := a.1) (y := b.1)]) le_rfl

theorem gap_triangle (a b c : Sheet) : gap a c ≤ gap a b + gap b c := by
  refine max_le ?_ ((dist_triangle ..).trans (add_le_add (le_max_right ..) (le_max_right ..)))
  calc
    _ ≤ 2 * dist a.1 b.1 + 2 * dist b.1 c.1 := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (dist_triangle ..) (by norm_num)
    _ ≤ _ := add_le_add (le_max_left ..) (le_max_left ..)

theorem continuous_angles : Continuous angles :=
  (continuous_fst.add continuous_fst).prodMk ((AddCircle.continuous_mk' _).comp continuous_snd)

theorem small_gap (a : Sheet) {η : ℝ} (h : 0 < η) : ∀ᶠ b in 𝓝 a, gap a b < η := by
  have : Continuous (gap a) := by unfold gap; fun_prop
  rw [← gap_self a] at h
  exact (this.tendsto a).eventually (gt_mem_nhds h)

private lemma representative (x : UnitAddCircle) : ∃ r : ℝ, (r : UnitAddCircle) = x ∧ |r| = ‖x‖ := by
  obtain ⟨s⟩ := x
  refine ⟨s - round s, ?_, UnitAddCircle.norm_eq.symm⟩
  have : (((round s : ℝ)) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).2 ⟨round s, by simp⟩
  rw [AddCircle.coe_sub, this, sub_zero]
  rfl

/-- Choose nearest representatives coordinatewise. -/
theorem lift_close (a : Sheet) (x : Angles) :
    ∃ b : Sheet, angles b = x ∧ gap a b = dist (angles a) x := by
  obtain ⟨u,hu,du⟩ := representative (x.1 - (a.1 + a.1))
  obtain ⟨v,hv,dv⟩ := representative (x.2 - a.2)
  refine ⟨(a.1 + ((u/2 : ℝ) : UnitAddCircle), a.2 + v), Prod.ext ?_ ?_, ?_⟩
  · dsimp [angles]
    rw [add_add_add_comm, ← AddCircle.coe_add, add_halves, hu, add_sub_cancel]
  · dsimp [angles]
    rw [hv, add_sub_cancel]
  · rw [gap_symm, dist_comm, Prod.dist_eq]
    simp only [gap, angles, dist_eq_norm, add_sub_cancel_left, Real.norm_eq_abs]
    rw [dv, ← du, (AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).2, abs_div, abs_two]
    · rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    · rw [abs_div, abs_two, du]
      have := AddCircle.norm_le_half_period 1 (x := x.1 - (a.1+a.1)) one_ne_zero
      linarith [abs_one (α := ℝ)]

private lemma real_unique {r : ℝ} (e : (r : UnitAddCircle) = 0) (h : |r| < 1) : r = 0 := by
  obtain ⟨n,rfl⟩ := (AddCircle.coe_eq_zero_iff _).1 e
  rw [zsmul_eq_mul, mul_one] at h ⊢
  have : |n| < 1 := by exact_mod_cast h
  rw [abs_lt] at this
  exact_mod_cast (show n = 0 by omega)

private lemma sheet_unique {a b : Sheet} (e : angles a = angles b) (h : gap a b < 1) : a = b := by
  obtain ⟨r,er,dr⟩ := representative (a.1 - b.1)
  apply Prod.ext
  · have hr : r+r = 0 := real_unique (by
      rw [AddCircle.coe_add, er, sub_add_sub_comm, sub_eq_zero]
      exact congrArg Prod.fst e) (by
      rw [← two_mul, abs_mul, abs_two, dr, ← dist_eq_norm]
      exact lt_of_le_of_lt (le_max_left ..) h)
    have : r = 0 := by linarith
    rw [this, AddCircle.coe_zero] at er
    exact sub_eq_zero.mp er.symm
  · refine sub_eq_zero.mp (real_unique ?_ ?_)
    · rw [AddCircle.coe_sub, sub_eq_zero]
      exact congrArg Prod.snd e
    · rw [← Real.dist_eq]
      exact lt_of_le_of_lt (le_max_right ..) h

/-- Below an injectivity threshold, the sheets also realize the distance downstairs. -/
theorem gap_eq {a b : Sheet} (h : dist (angles a) (angles b) + gap a b < 1) :
    gap a b = dist (angles a) (angles b) := by
  obtain ⟨c,e,d⟩ := lift_close a (angles b)
  have : gap c b < 1 := lt_of_le_of_lt (gap_triangle c a b) (by rwa [gap_symm c a, d])
  rwa [sheet_unique e this] at d

/-- Bundle over a base. -/
def bundle (f : ℂ → Angles) (S : Set ℂ) : Set (ℂ × Sheet) :=
  {p | p.1 ∈ S ∧ angles p.2 = f p.1}

variable {f : ℂ → Angles} {S : Set ℂ}

theorem closed_bundle (hc : IsClosed S) (hf : ContinuousOn f S) : IsClosed (bundle f S) :=
  (hc.preimage continuous_fst).isClosed_eq
    (continuous_angles.comp continuous_snd).continuousOn
    (hf.comp continuous_fst.continuousOn (fun _ h => h))

private lemma open_bundle (hf : ContinuousOn f S) {p} (hp : p ∈ bundle f S)
    {A : Set (ℂ × Sheet)} (hA : A ∈ 𝓝 p) :
    ∀ᶠ y in 𝓝[S] p.1, y ∈ Prod.fst '' (bundle f S ∩ A) := by
  obtain ⟨ε,hε,hA⟩ := Metric.mem_nhds_iff.mp hA
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds p.1 hε),
    hf _ hp.1 (Metric.ball_mem_nhds _ hε)] with y hy dy fy
  change dist y p.1 < ε at dy
  change dist (f y) (f p.1) < ε at fy
  obtain ⟨b,e,d⟩ := lift_close p.2 (f y)
  refine ⟨(y,b), ⟨⟨hy,e⟩, hA ?_⟩, rfl⟩
  rw [Metric.mem_ball, Prod.dist_eq]
  apply max_lt dy
  exact lt_of_le_of_lt (dist_le_gap b p.2) (by rwa [gap_symm, d, hp.2, dist_comm])

/-- A compact, relatively clopen part of a bundle has clopen projection,
which admits a real lift by taking the highest sheets. -/
theorem project (hc : IsClosed S) (hf : ContinuousOn f S)
    {A} (hsub : A ⊆ bundle f S) (hA : IsCompact A) (hcl : IsClosed (bundle f S \ A)) :
    IsClosed (S \ Prod.fst '' A) ∧ RealLift (fun x => (f x).2) (Prod.fst '' A) := by
  let K := Prod.fst '' A
  have lower {p} (hp : p ∈ A) {U} (hU : U ∈ 𝓝 p) :
      ∀ᶠ y in 𝓝[S] p.1, y ∈ Prod.fst '' (A ∩ U) := by
    have hp' : p ∈ (bundle f S \ A)ᶜ := fun h => h.2 hp
    refine (open_bundle hf (hsub hp) (inter_mem hU (hcl.isOpen_compl.mem_nhds hp'))).mono ?_
    rintro _ ⟨q,⟨hq,hU,h⟩,rfl⟩
    exact ⟨q,⟨of_not_not fun hn => h ⟨hq,hn⟩,hU⟩,rfl⟩
  have Ksub : K ⊆ S := by rintro _ ⟨p,hp,rfl⟩; exact (hsub hp).1
  constructor
  · refine isClosed_iff_frequently.mpr fun x hx =>
      ⟨isClosed_iff_frequently.mp hc _ (hx.mono fun _ h => h.1), ?_⟩
    rintro ⟨p,hp,rfl⟩
    apply hx
    have h : ∀ᶠ y in 𝓝[S] p.1, y ∈ K := by simpa [K] using lower hp univ_mem
    exact (eventually_nhdsWithin_iff.mp h).mono fun _ hy hy' => hy'.2 (hy hy'.1)
  let t (p : ℂ × Sheet) := p.2.2
  have ht : Continuous t := continuous_snd.comp continuous_snd
  have ex (x : ℂ) : ∃ r, x ∈ K →
      (∃ p ∈ A, p.1 = x ∧ t p = r) ∧ ∀ q ∈ A, q.1 = x → t q ≤ r := by
    by_cases hx : x ∈ K
    · obtain ⟨p,⟨hp,hp'⟩,h⟩ := (hA.inter_right
        (isClosed_eq continuous_fst (continuous_const (y := x)))).exists_isMaxOn
          (by obtain ⟨q,hq,hq'⟩ := hx; exact ⟨q,hq,hq'⟩) ht.continuousOn
      exact ⟨_,fun _ => ⟨⟨p,hp,hp',rfl⟩,fun _ hq hq' => h ⟨hq,hq'⟩⟩⟩
    · exact ⟨0,fun h => (hx h).elim⟩
  choose r hr using ex
  refine ⟨r, fun x hx => tendsto_order.mpr ⟨?_,?_⟩, fun x hx => ?_⟩
  · intro c hc
    obtain ⟨p,hp,rfl,e⟩ := (hr x hx).1
    rw [← e] at hc
    filter_upwards [self_mem_nhdsWithin,
      (lower hp (ht.tendsto _ (lt_mem_nhds hc))).filter_mono (nhdsWithin_mono _ Ksub)]
      with y hy hy'
    obtain ⟨q,⟨hq,hq'⟩,rfl⟩ := hy'
    exact lt_of_lt_of_le hq' ((hr _ hy).2 _ hq rfl)
  · intro c hc
    have hn : (Prod.fst '' (A ∩ {p | c ≤ t p}))ᶜ ∈ 𝓝 x := by
      apply ((hA.inter_right (isClosed_le continuous_const ht)).image
        continuous_fst).isClosed.isOpen_compl.mem_nhds
      rintro ⟨p,⟨hp,hp'⟩,rfl⟩
      exact not_le.mpr hc (le_trans hp' ((hr _ hx).2 p hp rfl))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hn] with y hy hy'
    obtain ⟨p,hp,rfl,e⟩ := (hr y hy).1
    rw [← e]
    exact lt_of_not_ge fun h => hy' ⟨p,⟨hp,h⟩,rfl⟩
  · obtain ⟨p,hp,rfl,e⟩ := (hr x hx).1
    rw [← e]
    exact congrArg Prod.snd (hsub hp).2

end OAI.Geometry.PlaneColoring.Influence
