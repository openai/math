module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KS2.CommonEmptyPeterKRev
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterKExpansion

/-!
# Spherical elliptic theory

Construction of the partial inverse by spectral calculus.
For its exact price bound (no derivative loss), the symbol's two-power
decay versus the projector's one-power growth gives an absolutely
summable estimate up to a logarithmic loss. The logarithm costs zero
in price: implement this via finitely many shells of arbitrarily small
positive price width.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KS2

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Ultra Set

variable [Zoom]

/-! ## One-power decay costs nothing to sum -/

private def cutoff (r : ℝ) (n : K) : K := max 0 (min 1 (2 - mon r * |n|))

private theorem cut_price (r : ℝ) (n) : Price 0 (cutoff r n) :=
  Price.one.of_abs_le (by
    rw [abs_one, abs_of_nonneg (le_max_left ..)]
    exact max_le zero_le_one (min_le_left ..))

private theorem cut_one {r : ℝ} {n} (h : High (-r) n) : cutoff r n = 1 := by
  have h' := h.abs_lt_mon
  have : mon r * |n| ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left h'.le (mon_pos r).le).trans
    rw [← mon_add, add_neg_cancel, mon_zero]
  rw [cutoff, min_eq_left (by linarith only [this]), max_eq_right zero_le_one]

private theorem cut_small {r : ℝ} {n} (h : cutoff r n ≠ 0) : Price (-r) n := by
  have h' := lt_of_le_of_ne (le_max_left ..) (Ne.symm h)
  rw [lt_max_iff, or_iff_right (lt_irrefl _), lt_min_iff] at h'
  have hv := sub_pos.mp h'.2
  refine (Price.one.add Price.one |>.mul (ExactPrice.mon r).low.inv |>.of_abs_le ?_) |>.mono ?_
  · rw [one_add_one_eq_two, ← div_eq_mul_inv]
    exact ((le_div_iff₀' (mon_pos r)).mpr hv.le).trans (le_abs_self _)
  · rw [zero_add]

private theorem cut_lifts (r) : Lifts (cutoff r) :=
  (LiftsOn.const 0).max ((LiftsOn.const 1).min
    ((LiftsOn.const 2).sub ((LiftsOn.const (mon r)).mul LiftsOn.id.abs)))

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {R : Type} [Reps B R]

section
variable [AddCommGroup R] [Module ℝ R] [RepsCart B R] [IntegrationTheory]

private theorem shell {p r ε : ℝ} (hr : 0 ≤ r) {w : K → B} (hl : LiftsOn w gridZ.set)
    (hb : ∀ n, CartInt n → Price (p+r-ε) (w n))
    (hs : ∀ n, CartInt n → w n ≠ 0 → Price (-r) n) :
    Price (p-ε) (integralZ gridZ w) :=
  (price_gridZ hl hb hs).mono (by
    rw [min_eq_left (neg_nonpos.mpr hr)]
    rw [show Nat.card (Cart.Index K) = 1 from (Nat.card_unique : Nat.card Unit = 1)]
    push_cast
    exact le_of_eq (by ring))

private theorem shells {p ε : ℝ} (he : 0 < ε) (k : ℕ) {w : K → B}
    (hl : LiftsOn w gridZ.set)
    (hb : ∀ n, CartInt n → ∀ t : ℝ, 0 ≤ t → t = 0 ∨ Low (-t) n → Price (p+t) (w n))
    (hs : ∀ n, CartInt n → w n ≠ 0 → Price (-(k*ε)) n) :
    Price (p-ε) (integralZ gridZ w) := by
  induction k generalizing w with
  | zero =>
    rw [Nat.cast_zero, zero_mul] at hs
    exact shell le_rfl hl (fun n hn =>
      (hb n hn 0 le_rfl (.inl rfl)).mono (sub_le_self _ he.le)) hs
  | succ k ih =>
    let r := (k:ℝ)*ε
    have hr : 0 ≤ r := by unfold r; positivity
    let u n := cutoff r n • w n
    let v n := (1 - cutoff r n) • w n
    have : w = fun n => u n + v n := funext fun n => by
      unfold u v; rw [← add_smul, add_sub_cancel, one_smul]
    rw [this, integralZ_add]
    unfold v
    have hc := (cut_lifts r).mono (subset_univ gridZ.set)
    refine (ih (hc.smul hl) (fun n hn t ht h =>
      (cut_price r n |>.smul (hb n hn t ht h)).mono (zero_add _).symm.le)
      (fun n _ h => cut_small (fun e => h (by rw [e, zero_smul])))).add ?_
    refine shell (r := k.succ * ε) (by positivity)
      (((LiftsOn.const 1).sub hc).smul hl) (fun n hn => ?_) (fun n hn h =>
        hs n hn (fun e => h (by rw [e, smul_zero])))
    by_cases h : High (-r) n
    · rw [cut_one h, sub_self, zero_smul]
      exact .zero
    · exact ((Price.one.sub (cut_price r n)).smul (hb n hn r hr (.inr h))).mono
        (le_of_eq (by unfold r; push_cast; ring))

theorem price_grid_decay {p : ℝ} {w : K → B} (hi : IntegrableZ w gridZ)
    (hb : ∀ n, CartInt n → ∀ t : ℝ, 0 ≤ t → t = 0 ∨ Low (-t) n → Price (p+t) (w n)) :
    Price p (integralZ gridZ w) := by
  obtain ⟨r,hr⟩ := hi.grid_bound
  refine Price.close fun q hq => ?_
  obtain ⟨k,hk⟩ := exists_nat_gt (-r/(p-q))
  rw [div_lt_iff₀ (sub_pos.mpr hq)] at hk
  exact (shells (sub_pos.mpr hq) k hi.lifts hb
    (fun n hn h => (hr n hn h).mono (by linarith only [hk]))).mono (by linarith only)

end

/-! ## The inverse multiplier -/

variable (l : ℕ)

private def gap (n : K) := l*(l+1) - n*(n+1)

private def symbol (n : K) := (gap l n)⁻¹

private theorem integral_gap {n} (hn : IntK n) : IntK (gap l n) :=
  let hl := IntK.natCast l
  (hl.mul (hl.add .one)).sub (hn.mul (hn.add .one))

private theorem int_one {x} (hx : IntK x) (h : x ≠ 0) : (1:K) ≤ |x| := by
  rcases lt_or_gt_of_ne h with h|h
  · rw [abs_of_neg h]
    linarith only [hx.add_one_le .zero h]
  · rw [abs_of_pos h]
    simpa using IntK.zero.add_one_le hx h

private theorem lifts_symbol : LiftsOn (symbol l) labels := by
  have h : LiftsOn (gap l) labels :=
    (LiftsOn.const _).sub (LiftsOn.id.mul (LiftsOn.id.add (.const 1)))
  refine (h.div ((LiftsOn.const 1).max (h.mul h)) (fun _ _ =>
    (lt_of_lt_of_le zero_lt_one (le_max_left ..)).ne')).congr fun n hn => ?_
  change gap l n / max 1 (gap l n * gap l n) = (gap l n)⁻¹
  by_cases e : gap l n = 0
  · simp [e]
  have b := int_one (integral_gap l hn.2) e
  rw [max_eq_right (by rw [← sq, ← sq_abs]; exact one_le_pow₀ b)]
  field_simp

private theorem symbol_decay {n} (hn : IntK n)
    {t} (ht : 0 ≤ t) (h : t = 0 ∨ Low (-t) n) :
    ∃ r : ℝ, 0 ≤ r ∧ Price (-r) n ∧ Price (t+r) (symbol l n) := by
  by_cases hp : Price 0 n
  · have : t = 0 := h.elim id (fun g => le_antisymm (by linarith only [hp.le g]) ht)
    subst t
    refine ⟨0,le_rfl,by simpa,?_⟩
    unfold symbol
    by_cases e : gap l n = 0
    · rw [e,inv_zero]; exact .zero
    · have g : Low 0 (gap l n) := ExactPrice.one.low.of_abs_le (by
        rw [abs_one]; exact int_one (integral_gap l hn) e)
      simpa using g.inv
  obtain ⟨p,he⟩ := exists_exact (Low.of_not hp).ne_zero
  have hp' : p < 0 := lt_of_not_ge (fun h => hp (he.price.mono h))
  refine ⟨-p, neg_nonneg_of_nonpos hp'.le, by simpa using he.price,?_⟩
  have c : Price 0 (l*(l+1):K) := by
    simpa using (Price.natCast (A := K) l).mul ((Price.natCast l).add .one)
  have g : Low (p+p) (gap l n) := by
    unfold gap
    rw [sub_eq_add_neg, add_comm _ (-(_ : K))]
    exact (he.low.mul (he.low.add (Price.one.high hp'))).neg.add
      (c.high (add_neg hp' hp'))
  apply g.inv.mono
  rcases h with h|h
  · linarith only [h,hp']
  · linarith only [he.price.le h]

private theorem label_nat : (l:K) ∈ labels := ⟨Nat.cast_nonneg _, .natCast _⟩

private theorem gap_ne {n} (hn : n ∈ labels) (h : n ≠ (l:K)) : gap l n ≠ 0 := by
  simpa only [neg_mul, ne_eq, neg_inj, gap, sub_eq_zero] using
    eigen_ne (label_nat l) hn h.symm

section linear
omit [Reps B R]

theorem rev_zero : rev l (0 : KS2 → B) = 0 := by
  ext; simp [rev,multiplier,project_zero]

theorem rev_add (f g : KS2 → B) : rev l (f+g) = rev l f + rev l g := by
  ext; simp [rev,multiplier,project_add,smul_add,integralZ_add]

theorem rev_sub (f g : KS2 → B) : rev l (f-g) = rev l f - rev l g := by
  ext; simp [rev,multiplier,project_sub,smul_sub,integralZ_sub]

theorem rev_smul (f : KS2 → B) (z : K) : rev l (z • f) = z • rev l f := by
  ext; simp [rev,multiplier,project_smul,smul_comm _ z,integralZ_smul]

end linear

section
variable [NormedAddCommGroup R] [NormedSpace ℝ R] [RepsCart B R]
variable [TransferTheory] [KBridgeTheory] [GenericTheory] [IntegrationTheory] [KmanTheory]
variable {f : KS2 → B} {r : ℝ}

theorem regular_rev (hr : 0 ≤ r) (hf : RegularZ r f univ) :
    RegularZ r (rev l f) univ :=
  regular_multiplier hr (lifts_symbol l) hf.liftsOn (window_regular hr hf)

theorem smooth_rev (hf : SmoothZ f univ) : SmoothZ (rev l f) univ :=
  let ⟨_,hp⟩ := hf
  ⟨_, regular_rev _ (le_max_left ..) (hp.weaken (le_max_right ..))⟩

private theorem rev_mode (hf : SmoothZ f univ) (n) :
    project n (rev l f) = (gap l n)⁻¹ • project n f :=
  let ⟨_,_,hw⟩ := window_smooth hf (symbol l)
  project_multiplier (lifts_symbol l) hf.liftsOn hw n

theorem price_rev (hf : SmoothZ f univ) {q} (hp : Price q f) :
    Price q (rev l f) := by
  obtain ⟨_,_,hw⟩ := window_smooth hf (symbol l)
  refine fun x => price_grid_decay (modes_integrable (lifts_symbol l) hf.liftsOn hw x) ?_
  intro n hn t ht h
  obtain ⟨r,hr,hp',hs⟩ := symbol_decay l (cartInt_k.mp hn) ht h
  exact (hs.smul (price_project hr hp' hf.liftsOn hp x)).mono (le_of_eq (by ring))

omit [Reps B R] in
private def helm (f : KS2 → B) := lap f + (l*(l+1):K) • f

omit [TransferTheory] [KBridgeTheory] [GenericTheory] [IntegrationTheory] in
private theorem smooth_helm (hf : SmoothZ f univ) : SmoothZ (helm l f) univ :=
  (smooth_lap hf).add ((SmoothZ.const _).smul hf)

omit [GenericTheory] [IntegrationTheory] in
private theorem helm_mode (hf : SmoothZ f univ) (n) :
    project n (helm l f) = gap l n • project n f := by
  rw [helm, project_add, project_smul, project_eigen hf, neg_mul, add_comm, ← add_smul,
    ← sub_eq_add_neg, gap]

theorem lap_rev (hf : SmoothZ f univ) :
    lap (rev l f) + (l*(l+1):K) • rev l f = f - project l f := by
  change helm l (rev l f) = _
  have hs := smooth_rev l hf
  have d := project_deg hf.liftsOn l
  refine eq_smooth (g := f - _) (smooth_helm l hs) (hf.sub (degree_lap d).1) fun n hn => ?_
  rw [helm_mode l hs, rev_mode l hf, project_sub, project_of_deg d]
  split_ifs with h
  · subst n; simp [gap]
  · rw [smul_inv_smul₀ (gap_ne l hn h), sub_zero]

theorem rev_lap (hf : SmoothZ f univ) :
    rev l (lap f + (l*(l+1):K) • f) = f - project l f := by
  rw [← lap_rev l hf]
  change rev l (helm l f) = helm l (rev l f)
  have hs := smooth_helm l hf
  have hr := smooth_rev l hf
  refine eq_smooth (smooth_rev l hs) (smooth_helm l hr) fun n _ => ?_
  rw [rev_mode l hs, helm_mode l hf, helm_mode l hr, rev_mode l hf, smul_comm]

theorem providesRevOn : RevOn l B where
  lap_rev := lap_rev l
  rev_lap := rev_lap l
  normal h := by rw [rev_mode l h]; simp [gap]
  regular := regular_rev l
  smooth := smooth_rev l
  price h := price_rev l h
  zero := rev_zero l
  add _ _ := rev_add ..
  sub _ _ := rev_sub ..
  smul _ _ := rev_smul ..
  liftsOn h g :=
    liftsOn_multiplier (a := fun _ => symbol l) h
      ((lifts_symbol l).comp LiftsOn.id.snd (fun _ h => h.2))
      (fun t ht => window_regular (le_max_left ..) ((g t ht).weaken (le_max_right ..)))
  arc h g :=
    arc_multiplier (a := fun _ => symbol l) h (fun _ _ => .const _)
      (fun _ _ => lifts_symbol l) (fun t ht => (g t ht).liftsOn)
      (fun t ht => window_regular (le_max_left ..) ((g t ht).weaken (le_max_right ..)))
  regular_param hr := regular_multiplier_param hr (lifts_symbol l)

end

/-! ## Poincaré -/

variable [KBridgeTheory] [KmanTheory]
variable {f g : KS2 → K}

section
variable [ArcTheory]

theorem ibp (hf : SmoothZ f univ) (hg : SmoothZ g univ) (i) :
    (∫ᶻ x, kRderiv i f x * g x ∂kProb2) + (∫ᶻ x, f x * kRderiv i g x ∂kProb2) = 0 := by
  rw [← integralZ_add]
  have h : integralZ kProb2 (kRderiv i (fun x => f x * g x)) = 0 := by
    rw [kProb_integral ((hf.mul hg).op _).liftsOn, kArea2_kRderiv i (hf.mul hg), smul_zero]
  rw [← h]
  obtain ⟨_,hf⟩ := hf
  obtain ⟨_,hg⟩ := hg
  refine integralZ_congr fun x _ => ?_
  have hh := (((hf.hol x trivial).has_kRderiv i).mul ((hg.hol x trivial).has_kRderiv i)).difZ
  rw [KSph.toSph_val_self] at hh
  exact hh.symm

theorem energy (hf : SmoothZ f univ) :
    (∫ᶻ x, f x * lap f x ∂kProb2) = -∑ i, ∫ᶻ x, kRderiv i f x ^ 2 ∂kProb2 := by
  simp only [lap_apply, Finset.mul_sum, integralZ_sum, ← Finset.sum_neg_distrib, sq]
  exact Finset.sum_congr rfl fun i _ => eq_neg_of_add_eq_zero_right
    (ibp hf (hf.op (kRderiv i)) i)

end

variable [TransferTheory] [GenericTheory] [IntegrationTheory]

theorem pair_nonneg (hf : SmoothZ f univ) (hg : Lifts g)
    (h : ∀ n ∈ labels, ∀ x, 0 ≤ project n f x * project n g x) :
    0 ≤ ∫ᶻ x, f x * g x ∂kProb2 := by
  change 0 ≤ ∫ᶻ x, f x • g x ∂kProb2
  rw [parseval hf hg]
  obtain ⟨r,hr,hw⟩ := window_smooth hf (fun _ => 1)
  refine gridZ_nonneg ((LiftsOn.integralZ_finite ((liftsOn_project hf.liftsOn).mono ?_ |>.smul
    ((liftsOn_project hg).mono ?_))).integrable_gridZ ⟨-r, ?_⟩) ?_
  · exact fun _ h => ⟨cartInt_k.mp h.1,h.2⟩
  · exact fun _ h => ⟨cartInt_k.mp h.1,h.2⟩
  · intro n _ h
    by_contra hp
    have e (x) : project n f x = 0 := by
      by_contra h
      exact hp (hw.cut x (by simpa)).2
    apply h; simp [e]
  · intro n _
    by_cases hn : n ∈ labels
    · exact integralZ_nonneg
        (((project_deg hf.liftsOn n).1.smul (project_deg hg n).1).integrableZ)
        (fun _ _ => h n hn _)
    · simp [project_none hn]

variable [ArcTheory]

theorem poincare {N : K} (hf : SmoothZ f univ) (hN : 0 ≤ N)
    (hz : ∀ n ∈ labels, n < N → project n f = 0) :
    N*(N+1)*(∫ᶻ x, (f x)^2 ∂kProb2) ≤ ∑ i, (∫ᶻ x, (kRderiv i f x)^2 ∂kProb2) := by
  have hh : 0 ≤ ∫ᶻ x, f x * ((-(N*(N+1))) • f - lap f) x ∂kProb2 := by
    refine pair_nonneg hf (((SmoothZ.const _).smul hf).sub (smooth_lap hf)).liftsOn
      (fun n hn x => ?_)
    rcases lt_or_ge n N with h|h
    · rw [hz n hn h, Pi.zero_apply, zero_mul]
    · rw [project_sub, project_smul, project_eigen hf, ← sub_smul, Pi.smul_apply, smul_eq_mul,
          mul_left_comm]
      have h' : N*(N+1) ≤ n*(n+1) := by have := hn.1; gcongr
      exact mul_nonneg (by linarith only [h']) (mul_self_nonneg _)
  simp only [Pi.sub_apply, Pi.smul_apply, mul_sub, integralZ_sub, energy hf, smul_eq_mul,
    mul_left_comm _ (-(N*(N+1))), ← sq, integralZ_const_mul] at hh
  linarith only [hh]

omit [Zoom] in
theorem providesSphereTheory : SphereTheory where
  revOn k A _ _ _ _ _ S _ _ _ _ := by
    let := Fintype.ofFinite (Cart.Index A)
    let e := RepsCart.coord (A := A) (R := S)
    let : NormedAddCommGroup S := .induced S _ e e.injective
    let : NormedSpace ℝ S := .induced ℝ S _ e
    exact providesRevOn k
  poincare := poincare

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.KS2.providesSphereTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KS2
