module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Build.Costs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Travel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Build.Perron

/-!
# Archimedean gauge
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD.H BSD.Flat Filter Topology
open scoped _root_.Matrix

namespace BSD.Ad.Build.Desk

variable {E K I : Type} [Field K]
variable (d : Desk E K)

private def sums (t : Ten E K) : Set ℝ :=
  {z | ∃ (I : Type) (_ : Fintype I) (x : I → t.I → K),
    ∑ i, x i = t.val ∧ ∑ i, d.raw (t.toBox.tensor (x i)) = z}

private lemma sums_raw (t : Ten E K) : d.raw t ∈ sums d t :=
  ⟨Unit,inferInstance,fun _ => t.val,by simp,by simp⟩

private lemma sums_ne (t : Ten E K) : (sums d t).Nonempty :=
  ⟨_,sums_raw d t⟩

private lemma sums_nn (t : Ten E K) : ∀ x ∈ sums d t, 0 ≤ x := by
  rintro _ ⟨I,_,x,-,rfl⟩
  exact Finset.sum_nonneg (fun _ _ => d.raw_nonneg _)

private lemma sums_bd (t : Ten E K) : BddBelow (sums d t) :=
  ⟨0, fun _ => sums_nn d t _⟩

/-- Archimedean gauge before regularization. -/
def gauge (t : Ten E K) : ℝ := sInf (sums d t)

private lemma cl (t : Ten E K) : d.gauge t ∈ closure (sums d t) :=
  csInf_mem_closure (sums_ne ..) (sums_bd ..)

private lemma gauge_le [Fintype I] (b : Box E) (x : I → b.I → K) {y}
    (e : ∑ i, x i = y) : d.gauge (b.tensor y) ≤ ∑ i, d.raw (b.tensor (x i)) :=
  csInf_le (sums_bd ..) ⟨_,_,x,e,rfl⟩

private lemma gauge_add (b : Box E) (x y : b.I → K) :
    d.gauge (b.tensor (x+y)) ≤ d.gauge (b.tensor x) + d.gauge (b.tensor y) := by
  refine closure_minimal ?_ (isClosed_le continuous_const
    (continuous_fst.add continuous_snd))
    (by rw [closure_prod_eq]; exact ⟨cl d _,cl d _⟩ :
      (_,_) ∈ closure (sums d (b.tensor x) ×ˢ sums d (b.tensor y)))
  rintro ⟨_,_⟩ ⟨⟨I,_,u,h,rfl⟩,⟨J,_,v,g,rfl⟩⟩
  simpa [Fintype.sum_sum_type] using d.gauge_le b (Sum.elim u v)
    (y := x+y) (by simpa [Fintype.sum_sum_type] using congrArg₂ (· + ·) h g)

theorem gauge_one : d.gauge 1 = 1 := by
  apply le_antisymm
  · apply (csInf_le (sums_bd ..) (sums_raw d 1)).trans_eq
    change d.raw (Ten.scalar 1) = _
    simp [raw_scalar]
  refine le_csInf (sums_ne ..) ?_
  rintro _ ⟨I,_,x,e,rfl⟩
  let a i := d.σ (x i ())
  have one : ∑ i, a i = 1 := by
    unfold a
    rw [← map_sum, ← Finset.sum_apply, e]
    exact map_one _
  change (1 : ℝ) ≤ ∑ i, d.raw (Ten.scalar (x i ()))
  simp_rw [raw_scalar, credit_fee' d.wp d.pos (norm_nonneg _)]
  change 1 ≤ ∑ i, ‖a i‖ ^ (d.lam/d.w)
  by_cases h : ∀ i, ‖a i‖ ≤ 1
  · have := norm_sum_le Finset.univ a
    rw [one,norm_one] at this
    exact this.trans (Finset.sum_le_sum fun i _ =>
      Real.self_le_rpow_of_le_one (norm_nonneg _) (h i) ((div_le_one d.wp).mpr d.le))
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact (Real.one_le_rpow hi.le (div_nonneg d.pos.le d.wp.le)).trans
    (Finset.single_le_sum (f := fun i => ‖a i‖ ^ (d.lam/d.w))
      (fun _ _ => by positivity) (Finset.mem_univ i))

private lemma raw_act [Fintype I] (c : I → Box E) (b : Box E) [Fintype b.I]
    (M : ∀ i, Matrix (c i).I b.I K)
    (a : WithBot ℝ) (ha : ∀ i, d.H (Ten.choi (c i) b (M i)) ≤ a)
    (r) (hr : joint (fun i => (M i).map d.σ) ≤ r)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i ≤ 1) (x : b.I → K) :
    ∑ i, credit d.w (fee (d.w-d.lam/2) (p i)) * d.raw ((c i).tensor (M i *ᵥ x)) ≤
      credit d.w (a + fee d.lam r) * d.raw (b.tensor x) := by
  have hs := half_pos d.pos
  have nn := (joint_nonneg _).trans hr
  unfold raw
  rw [← credit_add]
  refine (dual hs d.gap).mp ?_ p hp hp₁
  rw [add_add_add_comm a, ← fee_mul _ nn]
  refine le_trans ?_ (add_le_add le_rfl
    (?_ : lse (d.lam/2) (fun i => fee d.lam (((c i).tensor (M i *ᵥ x)).mapCoeff d.σ).frob) ≤ _))
  · rw [← add_lse]
    exact lse_mono _ (fun i =>
      add_le_add ((mulVec_le ..).trans (add_le_add (ha i) le_rfl)) le_rfl)
  · have sq z (hz : 0 ≤ z) : credit (d.lam/2) (fee d.lam z) = z^2 := by
      rw [credit_fee' hs d.pos hz, show d.lam/(d.lam/2) = 2 by field_simp [d.pos.ne']]
      norm_num
    rw [← credit_le hs, credit_lse hs, sq _ (mul_nonneg nn (Ten.frob_nonneg _))]
    have frob i : (((c i).tensor (M i *ᵥ x)).mapCoeff d.σ).frob =
        l2 ((M i).map d.σ *ᵥ (d.σ ∘ x)) :=
      congrArg l2 (funext (d.σ.map_mulVec (M i) x))
    simp_rw [sq _ (Ten.frob_nonneg _),frob]
    exact (joint_le_iff _ nn).mp hr (d.σ ∘ x)

theorem gauge_accept : d.Accept d.gauge where
  nn t := le_csInf (sums_ne ..) (sums_nn d t)
  add := gauge_add d
  act c b _ M a ha r hr p hp h₁ x := by
    refine closure_minimal ?_ (isClosed_le continuous_const
      (continuous_id.const_mul _)) (cl d (b.tensor x))
    rintro _ ⟨J,_,y,e,rfl⟩
    change _ ≤ _ * ∑ j, d.raw (b.tensor (y j))
    apply (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
      (gauge_le d (c i) (fun j => M i *ᵥ y j)
        (show _ = M i *ᵥ x from (Matrix.mulVec_sum ..).symm.trans (congrArg _ e)))
      (credit_nonneg ..))).trans
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum (fun j _ => raw_act d c b M a ha r hr p hp h₁ (y j))

/-- Regularized gauge over K. -/
structure Rate (f : Ten E K → ℝ) : Prop where
  ok : d.Accept f
  one : f 1 = 1
  mul (t u) : f (t*u) = f t * f u

private abbrev Trial (E K) [Field K] := {t : Ten E K // t.NZ}
private abbrev V (E K) := Ten E K → ℝ
private def mass (E K) [Field K] : V E K →L[ℝ] ℝ := ContinuousLinearMap.proj 1
private def shift (i : Trial E K) : V E K →L[ℝ] V E K :=
  ContinuousLinearMap.pi (fun t => ContinuousLinearMap.proj (t*i.val))

private lemma base :
    Perron.Base {f | d.Accept f ∧ f 1 = 1} (mass E K) shift where
  nonempty := ⟨d.gauge,d.gauge_accept,d.gauge_one⟩
  compact := by
    apply (isCompact_univ_pi (s := fun t => Set.Icc 0 (d.raw t))
      (fun _ => isCompact_Icc)).of_isClosed_subset
      ((d.isClosed).inter (isClosed_eq (continuous_apply 1) continuous_const))
    rintro f ⟨hf,h⟩ t _
    exact ⟨hf.nn t,(hf.bound t).trans_eq ((congrArg _ h).trans (mul_one _))⟩
  convex := by
    rintro f ⟨hf,e⟩ g ⟨hg,h⟩ a b ha hb he
    exact ⟨(hf.smul ha).combo (hg.smul hb),by simp [e,h,he]⟩
  one _ hf := hf.2
  good i := by
    rintro f ⟨hf,h⟩
    have p := hf.pos h i.property
    refine ⟨(f i.val)⁻¹ • shift i f, ⟨(hf.shift i.val).smul (inv_nonneg.mpr p.le),?_⟩,
      f i.val,p,(smul_inv_smul₀ p.ne' _).symm⟩
    change _ * f (1*i.val) = _
    rw [hf.iso (.oneMul _), inv_mul_cancel₀ p.ne']
  comm i j := by
    rintro f ⟨hf,-⟩
    funext t
    exact hf.iso (.trans (.mulAssoc ..)
      (.trans (.mul (.refl t) (.mulComm ..)) (.symm (.mulAssoc ..))))

private lemma iter {f} (hf : d.Accept f) (i : Trial E K) (n : ℕ) :
    mass E K ((shift i)^[n] f) = f (i.val ^ n) := by
  induction n generalizing f with
  | zero => exact (hf.iso (.powZero _)).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (show d.Accept (shift i f) from hf.shift _)]
    exact (hf.iso (.powSucc ..)).symm

theorem exists_rate {t : Ten E K} (ht : t.NZ) :
    ∃ f, d.Rate f ∧ ∀ r > f t, ∀ᶠ n : ℕ in atTop, d.gauge (t^n) < r^n := by
  obtain ⟨f,⟨hf,e⟩,h,g⟩ := Perron.joint_growth (base d) ⟨t,ht⟩
  have eq (i : Trial E K) : mass E K (shift i f) = f i.val := hf.iso (.oneMul _)
  refine ⟨f, ⟨hf,e,fun x y => ?_⟩,fun r hr => ?_⟩
  · by_cases hy : y.NZ
    · specialize h ⟨y,hy⟩
      rw [eq] at h
      exact (congrFun h x).trans (mul_comm ..)
    rw [hf.zero hy,mul_zero,hf.zero (by simp [hy])]
  · rw [eq] at g
    simpa only [iter d d.gauge_accept] using g _ ⟨d.gauge_accept,d.gauge_one⟩ r hr

/-- Binary split at the archimedean place. -/
theorem gauge_split {t : Ten E K} {s : Finset E} (ht : t.On s)
    (gap : d.lam < d.w) (sw : d.H.width s ≤ d.w-d.lam)
    (g b : ℝ) (low : d.gauge t < credit d.w ↑(g+d.lam*b)) :
    ∃ y z, t.val = y + z ∧ d.H (t.toBox.tensor y) ≤ ↑g ∧
      l2 (d.σ ∘ z) ≤ Real.exp b := by
  obtain ⟨_, ⟨I,_,x,e,rfl⟩,h⟩ := exists_lt_of_csInf_lt (sums_ne ..) low
  let p i := d.raw (t.toBox.tensor (x i)) / credit d.w ↑(g+d.lam*b)
  have pos : 0 < credit d.w ↑(g+d.lam*b) :=
    lt_of_le_of_ne (credit_nonneg ..) (Ne.symm (by simp [-WithBot.coe_add]))
  have hp i : 0 ≤ p i := div_nonneg (d.raw_nonneg _) pos.le
  have h₁ : ∑ i, p i ≤ 1 := by
    unfold p; rw [← Finset.sum_div]; exact (div_le_one pos).mpr h.le
  have split i :
      ∃ y z, x i = y + z ∧ d.H (t.toBox.tensor y) ≤ ↑g + fee (d.w-d.lam) (p i) ∧
        l2 (d.σ ∘ z) ≤ p i * Real.exp b := by
    rcases le_or_gt (l2 (d.σ ∘ x i)) (p i * Real.exp b) with l|l
    · exact ⟨0,x i,(zero_add _).symm, by simp,l⟩
    have nn := mul_nonneg (hp i) (Real.exp_pos b).le
    refine ⟨x i,0,(add_zero _).symm,?_,by
      rwa [show d.σ ∘ (0 : t.I → K) = 0 by ext; simp,l2_zero]⟩
    rw [← WithBot.add_le_add_iff_right
      (show fee d.lam (l2 (d.σ ∘ x i)) ≠ ⊥ by simpa using nn.trans_lt l)]
    apply le_of_eq_of_le _ (add_le_add le_rfl (fee_mono d.pos.le l.le))
    rw [fee_mul _ (hp i),fee_exp, ← add_assoc, add_assoc (g : WithBot ℝ),
      ← fee_add_left,sub_add_cancel,add_comm (g : WithBot ℝ),add_assoc,
      ← WithBot.coe_add]
    apply Function.LeftInverse.injective (fee_credit d.wp)
    rw [credit_add _ (fee d.w _),credit_fee d.wp (hp i),div_mul_cancel₀ _ pos.ne']
    rfl
  choose y z e' yh zh using split
  refine ⟨∑ i, y i, ∑ i, z i,by simpa only [e', Finset.sum_add_distrib] using e.symm, ?_,?_⟩
  · rw [← finsum_eq_sum_of_fintype]
    exact (d.H.finsum_le_lse ht y).trans ((lse_mono_left sw _).trans
      ((lse_le_iff_weights (sub_pos.mpr gap)).mpr ⟨p,hp,h₁,yh⟩))
  rw [show d.σ ∘ ∑ i, z i = ∑ i, d.σ ∘ z i by ext; simp]
  apply (l2_sum_le ..).trans ((Finset.sum_le_sum (fun _ _ => zh _)).trans ?_)
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (Real.exp_pos b).le h₁

namespace Rate
variable {d} {f : Ten E K → ℝ}

private lemma approx (hd : DenseRange d.σ) [Finite I] (x : I → ℂ) :
    ∃ y : ℕ → I → K, Tendsto (fun n => d.σ ∘ y n) atTop (𝓝 x) :=
  denseRange_seq (DenseRange.piMap (fun _ => hd)) x

private lemma tends_zero (h : d.Rate f) (b : Box E) {l : Filter I} {x : I → b.I → K}
    (hx : Tendsto (fun i => d.σ ∘ x i) l (𝓝 0)) :
    Tendsto (fun i => f (b.tensor (x i))) l (𝓝 0) := by
  let c : WithBot ℝ := 0 + ↑(d.H.width b.support * Real.log (Nat.card b.I))
  have up i : d.H (b.tensor (x i)) ≤ c := by
    apply d.H.entry_bound _ b.on_support
    intro j
    rw [d.triv]
    by_cases e : (b.tensor (x i)).val j = 0
    · rw [e]; simp
    exact (LogVal.trivial_of_ne e).le
  have cont : Continuous (fun y : b.I → ℂ => credit d.w (c + fee d.lam (l2 y))) := by
    have := d.pos; have := d.wp
    fun_prop
  have tend := (cont.tendsto _).comp hx
  rw [l2_zero,fee_zero,WithBot.add_bot,credit_bot] at tend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tend
    (fun _ => h.ok.nn _) (fun i => ?_)
  apply (h.ok.bound _).trans
  rw [h.one,mul_one]
  exact (credit_le d.wp).mpr (add_le_add (up i) le_rfl)

private lemma extend (h : d.Rate f) (hd : DenseRange d.σ) (b : Box E) (x : b.I → ℂ) :
    ∃ a, Tendsto (fun y => f (b.tensor y)) (comap (fun y => d.σ ∘ y) (𝓝 x)) (𝓝 a) := by
  apply CompleteSpace.complete
  obtain ⟨y,hy⟩ := approx hd x
  let l := comap (fun y => d.σ ∘ y) (𝓝 x)
  rw [cauchy_map_iff,tendsto_uniformity_iff_dist_tendsto_zero]
  refine ⟨(show Tendsto y atTop l from tendsto_comap_iff.mpr hy).neBot, ?_⟩
  have step {u v} (hu : Tendsto u (l ×ˢ l) l) (hv : Tendsto v (l ×ˢ l) l) :
      Tendsto (fun p => f (b.tensor (u p-v p))) (l ×ˢ l) (𝓝 0) := by
    have := (tendsto_comap_iff.mp hu).sub (tendsto_comap_iff.mp hv)
    rw [sub_self] at this
    exact tends_zero h b (this.congr (fun _ => by ext; simp))
  have high := (step tendsto_fst tendsto_snd).max (step tendsto_snd tendsto_fst)
  rw [max_self] at high
  have low (u v) : f (b.tensor u) - f (b.tensor v) ≤ f (b.tensor (u-v)) :=
    sub_le_iff_le_add.mpr (by simpa using h.ok.add b (u-v) v)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds high
    (fun _ => dist_nonneg) (fun _ => ?_)
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨le_max_of_le_left (low ..), le_max_of_le_right (low ..)⟩

variable (h : d.Rate f) (hd : DenseRange d.σ)

private def q (h : d.Rate f) (hd : DenseRange d.σ) (t : Ten E ℂ) : WithBot ℝ :=
  fee d.w (extend h hd t.toBox t.val).choose

private lemma tend (b : Box E) {x : b.I → ℂ} {y : ℕ → b.I → K}
    (hy : Tendsto (fun n => d.σ ∘ y n) atTop (𝓝 x)) :
    Tendsto (fun n => fee d.w (f (b.tensor (y n)))) atTop (𝓝 (q h hd (b.tensor x))) :=
  ((continuous_fee d.wp).tendsto _).comp
    ((extend h hd b x).choose_spec.comp (tendsto_comap_iff.mpr hy))

private lemma map (t : Ten E K) :
    q h hd (t.mapCoeff d.σ) = fee d.w (f t) :=
  tendsto_nhds_unique
    (tend h hd t.toBox (y := fun _ => t.val) tendsto_const_nhds) tendsto_const_nhds

private lemma nonzero (t : Ten E ℂ) : q h hd t ≠ ⊥ ↔ t.NZ := by
  by_cases ht : t.NZ
  · obtain ⟨i,hi⟩ := t.nz_iff.mp ht
    obtain ⟨y,hy⟩ := approx hd t.val
    suffices fee d.lam ‖t.val i‖ ≤ q h hd t from
      iff_of_true (ne_bot_of_le_ne_bot (by simp [hi]) this) ht
    apply le_of_tendsto_of_tendsto'
      (((continuous_fee d.pos).tendsto _).comp (tendsto_pi_nhds.mp hy i).norm)
      (tend h hd t.toBox hy)
    intro n
    rw [← credit_le d.wp, credit_fee d.wp (h.ok.nn _)]
    exact h.ok.entry h.one (t.toBox.tensor (y n)) i
  refine iff_of_false (not_not.mpr ?_) ht
  have e : t.val = d.σ ∘ (0 : t.I → K) := by rw [not_ne_iff.mp ht]; ext; simp
  change q _ _ (t.toBox.tensor t.val) = _
  rw [e]
  exact (map h hd (t.toBox.tensor 0)).trans (by rw [h.ok.zero (not_not.mpr rfl),fee_zero])

private lemma scalar (x : ℂ) :
    q h hd (Ten.scalar x) = fee d.lam ‖x‖ := by
  obtain ⟨y,hy⟩ := denseRange_seq hd x
  refine tendsto_nhds_unique_of_eventuallyEq
    (tend h hd (Box.unit E) (y := fun n _ => y n)
      (tendsto_pi_nhds.mpr (fun _ => hy)))
    (((continuous_fee d.pos).tendsto _).comp hy.norm)
    (Eventually.of_forall fun n => ?_)
  change fee _ (f (Ten.scalar _)) = _
  rw [h.ok.scalar,h.one,mul_one,fee_credit d.wp]; rfl

private lemma prod (t u : Ten E ℂ) :
    q h hd (t*u) = q h hd t + q h hd u := by
  obtain ⟨x,hx⟩ := approx hd t.val
  obtain ⟨y,hy⟩ := approx hd u.val
  let z n := t.toBox.tensor (x n) * u.toBox.tensor (y n)
  have hz : Tendsto (fun n => d.σ ∘ (z n).val) atTop (𝓝 (t*u).val) :=
    tendsto_pi_nhds.mpr fun i =>
      ((tendsto_pi_nhds.mp hx i.1).mul (tendsto_pi_nhds.mp hy i.2)).congr
        (fun _ => (map_mul d.σ _ _).symm)
  refine tendsto_nhds_unique_of_eventuallyEq (tend h hd (t*u).toBox hz)
    ((tend h hd t.toBox hx).add (tend h hd u.toBox hy))
    (Eventually.of_forall fun n => ?_)
  change fee _ (f (z n)) = _
  unfold z
  rw [h.mul, fee_mul _ (h.ok.nn _)]

private lemma add (b : Box E) (u v : b.I → ℂ) :
    q h hd (b.tensor (u+v)) ≤ max (q h hd (b.tensor u)) (q h hd (b.tensor v))
      + ↑(d.w * Real.log 2) := by
  obtain ⟨x,hx⟩ := approx hd u
  obtain ⟨y,hy⟩ := approx hd v
  have hz : Tendsto (fun n => d.σ ∘ (x n + y n)) atTop (𝓝 (u+v)) :=
    (hx.add hy).congr (fun _ => funext (fun _ => (map_add d.σ _ _).symm))
  apply le_of_tendsto_of_tendsto' (tend h hd b hz)
    (((tend h hd b hx).max (tend h hd b hy)).add tendsto_const_nhds)
  intro n
  rw [← (fee_mono d.wp.le).map_max, ← fee_of_pos _ zero_lt_two,
    ← fee_mul _ (le_max_of_le_left (h.ok.nn _)),mul_two]
  exact fee_mono d.wp.le ((h.ok.add ..).trans (add_le_add (le_max_left ..) (le_max_right ..)))

private lemma mulVec (c b : Box E) [Fintype b.I] {M : ℕ → Matrix c.I b.I K}
    {y : ℕ → b.I → K} {N} {x}
    (hM : Tendsto (fun n => (M n).map d.σ) atTop (𝓝 N))
    (hy : Tendsto (fun n => d.σ ∘ y n) atTop (𝓝 x)) :
    Tendsto (fun n => fee d.w (f (c.tensor (M n *ᵥ y n)))) atTop
      (𝓝 (q h hd (c.tensor (N *ᵥ x)))) :=
  tend h hd c ((((show Continuous (fun p : Matrix c.I b.I ℂ × (b.I → ℂ) =>
    p.1 *ᵥ p.2) by fun_prop).tendsto _).comp (hM.prodMk_nhds hy)).congr
    (fun _ => (funext (d.σ.map_mulVec _ _)).symm))

private lemma act (c b : Box E) [Fintype b.I]
    (M : Matrix c.I b.I K) (x : b.I → ℂ) :
    q h hd (c.tensor (M.map d.σ *ᵥ x)) ≤ q h hd (b.tensor x) +
      d.H (Ten.choi c b M) + fee d.lam (M.map d.σ).opNorm := by
  obtain ⟨y,hy⟩ := approx hd x
  rw [add_assoc,add_comm]
  apply le_of_tendsto_of_tendsto'
    (mulVec h hd c b (M := fun _ => M) tendsto_const_nhds hy)
    (tendsto_const_nhds.add (tend h hd b hy))
  intro n
  rw [← credit_le d.wp,credit_fee d.wp (h.ok.nn _),credit_add,credit_fee d.wp (h.ok.nn _)]
  exact h.ok.single c b M _ le_rfl _ le_rfl _

private lemma kraus {b : Box E} [Fintype I] {c : I → Box E}
    (k : ∀ i, Ker b (c i) ℂ)
    (hk : ∀ x, (∑ i, l2 ((k i).act x) ^ 2) ≤ l2 x ^ 2) (x) :
    lse (d.lam/2) (fun i => q h hd ((c i).tensor ((k i).act x))) ≤
      q h hd (b.tensor x) := by
  let := Fintype.ofFinite b.I
  have low : joint (fun i => (k i).matrix) ≤ 1 :=
    (joint_le_iff _ zero_le_one).mpr (fun y => by simpa only [Ker.mulVec_matrix,one_mul] using hk y)
  have neg : 0 + fee d.lam (joint (fun i => (k i).matrix)) ≤ 0 := by
    simpa only [zero_add,fee_one] using fee_mono d.pos.le low
  apply le_trans _ (add_le_of_nonpos_left neg)
  choose Y hY using fun i => (k i).approx hd
  obtain ⟨y,hy⟩ := approx hd x
  simp_rw [← Ker.mulVec_matrix]
  apply le_of_tendsto_of_tendsto'
    (tendsto_lse (half_pos d.pos) (fun i => mulVec h hd (c i) b (hY i) hy))
    ((tendsto_const_nhds.add
      ((((continuous_fee d.pos).comp continuous_joint).tendsto _).comp
        (tendsto_pi_nhds.mpr hY))).add (tend h hd b hy))
  intro n
  exact h.ok.lse_act c b _ 0 (fun i => d.triv.choi_ker (Y i n)) _ le_rfl (y n)

variable [PseudoMetricSpace E]

private lemma travel (real : d.H.Realizes) [Finite I] {a b : Format E I}
    {r} (u : Travel a b r) (x : I → ℂ) :
    q h hd (Ten.of b x) ≤ q h hd (Ten.of a x) + r := by
  classical
  let := Fintype.ofFinite I
  let v := Box.of a
  let : Fintype v.I := ‹Fintype I›
  let : DecidableEq v.I := inferInstanceAs (DecidableEq I)
  have le : d.H (Ten.choi (Box.of b) v (1 : Matrix I I K)) ≤ r :=
    (real.travel (u.prodRight a) _).trans (add_le_of_nonpos_left (d.triv.choi_one v))
  have := act h hd (Box.of b) v (1 : Matrix I I K) x
  rw [Matrix.map_one,Matrix.one_mulVec] at this <;> try simp
  refine this.trans ((add_le_of_nonpos_right ?_).trans (add_le_add le_rfl le))
  exact (fee_mono d.pos.le Matrix.opNorm_one_le).trans_eq (fee_one _)

include h hd in
theorem price (real : d.H.Realizes) :
    ∃ P : Price E d.lam, P.Inherits d.H d.σ ∧
      ∀ t : Ten E K, P (t.mapCoeff d.σ) = fee d.w (f t) :=
  ⟨{ pos := d.pos
     toFun := q h hd
     ne_bot_iff := nonzero h hd
     scalar := scalar h hd
     mul := prod h hd
     kraus := kraus h hd
     add_bound _ := ⟨_,fun b _ => add h hd b⟩
     teleport a ha hx hy := travel h hd real ⟨_,_,_,_,a,ha,hx,hy,le_rfl⟩ },
    act h hd, map h hd⟩

end Rate

theorem price [PseudoMetricSpace E] (hd : DenseRange d.σ)
    (real : d.H.Realizes) {t : Ten E K} (ht : t.NZ)
    (gap : d.lam < d.w) (sw : d.H.width t.support ≤ d.w-d.lam) :
    ∃ P : Price E d.lam, P.Inherits d.H d.σ ∧
      ∀ g b, P.real (t.mapCoeff d.σ) < g + d.lam*b →
        ∀ᶠ n : ℕ in atTop,
          ∃ y z, (t^n).val = y + z ∧
            d.H ((t^n).toBox.tensor y) ≤ ↑(n*g) ∧
            l2 (d.σ ∘ z) ≤ Real.exp (n*b) := by
  obtain ⟨f,h,u⟩ := d.exists_rate ht
  obtain ⟨P,hp,e⟩ := h.price hd real
  refine ⟨P,hp,fun g b low => ?_⟩
  have lt : f t < credit d.w ↑(g+d.lam*b) := by
    rw [← credit_fee d.wp (h.ok.nn t),credit_lt d.wp, ← e,
      ← P.coe_real (by simpa using ht)]
    exact WithBot.coe_lt_coe.mpr low
  filter_upwards [u _ lt] with n hn
  refine d.gauge_split (t.on_support.pow n) gap sw _ _ (hn.trans_eq ?_)
  rw [credit_coe,credit_coe, ← Real.exp_nat_mul]
  congr 1
  ring

theorem infinity [PseudoMetricSpace E] {H : TF E K} {σ : K →+* ℂ} {lam : ℝ}
    (pos : 0 < lam) (triv : H.Triv) (real : H.Realizes) (dense : DenseRange σ)
    {t : Ten E K} (ht : t.NZ) :
    ∃ P : Price E lam, P.Inherits H σ ∧
      ∀ g b, P.real (t.mapCoeff σ) < g + lam*b →
        ∀ᶠ n : ℕ in atTop,
          ∃ y z, (t^n).val = y + z ∧
            H ((t^n).toBox.tensor y) ≤ ↑(n*g) ∧
            l2 (σ ∘ z) ≤ Real.exp (n*b) := by
  have lt : lam < H.width t.support + lam + 1 := by
    linarith only [H.width_nonneg t.support]
  exact price ⟨H,σ,lam,_,pos,lt.le,triv⟩ dense real ht lt (by dsimp; linarith only)

end BSD.Ad.Build.Desk

end OAI.NumberTheory.BirchSwinnertonDyer
