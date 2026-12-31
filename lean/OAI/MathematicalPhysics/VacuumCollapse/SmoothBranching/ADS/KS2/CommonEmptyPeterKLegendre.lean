module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterSphere
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KS3.CommonEmptyPeterKSine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KS2.CommonEmptyPeterKLap

/-!
# Legendre polynomials at variable zoom-scale frequency

We pass ordinary derivative bounds to the quotient. Price `-r`
frequency gives analytic width price `2*r` (including a small
neighborhood of both poles). On the sphere the better width
price `r` for zonal polynomials will be crucial; see the analysis
of the projector below.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KS2

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Ultra Set

variable [Zoom]

variable {n m x y : K} {l j : Hy ℕ} {t : Hy ℝ}

private theorem read_nat_int (hn : Reads n (↑l)) : Reads n (↑(l : ℤ)) := by simpa

theorem label_eq (hn : Reads n (↑l)) (hm : Reads m (↑j)) : n = m ↔ Ev (l = j) := by
  simpa using (read_nat_int hn).eq_int_iff (read_nat_int hm)

theorem labels_iff : n ∈ labels ↔ ∃ k : Hy ℕ, Reads n (↑k) := by
  constructor
  · rintro ⟨hn,z,hz⟩
    have h : Ev (0 ≤ z) :=
      ((show Reads (0 : K) (↑(0 : ℤ)) by simp; exact .zero).le_int_iff hz).mp hn
    exact ⟨z.toNat,hz.congr (h.mono fun e => by exact_mod_cast (Int.toNat_of_nonneg e).symm)⟩
  · rintro ⟨k,hk⟩
    exact ⟨Reads.zero.le hk (.of_forall (Nat.cast_nonneg k)), _, read_nat_int hk⟩

theorem legendre_none (hn : n ∉ labels) : legendre n = 0 :=
  funext fun x => by rw [legendre, dite_eq_right (mt labels_iff.mpr hn)]; rfl

private theorem read_cut (hx : x ∈ Icc (-1) 1) :
    Reads x (max (-1) (min (rep x) 1)) := by
  simpa only [min_eq_left hx.2, max_eq_right hx.1] using
    Reads.one.neg.max ((Reads.rep x).min .one)

private theorem cut_rep (hx : |x| ≤ 1) : ∃ t : Hy ℝ, Reads x t ∧ Ev (|t| ≤ 1) :=
  ⟨_,read_cut (abs_le.mp hx),.of_forall (abs_le.mpr
    ⟨le_max_left ..,max_le (by norm_num) (min_le_right ..)⟩)⟩

variable {r : ℝ}

private theorem rate_legendre (hn : Reads n (↑l)) (hr : 0 ≤ r) (hp : Price (-r) n) :
    RateZ (S2.legendre l) (kThick (2*r) (Icc (-1 : K) 1)) 0 (2*r) := by
  rintro x ⟨y,hy,h⟩ t ht k
  refine ⟨.of_forall (((S2.cd_legendre l).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt),?_⟩
  change High (2*r) (x-y) at h
  obtain ⟨s,hs,hb⟩ := cut_rep (abs_le.mpr hy)
  have hp' := hp.add (Price.one.mono (neg_nonpos.mpr hr))
  have dh := ((hp'.pow 2).mul_high h.abs).mul_price (Price.ofNat 2)
  norm_num at dh
  have he := ((((hn.add .one).pow 2).mul (ht.sub hs).abs).mul (.ofNat 2)).ev_lt
    .one ((le_abs_self _).trans_lt (by simpa using dh.abs_lt_mon))
  have b := ((Reads.ofNat 2).mul ((hn.add .one).pow (2*k))).price_iff.mp
    (((Price.ofNat 2).mul (hp'.pow _)).mono (show 0-k*(2*r) ≤ _ by push_cast; linarith))
  refine .trans (.of_abs_le ((hb.and he).mono ?_)) b
  rintro i ⟨h₁,h₂⟩
  rw [abs_norm, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate]
  exact (S2.legendre_deriv_near l k s t h₁
    ((le_div_iff₀ (by norm_num)).mpr h₂.le)).trans (le_abs_self _)

variable [TransferTheory]

private theorem models_legendre (hn : Reads n (↑l)) (hr : 0 ≤ r) (hp : Price (-r) n) :
    ModelsOn (legendre n) (S2.legendre l) (kThick (2*r) (Icc (-1) 1)) := by
  intro x hx t ht
  have hm := (rate_legendre hn hr hp).tame.models_shadowZ (B := K) hx
  have e : legendre n x = shadowZ K K (S2.legendre l) x := by
    have hl : ∃ j : Hy ℕ, Reads n (↑j) := ⟨l,hn⟩
    have he := (label_eq hn hl.choose_spec).mp rfl
    rw [legendre, dite_eq_left hl]
    split
    · rename_i h
      exact ((hm (read_cut h)).congr (he.mono fun h => by dsimp; rw [h])).of_eq
    · exact ((hm (.rep x)).congr (he.mono fun h => by dsimp; rw [h])).of_eq
  exact e.symm ▸ hm ht

theorem regular_legendre (hr : 0 ≤ r) (hp : Price (-r) n) :
    RegularZ (2*r) (legendre n) (Icc (-1) 1) := by
  by_cases h : n ∈ labels
  · obtain ⟨l,hn⟩ := labels_iff.mp h
    have hm := models_legendre hn hr hp
    refine ⟨⟨_,hm⟩,fun x hx => ?_⟩
    have hs : disc (2*r) x ⊆ _ := kBall_subset_kThick hx
    exact TransferTheory.hol_of_rate (fun _ h => hm (hs h)) ((rate_legendre hn hr hp).mono hs)
  · rw [legendre_none h]; exact .const _

theorem reads_iter_legendre (hn : Reads n (↑l)) (hx : |x| ≤ 1) (ht : Reads x t) (k : ℕ) :
    Reads (iterZ k (legendre n) x (fun _ => 1)) (deriv^[k] (S2.legendre l) t) := by
  obtain ⟨p,hp⟩ := exists_price n
  have hr : 0 ≤ max 0 (-p) := le_max_left ..
  have h := hp.mono (neg_le.mp (le_max_right 0 _))
  simp only [← iteratedDeriv_eq_iterate, iteratedDeriv]
  exact (models_legendre hn hr h).reads_iterZ (rate_legendre hn hr h).tame
    ⟨_,kBall_subset_kThick (abs_le.mp hx)⟩ ht (fun _ => .one)

theorem reads_legendre (hn : Reads n (↑l)) (hx : |x| ≤ 1) (ht : Reads x t) :
    Reads (legendre n x) (S2.legendre l t) :=
  reads_iter_legendre hn hx ht 0

theorem reads_legendreD (hn : Reads n (↑l)) (hx : |x| ≤ 1) (ht : Reads x t) :
    Reads (legendreD n x) (deriv (S2.legendre l) t) :=
  reads_iter_legendre hn hx ht 1

private theorem reads_legendreDD (hn : Reads n (↑l)) (hx : |x| ≤ 1) (ht : Reads x t) :
    Reads (difZ (legendreD n) x 1) (deriv (deriv (S2.legendre l)) t) :=
  reads_iter_legendre hn hx ht 2

omit [TransferTheory] in
theorem legendreD_none (hn : n ∉ labels) : legendreD n = 0 := by
  funext x; rw [legendreD, legendre_none hn]; exact difZ_const 0 _ _

omit [TransferTheory] in
private theorem lifts_family {f : K → K → K} (g : ℕ → ℝ → ℝ)
    (h : ∀ {n : K} {l : Hy ℕ} {x : K} {t : Hy ℝ}, Reads n (↑l) → |x| ≤ 1 → Reads x t →
      Reads (f n x) (g l t))
    (hn : ∀ {n}, n ∉ labels → f n = 0) :
    LiftsOn (Function.uncurry f) ({n | IntK n} ×ˢ Icc (-1) 1) := by
  refine ⟨fun z => if -1 < 2 * z.1 then g ⌊z.1+1/2⌋₊ z.2 else 0, ?_⟩
  rintro ⟨n,x⟩ ⟨hi,hx⟩ z ⟨ht,hu⟩
  dsimp at *
  have ha := (Reads.ofNat 2).mul ht
  by_cases h0 : 0 ≤ n
  · obtain ⟨l,hl⟩ := labels_iff.mp ⟨h0,hi⟩
    refine (h hl (abs_le.mpr hx) hu).congr ?_
    have hv := ((Reads.ofNat 2).mul (ht.sub hl)).abs.ev_lt .one (by simp)
    exact ((Reads.one.neg.ev_lt ha (by linarith)).and hv).mono fun ⟨e,b⟩ => by
      rw [ite_eq_left e, Nat.floor_eq_on_Ico l]
      obtain ⟨_,_⟩ := abs_lt.mp b; constructor <;> linarith
  · rw [hn (fun h => h0 h.1), Pi.zero_apply]
    have := hi.add_one_le .zero (not_le.mp h0)
    exact Reads.zero.congr ((ha.ev_lt Reads.one.neg (by linarith)).mono fun h =>
      (ite_eq_right h.not_gt).symm)

theorem liftsOn_legendre : LiftsOn (Function.uncurry legendre)
    ({n | IntK n} ×ˢ Icc (-1) 1) :=
  lifts_family _ reads_legendre legendre_none

theorem liftsOn_legendreD : LiftsOn (Function.uncurry legendreD)
    ({n | IntK n} ×ˢ Icc (-1) 1) :=
  lifts_family (fun l => deriv (S2.legendre l)) reads_legendreD legendreD_none

theorem legendre_bound (n x : K) (hx : |x| ≤ 1) : |legendre n x| ≤ 1 := by
  by_cases h : n ∈ labels
  · obtain ⟨l,hl⟩ := labels_iff.mp h
    obtain ⟨t,ht,hb⟩ := cut_rep hx
    exact (reads_legendre hl hx ht).abs.le .one (hb.mono (fun e => S2.legendre_bound _ _ e))
  · simp [legendre_none h]

theorem legendreD_bound (n x : K) (hx : |x| ≤ 1) : |legendreD n x| ≤ (n+1)^2 := by
  by_cases h : n ∈ labels
  · obtain ⟨l,hl⟩ := labels_iff.mp h
    obtain ⟨t,ht,hb⟩ := cut_rep hx
    exact (reads_legendreD hl hx ht).abs.le ((hl.add .one).pow 2)
      (hb.mono fun e => S2.legendre_deriv_bound l 1 t e)
  · simpa [legendreD_none h] using sq_nonneg (n+1)

theorem legendre_lip (n x y : K) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |legendre n x - legendre n y| ≤ (n+1)^2 * |x-y| := by
  by_cases h : n ∈ labels
  · obtain ⟨l,hl⟩ := labels_iff.mp h
    obtain ⟨t,ht,hb⟩ := cut_rep hx
    obtain ⟨s,hs,hc⟩ := cut_rep hy
    refine ((reads_legendre hl hx ht).sub (reads_legendre hl hy hs)).abs.le
      (((hl.add .one).pow 2).mul (ht.sub hs).abs) ((hc.and hb).mono fun ⟨e,f⟩ => ?_)
    exact (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => (S2.hd_legendre l z).differentiableAt)
      (fun z hz => S2.legendre_deriv_bound l 1 z (abs_le.mpr hz)) (abs_le.mp e) (abs_le.mp f)
  · simp only [legendre_none h, Pi.zero_apply, sub_self, abs_zero]; positivity

theorem legendre_one (hn : n ∈ labels) : legendre n 1 = 1 := by
  obtain ⟨l,hl⟩ := labels_iff.mp hn
  exact (reads_legendre hl (by simp) .one).eq .one (.of_forall (S2.legendre_one l))

theorem legendre_zero (x : K) (hx : |x| ≤ 1) : legendre 0 x = 1 := by
  have h : Reads (0 : K) (↑(0 : ℕ)) := by rw [Nat.cast_zero]; exact .zero
  exact (reads_legendre h hx (.rep x)).eq .one (.of_forall (S2.legendre_zero _))

theorem legendre_linear (x : K) (hx : |x| ≤ 1) : legendre 1 x = x := by
  have h : Reads (1 : K) (↑(1 : ℕ)) := by rw [Nat.cast_one]; exact .one
  exact (reads_legendre h hx (.rep x)).eq (.rep x) (.of_forall (S2.legendre_one_apply _))

theorem legendre_lower (hn : n ∈ labels) (he : IntK (n/2)) :
    1/(n+1) ≤ |legendre n 0| := by
  have := hn.1
  obtain ⟨k,hk⟩ := labels_iff.mp (show n/2 ∈ labels from ⟨by positivity,he⟩)
  have h' := (Reads.ofNat 2).mul hk
  rw [show 2*(n/2)=n by ring] at h'
  have h : Reads n (↑(2*k)) := by push_cast; exact h'
  exact (Reads.one.div (h'.add .one) (by positivity)).le
    (reads_legendre h (by simp) .zero).abs (.of_forall (S2.legendre_lower k))

omit [TransferTheory] in
theorem read_cos_pi (hn : Reads n (↑l)) : Reads (K.cos (K.pi*n)) ((-1)^l) := by
  rw [mul_comm]
  exact (hn.mul .pi_const).cos.congr (.of_forall (Real.cos_nat_mul_pi l))

theorem legendre_neg (n x : K) (hx : |x| ≤ 1) :
    legendre n (-x) = K.cos (K.pi*n) * legendre n x := by
  by_cases h : n ∈ labels
  · obtain ⟨l,hl⟩ := labels_iff.mp h
    exact (reads_legendre hl (by simpa using hx) (Reads.rep x).neg).eq
      ((read_cos_pi hl).mul (reads_legendre hl hx (.rep x))) (.of_forall (S2.legendre_neg ..))
  · simp [legendre_none h]

private theorem read_prev (hl : Reads n (↑l)) (hx : |x| ≤ 1) (ht : Reads x t) :
    Reads (n * legendre (n-1) x) (l * S2.legendre (l-1) t) := by
  have h0 : Reads (0 : K) (↑(0 : ℕ)) := by rw [Nat.cast_zero]; exact .zero
  by_cases h : n = 0
  · rw [h, zero_mul]
    exact Reads.zero.congr (((label_eq hl h0).mp h).mono fun e => by simp [e])
  · have he : Ev (l ≠ 0) := ev_not.mpr (mt (label_eq hl h0).mpr h)
    have hp : Reads (n-1) (↑(l-1)) :=
      (hl.sub .one).congr (he.mono fun e => by rw [Nat.cast_sub (by omega), Nat.cast_one])
    exact hl.mul (reads_legendre hp hx ht)

theorem legendre_rec (hn : n ∈ labels) (hx : |x| ≤ 1) :
    (n+1) * legendre (n+1) x = (2*n+1) * (x * legendre n x) - n * legendre (n-1) x := by
  obtain ⟨l,h⟩ := labels_iff.mp hn
  have t := Reads.rep x
  have h' : Reads (n+1) (↑(l+1)) := by push_cast; exact h.add .one
  rw [← mul_assoc]
  exact ((h.add .one).mul (reads_legendre h' hx t)).eq
    ((((((Reads.ofNat 2).mul h).add .one).mul t).mul
      (reads_legendre h hx t)).sub (read_prev h hx t))
    (.of_forall (S2.legendre_rec ..))

theorem legendre_deriv (hn : n ∈ labels) (hx : |x| ≤ 1) :
    (1-x^2) * legendreD n x = n * (legendre (n-1) x - x * legendre n x) := by
  obtain ⟨l,h⟩ := labels_iff.mp hn
  have t := Reads.rep x
  rw [mul_sub]
  refine ((Reads.one.sub (t.pow 2)).mul (reads_legendreD h hx t)).eq
    ((read_prev h hx t).sub (h.mul (t.mul (reads_legendre h hx t)))) ?_
  simp only [← mul_sub]
  exact .of_forall (S2.deriv_legendre ..)

theorem legendre_ode (n x : K) (hx : |x| ≤ 1) :
    (1-x^2) * difZ (legendreD n) x 1 - 2*x * legendreD n x =
      -n*(n+1)*legendre n x := by
  by_cases hn : n ∈ labels
  · obtain ⟨l,h⟩ := labels_iff.mp hn
    have t := Reads.rep x
    exact (((Reads.one.sub (t.pow 2)).mul (reads_legendreDD h hx t)).sub
      (((Reads.ofNat 2).mul t).mul (reads_legendreD h hx t))).eq
      ((h.neg.mul (h.add .one)).mul (reads_legendre h hx t))
      (.of_forall (S2.legendre_ode ..))
  · rw [legendre_none hn, legendreD_none hn,
      show difZ (0 : K → K) x 1 = 0 from difZ_const 0 _ _]
    simp

open MeasureTheory
open scoped ContDiff FastInstances

section
variable [RenderIntegrationTheory]

theorem reads_int_legendre (hn : Reads n (↑l)) {f : K → K} {g : Hy (ℝ → ℝ)}
    (hf : ModelsOn f g (Icc (-1) 1)) (hg : Ev (Continuous g)) :
    Reads (∫ᶻ t in -1..1, f t * legendre n t) (∫ t in -1..1, g t * S2.legendre l t) := by
  apply reads_boxZ_k (g := fun t => g t * S2.legendre l t) Reads.one.neg .one _
    (hg.mono fun h => (h.mul (S2.cd_legendre l).continuous).intervalIntegrable ..)
  rw [boxZ_set_k, uIcc_of_le (by norm_num)]
  exact fun _ hx _ h => (hf hx h).mul (reads_legendre hn (abs_le.mpr hx) h)

theorem legendre_int (m) (hn : n ∈ labels) :
    (∫ᶻ t in -1..1, legendre m t * legendre n t) = if m = n then 2/(2*n+1) else 0 := by
  by_cases h : m ∈ labels
  · obtain ⟨j,hj⟩ := labels_iff.mp h
    obtain ⟨l,hl⟩ := labels_iff.mp hn
    have e := reads_int_legendre hl (g := S2.legendre j)
      (fun _ hx _ => reads_legendre hj (abs_le.mpr hx))
      (.of_forall (S2.cd_legendre j).continuous)
    simp only [S2.legendre_int] at e
    have := hn.1
    split
    · exact e.eq ((Reads.ofNat 2).div (((Reads.ofNat 2).mul hl).add .one) (by positivity))
        (((label_eq hj hl).mp ‹_›).mono fun h => ite_eq_left h)
    · exact e.eq .zero ((ev_not.mpr (mt (label_eq hj hl).mpr ‹_›)).mono fun h => ite_eq_right h)
  · simp only [legendre_none h, Pi.zero_apply, zero_mul, integralZ_zero,
      ite_eq_right (show m ≠ n by rintro rfl; contradiction)]

end

/-! ## Kernel and projectors -/

variable {a b : KS2} {u v : Hy S2}

section
omit [TransferTheory]

theorem reads_lat (ha : Reads a u) (hb : Reads b v) :
    Reads (a.1 ⬝ᵥ b.1) (u.1 ⬝ᵥ v.1) :=
  Reads.sum (g := fun i => u.1 i * v.1 i)
    (fun i _ => (ha.ksph_val.apply i).mul (hb.ksph_val.apply i))

theorem abs_lat (a b : KS2) : |a.1 ⬝ᵥ b.1| ≤ 1 :=
  (reads_lat (.rep a) (.rep b)).abs.le .one (.of_forall (S2.abs_lat ..))

theorem kernel_symm (n a b) : kernel n a b = kernel n b a := by
  rw [kernel, kernel, dotProduct_comm]

theorem kernel_none (hn : n ∉ labels) : kernel n = 0 :=
  funext fun _ => funext fun _ => by simp [kernel, legendre_none hn]

end

theorem reads_kernel (hn : Reads n (↑l)) (ha : Reads a u) (hb : Reads b v) :
    Reads (kernel n a b) (S2.kernel l u v) :=
  (((Reads.ofNat 2).mul hn).add .one).mul
    (reads_legendre hn (abs_lat a b) (reads_lat ha hb))

theorem kernel_bound (n a b) : |kernel n a b| ≤ |2*n+1| := by
  rw [kernel, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (legendre_bound _ _ (abs_lat ..))

theorem liftsOn_kernel : LiftsOn (fun z : K × KS2 × KS2 => kernel z.1 z.2.1 z.2.2)
    ({n | IntK n} ×ˢ univ) := by
  have h : LiftsOn (fun z : K × KS2 × KS2 => (z.1,z.2.1.1 ⬝ᵥ z.2.2.1))
      ({n | IntK n} ×ˢ univ) :=
    ⟨fun z => (z.1,z.2.1.1 ⬝ᵥ z.2.2.1), fun _ _ _ h =>
      h.fst.pair (reads_lat h.snd.fst h.snd.snd)⟩
  exact (((LiftsOn.const 2).mul LiftsOn.id.fst).add (.const 1)).mul
    (liftsOn_legendre.comp h (fun _ h => ⟨h.1,abs_le.mp (abs_lat ..)⟩))

theorem lifts_kernel (n) : Lifts (fun z : KS2 × KS2 => kernel n z.1 z.2) := by
  by_cases h : n ∈ labels
  · exact liftsOn_kernel.comp ((LiftsOn.const n).pair .id) (fun _ _ => ⟨h.2,trivial⟩)
  · rw [kernel_none h]; exact LiftsOn.const 0

theorem lifts_kernel' (n a) : Lifts (kernel n a) :=
  LiftsOn.comp (f := fun y => (a, y)) (lifts_kernel n)
    ((LiftsOn.const a).pair .id) (mapsTo_univ _ _)

variable [KBridgeTheory]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {f g : KS2 → B}

omit [TransferTheory] [KBridgeTheory] in
theorem project_none (hn : n ∉ labels) : project n f = 0 :=
  funext fun _ => by simp only [project, kernel_none hn, Pi.zero_apply, zero_smul, integralZ_zero]

omit [TransferTheory] [KBridgeTheory] in
theorem project_zero (n) : project n (0 : KS2 → B) = 0 :=
  funext fun _ => by simp only [project, Pi.zero_apply, smul_zero, integralZ_zero]

variable {S : Type} [Reps B S]

omit [TransferTheory] [KBridgeTheory] in
theorem zero_deg (n) : HasDegree n (0 : KS2 → B) := ⟨LiftsOn.const 0, project_zero n⟩

omit [TransferTheory] [KBridgeTheory] in
theorem HasDegree.none (hf : HasDegree n f) (hn : n ∉ labels) : f = 0 :=
  hf.2.symm.trans (project_none hn)

variable [NormedAddCommGroup S] [NormedSpace ℝ S] [RepsCart B S]
variable {F : Hy (S2 → S)}

theorem models_project (hf : ModelsOn f F univ) (hc : Ev (Continuous F)) (hn : Reads n (↑l)) :
    ModelsOn (project n f) (S2.project l F) univ := by
  intro x _ u hu
  exact reads_kProb (f := fun y => kernel n x y • f y)
    (g := fun v => S2.kernel l u v • F v)
    (fun _ _ _ hv => (reads_kernel hn hu hv).smul (hf trivial hv))
    (hc.mono fun h => ((S2.cm_kernel l u).continuous.smul h).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

theorem degree_raw (hf : ModelsOn f F univ) (hd : Ev (S2.HasDegree l F))
    (hn : Reads n (↑l)) : HasDegree n f :=
  ⟨⟨_,hf⟩, funext fun x =>
    (models_project hf (hd.mono fun h => h.1) hn trivial (.rep x)).eq
      (hf trivial (.rep x)) (hd.mono fun h => congrFun h.2 _)⟩

theorem kernel_deg (n a) : HasDegree n (kernel n a) := by
  by_cases h : n ∈ labels
  · obtain ⟨l,hn⟩ := labels_iff.mp h
    exact degree_raw (F := S2.kernel l (rep a)) (fun _ _ _ => reads_kernel hn (.rep a))
      (.of_forall (S2.kernel_deg ..)) hn
  · rw [kernel_none h]; exact zero_deg n

theorem zonal_deg (n) (a : KS2) : HasDegree n (fun b => legendre n (a.1 ⬝ᵥ b.1)) := by
  by_cases h : n ∈ labels
  · obtain ⟨l,hn⟩ := labels_iff.mp h
    exact degree_raw (F := S2.legendre l ∘ S2.lat (rep a).1)
      (fun _ _ _ h => reads_legendre hn (abs_lat ..) (reads_lat (.rep a) h))
      (.of_forall (S2.zonal_deg ..)) hn
  · rw [legendre_none h]; exact zero_deg n

theorem project_deg (hf : Lifts f) (n) : HasDegree n (project n f) := by
  have : FiniteDimensional ℝ S := RepsCart.finiteDimensional (A := B)
  by_cases h : n ∈ labels
  · obtain ⟨l,hn⟩ := labels_iff.mp h
    obtain ⟨F,hf,hc⟩ := continuous_model_ksph hf
    exact degree_raw (models_project hf hc hn) (hc.mono fun c => S2.project_deg c l) hn
  · rw [project_none h]; exact zero_deg n

theorem HasDegree.models (hf : HasDegree n f) (hn : Reads n (↑l)) :
    ∃ F : Hy (S2 → S), ModelsOn f F univ ∧ Ev (S2.HasDegree l F) := by
  have : FiniteDimensional ℝ S := RepsCart.finiteDimensional (A := B)
  obtain ⟨F,hm,hc⟩ := continuous_model_ksph hf.1
  rw [← hf.2]
  exact ⟨_,models_project hm hc hn, hc.mono fun h => S2.project_deg h l⟩

theorem project_of_deg (hf : HasDegree n f) (m : K) :
    project m f = if m = n then f else 0 := by
  split
  · subst m; exact hf.2
  rename_i h
  by_cases hm : m ∈ labels
  · by_cases hn : n ∈ labels
    · have : FiniteDimensional ℝ S := RepsCart.finiteDimensional (A := B)
      obtain ⟨l,hl⟩ := labels_iff.mp hn
      obtain ⟨j,hj⟩ := labels_iff.mp hm
      obtain ⟨F,hm,hd⟩ := hf.models hl
      have he := ev_not.mpr (mt (label_eq hj hl).mpr h)
      exact funext fun x => (models_project hm (hd.mono fun c => c.1)
        hj trivial (.rep x)).eq .zero
        ((hd.and he).mono fun ⟨d,e⟩ => by dsimp; rw [d.project, ite_eq_right e]; rfl)
    · rw [hf.none hn, project_zero]
  · exact project_none hm

theorem parity (hf : HasDegree n f) (x) : f (-x) = K.cos (K.pi*n) • f x := by
  by_cases hn : n ∈ labels
  · have : FiniteDimensional ℝ S := RepsCart.finiteDimensional (A := B)
    obtain ⟨l,hl⟩ := labels_iff.mp hn
    obtain ⟨F,hm,hd⟩ := hf.models hl
    exact (hm trivial (Reads.rep x).ksph_neg).eq
      ((read_cos_pi hl).smul (hm trivial (.rep x))) (hd.mono fun d => S2.parity d _)
  · simp [hf.none hn]

open Matrix

private theorem project_matrix (O : Matrix (Fin 3) (Fin 3) K) (T : KS2 → KS2)
    (hf : Lifts f) (hO : ∀ v w, (O *ᵥ v) ⬝ᵥ (O *ᵥ w) = v ⬝ᵥ w)
    (hT : ∀ x, (T x).1 = O *ᵥ x.1) (n) :
    project n (f ∘ T) = project n f ∘ T := by
  have hl : Lifts T := liftsOn_ksph_iff.mpr (by
    rw [funext hT]; exact (LiftsOn.const O).mulVec LiftsOn.id.ksph_val)
  funext x
  let g (y : KS2) := kernel n (T x) y • f y
  have hg : Lifts g := (lifts_kernel' n (T x)).smul hf
  have h : project n (f ∘ T) x = (∫ᶻ y, g (T y) ∂kProb2) := by
    unfold project
    congr 1
    funext y
    simp only [Function.comp_apply, g, kernel, hT, hO]
  change _ = integralZ kProb2 g
  rw [h, kProb_integral hg, kProb_integral (hg.comp hl (mapsTo_univ _ _)),
    kArea_comp_matrix O T hg hT]

theorem project_rotate (hf : Lifts f) (n q) :
    project n (f ∘ rotate q) = project n f ∘ rotate q :=
  project_matrix _ _ hf (KS3.rotate_dot q) (fun _ => rfl) n

theorem project_orthogonal (O : Matrix (Fin 3) (Fin 3) K) (T : KS2 → KS2)
    (hf : Lifts f) (hO : Oᵀ * O = 1) (hT : ∀ x, (T x).1 = O *ᵥ x.1) (n) :
    project n (f ∘ T) = project n f ∘ T :=
  project_matrix O T hf (fun v _ => by
    rw [← vecMul_transpose O v, ← dotProduct_mulVec, mulVec_mulVec, hO, one_mulVec]) hT n

section
omit [TransferTheory] [KBridgeTheory] [Reps B S] [NormedAddCommGroup S] [NormedSpace ℝ S] [RepsCart B S]

theorem project_add (n) : project n (f+g) = project n f + project n g :=
  funext fun _ => by simp only [Pi.add_apply, project, smul_add, integralZ_add]

theorem project_sub (n) : project n (f-g) = project n f - project n g :=
  funext fun _ => by simp only [Pi.sub_apply, project, smul_sub, integralZ_sub]

theorem project_sum {ι : Type} (s : Finset ι) (f : ι → KS2 → B) (n) :
    project n (∑ i ∈ s, f i) = ∑ i ∈ s, project n (f i) :=
  funext fun x => by
    simp only [Finset.sum_apply, project, Finset.smul_sum]
    exact integralZ_sum _ s (fun i y => kernel n x y • f i y)

theorem project_smul (n) (c : K) : project n (c • f) = c • project n f := by
  funext x
  rw [Pi.smul_apply, project, project, ← integralZ_smul]
  congr 1
  exact funext fun _ => smul_comm _ c _

theorem project_smul_const (n) (g : KS2 → K) (b : B) :
    project n (fun x => g x • b) = fun x => project n g x • b := by
  funext x
  unfold project
  rw [← integralZ_smul_const]
  simp only [smul_eq_mul, mul_smul]

end

omit [KBridgeTheory] [Reps B S] [NormedAddCommGroup S] [NormedSpace ℝ S] [RepsCart B S] in
theorem project_zero_label (f : KS2 → B) : project 0 f = fun _ => integralZ kProb2 f :=
  funext fun _ => by
    simp only [project, kernel, mul_zero, zero_add, one_mul, legendre_zero _ (abs_lat ..), one_smul]

omit [NormedAddCommGroup S] [NormedSpace ℝ S] [RepsCart B S] in
theorem deg_zero : HasDegree 0 f ↔ ∃ b, f = fun _ => b := by
  unfold HasDegree
  rw [project_zero_label]
  constructor
  · exact fun h => ⟨_,h.2.symm⟩
  · rintro ⟨b,rfl⟩
    exact ⟨LiftsOn.const _, by rw [integralZ_const, kProb_mass, one_smul]⟩

private def axis (i : Fin 3) : KS2 :=
  ⟨Pi.single i 1, by rw [single_one_dotProduct, Pi.single_eq_same]⟩

theorem deg_coord (i : Fin 3) : HasDegree 1 (fun x => x.1 i) := by
  have h := zonal_deg 1 (axis i)
  simp only [legendre_linear _ (abs_lat (axis i) _)] at h
  simpa only [axis, single_one_dotProduct] using h

theorem deg_one : HasDegree 1 f ↔ ∃ v : Fin 3 → B, f = fun x => ∑ i, x.1 i • v i := by
  constructor
  · intro h
    let g (i) (y : KS2) := ((2*1+1)*y.1 i) • f y
    refine ⟨fun i => integralZ kProb2 (g i), h.2.symm.trans (funext fun x => ?_)⟩
    simp only [project, ← integralZ_smul, ← integralZ_sum]
    congr 1
    funext y
    rw [kernel, legendre_linear _ (abs_lat ..), dotProduct, Finset.mul_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm, mul_smul]
  · rintro ⟨v,rfl⟩
    let g (i) (x : KS2) := x.1 i • v i
    constructor
    · exact LiftsOn.sum (f := g) fun i _ => (deg_coord i).1.smul (.const _)
    · have e : (fun x => ∑ i, g i x) = ∑ i, g i := by ext; rw [Finset.sum_apply]
      change project 1 (fun x => ∑ i, g i x) = _
      rw [e, project_sum]
      exact Finset.sum_congr rfl fun i _ =>
        (project_smul_const 1 (fun x => x.1 i) (v i)).trans (by rw [(deg_coord i).2])

section

variable [FilterTheory] [RenderIntegrationTheory]

theorem funk (hf : HasDegree n f) (g : K → K) (hg : LiftsOn g (Icc (-1) 1)) (x : KS2) :
    ∫ᶻ y, g (x.1 ⬝ᵥ y.1) • f y ∂kProb2 =
      ((∫ᶻ t in -1..1, g t * legendre n t)/2) • f x := by
  by_cases h : n ∈ labels
  · have : FiniteDimensional ℝ S := RepsCart.finiteDimensional (A := B)
    obtain ⟨l,hl⟩ := labels_iff.mp h
    obtain ⟨F,hf,hd⟩ := hf.models hl
    obtain ⟨G,hg,hc⟩ := hg.exists_continuous
    have hx := Reads.rep x
    exact (reads_kProb (g := fun v => G ((rep x).1 ⬝ᵥ v.1) • F v)
      (fun _ _ _ h => (hg (abs_le.mp (abs_lat ..)) (reads_lat hx h)).smul (hf trivial h))
      ((hd.and hc).mono fun ⟨d,c⟩ =>
        ((S2.continuous_zonal _ c.1.continuousOn).smul d.1).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))).eq
      (((reads_int_legendre hl hg (hc.mono fun c => c.1)).div (.ofNat 2) (by norm_num)).smul
        (hf trivial hx))
      ((hd.and hc).mono fun ⟨d,c⟩ => S2.funk d G c.1.continuousOn _)
  · simp only [hf.none h, Pi.zero_apply, smul_zero, integralZ_zero]

end

/-! ## Zonal projection on latitude circles, by duality in Funk -/

section

section
omit [TransferTheory] [KBridgeTheory]

private theorem longitude_val (t z : K) :
    (longitude t z).1 =
      arr3 (K.sqrt (1-z^2)*t.cos) (K.sqrt (1-z^2)*t.sin) (min 1 (max (-1) z)) := by
  have h := KSph.reads_val_of (S2.longitude (rep t) (rep z))
  have hr := (Reads.one.sub ((Reads.rep z).pow 2)).sqrt
  refine h.uniq (fun i => ?_)
  fin_cases i
  · exact hr.mul (Reads.rep t).cos
  · exact hr.mul (Reads.rep t).sin
  · exact Reads.one.min (Reads.one.neg.max (.rep z))

private theorem lifts_longitude : Lifts (fun p : K × K => longitude p.2 p.1) := by
  have ht : Lifts (Prod.snd : K × K → K) := LiftsOn.id.snd
  have hz : Lifts (Prod.fst : K × K → K) := LiftsOn.id.fst
  have hr := ((LiftsOn.const 1).sub (hz.pow 2)).sqrt
  apply liftsOn_ksph_iff.mpr
  simp only [longitude_val]
  apply LiftsOn.pi
  intro i; fin_cases i
  · exact hr.mul ht.cos
  · exact hr.mul ht.sin
  · exact (LiftsOn.const 1).min ((LiftsOn.const (-1)).max hz)

private theorem box_set : (boxZ (-1:K) 1).set = Icc (-1) 1 :=
  (boxZ_set_k ..).trans (uIcc_of_le (by norm_num))

private theorem detect [IntegrationTheory] {f g : K → K} (hf : LiftsOn f (Icc (-1) 1))
    (hg : LiftsOn g (Icc (-1) 1))
    (h : ∀ p : K → K, LiftsOn p (Icc (-1) 1) →
      (∫ᶻ z in -1..1, p z * f z) = ∫ᶻ z in -1..1, p z * g z) :
    EqOn f g (Icc (-1) 1) := by
  intro z hz
  by_contra hn
  have k := boxZ_pos (f := fun z => (f z - g z) * (f z - g z)) (x := z) (a := -1) (b := 1)
    (box_set.symm ▸ ((hf.sub hg).mul (hf.sub hg)))
    (by rw [Cart.content_k]; norm_num)
    (fun _ _ => mul_self_nonneg _) (box_set.symm ▸ hz)
    (mul_self_pos.mpr (sub_ne_zero.mpr hn))
  simp only [mul_sub, integralZ_sub] at k
  rw [h _ (hf.sub hg), sub_self] at k
  exact lt_irrefl _ k

end

variable [FilterTheory] [RenderIntegrationTheory] [IntegrationTheory] [GenericTheory]

private theorem latitude {f : KS2 → K} (hf : HasDegree n f) (hn : n ∈ labels) :
    EqOn (fun z => ∫ᶻ t in 0..2*K.pi, f (longitude t z))
      (fun z => (legendre n z * f (axis 2)) * (2*K.pi)) (Icc (-1) 1) := by
  apply detect
  · exact LiftsOn.integralZ_finite (f := fun z t => f (longitude t z))
      ((LiftsOn.comp hf.1 lifts_longitude (mapsTo_univ _ _)).mono (subset_univ _))
  · exact ((liftsOn_legendre.comp ((LiftsOn.const n).pair .id)
      (fun _ h => ⟨hn.2,h⟩)).mul (.const _)).mul (.const _)
  intro p hp
  have h := funk hf p hp (axis 2)
  simp only [axis, single_one_dotProduct, smul_eq_mul] at h
  have hl : Lifts (fun y : KS2 => p (y.1 2) * f y) :=
    (hp.comp (LiftsOn.id.ksph_val.apply 2) (fun y _ => abs_le.mp (by
      simpa only [axis, single_one_dotProduct] using abs_lat (axis 2) y))).mul hf.1
  rw [kProb_integral hl, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ (mass_kArea_pos _).ne',
    kArea2_mass, kArea2_longitude hl] at h
  refine (integralZ_congr ?_).trans (h.trans ?_)
  · rw [box_set]
    intro z hz
    dsimp only
    rw [← integralZ_const_mul]
    apply integralZ_congr
    intro t _
    have hz' : (longitude t z).1 2 = z := by
      rw [longitude_val, arr3_2, max_eq_right hz.1, min_eq_right hz.2]
    dsimp only
    rw [hz']
  · conv_rhs =>
      arg 2; ext z
      rw [← mul_assoc (p z), ← mul_assoc (p z)]
    rw [integralZ_mul_const, integralZ_mul_const]
    unfold axis
    ring

theorem zonal (n) (x : KS2) {z} (hz : |z| ≤ 1) :
    (∫ᶻ t in 0..2*K.pi, legendre n (x.1 ⬝ᵥ (longitude t z).1))/(2*K.pi) =
      legendre n (x.1 2) * legendre n z := by
  by_cases hn : n ∈ labels
  · rw [div_eq_iff (mul_ne_zero (by norm_num) K.pi_pos.ne'),
      mul_comm (legendre n (x.1 2))]
    simpa only [axis, dotProduct_single_one] using latitude (zonal_deg n x) hn (abs_le.mp hz)
  · simp [legendre_none hn, integralZ_zero]

theorem legendre_circle (n) :
    (∫ᶻ t in 0..2*K.pi, legendre n (K.cos t))/(2*K.pi) = legendre n 0 ^ 2 := by
  simpa [axis, longitude_val, single_one_dotProduct, sq]
    using zonal n (axis 0) (z := 0) (by simp)

end

/-! ## Exact width of the kernel and projector -/

omit [TransferTheory] [KBridgeTheory] in
theorem price_amp (hr : 0 ≤ r) (hp : Price (-r) n) : Price (-r) (2*n+1) :=
  ((Price.ofNat 2).mul hp |>.mono (by rw [zero_add])).add (Price.one.mono (neg_nonpos.mpr hr))

theorem hol_kernel (hr : 0 ≤ r) (hp : Price (-r) n) (a b) :
    Hol (kernel n a) (kBall r b) := by
  by_cases h : n ∈ labels
  · obtain ⟨l,hn⟩ := labels_iff.mp h
    have hm : ModelsOn (kernel n a) (S2.kernel l (rep a)) (kBall r b) :=
      fun _ _ _ => reads_kernel hn (.rep a)
    refine FrameBridge.Rate.hol (F := rBridge) (p := -r) ?_ hm hr
    refine .of_word hr (fun y _ v _ => ⟨fun k => ?_, fun w => ?_⟩)
    · exact .of_forall ((S2.cm_kernel l (rep a)).of_le
        (WithTop.coe_le_coe.mpr le_top) v)
    · have hb := ((((Reads.ofNat 2).mul hn).add .one).mul (hn.pow w.length)).price_iff.mp
        ((price_amp hr hp).mul (hp.pow _))
      rw [mul_neg, ← sub_eq_add_neg] at hb
      exact .trans (.of_le (.of_forall (norm_nonneg _))
        (.of_forall (S2.kernel_Rderivs_bound l w (rep a) v))) hb
  · rw [kernel_none h]; exact Hol.const 0

variable [IntegrationTheory]

section
variable {w : K → KS2 → B}

theorem arc_project_eval (ha : Arc w) (hw : ∀ t ∈ delta, Lifts (w t)) {c : K → KS2}
    (hr : 0 ≤ r) (hp : Price (-r) n) (hc : Arc c) (hm : MapsTo c delta (kBall r a)) :
    Arc (fun t => project n (w t) (c t)) := by
  apply arc_integralZ (f := fun t y => kernel n (c t) y • w t y)
  · intro y _
    simp only [kernel_symm _ _ y]
    exact ((hol_kernel hr hp y a).arc hc hm).smul (ha y)
  · exact fun t ht => ((lifts_kernel' n (c t)).smul (hw t ht)).integrableZ

theorem arc_project (ha : Arc w) (hw : ∀ t ∈ delta, Lifts (w t)) (n) :
    Arc (fun t => project n (w t)) := by
  obtain ⟨p,h⟩ := exists_price n
  exact fun x => arc_project_eval ha hw (le_max_left 0 (-p))
    (h.mono (neg_le.mp (le_max_right ..))) (.const x) (fun _ _ => mem_kBall)

end

theorem regular (hr : 0 ≤ r) (hp : Price (-r) n) (hf : HasDegree n f) :
    RegularZ r f univ :=
  ⟨hf.1.mono (subset_univ _), fun x _ => hf.2 ▸ (show Hol (project n f) (kBall r x) from
    fun _ hc hm => arc_project_eval (.const f) (fun _ _ => hf.1) hr hp hc hm)⟩

theorem regular_kernel (hr : 0 ≤ r) (hp : Price (-r) n) :
    RegularZ r (fun z : KS2 × KS2 => kernel n z.1 z.2) univ := by
  refine ⟨(lifts_kernel n).mono (subset_univ _), fun x _ c hc hm => ?_⟩
  have ha : Arc (fun t => kernel n (c t).1) := by
    intro y
    simp only [kernel_symm _ _ y]
    exact (hol_kernel hr hp y x.1).arc hc.fst (fun _ h => (mem_kBall_prod.mp (hm h)).1)
  have h := arc_project_eval ha (fun _ _ => lifts_kernel' n _) hr hp hc.snd (a := x.2)
    (fun _ h => (mem_kBall_prod.mp (hm h)).2)
  simpa only [(kernel_deg n _).2] using h

theorem regular_zonal (hr : 0 ≤ r) (hp : Price (-r) n) :
    RegularZ r (fun z : KS2 × KS2 => legendre n (z.1.1 ⬝ᵥ z.2.1)) univ := by
  by_cases h : n ∈ labels
  · have := h.1
    exact ((RegularZ.const (2*n+1)⁻¹).mul (regular_kernel hr hp)).congr
      (fun _ _ => inv_mul_cancel_left₀ (by positivity) _)
  · rw [legendre_none h]; exact .const 0

theorem regular_cos [ElemTheory] (hr : 0 ≤ r) (hp : Price (-r) n) :
    RegularZ r (fun t => legendre n (K.cos t)) univ := by
  have e (t) : (longitude t 0).1 = arr3 t.cos t.sin 0 := by simp [longitude_val]
  have h : RegularZ r (fun t => longitude t 0) univ := by
    apply regularZ_ksph_iff.mpr
    simp only [e]
    apply RegularZ.pi
    intro i; fin_cases i
    · exact regularZ_cos.weaken hr
    · exact regularZ_sin.weaken hr
    · exact .const 0
  refine ((regular hr hp (zonal_deg n (axis 0))).comp h (mapsTo_univ _ _) ?_).congr ?_
  · rintro t _ s ⟨p,hp,hs⟩
    change Price p (s-t) at hs
    refine ⟨p,hp,KSph.kClose_iff.mpr ?_⟩
    rw [e,e]
    intro i; fin_cases i
    · exact hs.of_abs_le (K.abs_cos_sub_cos_le ..)
    · exact hs.of_abs_le (K.abs_sin_sub_sin_le ..)
    · change Price p (0-0 : K); rw [sub_zero]; exact .zero
  · intro t _
    simp [axis, e]

variable {α β : Type} [Reps α β] {s : Set α}
variable [GenericTheory]

section
omit [IntegrationTheory]

theorem liftsOn_project_eval {w : α → KS2 → B} {l : α → K} {x : α → KS2}
    (hw : LiftsOn (Function.uncurry w) (s ×ˢ univ))
    (hl : LiftsOn l s) (hi : ∀ a ∈ s, IntK (l a)) (hx : LiftsOn x s) :
    LiftsOn (fun a => project (l a) (w a) (x a)) s := by
  have hk : LiftsOn (fun z : α × KS2 => kernel (l z.1) (x z.1) z.2) (s ×ˢ univ) :=
    liftsOn_kernel.comp (U := s ×ˢ univ) (f := fun z : α × KS2 => (l z.1,x z.1,z.2))
      ((hl.comp LiftsOn.id.fst (fun _ h => h.1)).pair
        ((hx.comp LiftsOn.id.fst (fun _ h => h.1)).pair LiftsOn.id.snd))
      (fun _ h => ⟨hi _ h.1,trivial⟩)
  exact LiftsOn.integralZ_finite (f := fun a y => kernel (l a) (x a) y • w a y) (hk.smul hw)

theorem liftsOn_project (hf : Lifts f) :
    LiftsOn (fun z : K × KS2 => project z.1 f z.2) ({n | IntK n} ×ˢ univ) :=
  liftsOn_project_eval (w := fun _ => f) (hf.comp LiftsOn.id.snd (mapsTo_univ _ _))
    LiftsOn.id.fst (fun _ h => h.1) LiftsOn.id.snd

theorem liftsOn_project_param {w : α → KS2 → B}
    (hw : LiftsOn (Function.uncurry w) (s ×ˢ univ)) :
    LiftsOn (fun z : α × K × KS2 => project z.2.1 (w z.1) z.2.2) (s ×ˢ ({n | IntK n} ×ˢ univ)) :=
  liftsOn_project_eval (α := α × K × KS2) (l := fun z : α × K × KS2 => z.2.1) (x := fun z => z.2.2)
    (w := fun z => w z.1)
    (hw.comp (f := fun z : (α × K × KS2) × KS2 => (z.1.1,z.2))
      (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) (fun _ h => ⟨h.1.1,h.2⟩))
    LiftsOn.id.snd.fst (fun _ h => h.2.1) LiftsOn.id.snd.snd

end

section
variable [Arcs α] [KClose α]

/- Sharp parametric width criterion for an operator. Slice arcs alone
suffice with an evaluation clause; lifts are required jointly. -/

omit [TransferTheory] [KBridgeTheory] [IntegrationTheory] [GenericTheory]
  [AddCommGroup B] [Module K B] [Cart B] [Prices B]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [RepsCart B S] in
theorem regular_op (T : (KS2 → B) → KS2 → B)
    (hl : ∀ {u : Set α} {f : α → KS2 → B},
      LiftsOn (Function.uncurry f) (u ×ˢ univ) →
      (∀ z ∈ u, RegularZ r (f z) univ) →
      LiftsOn (fun p : α × KS2 => T (f p.1) p.2) (u ×ˢ univ))
    (ha : ∀ {w : K → KS2 → B} {x : K → KS2} {b},
      Arc w → (∀ t ∈ delta, RegularZ r (w t) univ) →
      Arc x → MapsTo x delta (kBall r b) → Arc (fun t => T (w t) (x t)))
    {f : α → KS2 → B} (hf : RegularZ r (Function.uncurry f) (s ×ˢ univ)) :
    RegularZ r (fun p : α × KS2 => T (f p.1) p.2) (s ×ˢ univ) := by
  have h := hf.thick
  rw [kThick_prod, kThick_univ] at h
  have hz z (hz : z ∈ kThick r s) : RegularZ r (f z) univ :=
    h.right (fun _ e => ⟨hz,e⟩)
  constructor
  · rw [kThick_prod, kThick_univ]
    exact hl h.liftsOn hz
  intro p hp c hc hm
  exact ha (w := fun t => f (c t).1)
    (fun y => (hf.hol (p.1,y) ⟨hp.1,trivial⟩).arc (hc.fst.pair (.const y))
      (fun _ h => mem_kBall_prod.mpr ⟨(mem_kBall_prod.mp (hm h)).1,mem_kBall⟩))
    (fun _ h => hz _ ⟨_,hp.1,(mem_kBall_prod.mp (hm h)).1⟩) hc.snd
    (fun _ h => (mem_kBall_prod.mp (hm h)).2)

theorem regular_project_param {f : α → KS2 → B}
    (hr : 0 ≤ r) (hp : Price (-r) n)
    (hf : RegularZ r (Function.uncurry f) (s ×ˢ univ)) :
    RegularZ r (fun p : α × KS2 => project n (f p.1) p.2) (s ×ˢ univ) := by
  refine regular_op _ ?_
    (fun h g => arc_project_eval h (fun _ ht => (g _ ht).liftsOn) hr hp) hf
  intro u f hl _
  by_cases h : n ∈ labels
  · exact (liftsOn_project_param hl).comp (f := fun z : α × KS2 => (z.1,n,z.2))
      (LiftsOn.id.fst.pair ((LiftsOn.const n).pair LiftsOn.id.snd))
      (fun _ hz => ⟨hz.1,h.2,hz.2⟩)
  · simp only [project_none h]; exact .const 0

end

section
omit [IntegrationTheory]

theorem price_project (hr : 0 ≤ r) (hp : Price (-r) n) (hf : Lifts f) {p}
    (h : Price p f) : Price (p-r) (project n f) := by
  intro x
  rw [show p-r=0+(-r+p) by ring]
  exact price_integralZ_finite (μ := kProb2) (by rw [kProb_mass]; exact .one)
    ((lifts_kernel' n x).smul hf)
    (fun y _ => ((price_amp hr hp).of_abs_le (kernel_bound ..)).smul (h y))

theorem adjoint {f : KS2 → K} (hf : Lifts f) (hg : Lifts g) (n) :
    ∫ᶻ x, project n f x • g x ∂kProb2 = ∫ᶻ x, f x • project n g x ∂kProb2 := by
  simp only [project, ← integralZ_smul_const, ← integralZ_smul]
  rw [integralZ_swap_finite]
  · exact integralZ_congr fun x _ => integralZ_congr fun y _ => by
      rw [smul_eq_mul, kernel_symm n y, mul_comm, mul_smul]
  · exact ((LiftsOn.mono (lifts_kernel n) (subset_univ _)).smul
      (hf.comp LiftsOn.id.snd (mapsTo_univ _ _))).smul
      (hg.comp LiftsOn.id.fst (mapsTo_univ _ _))

end

/-! ## Angular derivatives -/

section
omit [GenericTheory] [IntegrationTheory]

private theorem derivatives (hf : SmoothZ f univ) (n) :
    (∀ i, kRderiv i (project n f) = project n (kRderiv i f)) ∧
    lap (project n f) = (-n*(n+1)) • project n f := by
  by_cases h : n ∈ labels
  · have : FiniteDimensional ℝ S := RepsCart.finiteDimensional (A := B)
    obtain ⟨l,hl⟩ := labels_iff.mp h
    obtain ⟨F,hf,ht,hc⟩ := KS3.smooth_model rBridge hf
    obtain ⟨hw,hd⟩ := KS3.transfer_commutator rBridge (project n) (S2.project l)
      (fun _ c => ⟨S2.cm_project c.continuous l,
        fun i => S2.Rderiv_project (c.of_le (by decide)) i l⟩)
      (fun _ _ hm c => models_project hm (.of_forall fun [_] => c.continuous) hl)
      hf ht hc
    refine ⟨hd,funext fun x => ?_⟩
    have h : Reads (lap (project n f) x) (S2.lap (S2.project l F) (rep x)) := by
      rw [lap_apply]
      simp only [S2.lap, Finset.sum_apply]
      exact Reads.sum (g := fun i => Rderivs [i,i] (S2.project l F) (rep x))
        (fun i _ => hw [i,i] trivial (.rep x))
    rw [Pi.smul_apply]
    exact h.eq ((hl.neg.mul (hl.add .one)).smul (hw [] trivial (.rep x)))
      (.of_forall fun [_] => congrFun (S2.deg_iff.mp (S2.project_deg hc.continuous l)).2 _)
  · simp only [project_none h, lap_zero, smul_zero]
    exact ⟨fun i => kR_const 0 i,trivial⟩

theorem kRderiv_project (hf : SmoothZ f univ) (i n) :
    kRderiv i (project n f) = project n (kRderiv i f) :=
  (derivatives hf n).1 i

theorem project_eigen [KmanTheory] (hf : SmoothZ f univ) (n) :
    project n (lap f) = (-n*(n+1)) • project n f := by
  rw [← (derivatives hf n).2, lap, lap, project_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [kRderiv_project hf, kRderiv_project (hf.op _)]

end

omit [GenericTheory] in
theorem degree_lap (hf : HasDegree n f) :
    SmoothZ f univ ∧ lap f = (-n*(n+1)) • f := by
  obtain ⟨p,hp⟩ := exists_price n
  have h : SmoothZ f univ := ⟨_,regular (le_max_left 0 (-p))
    (hp.mono (neg_le.mp (le_max_right ..))) hf⟩
  have hd := (derivatives h n).2
  rw [hf.2] at hd
  exact ⟨h,hd⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KS2
