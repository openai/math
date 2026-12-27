module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine.Wall
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# The maximum principle in our setting
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Asymptotics Set MeasureTheory UpperHalfPlane
open CongruenceSubgroup
open scoped Topology ComplexConjugate ModularForm MatrixGroups Manifold Real
local notation "ii" => Complex.I

variable {x y : ℍ}

theorem shift (γ : SL(2,ℤ)) (z : ℍ) :
    ∃ w : ℍ, |w.re| ≤ 32 ∧ w.im = z.im ∧ Lands (γ • z) (γ • w) := by
  obtain ⟨n,h⟩ := ModularGroup_T_zpow_mem_verticalStrip z (N := 32) (by decide)
  norm_num only [Nat.cast_ofNat] at h
  refine ⟨_,h.1,by rw [modular_T_zpow_smul]; simp,?_⟩
  have ht := ModularGroup_T_pow_mem_Gamma 32 (32*n) (dvd_mul_right ..)
  exact ⟨_,gamma_le_gamma0 32 ((Gamma_normal 32).conj_mem _ ht γ),
    by rw [mul_smul,mul_smul,inv_smul_smul]⟩

theorem box_compact {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    IsCompact {z : ℍ | |z.re| ≤ c ∧ z.im ∈ Icc a b} := by
  let g (p : ℝ × ℝ) := pt p.1 p.2
  have h : ContinuousOn g (Icc (-c) c ×ˢ Icc a b) := fun _ hp =>
    (pt_cont continuousAt_fst continuousAt_snd (ha.trans_le hp.2.1)).continuousWithinAt
  convert (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn h using 1
  ext z
  constructor
  · rintro ⟨h,k⟩
    refine ⟨(z.re,z.im),⟨abs_le.mp h,k⟩,
      isEmbedding_coe.injective (Complex.ext (pt_re _ z.im_pos) (pt_im _ z.im_pos))⟩

  · rintro ⟨p,⟨s,t⟩,rfl⟩
    rw [_root_.Set.mem_ofPred_eq, show g p = pt p.1 p.2 from rfl,pt_re _ (ha.trans_le t.1),pt_im _ (ha.trans_le t.1)]
    exact ⟨abs_le.mpr s,t⟩

open InnerProductSpace

structure Held (U : Set ℍ) (f : ℍ → ℝ) : Prop where
  small : Uᶜ.Countable
  isOpen : IsOpen U
  ring : Ringing f U
  lands : ∀ {x y}, Lands x y → x ∈ U → y ∈ U ∧ f y = f x
  traps : ∀ x, x ∉ U → ∃ M, ∀ᶠ y in 𝓝[≠] x, y ∈ U ∧ f y ≤ M
  caps : ∀ γ : SL(2,ℤ), ∃ a M, 0 < a ∧
    ∀ z ∈ verticalStrip 32 a, γ • z ∈ U ∧ f (γ • z) ≤ M

namespace Held

variable {U : Set ℍ} {f : ℍ → ℝ}

theorem conn (h : Held U f) : IsConnected U := connected h.small

private theorem empty_tether (h : Held U f) : Tether f U ∅ :=
  tether_compact h.ring h.conn.nonempty isCompact_empty (empty_subset _)

theorem compact_tether (h : Held U f) {K} (hk : IsCompact K) : Tether f U K := by
  refine hk.induction_on h.empty_tether (fun _ _ hs e => e.mono hs)
    (fun _ _ e => e.union) ?_
  intro x _
  by_cases hx : x ∈ U
  · obtain ⟨S,c,n,s⟩ := exists_compact_subset h.isOpen hx
    exact ⟨S,mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp n),
      tether_compact h.ring h.conn.nonempty c s⟩
  obtain ⟨_,p⟩ := h.traps x hx
  obtain ⟨W,n,w⟩ := puncture h.isOpen h.conn h.ring hx p
  exact ⟨W,mem_nhdsWithin_of_mem_nhds n,w⟩

open ModularGroup (fd)

theorem cusp_tether (h : Held U f) (γ : SL(2,ℤ)) :
    Tether f U ((γ • ·) '' fd) := by
  obtain ⟨a,M,ha,p⟩ := h.caps γ
  let g (z : ℍ) := (γ⁻¹ • z).im
  have e z : g (γ • z) = z.im := by unfold g; rw [inv_smul_smul]
  have hg : Ringing g U := by
    let F z := ((γ⁻¹ • ofComplex z : ℍ) : ℂ)
    have dh : DifferentiableOn ℂ F (range UpperHalfPlane.coe) := by
      rintro _ ⟨z,rfl⟩
      exact (smul_deriv _ _).differentiableAt.differentiableWithinAt
    intro z _
    exact (dh.analyticAt (isOpenEmbedding_coe.isOpen_range.mem_nhds
      (mem_range_self z))).harmonicAt_im

  have s (x) (hx : x ∈ U) :
      ∃ w : ℍ, |w.re| ≤ 32 ∧ w.im = g x ∧ f (γ • w) = f x := by
    obtain ⟨w,hw,i,l⟩ := shift γ (γ⁻¹ • x)
    rw [smul_inv_smul] at l
    exact ⟨w,hw,i,(h.lands l hx).2⟩
  suffices t : Tether f U {x | a ≤ g x} by
    apply (t.union (h.compact_tether ((tile_compact a).image (continuous_smul_sl γ)))).mono
    rintro _ ⟨z,hz,rfl⟩
    rcases le_total a z.im with l|l
    · left
      rwa [_root_.Set.mem_ofPred_eq,e]
    · exact Or.inr (mem_image_of_mem _ ⟨hz,l⟩)
  refine barrier h.isOpen h.conn h.ring hg (M := M) ?_ ?_
  · intro x hx gx
    obtain ⟨w,hw,i,j⟩ := s x hx
    exact j ▸ (p w ⟨hw,by rwa [i]⟩).2
  intro b _
  refine ⟨_,(box_compact ha b 32).image (continuous_smul_sl γ), ?_, ?_⟩
  · rintro _ ⟨w,⟨hw,i⟩,rfl⟩
    exact ⟨(p w ⟨hw,i.1⟩).1, (e w).symm ▸ i⟩
  · rintro x ⟨hx,gx⟩
    obtain ⟨w,hw,i,j⟩ := s x hx
    exact ⟨_,mem_image_of_mem _ ⟨hw,i.symm ▸ gx⟩, j.symm, ((e w).trans i).symm⟩

theorem const (h : Held U f) (hx : x ∈ U) (hy : y ∈ U) : f x = f y := by
  choose p a b using fun q : Slot => h.cusp_tether (shard q)
  obtain ⟨q,-,m⟩ := Finset.exists_max_image Finset.univ (fun i => f (p i))
    ⟨keySlot,Finset.mem_univ _⟩
  have hm : IsLocalMax f (p q) := by
    filter_upwards [h.isOpen.mem_nhds (a q)] with v hv
    obtain ⟨γ,hγ⟩ := ModularGroup.exists_smul_mem_fd v
    obtain ⟨r,δ,k,e⟩ := exists_shard γ⁻¹
    have l : Lands (shard r • (γ • v)) v :=
      ⟨δ,k,by rw [← mul_smul, ← e, inv_smul_smul]⟩
    obtain ⟨hw,i⟩ := h.lands l.symm hv
    exact i.ge.trans ((b r _ ⟨mem_image_of_mem _ hγ,hw⟩).trans (m r (Finset.mem_univ _)))
  exact (h.ring.const h.conn (a q) hm hx).trans (h.ring.const h.conn (a q) hm hy).symm

end Held

theorem constant (r : ℍ → ℝ)
    (hr : ∀ γ ∈ grp, ∀ z, r (γ • z) = r z)
    (hh : ∀ z : ℍ, HarmonicAt (r ∘ ofComplex) z)
    (hc : ∀ γ : SL(2,ℤ), ∃ C, ∀ᶠ z : ℍ in atImInfty, C ≤ r (γ • z))
    (x y : ℍ) :
    r x = r y := by
  have k : Held univ (fun z => -r z) := by
    refine ⟨by simp,isOpen_univ,fun z _ => (hh z).neg,?_,by simp,?_⟩
    · rintro z _ ⟨γ,h,rfl⟩ _
      exact ⟨mem_univ _,congrArg Neg.neg (hr _ h _)⟩
    · intro γ
      obtain ⟨C,b⟩ := hc γ
      obtain ⟨a,l⟩ := eventually_atTop.mp (eventually_comap.mp b)
      refine ⟨max a 1,-C,by positivity, fun z h => ⟨mem_univ _,neg_le_neg ?_⟩⟩
      exact l z.im ((le_max_left ..).trans h.2) z rfl
  exact neg_inj.mp (k.const (mem_univ x) (mem_univ y))

theorem few_unclear : {x | Clear x}ᶜ.Countable := by
  have h (m : ℕ) [NeZero m] : {x | mass m x ≠ 0}.Countable := by
    have : Countable SL(2,ℤ) := by
      change Countable {M : Matrix (Fin 2) (Fin 2) ℤ // M.det = 1}
      have : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
        inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
      infer_instance
    apply (countable_range (fun p : Hecke.Idx m × SL(2,ℤ) => p.2 • nbr p.1 cm)).mono
    intro x hx
    change ¬ mass m x = 0 at hx
    rw [mass_zero_iff] at hx
    push Not at hx
    obtain ⟨i,γ,_,rfl⟩ := hx
    exact ⟨(i,γ),rfl⟩
  refine ((h 5).union (h 13)).mono (fun x hx => ?_)
  exact not_and_or.mp hx

structure Echoes (I : ℍ → ℂ) : Prop where
  invariant : ∀ γ ∈ grp, ∀ v, I (γ • v) = I v
  harmonic : ∀ v, Clear v → HarmonicAt (I ∘ ofComplex) v
  sings : ∀ v : ℍ, ∃ M, ∀ᶠ w in 𝓝[≠] v, Clear w ∧
    ‖I w + 4 * (charge v : ℂ) * Real.log ‖(w : ℂ) - v‖‖ ≤ M
  cap : ∀ γ : SL(2,ℤ), ∃ a M, ∀ v ∈ verticalStrip 32 a,
    Clear (γ • v) ∧ ‖I (γ • v)‖ ≤ M / v.im

theorem Echoes.compare {I : ℍ → ℂ} {g : ℍ → ℝ}
    (e : Echoes I) (p : Peals g) (hx : Clear x) :
    I x = 4 * (g x : ℂ) := by
  let J (v) := I v - ((4 * g v : ℝ) : ℂ)
  have k (L : ℂ →L[ℝ] ℝ) (hl : ∀ z, L z ≤ ‖z‖) : Held {x | Clear x} (L ∘ J) := by
    have bound (v) (r : ℝ) : L (J v) ≤ ‖I v + 4 * r‖ + 4 * ‖g v + r‖ := by
      have eq : J v = I v + 4 * r - 4 * ((g v + r : ℝ) : ℂ) := by
        unfold J
        push_cast; ring
      refine (hl _).trans ?_
      rw [eq]
      refine (norm_sub_le ..).trans (le_of_eq ?_)
      rw [norm_mul, Complex.norm_real]
      norm_num
    refine ⟨few_unclear, isOpen_iff_mem_nhds.mpr (fun x hx => ?_), ?_, ?_, ?_, ?_⟩
    · obtain ⟨_,b⟩ := e.sings x
      filter_upwards [eventually_nhdsWithin_iff.mp b] with y hy
      by_cases h : y = x
      · exact h.symm ▸ hx
      · exact (hy h).1
    · intro v hv
      exact ((e.harmonic v hv).sub
        (((p.harmonic v hv).const_smul (c := 4)).comp_CLM Complex.ofRealCLM)).comp_CLM L

    · intro x y l hx
      refine ⟨l.clear_iff.mp hx,?_⟩
      obtain ⟨γ,h,rfl⟩ := l
      simp only [Function.comp_apply,J,e.invariant _ h,p.invariant _ h _ hx]
    · intro v _
      obtain ⟨M,b⟩ := e.sings v
      obtain ⟨D,d⟩ := (p.sings v).bound
      simp only [norm_one,mul_one] at d
      refine ⟨M+4*D,?_⟩
      filter_upwards [b,d] with w h k
      refine ⟨h.1,(bound w _).trans (add_le_add ?_ (mul_le_mul_of_nonneg_left k (by norm_num)))⟩
      rw [Complex.ofReal_mul, ← mul_assoc]
      exact h.2

    · intro γ
      obtain ⟨a,M,b⟩ := e.cap γ
      obtain ⟨D,d⟩ := (p.cap γ).bound
      simp only [norm_one,mul_one] at d
      obtain ⟨t,q⟩ := eventually_atTop.mp (eventually_comap.mp d)
      refine ⟨max 1 (max a t), |M|+4*D, by positivity, fun v hv => ?_⟩
      obtain ⟨h1,h2,h3⟩ := (by simpa using hv.2 : 1 ≤ v.im ∧ a ≤ v.im ∧ t ≤ v.im)
      obtain ⟨l,i⟩ := b v ⟨hv.1,h2⟩
      refine ⟨l,(bound _ 0).trans ?_⟩
      rw [Complex.ofReal_zero,mul_zero,add_zero,add_zero]
      refine add_le_add (i.trans ?_)
        (mul_le_mul_of_nonneg_left (q _ h3 _ rfl) (by norm_num))
      rw [div_le_iff₀ v.im_pos]
      exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) h1)
  have h (y) (hy : Clear y) : J y = J x :=
    Complex.ext ((k Complex.reCLM Complex.re_le_norm).const hy hx)
      ((k Complex.imCLM Complex.im_le_norm).const hy hx)

  obtain ⟨a,M,b⟩ := e.cap 1
  simp only [one_smul] at b
  have d : ∀ᶠ t in atTop, Clear (pt 0 t) ∧ ‖I (pt 0 t)‖ ≤ M/t := by
    filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop a] with t h1 h2
    simpa only [pt_im _ h1] using b (pt 0 t)
      ⟨by rw [pt_re _ h1]; norm_num, by rwa [pt_im _ h1]⟩
  have i : Tendsto (I ∘ pt 0) atTop (𝓝 0) := squeeze_zero_norm'
    (d.mono (fun t h => h.2)) (tendsto_const_nhds.div_atTop tendsto_id)
  have j : Tendsto (pt 0) atTop atImInfty := tendsto_comap_iff.mpr (tendsto_id.congr'
    ((eventually_gt_atTop 0).mono (fun t ht => (pt_im 0 ht).symm)))
  have l : Tendsto (J ∘ pt 0) atTop (𝓝 0) := by
    simpa only [mul_zero, Complex.ofReal_zero, sub_zero] using!
      i.sub (((p.limit.comp j).const_mul 4).ofReal)
  have e0 : 0 = J x := tendsto_nhds_unique_of_eventuallyEq l tendsto_const_nhds
    (d.mono (fun t ht => h _ ht.1))
  simpa [J, sub_eq_zero] using e0.symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine
