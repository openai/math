module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Travel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Nonstationary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Reading a traveling test on a transverse curve
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross

set_option autoImplicit false
set_option genInjectivity false

noncomputable section

open SmoothBranching.Extensions
open scoped Ultra.Grow

open _root_.Filter Topology Ultra

/-! ### Mixed jets along a trail -/

public section

variable {D E F G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {d : ℕ}

structure Trail (B : Budget) (a : Hy (D → V d)) (x : Hy D) (k : ℕ) (r : Hy ℝ)
    (f : Hy (V d → E)) : Prop where
  cont : Ev (ContinuousAt a x)
  cd : Ev (ContDiffAt ℝ k f (a x))
  jets : ∀ l : List (Fin d), l.length ≤ k → AllJetAt B r (pds l f ∘ a) x

namespace Trail

variable {B : Budget} {a : Hy (D → V d)} {x : Hy D} {k : ℕ} {r s : Hy ℝ}
variable {f g : Hy (V d → E)}

theorem of_all (ha : AllJetAt B 1 a x) (hf : AllJetAt B r f (a x)) :
    Trail B a x k r f :=
  ⟨(ha 0).cd.mono (fun h => h.continuousAt), (hf k).cd,
    fun l _ => ha.comp_left (hf.pds l)⟩

theorem head (h : Trail B a x k r f) : AllJetAt B r (f ∘ a) x :=
  h.jets [] (Nat.zero_le _)

theorem mono (h : Trail B a x k r f) (hrs : r ≲[B] s) : Trail B a x k s f :=
  ⟨h.cont, h.cd, fun l hl => (h.jets l hl).mono hrs⟩

theorem lower {j : ℕ} (h : Trail B a x k r f) (hj : j ≤ k) : Trail B a x j r f :=
  ⟨h.cont, h.cd.mono (fun h => h.of_le (by exact_mod_cast hj)),
    fun l hl => h.jets l (hl.trans hj)⟩

theorem congr (h : Trail B a x k r f) (he : Ev (g =ᶠ[𝓝 (a x)] f)) : Trail B a x k r g := by
  refine ⟨h.cont, ?_, fun l hl => (h.jets l hl).congr ?_⟩
  · filter_upwards [h.cd, he] with _ hf he using hf.congr_of_eventuallyEq he
  · filter_upwards [h.cont, he] with _ ha he using ha.eventually (he.pds l)

theorem deriv (h : Trail B a x k r f) (i : Fin d) {j : ℕ} (hj : j < k) :
    Trail B a x j r (pd i f) := by
  refine ⟨h.cont, h.cd.mono (fun h => h.pd i (by exact_mod_cast hj)), fun l hl => ?_⟩
  have := h.jets (l ++ [i]) (by simp; omega)
  simpa only [pds_append, pds_nil, pds_cons] using this

theorem build (ha : Ev (ContinuousAt a x)) (hf : Ev (ContDiffAt ℝ k f (a x)))
    (hj : AllJetAt B r (f ∘ a) x)
    (hd : ∀ (i : Fin d) (j : ℕ), j < k → Trail B a x j r (pd i f)) :
    Trail B a x k r f := by
  refine ⟨ha, hf, fun l hl => ?_⟩
  induction l using List.reverseRecOn with
  | nil => exact hj
  | append_singleton l i _ =>
    simp only [pds_append]
    exact (hd i l.length (by rw [List.length_append] at hl; exact hl)).jets l .refl

theorem around (h : Trail B a x k r f) {j : ℕ} (hj : j < k) :
    Ev (∀ᶠ y in 𝓝 (a x), DifferentiableAt ℝ f y) := by
  filter_upwards [h.cd] with _ hf
  have h1 := hf.of_le (m := 1) (by exact_mod_cast (show 1 ≤ k by omega))
  exact (h1.eventually (by decide)).mono fun _ h => h.differentiableAt one_ne_zero

theorem add (hf : Trail B a x k r f) (hg : Trail B a x k r g) :
    Trail B a x k r (fun y => f y + g y) := by
  induction k using Nat.strong_induction_on generalizing f g with | h k ih =>
  refine .build hf.cont ?_ (hf.head.add hg.head) (fun i j hj => ?_)
  · filter_upwards [hf.cd, hg.cd] with _ hf hg using hf.add hg
  · refine (ih j hj (hf.deriv i hj) (hg.deriv i hj)).congr ?_
    filter_upwards [hf.around hj, hg.around hj] with _ hf hg
    filter_upwards [hf, hg] with _ hf hg using pd_fun_add hf hg

open scoped FastInstances.Normed

theorem bilinear (L : E →L[ℝ] F →L[ℝ] G) {g : Hy (V d → F)}
    (hf : Trail B a x k r f) (hg : Trail B a x k s g) :
    Trail B a x k (r * s) (fun y => L (f y) (g y)) := by
  induction k using Nat.strong_induction_on generalizing f g with | h k ih =>
  refine .build hf.cont ?_ (hf.head.bilinear L hg.head) (fun i j hj => ?_)
  · filter_upwards [hf.cd, hg.cd] with _ hf hg
    exact (L.contDiff.comp_contDiffAt _ hf).clm_apply hg
  · refine ((ih j hj (hf.deriv i hj) (hg.lower hj.le)).add
      (ih j hj (hf.lower hj.le) (hg.deriv i hj))).congr ?_
    filter_upwards [hf.around hj, hg.around hj] with _ hf hg
    filter_upwards [hf, hg] with _ hf hg using pd_bilinear L hf hg

theorem clm {L : Hy (E →L[ℝ] F)} (hf : Trail B a x k r f) (hL : ‖L‖ ≲[B] s) :
    Trail B a x k (s * r) (fun y => L (f y)) := by
  induction k using Nat.strong_induction_on generalizing f with | h k ih =>
  refine .build hf.cont ?_ ?_ (fun i j hj => ?_)
  · filter_upwards [hf.cd] with _ hf using L.contDiff.comp_contDiffAt _ hf
  · exact hf.head.clm_comp hL
  · refine (ih j hj (hf.deriv i hj)).congr ?_
    filter_upwards [hf.around hj] with _ hf
    filter_upwards [hf] with _ hf using pd_clm_comp L hf

theorem map (L : E →L[ℝ] F) (hf : Trail B a x k r f) :
    Trail B a x k r (fun y => L (f y)) := by
  simpa only [one_mul] using hf.clm (L := L) (.const _)

theorem zero (ha : Ev (ContinuousAt a x)) : Trail B a x k r (fun _ => (0 : E)) := by
  induction k using Nat.strong_induction_on with | h k ih =>
  refine .build ha (.of_forall contDiffAt_const) .zero (fun i j hj => ?_)
  exact (ih j hj).congr (.of_forall <| .of_forall fun _ => pd_zero)

theorem sum (ha : Ev (ContinuousAt a x)) {ι : Type*} {t : Finset ι}
    {f : Hy (ι → V d → E)} (hf : ∀ i ∈ t, Trail B a x k r (f i)) :
    Trail B a x k r (fun y => ∑ i ∈ t, f i y) := by
  classical
  induction t using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using zero (E := E) (B := B) (k := k) (r := r) ha
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (by simp)).add (ih fun j hj => hf j (by simp [hj]))

theorem smul {g : Hy (V d → ℝ)} (hg : Trail B a x k r g) (hf : Trail B a x k s f) :
    Trail B a x k (r * s) (fun y => g y • f y) :=
  hg.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hf

theorem comp {d' : ℕ} {f : Hy (V d' → E)} {g : Hy (V d → V d')}
    (hf : Trail B (g ∘ a) x k r f) (hg : Trail B a x k 1 g) :
    Trail B a x k r (f ∘ g) := by
  induction k using Nat.strong_induction_on generalizing f with | h k ih =>
  refine .build hg.cont ?_ hf.head (fun i j hj => ?_)
  · filter_upwards [hf.cd, hg.cd] with _ hf hg using hf.comp (a x) hg
  · have h : Trail B a x j (1 * r) (fun y => ∑ l, pd i g y l • pd l f (g y)) :=
      .sum hg.cont (fun l _ => ((hg.deriv i hj).map (ContinuousLinearMap.proj l)).smul
        (ih j hj (hf.deriv l hj) (hg.lower hj.le)))
    simp only [one_mul] at h
    refine h.congr ?_
    filter_upwards [hf.around hj, hg.cd, hg.around hj] with _ hf hg hg'
    filter_upwards [hg.continuousAt.eventually hf, hg'] with y hf hg'
    exact (pd_fun_comp hf hg').trans (fderiv_apply_eq_sum_pd ..)

end Trail
end

/-! ### Demodulated derivatives -/

open Complex (I exp)

def wave (b : ℝ) (ψ : V 5 → ℝ) (z : V 5) : ℂ :=
  exp (I * ((b⁻¹ : ℝ) : ℂ) * (ψ z : ℂ))

def ik (b : ℝ) : ℝ →L[ℝ] ℂ :=
  (((b⁻¹ : ℝ) • (I • Complex.ofRealCLM)))

theorem wave_eq (b : ℝ) (ψ : V 5 → ℝ) (z : V 5) :
    wave b ψ z = exp (ik b (ψ z)) := by simp [ik, wave, mul_assoc, mul_left_comm I]

variable {ι : Type} [Fintype ι]

theorem pd_wave {ψ : V 5 → ℝ} {r : V 5 → ι → ℂ} {z : V 5}
    (hψ : DifferentiableAt ℝ ψ z) (hr : DifferentiableAt ℝ r z) (b : ℝ) (i : Fin 5) :
    pd i (fun u => wave b ψ u • r u) z =
      wave b ψ z • (ik b (pd i ψ z) • r z + pd i r z) := by
  simp only [wave_eq]
  have h := ((ik b).hasFDerivAt.comp z hψ.hasFDerivAt).cexp
  refine (pd_bilinear (ContinuousLinearMap.lsmul ℝ ℂ) h.differentiableAt hr).trans ?_
  rw [smul_add, ← mul_smul]
  rw [pd, h.fderiv]
  rfl

def demod (b : ℝ) (ψ : V 5 → ℝ) (l : List (Fin 5)) (r : V 5 → ι → ℂ) (z : V 5) :=
  (wave b ψ z)⁻¹ • pds l (fun u => wave b ψ u • r u) z

variable {ω : Scale} {b R : Hy ℝ}
variable {a : Hy (ℝ → V 5)} {x : Hy ℝ} {ψ : Hy (V 5 → ℝ)} {r : Hy (V 5 → ι → ℂ)}

theorem demod_bound (hb : Mid ω b) (l : List (Fin 5))
    (hψ : Trail ω.sub a x l.length 1 ψ)
    (hr : Trail ω.sub a x l.length R r) :
    AllJetAt ω.sub (b⁻¹ ^ l.length * R) (demod b ψ l r ∘ a) x := by
  induction l using List.reverseRecOn generalizing r R with
  | nil =>
    simp only [List.length_nil, pow_zero, one_mul]
    refine hr.head.congr (.of_forall (.of_forall fun y => ?_))
    simp [demod, wave, smul_smul]
  | append_singleton l i ih =>
    simp only [List.length_append, List.length_singleton] at *
    have hj : l.length < l.length+1 := Nat.lt_succ_self _
    have hi : ‖ik b‖ ≲[ω.sub] b⁻¹ := by
      simp only [ik, norm_smul]
      ugrow []
    have ht : Trail ω.sub a x l.length (b⁻¹ * R)
        (fun u => ik b (pd i ψ u) • r u + pd i r u) :=
      .add ((((hψ.deriv i hj).clm hi).bilinear (ContinuousLinearMap.lsmul ℝ ℂ)
        (hr.lower hj.le)).mono (by ugrow [])) ((hr.deriv i hj).mono (by ugrow [hb.small, hb.pos]))
    simp only [pow_succ, mul_assoc]
    refine (ih (hψ.lower hj.le) ht).congr ?_
    filter_upwards [hψ.around hj, hr.around hj, hr.cont] with _ hψ hr ha
    have h : pd i (fun u => wave b ψ u • r u) =ᶠ[𝓝 (a x)]
        fun u => wave b ψ u • (ik b (pd i ψ u) • r u + pd i r u) := by
      filter_upwards [hψ, hr] with _ hψ hr using pd_wave hψ hr b i
    filter_upwards [ha.eventually (h.pds l)] with y hy
    simp only [Function.comp_apply, demod, pds_append, pds_cons, pds_nil, hy]

/-! ### A curve integral -/

open MeasureTheory
open scoped FastInstances.Normed

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {μ : Measure ℝ}

theorem via_dual (u : ℝ → E) (ℓ : E →L[ℝ] ℝ)
    (hn : ℓ (∫ v, u v ∂μ) = ‖∫ v, u v ∂μ‖)
    (f : ℝ → ℂ) (hf : Integrable f μ)
    (he : ∀ v, (f v).re = ℓ (u v)) :
    ‖∫ v, u v ∂μ‖ ≤ ‖∫ v, f v ∂μ‖ := by
  by_cases h : Integrable u μ
  · rw [← hn, ← ℓ.integral_comp_comm h]
    have h' : (fun v => ℓ (u v)) = (fun v => Complex.reCLM (f v)) :=
      funext (fun v => (he v).symm)
    rw [h', Complex.reCLM.integral_comp_comm hf]
    exact Complex.re_le_norm _
  · simp [integral_undef h]

def testWave (b : ℝ) (φ : ℝ → ℝ) (a : ℝ → ℂ) (v : ℝ) : ℂ :=
  exp (I * ((b⁻¹ : ℝ) : ℂ) * (φ v : ℂ)) • a v

variable {T : Set ℝ} {φ : Hy (ℝ → ℝ)}

theorem int_wave (hT : IsCompact T)
    {b : ℝ} {φ : ℝ → ℝ} {a : ℝ → ℂ}
    (hs : Function.support a ⊆ T)
    (hc : ∀ v ∈ tsupport a, ContinuousAt φ v ∧ ContinuousAt a v) :
    Integrable (testWave b φ a) :=
  NSP.integ
    (hT.of_isClosed_subset (isClosed_tsupport _) (closure_minimal hs hT.isClosed))
    (fun v hv => by
      obtain ⟨hφ, ha⟩ := hc v hv
      unfold testWave
      fun_prop)
    (fun v hv => by simp [testWave, image_eq_zero_of_notMem_tsupport hv])

theorem tiny_wave (hb : Mid ω b) (hT : IsCompact T)
    {A : Hy ℝ} (hA : A ≲[ω.poly] 1) {a : Hy (ℝ → ℂ)}
    (hs : Ev (Function.support a ⊆ T))
    (h : ∀ v : Hy ℝ, Ev (v ∈ tsupport a) →
      AllJetAt ω.sub 1 φ v ∧ 1 ≲[ω.sub] ‖fderiv ℝ φ v‖ ∧ AllJetAt ω.sub A a v) :
    ‖∫ v, testWave b φ a v‖ ≺[ω.poly] 1 ∧ Ev (Integrable (testWave b φ a)) := by
  constructor
  · refine hb.negl_of_poly hA (fun k => ?_)
    have h₁ : ‖∫ v, testWave b φ a v‖ * |b⁻¹| ^ k ≲[ω.sub] A :=
      nonstationary volume b⁻¹ k hT hs h
    ugrow [h₁, show Ev (|b⁻¹| ^ k * b ^ k = 1) from
      hb.pos.mono fun hp => by simp [abs_of_pos hp, hp.ne']]
  · have hc : Ev (∀ v ∈ tsupport a, ContinuousAt φ v ∧ ContinuousAt a v) := by
      rw [ev_forall]
      intro v
      rw [ev_imp]
      intro hv
      filter_upwards [((h v hv).1 0).cd, ((h v hv).2.2 0).cd] with _ hφ ha
      exact ⟨hφ.continuousAt, ha.continuousAt⟩
    filter_upwards [hs, hc] with _ hs hc using int_wave hT hs hc

omit [FiniteDimensional ℝ E] in
def polarization (ℓ : E →L[ℝ] ℝ) (m : (ι → ℂ) →L[ℝ] E) (a : ι → ℂ) : ℂ :=
  (ℓ (m a) : ℂ) - I * (ℓ (m (I • a)) : ℂ)

omit [FiniteDimensional ℝ E] in
theorem read_re (ℓ : E →L[ℝ] ℝ) (m : (ι → ℂ) →L[ℝ] E) (a : ι → ℂ) (c : ℂ) :
    (c • polarization ℓ m a).re = ℓ (m (c • a)) := by
  have e : polarization ℓ m a =
      StrongDual.extendRCLike (𝕜 := ℂ) (ℓ.comp m) a :=
    (StrongDual.extendRCLike_apply (𝕜 := ℂ) (ℓ.comp m) a).symm
  rw [e, ← map_smul]
  exact StrongDual.re_extendRCLike_apply (𝕜 := ℂ) (ℓ.comp m) (c • a)

omit [FiniteDimensional ℝ E] in
theorem read_jet {ℓ : Hy (E →L[ℝ] ℝ)} {m : Hy (ℝ → (ι → ℂ) →L[ℝ] E)}
    {a : Hy (ℝ → ι → ℂ)} {A v : Hy ℝ}
    (hℓ : ‖ℓ‖ ≲[ω.sub] 1)
    (hm : AllJetAt ω.sub R m v) (ha : AllJetAt ω.sub A a v) :
    AllJetAt ω.sub (R * A) (fun t => polarization ℓ (m t) (a t)) v := by
  have cl {f : Hy (ℝ → E)} (hf : AllJetAt ω.sub (R * A) f v) :
      AllJetAt ω.sub (R * A) (fun t => (ℓ (f t) : ℂ)) v := by
    simpa only [one_mul] using! (hf.clm_comp hℓ).map Complex.ofRealCLM
  exact (cl (hm.clm_apply ha)).sub
    ((cl (hm.clm_apply (ha.map (ContinuousLinearMap.lsmul ℝ ℂ I)))).map
      (ContinuousLinearMap.lsmul ℝ ℂ I))

omit [FiniteDimensional ℝ E] in
theorem read_support (hT : IsCompact T)
    (ℓ : E →L[ℝ] ℝ) (m : ℝ → (ι → ℂ) →L[ℝ] E) (a : ℝ → ι → ℂ) :
    tsupport (T.indicator fun v => polarization ℓ (m v) (a v)) ⊆
      T ∩ tsupport m ∩ tsupport a := by
  refine closure_minimal ?_ ((hT.isClosed.inter (isClosed_tsupport _)).inter
    (isClosed_tsupport _))
  intro v hv
  have ht : v ∈ T := by_contra fun h => hv (Set.indicator_of_notMem h _)
  change T.indicator _ v ≠ 0 at hv
  rw [Set.indicator_of_mem ht] at hv
  exact ⟨⟨ht, by_contra fun h => hv (by simp [polarization,
    image_eq_zero_of_notMem_tsupport h])⟩,
    by_contra fun h => hv (by simp [polarization, image_eq_zero_of_notMem_tsupport h])⟩

theorem tiny_read (hb : Mid ω b) (hT : IsCompact T)
    {m : Hy (ℝ → (ι → ℂ) →L[ℝ] E)} {a : Hy (ℝ → ι → ℂ)}
    {A : Hy ℝ} (hA : A ≲[ω.poly] 1) (hR : R ≲[ω.poly] 1)
    (h : ∀ v : Hy ℝ, Ev (v ∈ T) → Ev (v ∈ tsupport m) → Ev (v ∈ tsupport a) →
      Ev (T ∈ 𝓝 v) ∧
      AllJetAt ω.sub 1 φ v ∧
      1 ≲[ω.sub] ‖fderiv ℝ φ v‖ ∧
      AllJetAt ω.sub R m v ∧ AllJetAt ω.sub A a v) :
    ‖∫ v in T, m v (exp (I * ((b⁻¹ : ℝ) : ℂ) * (φ v : ℂ)) • a v)‖ ≺[ω.poly] 1 := by
  let u : Hy (ℝ → E) := T.indicator fun v =>
    m v (exp (I * ((b⁻¹ : ℝ) : ℂ) * (φ v : ℂ)) • a v)
  have hex : Ev (∃ ℓ : E →L[ℝ] ℝ,
      ‖ℓ‖ ≤ 1 ∧ ℓ (∫ v, u v) = ‖∫ v, u v‖) :=
    .of_forall (exists_dual_vector'' ℝ _)
  obtain ⟨ℓ, hℓ⟩ := ev_exists.mp hex
  obtain ⟨hℓ, hnorm⟩ := ev_and.mp hℓ
  let amp : Hy (ℝ → ℂ) := T.indicator fun v => polarization ℓ (m v) (a v)
  refine (tiny_wave (φ := φ) hb hT (A := R * A)
    (by ugrow [hR, hA]) (a := amp) ?_ ?_).elim (fun hsmall hint => ?_)
  rotate_left 2
  · simp only [← integral_indicator hT.measurableSet]
    change ‖∫ v, u v‖ ≺[ω.poly] 1
    have hl : Ev (‖∫ v, u v‖ ≤ ‖∫ v, testWave b φ amp v‖) := by
      filter_upwards [hnorm, hint] with _ hn hi
      refine via_dual _ _ hn _ hi (fun v => ?_)
      by_cases hv : v ∈ T
      · simp only [testWave, amp, u, Set.indicator_of_mem hv]
        exact read_re ..
      · simp [testWave, amp, u, Set.indicator_of_notMem hv]
    ugrow [hl, hsmall]
  · exact .of_forall (fun hv => Set.support_indicator_subset hv)
  · intro v hv
    have hmem : Ev ((v ∈ T ∧ v ∈ tsupport m) ∧ v ∈ tsupport a) :=
      hv.mono (fun hv => read_support hT ℓ m a hv)
    simp only [ev_and] at hmem
    obtain ⟨ht, hφ, hgrad, hm, ha⟩ := h v hmem.1.1 hmem.1.2 hmem.2
    refine ⟨hφ, hgrad, (read_jet (ℓ := ℓ) (by ugrow [hℓ]) hm ha).congr ?_⟩
    exact ht.mono fun ht => eventually_of_mem ht fun _ hv => Set.indicator_of_mem hv _

end

/-! ### Restrict the traveling test -/

theorem along {φ : V 5 → ℝ} {y : ℝ → V 4} {u v : ℝ}
    (hφ : DifferentiableAt ℝ φ (tx u (y v))) (hy : DifferentiableAt ℝ y v) :
    deriv (fun w => φ (tx u (y w))) v = cov φ (tx u (y v)) ⬝ᵥ deriv y v := by
  refine (hφ.hasFDerivAt.comp_hasDerivAt v
    ((hasDerivAt_const v u).tx hy.hasDerivAt)).deriv.trans ?_
  rw [fderiv_apply_eq_sum_pd, Fin.sum_univ_succ]
  simp [cov, dotProduct, mul_comm]

theorem deriv_small {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (x : ℝ) :
    ‖deriv f x‖ ≤ ‖fderiv ℝ f x‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans (by simp)

def dotR : V 4 →L[ℝ] V 4 →L[ℝ] ℝ :=
  WJ.bundle₂ dotProduct add_dotProduct (fun _ r _ => smul_dotProduct r _ _)
    dotProduct_add (fun _ r _ => dotProduct_smul r _ _)

variable {y : Hy (ℝ → V 4)} {u v : Hy ℝ}

theorem along_ne {φ : Hy (V 5 → ℝ)} {p : Hy (V 4)}
    (hφ : Ev (DifferentiableAt ℝ φ (tx u (y v))))
    (hy : AllJetAt .base 1 y v)
    (hp : ‖cov φ (tx u (y v)) - p‖ ≺ 1) (ht : 1 ≲ p ⬝ᵥ deriv y v) :
    1 ≲ ‖fderiv ℝ (fun w => φ (tx u (y w))) v‖ := by
  have hy' : ‖deriv y v‖ ≲ 1 := by
    ugrow [hy.fderiv.val, show Ev (‖deriv y v‖ ≤ ‖fderiv ℝ y v‖) from
      .of_forall (deriv_small y v)]
  let f : Hy (ℝ → ℝ) := fun w => φ (tx u (y w))
  let p' : Hy (V 4) := cov φ (tx u (y v))
  change ‖p' - p‖ ≺ 1 at hp
  have he : Ev (‖deriv f v - p ⬝ᵥ deriv y v‖ ≤ ‖dotR‖ * ‖p' - p‖ * ‖deriv y v‖) := by
    filter_upwards [hφ, (hy 1).cd] with _ hφ hy
    rw [along hφ (hy.differentiableAt (by decide)), ← sub_dotProduct]
    exact dotR.le_opNorm₂ _ _
  change 1 ≲ ‖fderiv ℝ f v‖
  ugrow [ht, hp, hy', he, show Ev (‖deriv f v‖ ≤ ‖fderiv ℝ f v‖) from
    .of_forall (deriv_small f v)]

omit [Fintype ι] in
theorem wave_ne (b : ℝ) (ψ : V 5 → ℝ) (z : V 5) : wave b ψ z ≠ 0 :=
  Complex.exp_ne_zero _

def mod_amp (c : ℂ) (b : ℝ) (w : Wavelet ι) (l : List (Fin 5)) (z : V 5) : ι → ℂ :=
  c • demod b w.φ l w.r z

theorem mod_eq (c : ℂ) (b : ℝ) (w : Wavelet ι) (l : List (Fin 5)) (z : V 5) :
    c • pds l (w.q b) z =
      exp (I * ((b⁻¹ : ℝ) : ℂ) * (w.φ z : ℂ)) • mod_amp c b w l z := by
  unfold mod_amp demod
  rw [smul_comm _ c, smul_smul (exp _)]
  change _ = c • ((wave b w.φ z * _) • _)
  rw [mul_inv_cancel₀ (wave_ne _ _ _), one_smul]
  rfl

theorem mod_support {c : ℂ} {b : ℝ} {w : Wavelet ι} {l : List (Fin 5)}
    {v : ℝ} {a : ℝ → V 5} (ha : ContinuousAt a v)
    (hv : v ∈ tsupport (mod_amp c b w l ∘ a)) : a v ∈ tsupport w.r := by
  by_contra h
  refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hv
  have hq : (fun u => wave b w.φ u • w.r u) =ᶠ[𝓝 (a v)] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with _ h
    rw [h, Pi.zero_apply, smul_zero]
  filter_upwards [ha.eventually (hq.pds l)] with _ h
  simp [mod_amp, demod, h, pds_zero]

variable {P : Passage} {τ : Bool} {L : Set ℕ}
variable {F : Hy (Set (V 4))} {e : Hy (V 4 → WJ.LC ι ℂ)}
variable {ξ : Hy (V 4 → ℝ)} {c : Hy (V 4 → ι → ℂ)}
variable {w : Hy (Wavelet ι)} {s t : ℝ} {n : ℕ}

theorem trails
    (hw : Shard ω P τ L F e b ξ c w) (hn : n ∈ L)
    (ha : AllJetAt ω.sub 1 a x)
    (hh : P.Here (a x)) (hs : Ev (a x ∈ tsupport w.r))
    (hg : Clean ω w (a x) ∨ Gentle ω (n+2) w a x) :
    Trail ω.sub a x (n+2) 1 w.r ∧ Trail ω.sub a x (n+2) 1 w.φ := by
  rcases hg with h|h
  · exact ⟨.of_all ha h.r, .of_all ha (h.φ hs)⟩
  · have hc := (ha 0).cd.mono (fun h => h.continuousAt)
    exact ⟨⟨hc, (hw.jet_r n hn _ hh).cd, h.r⟩,
      ⟨hc, (hw.jet_φ n hn _ hh hs).cd, fun l hl => h.φ l hl hs⟩⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {m : Hy (ℝ → (ι → ℂ) →L[ℝ] E)}

theorem one_probe (hw : Shard ω P τ L F e b ξ c w)
    (hb : Mid ω b) (hn : n ∈ L)
    (hy : ∀ v : Hy ℝ, Ev (v ∈ Set.Icc s t) → AllJetAt .base 1 y v)
    (hr : R ≲[ω.poly] 1)
    (hm : ∀ v : Hy ℝ, Ev (v ∈ Set.Icc s t) → AllJetAt ω.sub R m v)
    (hg : ∀ v : Hy ℝ, Ev (v ∈ Set.Icc s t) → Ev (v ∈ tsupport m) →
      ∀ u : Hy ℝ, P.Halo (tx u (y v)) →
        Ev (v ∈ Set.Ioo s t) ∧
        1 ≲ P.p u ⬝ᵥ deriv y v ∧
        (Clean ω w (tx u (y v)) ∨ Gentle ω (n+2) w (fun v' => tx u (y v')) v))
    (l : List (Fin 5)) (hl : l.length ≤ n+2)
    (μ : Hy ℂ) (hμ : ‖μ‖ ≲[ω.sub] 1)
    (hu : Ev (u ∈ Set.Icc 0 P.H)) :
    ‖∫ v in Set.Icc s t, m v (μ • pds l (w.q b) (tx u (y v)))‖ ≺[ω.poly] 1 := by
  simp only [mod_eq]
  let a : Hy (ℝ → V 5) := fun v => tx u (y v)
  have hbinv : b⁻¹ ≲[ω.poly] 1 := by ugrow [hb.poly]
  refine tiny_read hb isCompact_Icc (φ := w.φ ∘ a)
    (A := b⁻¹ ^ l.length) (by simpa using hbinv.pow l.length) hr ?_
  intro v hv hvm hs
  have ha : AllJetAt ω.sub 1 a v := by
    have huu : Ev (0 ≤ u ∧ u ≤ P.H) := hu
    have h1 : AllJetAt ω.sub 1 (fun _ => u) v := .const (by ugrow [huu])
    exact (h1.prodMk ((hy v hv).mono_budget ω.sub.base_le)).map
      (txCLE 4).toContinuousLinearMap
  have hh : P.Here (a v) := hu
  have hs' : Ev (a v ∈ tsupport w.r) := by
    filter_upwards [(ha 0).cd, hs] with _ ha hs using mod_support ha.continuousAt hs
  obtain ⟨hv', ht, hg⟩ := hg v hv hvm u (hw.supp _ hh hs')
  obtain ⟨hr', hφ⟩ := trails hw hn ha hh hs' hg
  refine ⟨hv'.mono fun h => Icc_mem_nhds h.1 h.2, hφ.head, ?_, hm v hv, ?_⟩
  · have := along_ne (hφ.cd.mono fun h => h.differentiableAt (by simp))
      (hy v hv) (hw.tracks _ hh hs') ht
    exact (Budget.bound_base.mpr this).mono ω.sub.base_le
  · have hd := demod_bound hb l (hφ.lower hl) (hr'.lower hl)
    have h1 : AllJetAt ω.sub 1 (fun _ => μ) v := .const hμ
    simpa only [mul_one, one_mul] using!
      h1.bilinear (ContinuousLinearMap.lsmul ℝ ℂ) hd

/-! ### Integral manipulations -/

section

variable {f : V 5 → ι → ℂ} {u : ℝ}

theorem slice_test (c : ℂ) (l : List (Fin 4))
    (hf : ∀ x, ContDiffAt ℝ l.length f (tx u x)) :
    pds l (fun x => c • f (tx u x)) = fun x => c • pds (l.map Fin.succ) f (tx u x) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [pds_cons, ih (fun x => (hf x).of_le (by simp))]
    funext x
    have h : DifferentiableAt ℝ (pds (l.map Fin.succ) f) (tx u x) :=
      ((hf x).pds _ (m := 1) (by simp [add_comm])).differentiableAt one_ne_zero
    refine (pd_clm_comp (ContinuousLinearMap.lsmul ℝ ℂ c)
      (h.comp x (differentiableAt_const u |>.tx differentiableAt_id))).trans ?_
    simp only [Function.comp_def, pd_tx_right h]
    rfl

def factor (P : Passage) (b : ℝ) := -I * (P.σ : ℂ) * (b : ℂ)

theorem pds_u {P : Passage} {w : Wavelet ι} {b : ℝ} (l : List (Fin 4))
    (hq : ∀ u ∈ Set.Icc 0 P.H, ∀ x, ContDiffAt ℝ l.length (w.q b) (tx u x)) (x : V 4) :
    pds l (w.u P b) x =
      ∫ u in Set.Icc 0 P.H, factor P b • pds (l.map Fin.succ) (w.q b) (tx u x) := by
  have he : w.u P b = (fun z => ∫ u in Set.Icc 0 P.H, factor P b • w.q b (tx u z)) := by
    ext z i
    rw [integral_smul]
    rfl
  rw [he, pds_setIntegral_compact isCompact_Icc]
  · exact setIntegral_congr_fun measurableSet_Icc fun u hu => congrFun (slice_test _ l (hq u hu)) x
  · intro u hu
    change ContDiffAt _ _ (fun z : V 4 × ℝ => _ • w.q b (tx z.2 z.1)) (x,u)
    apply contDiffAt_const.fun_smul
    exact (hq u hu x).comp (x,u) (contDiffAt_snd.tx contDiffAt_fst)

theorem read_u {P : Passage} {w : Wavelet ι} {b : ℝ} (l : List (Fin 4))
    {y : ℝ → V 4} {m : ℝ → (ι → ℂ) →L[ℝ] E}
    (hq : ∀ u ∈ Set.Icc 0 P.H, ∀ x, ContDiffAt ℝ l.length (w.q b) (tx u x))
    (hy : ContinuousOn y (Set.Icc s t)) (hm : ContinuousOn m (Set.Icc s t)) :
    ∫ v in Set.Icc s t, m v (pds l (w.u P b) (y v)) =
      ∫ u in Set.Icc 0 P.H, ∫ v in Set.Icc s t,
        m v (factor P b • pds (l.map Fin.succ) (w.q b) (tx u (y v))) := by
  have h (u : ℝ) (hu : u ∈ Set.Icc 0 P.H) (x) :
      ContinuousAt (pds (l.map Fin.succ) (w.q b)) (tx u x) :=
    ((hq u hu x).pds _ (m := 0) (by simp)).continuousAt
  refine Eq.trans ?_ (integral_integral_swap ?_)
  · refine setIntegral_congr_fun measurableSet_Icc fun v _ => ?_
    rw [pds_u _ hq, ← (m v).integral_comp_comm]
    refine ContinuousOn.integrableOn_compact isCompact_Icc fun u hu => ?_
    exact continuousWithinAt_const.fun_smul ((h u hu (y v)).comp (f := fun u => tx u (y v))
      (continuousAt_id.tx continuousAt_const)).continuousWithinAt
  · rw [Measure.prod_restrict]
    refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      fun z hz => ?_
    unfold Function.uncurry
    refine ((hm z.1 hz.1).comp continuousWithinAt_fst (fun _ h => h.1)).clm_apply
      ?_
    refine continuousWithinAt_const.fun_smul ?_
    exact (h z.2 hz.2 (y z.1)).comp_continuousWithinAt
      (f := fun z : ℝ × ℝ => tx z.2 (y z.1))
      (continuousWithinAt_snd.tx ((hy z.1 hz.1).comp continuousWithinAt_fst (fun _ h => h.1)))

end

omit [FiniteDimensional ℝ E] in
theorem tiny_average {f : Hy (ℝ → E)}
    (h : ∀ u : Hy ℝ, Ev (u ∈ Set.Icc s t) → ‖f u‖ ≺[ω.poly] 1) :
    ‖∫ u in Set.Icc s t, f u‖ ≺[ω.poly] 1 := by
  obtain ⟨C, hC, _, hf⟩ := ω.poly.uniform_little (fun u => u ∈ Set.Icc s t)
    (fun u => ‖f u‖) (fun _ => 1) (fun u hu => Or.inr (h u hu))
  simp only [abs_norm, abs_one, mul_one] at hf
  have hl : Ev (‖∫ u in Set.Icc s t, f u‖ ≤ C * volume.real (Set.Icc s t)) :=
    hf.mono fun hf => norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top hf
  ugrow [hC, hl]

public theorem makeProbeAPI : ProbeAPI where
  probe {ι} _ {ω P _ _ _ _ b _ _ w s t n l y E} _ _ _ {m _} hw _ hb hn hl hy hr hm hg := by
    let f : Hy (ℝ → E) := fun u => ∫ v in Set.Icc s t,
      m v (factor P b • pds (l.map Fin.succ) (w.q b) (tx u (y v)))
    have ht : ‖∫ u in Set.Icc 0 P.H, f u‖ ≺[ω.poly] 1 := by
      refine tiny_average (fun u hu => one_probe hw hb hn hy hr hm hg
        (l.map Fin.succ) (by simpa) (factor P b) ?_ hu)
      simp only [factor, norm_mul, Complex.norm_real]
      ugrow [hb.small]
    have hq : Ev (∀ u ∈ Set.Icc 0 P.H, ∀ x,
        ContDiffAt ℝ l.length (w.q b) (tx u x)) := by
      simp only [ev_forall, ev_imp]
      intro u hu x
      exact (hw.jet_q n hn (tx u x) hu).cd.mono fun h => h.of_le (by exact_mod_cast hl)
    have hy' : Ev (ContinuousOn y (Set.Icc s t)) := by
      simp only [ContinuousOn, ev_forall, ev_imp]
      intro v hv
      exact ((hy v hv) 0).cd.mono fun h => h.continuousAt.continuousWithinAt
    have hm' : Ev (ContinuousOn m (Set.Icc s t)) := by
      simp only [ContinuousOn, ev_forall, ev_imp]
      intro v hv
      exact ((hm v hv) 0).cd.mono fun h => h.continuousAt.continuousWithinAt
    have he : Ev (‖∫ v in Set.Icc s t, m v (pds l (w.u P b) (y v))‖ =
        ‖∫ u in Set.Icc 0 P.H, f u‖) := by
      filter_upwards [hq, hy', hm'] with _ hq hy hm using congrArg norm (read_u l hq hy hm)
    ugrow [ht, he]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Laser.Cross.makeProbeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross
