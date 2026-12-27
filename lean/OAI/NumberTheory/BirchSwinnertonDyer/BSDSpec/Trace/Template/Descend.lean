module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Setup
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Weak.Weak
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Conj
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Conj
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Density.Density


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology NumberField
open Function Set

namespace BSDSpec.Trace.Template

open BSD BSD.P7
open scoped Abelian

variable {ℓ : Nat.Primes} {Γ E : Type} [Algebra ℚ_[ℓ] ℂ]
  [Group Γ] [TopologicalSpace Γ] [Field E] [NumberField E] [Places E]

/-- Data over the completion at the coefficient place. -/
structure Native (T : Template ℓ Γ E) (v : FPlace E) where
  runs : Nonempty (Run (standard ℚ) T)
  embed : v.Completion →+* ℂ
  over (x : E) : embed (algebraMap E _ x) = T.ιℓ x
  t : E
  ne : t ≠ 0
  integral (x : 𝓞 E) : ‖algebraMap E v.Completion (t*x)‖ ≤ 1 → ∃ y : 𝓞 E, (y:E) = t*x
  c : Γ → LocalInt v.Completion
  χ : Γ →* LocalInt v.Completion
  match_c (g) : embed (c g) = T.ιℓ t * T.c g
  match_χ (g) : embed (χ g) = T.χ g
  cont : Continuous c
  continuous : Continuous χ
  unit : ∃ g, IsUnit (c g)

section existence

variable (T : Template ℓ Γ E) (r : Run (standard ℚ) T)

section
omit [Places E]
include r

/-- Frobenius density, expressed in Γ. -/
private lemma dense_test (S : Set Γ) (hs : IsClosed S)
    (hc : ∀ g h, h ∈ S → g * h * g⁻¹ ∈ S)
    (hp : ∀ p ∉ r.bad, r.π ((standard ℚ).frob p) ∈ S)
    (g : Γ) : g ∈ S := by
  obtain ⟨g,rfl⟩ := r.onto g
  have cf : ∀ᶠ q in cofinite, ∀ u, r.π (u * (standard ℚ).frob q * u⁻¹) ∈ S := by
    filter_upwards [r.bad.finite_toSet.compl_mem_cofinite] with q h u
    rw [map_mul, map_mul, map_inv]
    exact hc _ _ (hp _ h)
  by_contra h
  have ev : ∀ᶠ x in 𝓝 g, r.π x ∉ S := (hs.isOpen_compl.preimage r.cont).mem_nhds h
  obtain ⟨q,⟨u,hu⟩,hq⟩ := ((P1.Density.frequent ev).and_eventually cf).exists
  exact hu (hq u)

private lemma chi_one : T.χ 1 = 1 := by
  rw [← map_one r.π, r.cyclo, map_one]

private lemma chi_mul (g h) : T.χ (g*h) = T.χ g * T.χ h := by
  obtain ⟨g,rfl⟩ := r.onto g
  obtain ⟨h,rfl⟩ := r.onto h
  rw [← map_mul, r.cyclo, r.cyclo, r.cyclo, map_mul]

end

variable (v : FPlace E) [NormedAlgebra ℚ_[ℓ] v.Completion]
  [FiniteDimensional ℚ_[ℓ] v.Completion]
  (j : v.Completion →ₐ[ℚ_[ℓ]] ℂ)

include r

private lemma transfer_c (hj : ∀ x, j (algebraMap E _ x) = T.ιℓ x) :
    ∃ c : Γ → v.Completion, Continuous c ∧ ∀ g, j (c g) = T.c g := by
  let S := LinearMap.range j.toLinearMap
  have h : ∀ g, T.c g ∈ S := by
    apply dense_test T r {g | T.c g ∈ S} (T.weak.isClosed_mem S)
    · intro g h hh
      change T.c _ ∈ S
      rw [T.central, inv_mul_cancel_left]
      exact hh
    · intro p hp
      change T.c _ ∈ S
      rw [← r.frob p hp, ← hj]
      exact ⟨_,rfl⟩
  choose c hc using (show ∀ g, ∃ x, j x = T.c g from h)
  exact ⟨c, Weak.continuous_lift j.toLinearMap j.injective
    (T.weak.congr fun g => (hc g).symm), hc⟩

open Common in
private lemma transfer_chi [T2Space Γ] :
    ∃ χ : Γ →* LocalInt v.Completion, Continuous χ ∧ ∀ g, j (χ g) = T.χ g := by
  have h (g) : ∃ x : LocalInt v.Completion, j x = T.χ g := by
    obtain ⟨g,rfl⟩ := r.onto g
    rw [r.cyclo, cyclo_apply, ← j.commutes]
    refine ⟨⟨_, ?_⟩,rfl⟩
    change ‖algebraMap ℚ_[ℓ] v.Completion _‖ ≤ 1
    rw [norm_algebraMap']
    exact (cyc ℚ ℓ g).val.property
  choose χ hχ using h
  have ji : Injective j := j.injective
  have one : χ 1 = 1 :=
    Subtype.ext (ji (by rw [hχ, chi_one T r]; exact (map_one _).symm))
  have mul (g h) : χ (g*h) = χ g * χ h :=
    Subtype.ext (ji (by rw [hχ, chi_mul T r, ← hχ, ← hχ, ← map_mul]; rfl))
  have wt : Weak ℓ T.χ :=
    Weak.of_comp (r.cont.isClosedMap.isQuotientMap r.cont r.onto)
      ((cyclo_weak ℚ ℓ).congr fun g => (r.cyclo g).symm)
  exact ⟨⟨⟨χ,one⟩,mul⟩,
    continuous_induced_rng.mpr (Weak.continuous_lift j.toLinearMap j.injective
      (wt.congr fun g => (hχ g).symm)), hχ⟩

theorem exists_native [CompactSpace Γ] [T2Space Γ] (hc : T.c ≠ 0) :
    ∃ v : FPlace E, Nonempty (Native T v) := by
  obtain ⟨v,va,j,hfd,hj⟩ := FPlace.factors_completion (ratPlace ℓ) T.ιℓ
  change NormedAlgebra ℚ_[ℓ] v.Completion at va
  change v.Completion →ₐ[ℚ_[ℓ]] ℂ at j
  change FiniteDimensional ℚ_[ℓ] v.Completion at hfd
  obtain ⟨χ,χc,hχ⟩ := transfer_chi T r v j
  obtain ⟨c,cc,h⟩ := transfer_c T r v j hj
  obtain ⟨g,_,m⟩ := isCompact_univ.exists_isMaxOn univ_nonempty cc.norm.continuousOn
  have mp : 0 < ‖c g‖ := by
    by_contra! h0
    apply hc
    funext y
    rw [← h, norm_le_zero_iff.mp ((m (mem_univ y)).trans h0), map_zero]
    rfl
  obtain ⟨t,ht,i⟩ := v.exists_scale (c g)⁻¹ (inv_ne_zero (norm_pos_iff.mp mp))
  rw [norm_inv] at ht
  let s := algebraMap E v.Completion t
  refine ⟨v,⟨{
    runs := ⟨r⟩
    embed := j.toRingHom
    over := hj
    t := t
    ne := ?_
    integral := i
    c := fun y => ⟨s * c y, show ‖s*c y‖ ≤ 1 from ?_⟩
    χ := χ
    match_c := ?_
    match_χ := hχ
    cont := (continuous_const.mul cc).subtype_mk _
    continuous := χc
    unit := ?_
  }⟩⟩
  · exact (map_ne_zero _).mp (norm_pos_iff.mp (ht.symm ▸ inv_pos.mpr mp))
  · rw [norm_mul, ht, inv_mul_le_iff₀ mp, mul_one]
    exact m (mem_univ y)
  · intro y
    change j (s * c y) = _
    rw [map_mul, h, hj]
  · refine ⟨g,LocalInt.isUnit_iff.mpr ?_⟩
    change ‖s * c g‖ = _
    rw [norm_mul, ht, inv_mul_cancel₀ mp.ne']

end existence

namespace Native

variable {T : Template ℓ Γ E} {v : FPlace E} (d : Native T v)
local notation "A" => LocalInt v.Completion

def i : A →+* ℂ := d.embed.comp (localSubring _).subtype

lemma inj : Injective d.i := d.embed.injective.comp Subtype.val_injective

lemma ic (g) : d.i (d.c g) = T.ιℓ d.t * T.c g := d.match_c g
lemma iχ (g) : d.i (d.χ g) = T.χ g := d.match_χ g

lemma central (g h) : d.c (g*h) = d.c (h*g) := by
  apply d.inj
  rw [ic, ic, T.central]

variable (r : Run (standard ℚ) T)

lemma inertia_c (p : Nat.Primes) (hp : p ∉ r.bad) (g) (hg : g ∈ (ratPlace p).inertia) (y) :
    d.c (r.π g * y) = d.c y := by
  obtain ⟨h,rfl⟩ := r.onto y
  apply d.inj
  rw [ic, ic, ← map_mul, r.unram p hp g hg h]

lemma inertia_chi (p : Nat.Primes) (hp : p ∉ r.bad) (g) (hg : g ∈ (ratPlace p).inertia) :
    d.χ (r.π g) = 1 := by
  apply d.inj
  rw [iχ, map_one, r.cyclo, cyclo_inertia (ratPlace p) (r.small p hp) hg]

lemma cyclo (p : Nat.Primes) (hp : p ∉ r.bad) :
    d.χ (r.π (ratPlace p).arithFrob) = p.val := by
  apply d.inj
  rw [iχ, map_natCast, r.cyclo, cyclo_frob (ratPlace p) (r.small p hp)]
  rfl

lemma conj : d.χ (r.π qbarConj) = -1 := by
  apply d.inj
  rw [iχ, map_neg, map_one, r.cyclo, cyclo_apply, Common.cyc_qbarConj]
  simp

lemma val_local (p : Nat.Primes) (hp : p ∉ r.bad) :
    algebraMap E v.Completion (d.t * r.val p) = d.c (r.π (ratPlace p).arithFrob) := by
  apply d.embed.injective
  rw [d.over, map_mul, r.frob p hp, d.match_c]

lemma integral_val (p : Nat.Primes) : ∃ y : 𝓞 E, (y:E) = d.t * r.val p := by
  by_cases hp : p ∈ r.bad
  · exact ⟨0, by simp [r.zero p hp]⟩
  · exact d.integral _ (by rw [d.val_local r p hp]; exact LocalInt.norm_le_one _)

def val (p : Nat.Primes) := (d.integral_val r p).choose

lemma val_eq (p : Nat.Primes) : (d.val r p:E) = d.t * r.val p := (d.integral_val r p).choose_spec

lemma val_frob (p : Nat.Primes) (hp : p ∉ r.bad) :
    d.c (r.π (ratPlace p).arithFrob) = v.intMap (d.val r p) := by
  apply Subtype.ext
  exact ((congrArg _ (d.val_eq r p)).trans (d.val_local r p hp)).symm

lemma val_zero (p : Nat.Primes) (hp : p ∈ r.bad) : d.val r p = 0 :=
  Subtype.ext ((d.val_eq r p).trans (by simp [r.zero p hp]))

def bound := Finset.univ.sup' Finset.univ_nonempty
  (fun j : InfinitePlace E => j d.t * T.bound)

lemma val_bound (p : Nat.Primes) (j : InfinitePlace E) {C : ℝ} (h : d.bound ≤ C) :
    j (d.val r p) ≤ C * (p : ℝ) ^ T.α j := by
  have cj : j d.t * T.bound ≤ C :=
    (Finset.le_sup' (fun i : InfinitePlace E => i d.t * T.bound) (Finset.mem_univ j)).trans h
  rw [val_eq, map_mul]
  apply (mul_le_mul_of_nonneg_left (r.growth p j) (j.val.nonneg _)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right cj (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end Native
end BSDSpec.Trace.Template

end OAI.NumberTheory.BirchSwinnertonDyer
