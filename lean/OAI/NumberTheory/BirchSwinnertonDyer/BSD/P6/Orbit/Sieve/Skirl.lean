module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve.Readout
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArtinEuler
import OAI.NumberTheory.BirchSwinnertonDyer.Arch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalDegree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace

/-!
# From the derivative formula to the determinant
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve

open NumberField Function Filter

variable {K L : Type} [Field K] [Field L]
variable {G : Type} [CommGroup G]
variable [Algebra K L] [Fintype G]
open scoped Classical

open BSD.Common NumberField.InfinitePlace
open scoped Topology

variable [NumberField K] [Places K]

/-- One-value identity with imprimitive Euler product, in coefficient-normalization. -/
@[expose] def Skirl (S : Finset (FPlace K)) (ψ : GalAbs K →* ℂˣ) (c : ℂ) : Prop :=
  ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
    (∀ s : ℂ, 1 < s.re → HasProd
      (fun v : {v : FPlace K // v ∉ S} =>
        (1 - (ψ v.val.arithFrob : ℂ) / (v.val.q : ℂ) ^ s)⁻¹) (F s)) ∧
    c = deriv F 0

variable {S : Finset (FPlace K)} {ψ : GalAbs K →* ℂˣ}

private lemma residue_gamma : Complex.Gammaℝ 0 = 0 := by simp [Complex.Gammaℝ_def]

private lemma diff_gamma : HasDerivAt (fun s => (Complex.Gammaℝ s)⁻¹) (2⁻¹) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (Complex.Gammaℝ_residue_zero.inv₀ (by norm_num)).congr fun s => ?_
  rw [slope, residue_gamma, inv_zero, sub_zero, vsub_eq_sub, sub_zero, smul_eq_mul, mul_inv]

private lemma euler_prod (hψ : Lisse ψ) (hu : ∀ v ∉ S, v.inertia ≤ ψ.ker)
    {s : ℂ} (hs : 1 < s.re) :
    HasProd
      (fun v : {v : FPlace K // v ∉ S} =>
        (1 - (ψ v.val.arithFrob : ℂ) / (v.val.q : ℂ) ^ s)⁻¹)
      ((rep ψ).euler.DS S s * (rep ψ).euler.L s) := by
  let f (v : FPlace K) := (1 - (ψ v.arithFrob : ℂ) / (v.q : ℂ) ^ s)⁻¹
  have ht : 0 + 1 < s.re := by simpa
  rw [← (rep ψ).euler_good.L_without ht S]
  apply (hasProd_subtype_iff_mulIndicator (s := (S : Set (FPlace K))ᶜ) (f := f)).mpr
  refine (((rep ψ).euler_good.without S).hasProd_L ht).congr_fun fun v => ?_
  rw [Euler.D_without]
  by_cases h : v ∈ (S : Set (FPlace K))
  · rw [_root_.ite_eq_left h, Set.mulIndicator_of_notMem (not_not.mpr h), inv_one]
  · rw [_root_.ite_eq_right h, Set.mulIndicator_of_mem (Set.mem_compl h), rep_D_unr hψ v (hu v h),
      Complex.cpow_neg, ← div_eq_mul_inv]

section
variable [Subsingleton (InfinitePlace K)]

private lemma packet_imag
    (hk : ∀ w : InfinitePlace K, w.IsComplex)
    (hψ : Lisse ψ) (hne : ψ ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    packet K ψ s = Complex.Gammaℝ s * Complex.Gammaℝ (s + 1) * (rep ψ).euler.L s := by
  have : Subsingleton (IPlace K) := IPlace.equivInfinite.injective.subsingleton
  let : Fintype (IPlace K) := Fintype.ofFinite _
  have hc : Fintype.card (IPlace K) = 1 := by
    rw [Fintype.card_congr IPlace.equivInfinite]
    exact le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr inferInstance)
      Fintype.card_pos
  have hn (w : IPlace K) : ¬w.IsReal := not_isReal_iff_isComplex.mpr (hk _)
  have e₁ (w : IPlace K) := (rep ψ).dPlusAt_complex w (hn w)
  have e₂ (w : IPlace K) := (rep ψ).dMinusAt_complex w (hn w)
  rw [packet_right hψ hne hs, ArtinRep.dPlus_coind, ArtinRep.dMinus_coind]
  simp [e₁, e₂, rep_dim, hc]

lemma Skirl.sound {c} (h : Skirl S ψ c)
    (hk : ∀ w : InfinitePlace K, w.IsComplex)
    (hψ : Lisse ψ) (hne : ψ ≠ 1) (hu : ∀ v ∉ S, v.inertia ≤ ψ.ker) :
    c = packet K ψ 0 / 2 * (rep ψ).euler.DS S 0 := by
  obtain ⟨F, hd, he, rfl⟩ := h
  let g (s : ℂ) := packet K ψ s * (rep ψ).euler.DS S s * (Complex.Gammaℝ (s + 1))⁻¹
  let f (s : ℂ) := g s * (Complex.Gammaℝ s)⁻¹
  have hg : Differentiable ℂ g :=
    ((packet_differentiable K ψ).mul (fun s =>
      ((rep ψ).euler.analyticAt_DS S s).differentiableAt)).mul
      (Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1))
  have hf : Differentiable ℂ f := hg.mul Complex.differentiable_Gammaℝ_inv
  have hr (s : ℂ) (hs : 1 < s.re) : F s = f s := by
    have h₁ : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
    have h₂ : Complex.Gammaℝ (s + 1) ≠ 0 :=
      Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    unfold f g
    rw [(he s hs).unique (euler_prod hψ hu hs), packet_imag hk hψ hne hs]
    field_simp

  have e : F = f := by
    apply AnalyticOnNhd.eq_of_eventuallyEq (z₀ := (2 : ℂ)) (fun z _ => hd.analyticAt z)
      (fun z _ => hf.analyticAt z)
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {s : ℂ | 1 < s.re} by norm_num)] with s hs using hr s hs
  change F = g * (fun s => s.Gammaℝ⁻¹) at e
  rw [e, ((hg 0).hasDerivAt.mul diff_gamma).deriv, residue_gamma]
  simp only [inv_zero, mul_zero, zero_add, g, Complex.Gammaℝ_one]
  ring

end

private lemma arith_ne (hψ : Lisse ψ) (v : FPlace K) (hu : v.inertia ≤ ψ.ker)
    (hd : ¬v.decomp ≤ ψ.ker) : (ψ v.arithFrob : ℂ) ≠ 1 := by
  intro e
  apply hd
  rintro _ ⟨g, rfl⟩
  apply GalAbs.local_induction g
  · exact fun x hx => hu ⟨x, hx, rfl⟩
  · exact Units.ext e
  · intro _ _ hx hy
    rw [map_mul]
    exact mul_mem hx hy
  · exact (ψ.ker.isClosed_of_isOpen hψ).preimage v.loc.continuous

lemma cost_D {p : Nat.Primes} {m : ℕ} [NeZero m] (hm : p.val.Coprime m)
    (hψ : Lisse ψ) (hroot : ∀ g, (ψ g : ℂ)^m = 1) (v : FPlace K)
    (hd : ¬v.decomp ≤ ψ.ker) :
    cost p ‖(rep ψ).euler.D v 0‖ = 1 := by
  by_cases hu : v.inertia ≤ ψ.ker
  · rw [rep_D_unr hψ v hu, neg_zero, Complex.cpow_zero, mul_one]
    exact cost_root p hm (hroot _) (arith_ne hψ v hu hd)
  · rw [rep_D_ram hψ v hu, norm_one, map_one]

variable [IsGalois K L] (σ : G ≃* Gal(L/K)) (j : L →ₐ[K] AlgebraicClosure K)
variable {p : Nat.Primes}

omit [Fintype G] in
private lemma fixes_roots (v : FPlace K) (hv : v.p ≠ p) (g : GalAbs K) (hg : g ∈ v.inertia)
    {k : ℕ} (x : Lˣ) (hx : x ^ (p.val ^ k) = 1) :
    un (σ (project σ j g)).toRingHom x = x := by
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  have hjx : j x ^ (p.val ^ k) = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hx, Units.val_one, map_one]
  have hcop := ((Nat.coprime_primes v.p.property p.property).mpr
    (fun e => hv (Subtype.ext e))).pow_right k
  have e := cycMod_inertia v (v.p.property.coprime_iff_not_dvd.mp hcop) hg
  apply Units.ext
  apply j.injective
  change j (σ (σ.symm (GalAbs.quotient j g)) x) = j x
  rw [MulEquiv.apply_symm_apply, GalAbs.quotient_apply, cycMod_spec g hjx, e, Units.val_one,
    ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod 1 hjx, pow_one]

omit [Fintype G] in
lemma delta_T (v : FPlace K) (hv : v.p ≠ p) (g : GalAbs K) (hg : g ∈ v.inertia)
    {n : ℕ} (x : M L (p.val ^ n)) (hx : x ∈ T L (p.val ^ n)) :
    delta (ride (p.val ^ n) σ) (project σ j g) x = 0 := by
  obtain ⟨y, hy, rfl⟩ := mem_T.mp hx
  obtain ⟨m, hm, he⟩ := ((CommGroup.mem_torsion y).mp hy).exists_pow_eq_one
  obtain ⟨k, d, hd, rfl⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p.val p.property.ne_one
  have hcop := (p.property.coprime_iff_not_dvd.mpr hd).symm.pow_right n
  have hr : (Rill.rise L y ^ d) ^ (p.val ^ k) = 1 := by
    rw [← pow_mul, mul_comm, ← map_pow, he, map_one]
  rw [← AddSubgroup.mem_bot]
  apply mem_of_multiple hcop
  rw [← map_nsmul, ← cl_pow, delta_apply, ride_cl, fixes_roots σ j v hv g hg _ hr, sub_self]
  exact zero_mem _

variable [NumberField L] [Subsingleton (InfinitePlace K)]

variable (w : InfinitePlace L) (hk : ∀ w : InfinitePlace K, w.IsComplex)
variable {y : Lˣ} {k : ℕ}

@[expose] def chips (E : Finset (FPlace K)) (ξ : Ch G) : ℝ :=
  ‖(rep (ξ.comp (project σ j))).euler.DS E 0‖

/-- Analytic determinant on any character set, assuming derivative formulas.
Only local factors over E can remain. -/
lemma drum_skirl (shape : Ch G → Prop) (hne : ∀ ξ, shape ξ → ξ ≠ 1)
    (hk : ∀ w : InfinitePlace K, w.IsComplex)
    {E : Finset (FPlace K)} (hE : E ⊆ S)
    (hr : ∀ ξ, shape ξ → ∀ v ∈ S, v ∉ E → ¬v.inertia ≤ (ξ.comp (project σ j)).ker)
    (hu : ∀ v ∉ S, v.inertia ≤ (project σ j).ker)
    (he : ∀ ξ, shape ξ → Skirl S (ξ.comp (project σ j)) (tone σ w ξ y / k)) :
    ‖(drum σ w shape y k).det‖ =
      part shape (half σ j) * part shape (chips σ j E) := by
  rw [drum_det, norm_prod, ← part_mul]
  refine Finset.prod_congr rfl ?_
  rintro ⟨ξ, hξ⟩ _
  change ‖tone σ w ξ y / k‖ = half σ j ξ * chips σ j E ξ
  have hl := lisse_comp (project_open σ j) ξ
  rw [(he ξ hξ).sound hk hl]
  · have e : (rep (ξ.comp (project σ j))).euler.DS E 0 =
        (rep (ξ.comp (project σ j))).euler.DS S 0 :=
      Finset.prod_subset hE (fun v hv hn => rep_D_ram hl v (hr ξ hξ v hv hn) _)
    rw [norm_mul, norm_div, packet_zero, Complex.norm_ofNat, ← e]; rfl
  · intro hem
    refine hne ξ hξ (MonoidHom.ext fun t => ?_)
    obtain ⟨g, rfl⟩ := project_surjective σ j t
    exact DFunLike.congr_fun hem g
  · intro v hv g hg
    change ξ (project σ j g) = 1
    rw [show project σ j g = 1 from hu v hv hg, map_one]

include hk

/-- Index/class group balance on a block with two tame blockers. -/
theorem balance_of_skirl (hp : p.val.Coprime (Nat.card G))
    (hy : y ∈ (Rill.rise L).range) (hny : p.val.Coprime k) (a b : G)
    (shape : Ch G → Prop) (hs : ∀ ξ, shape ξ ↔ Pick a b ξ)
    {E : Finset (FPlace K)} (hE : E ⊆ S)
    (r : GalAbs K →* G) (eq : project σ j = r)
    (hi : ∃ v : FPlace K, v.p ≠ p ∧ ∃ g ∈ v.inertia, r g = a)
    (hr : ∀ ξ, shape ξ → ∀ v ∈ S, v ∉ E → ¬v.inertia ≤ (ξ.comp r).ker)
    (hd : ∀ ξ, shape ξ → ∀ v ∈ E, ¬v.decomp ≤ (ξ.comp r).ker)
    (hu : ∀ v ∉ S, v.inertia ≤ r.ker)
    (he : ∀ ξ, shape ξ → Skirl S (ξ.comp r) (tone σ w ξ y / k)) :
    Balances p σ a b y := by
  subst r
  have hw : w.IsUnramified K := isUnramified_iff.mpr (.inr (hk _))
  have det := drum_skirl σ j w shape (fun ξ h => ((hs ξ).mp h).ne) hk hE hr hu he
  refine balance_of_quotient σ w hw p hp a b ?_ hy hny
    (localFactor := part shape (chips σ j E)) ?_ (fun B => ?_)
  · obtain ⟨v, hv, g, hg, rfl⟩ := hi
    intro n x hx
    rw [mask_apply, delta_delta, delta_T σ j v hv g hg x hx, map_zero]
  · rw [part, map_prod]
    have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
    apply Finset.prod_eq_one
    rintro ⟨ξ, hξ⟩ _
    rw [chips, Euler.DS, norm_prod, map_prod]
    exact Finset.prod_eq_one (fun v hv =>
      cost_D hp (lisse_comp (project_open σ j) ξ)
        (fun g => root_char ξ (project σ j g)) v (hd ξ hξ v hv))
  · rw [← B.half_quotient a b j w hw,
      ← show shape = Pick a b from funext fun ξ => propext (hs ξ), det]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve
