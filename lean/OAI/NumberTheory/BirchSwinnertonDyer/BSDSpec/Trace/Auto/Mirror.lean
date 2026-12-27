module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Auto.Auto
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusMixed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Dense

/-!
# Galois representations for scaled parameters

Embedding, absolutely irreducible subspace test, passage from
continuous coefficients to Weak. Given purity of the scaled
parameters and geometric-Frobenius matching by an ℓ-adic
representation, produce a pure hybrid representation: use the
twisted dual.
-/

set_option autoImplicit false
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Auto

@[expose] public noncomputable section

open Abelian Filter
open scoped Topology

open BSD BSD.Common

variable {K : Type} [Field K] {ℓ : Nat.Primes} {n : ℕ}
  (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Rep K ℓ n)

/-! ## Scalar change -/

private def scalarMat :
    Square n (PadicAlgCl ℓ) →* Module.End ℂ (Fin n → ℂ) :=
  Matrix.toLinAlgEquiv'.toAlgHom.toMonoidHom.comp
    ι.toRingHom.mapMatrix.toMonoidHom

private abbrev raw : Rho (Galois K) :=
  .of ((scalarMat ι).comp ρ)

private lemma raw_roots (g : Galois K) :
    (raw ι ρ).roots g = spec ι (ρ g) := by
  change (Matrix.toLin' ((ρ g).map ι.toRingHom)).charpoly.roots = _
  rw [Matrix.charpoly_toLin', Matrix.charpoly_map]
  rfl

private lemma raw_char (g : Galois K) :
    (raw ι ρ).char g = ι (ρ g).trace := by
  change LinearMap.trace ℂ _ (Matrix.toLin' ((ρ g).map ι.toRingHom)) = _
  simp
  simp [Matrix.trace]

/-! ## Descending irreducibility -/

private lemma irred_test {G : Type} [Group G] (V : Rho G) (h : V.Irred)
    (S : Submodule ℂ V)
    (stable : ∀ g, ∀ x ∈ S, V.ρ g x ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  let s : Subrepresentation V.ρ := ⟨S, stable⟩
  rcases h.eq_bot_or_eq_top s with h₀|h₀
  · exact .inl (congrArg Subrepresentation.toSubmodule h₀)
  · exact .inr (congrArg Subrepresentation.toSubmodule h₀)

private lemma irred_dual {G : Type} [Group G] (V : Rho G) (χ : G →* ℂ)
    (h : (V.dual.twist χ).Irred)
    (S : Submodule ℂ V)
    (stable : ∀ g, ∀ x ∈ S, V.ρ g x ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  rw [← Submodule.dualAnnihilator_eq_top_iff, ← Submodule.dualAnnihilator_eq_bot_iff
    (W := S), or_comm]
  apply irred_test _ h
  intro g y hy
  change χ g • (V.dual.ρ g) y ∈ S.dualAnnihilator
  apply S.dualAnnihilator.smul_mem
  rw [Submodule.mem_dualAnnihilator]
  exact fun x hx => (Submodule.mem_dualAnnihilator _).mp hy _ (stable g⁻¹ x hx)

section

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

private def scalarVec :
    (Fin n → PadicAlgCl ℓ) ≃ₛₗ[(ι : PadicAlgCl ℓ →+* ℂ)] (Fin n → ℂ) where
  toFun x := ι ∘ x
  invFun y := ι.symm ∘ y
  left_inv _ := funext fun _ => ι.symm_apply_apply _
  right_inv _ := funext fun _ => ι.apply_symm_apply _
  map_add' _ _ := funext fun _ => map_add ι _ _
  map_smul' _ _ := funext fun _ => map_mul ι _ _

private lemma scalarVec_act (g : Galois K) (x) :
    scalarVec ι ((ρ g).mulVec x) =
      (raw ι ρ).ρ g (scalarVec ι x) :=
  funext (ι.toRingHom.map_mulVec (ρ g) x)

private lemma irred_of_raw (χ : Galois K →* ℂ)
    (h : (((raw ι ρ).dual).twist χ).Irred) : Irred ρ := by
  intro S stable
  rw [← Submodule.map_eq_bot_iff (e := scalarVec ι),
    ← Submodule.map_eq_top_iff (e := scalarVec ι)]
  apply irred_dual _ _ h
  rintro g _ ⟨x, hx, rfl⟩
  exact ⟨_, stable g x hx, scalarVec_act ι ρ g x⟩

end

/-! ## Weak continuity -/

variable [Algebra ℚ_[ℓ] ℂ]

def Aligned : Prop :=
  ∀ z : ℚ_[ℓ], algebraMap ℚ_[ℓ] ℂ z = ι (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) z)

private lemma cont_cyclo (hι : Aligned ι) :
    Continuous fun g => ι.symm (cyclo K ℓ g) := by
  simp_rw [cyclo_apply, hι _, RingEquiv.symm_apply_apply]
  have hc : Continuous (fun x : ℤ_[ℓ] => (x : ℚ_[ℓ])) := continuous_subtype_val
  exact (continuous_algebraMap _ _).comp (hc.comp
    (Units.continuous_val.comp (cyc_continuous K ℓ)))

private lemma cont_mirror (hι : Aligned ι) (b : ℕ) (hc : Continuous ρ) :
    Continuous fun g => ι.symm (((raw ι ρ).adj ℓ b).char g) := by
  simp only [Rho.adj, Rho.char_twist, Rho.char_dual, MonoidHom.pow_apply,
    raw_char, map_mul, map_pow, RingEquiv.symm_apply_apply]
  exact ((cont_cyclo ι hι).pow _).mul (hc.comp continuous_inv).matrix_trace

omit [Algebra ℚ_[ℓ] ℂ] in
private lemma finite_piece (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] :
    ∃ S : Submodule ℚ_[ℓ] (PadicAlgCl ℓ),
      FiniteDimensional ℚ_[ℓ] S ∧ ∀ x ∈ E, ι.symm x ∈ S := by
  let f : E →ₗ[ℚ] PadicAlgCl ℓ :=
    ι.symm.toRingHom.toRatAlgHom.toLinearMap.comp E.val.toLinearMap
  have fg : (LinearMap.range f).FG := by
    exact Module.Finite.iff_fg.mp inferInstance
  obtain ⟨s, hs⟩ := fg
  let S := Submodule.span ℚ_[ℓ] (s : Set (PadicAlgCl ℓ))
  have le : f.range ≤ S.restrictScalars ℚ := by
    rw [← hs, Submodule.span_le]
    exact fun _ hx => Submodule.subset_span hx
  exact ⟨S, by unfold S; infer_instance,
    fun x hx => @le _ ⟨⟨x, hx⟩, rfl⟩⟩

variable [NumberField K] [Places K]

private lemma weak_of_cont (hι : Aligned ι) (V : Rho (Galois K))
    (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
    (hc : Continuous fun g => ι.symm (V.char g))
    (he : ∀ᶠ v : FPlace K in cofinite, V.char v.arithFrob ∈ E) :
    Weak ℓ V.char := by
  obtain ⟨S, _, mem⟩ := finite_piece ι E
  have all (g) : ι.symm (V.char g) ∈ S := by
    have cl : IsClosed {g | ι.symm (V.char g) ∈ S} :=
      S.closed_of_finiteDimensional.preimage hc
    refine closure_minimal ?_ cl (dense_arithFrob
      (S := {v | V.char v.arithFrob ∈ E}) he g)
    rintro _ ⟨v, hv, σ, rfl⟩
    change ι.symm (V.char _) ∈ S
    rw [V.char_conj]
    exact mem _ hv
  let i : PadicAlgCl ℓ →ₗ[ℚ_[ℓ]] ℂ :=
    { ι with
      map_smul' := fun z x => by
        rw [Algebra.smul_def, RingHom.id_apply, Algebra.smul_def, hι z]
        exact map_mul ι _ _ }
  have w := Weak.of_continuous (i.comp S.subtype) (hc.subtype_mk all)
  exact w.congr fun _ => ι.apply_symm_apply _

/-! ## Pure model -/

variable {ι ρ}
local notation "F" => standard K

private lemma mirror_unram {a : Params F} {v : FPlace K}
    (m : Matches F a ι ρ v) (away : v.p ≠ ℓ) (b : ℕ) :
    v.inertia ≤ ((raw ι ρ).adj ℓ b).ρ.ker := by
  refine Rho.unram_adj v ?_ away _
  intro g hg
  rw [MonoidHom.mem_ker]
  change scalarMat ι (ρ g) = _
  rw [m.1 g hg, map_one]

private lemma mirror_spec {a : Params F} {v : FPlace K}
    (m : Matches F a ι ρ v) (away : v.p ≠ ℓ) (b : ℕ) :
    ((raw ι ρ).adj ℓ b).roots v.arithFrob = twist b a v := by
  rw [Rho.adj, Rho.roots_twist, Rho.roots_dual, ← Rho.roots_inv, raw_roots]
  change ((spec ι (ρ ((F).frob v)⁻¹)).map _) = _
  rw [m.2, twist, Real.rpow_natCast, Complex.ofReal_pow, Complex.ofReal_natCast,
    MonoidHom.pow_apply, cyclo_frob v away]

/-- Mirror the matching representation into a pure model of the
scaled parameters. -/
lemma mirror (hι : Aligned ι) {a : Params F} {E : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ E] {b w : ℕ}
    (pure : ∀ᶠ v in cofinite, PureAt E ((F).q v) w (twist b a v))
    (hc : Continuous ρ)
    (hm : ∀ᶠ v in cofinite, Matches F a ι ρ v) :
    ∃ V, IsPure F ℓ E w V ∧
      arithmetic F V =ᶠ[cofinite] twist b a ∧
      V.dim = n ∧ (V.Irred → Irred ρ) := by
  let V := (raw ι ρ).adj ℓ b
  have away : ∀ᶠ v in cofinite, (F).p v ≠ ℓ :=
    FPlace.tendsto_p.eventually (eventually_cofinite_ne ℓ)
  have ev : arithmetic F V =ᶠ[cofinite] twist b a :=
    (hm.and away).mono fun _ h => mirror_spec h.1 h.2 b
  have pv : ∀ᶠ v in cofinite,
      PureAt E ((F).q v) w (V.roots ((F).frob v)) := by
    filter_upwards [ev, pure] with v e p
    rw [← e] at p
    exact p
  refine ⟨V, ⟨inferInstance, ?_, ?_, pv⟩, ev, ?_, irred_of_raw ι ρ _⟩
  · apply weak_of_cont ι hι V E (cont_mirror ι ρ hι b hc)
    filter_upwards [pv] with v p
    rw [← V.sum_roots]
    exact p.sum_mem
  · exact (hm.and away).mono fun _ h => mirror_unram h.1 h.2 b
  · simp [V, Rho.adj, raw, Rho.dim_of]

/-! ## Normalization -/

/-- Determinant singles out the unitary scaling. -/
private lemma scale_unique (l : Multiset ℂ) (r s : ℝ)
    (hr : 0 < r) (hs : 0 < s)
    (rd : ‖(l.map ((r : ℂ) * ·)).prod‖ = 1)
    (unit : ∀ x ∈ l.map ((s : ℂ) * ·), ‖x‖ = 1) :
    l.map ((r : ℂ) * ·) = l.map ((s : ℂ) * ·) := by
  have aux (m : Multiset ℂ) (h : ∀ x ∈ m, ‖x‖ = 1) : ‖m.prod‖ = 1 := by
    induction m using Multiset.induction_on with
    | empty => simp
    | @cons x m ih =>
      simp only [Multiset.mem_cons, forall_eq_or_imp] at h
      rw [Multiset.prod_cons, norm_mul, h.1, ih h.2, mul_one]
  have sd := aux _ unit
  by_cases zero : l.card = 0
  · rw [Multiset.card_eq_zero.mp zero]
    rfl
  have det (t : ℝ) (ht : 0 < t) :
      ‖(l.map ((t : ℂ) * ·)).prod‖ = t ^ l.card * ‖l.prod‖ := by
    rw [Multiset.prod_map_mul (f := fun _ => (t : ℂ)) (g := fun x => x),
      Multiset.map_const', Multiset.map_id', Multiset.prod_replicate, norm_mul,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  rw [det r hr] at rd
  rw [det s hs] at sd
  have ne := right_ne_zero_of_mul_eq_one rd
  rw [(pow_left_inj₀ hr.le hs.le zero).mp (mul_right_cancel₀ ne (rd.trans sd.symm))]

private lemma unit_pure {q : ℕ} (pos : 0 < q)
    {E : IntermediateField ℚ ℂ} {w : ℕ} {l : Multiset ℂ}
    (h : PureAt E q w l) :
    ∀ x ∈ l.map (fun z => (((q : ℝ)^(-(w/2 : ℝ)) : ℝ) : ℂ) * z), ‖x‖ = 1 := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
  rw [norm_mul, h.abs y hy, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity), Real.rpow_neg (by positivity), inv_mul_cancel₀ (by positivity)]

lemma Normalizes.eq_pure {a u p : Params F} (normal : Normalizes a u)
    {b : ℕ} (e : p =ᶠ[cofinite] twist b (coh n a))
    {E : IntermediateField ℚ ℂ} {w : ℕ}
    (pure : ∀ᶠ v in cofinite, PureAt E ((F).q v) w (p v)) :
    u =ᶠ[cofinite] twist (-(w/2 : ℝ)) p := by
  filter_upwards [normal, e, pure] with v hv ev pv
  have pos : 0 < (F).q v := FPlace.q_pos v
  have unit : ∀ x ∈ twist (-(w/2 : ℝ)) p v, ‖x‖ = 1 := unit_pure pos pv
  obtain ⟨d, r, hr, rev⟩ := hv
  rw [rev] at d ⊢
  rw [twist, ev, coh] at unit ⊢
  simp only [twist, Multiset.map_map, Function.comp_def, ← mul_assoc,
    ← Complex.ofReal_mul] at unit ⊢
  exact scale_unique _ _ _ hr (by positivity) d unit

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Auto
