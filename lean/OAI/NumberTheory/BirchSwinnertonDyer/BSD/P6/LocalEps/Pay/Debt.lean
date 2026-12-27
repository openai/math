module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Pay.Layer
public import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.LocalRing.Basic

/-!
# Debt of a presentation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

namespace Pay
open Module

variable {R : Type*} [CommRing R] {p x y : R}

/-- The elementary cyclic module. -/
abbrev Slice (x : R) := R ⧸ Ideal.span ({x} : Set R)

private abbrev can (x : R) : R →ₗ[R] Slice x := Submodule.mkQ _

private lemma can_zero (x y : R) : can x y = 0 ↔ x ∣ y :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

lemma slice_kill (x : R) (z : Slice x) : x • z = 0 := by
  obtain ⟨y,rfl⟩ : ∃ y, can x y = z := Submodule.mkQ_surjective _ _
  rw [← map_smul, can_zero, smul_eq_mul]
  exact dvd_mul_right ..

lemma slice_quiet (hx : x ≠ 0) : Quiet R (Slice x) := ⟨_,hx,slice_kill _⟩

variable [IsDomain R] [IsPrincipalIdealRing R]

lemma width_slice_prime (hp : Prime p) : width p (Slice p) = 1 := by
  rw [width_eq_length ⟨1, by rw [pow_one]; exact slice_kill _⟩]
  have : (Ideal.span ({p} : Set R)).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hm := IsPrime.to_maximal_ideal (Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero)
  exact length_eq_one_iff.mpr (isSimpleModule_iff_isCoatom.mpr hm.1)

lemma width_slice_step (hp : Prime p) (hx : x ≠ 0) :
    width p (Slice (p*x)) = width p (Slice x) + 1 := by
  let f : Slice x →ₗ[R] Slice (p*x) :=
    Submodule.mapQ _ _ (LinearMap.mul R R p) (by
      intro a ha
      exact Ideal.mem_span_singleton.mpr (mul_dvd_mul_left p (Ideal.mem_span_singleton.mp ha)))
  let g : Slice (p*x) →ₗ[R] Slice p :=
    Submodule.factor (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right ..))
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z
    obtain ⟨y,rfl⟩ : ∃ y, can x y = z := Submodule.mkQ_surjective _ _
    change can (p*x) (p*y) = 0 → _
    rw [can_zero, can_zero, mul_dvd_mul_iff_left hp.ne_zero]
    exact id
  have he : Function.Exact f g := by
    intro z
    constructor
    · obtain ⟨y,rfl⟩ : ∃ y, can (p*x) y = z := Submodule.mkQ_surjective _ _
      intro h
      obtain ⟨a,rfl⟩ := (can_zero p y).mp h
      exact ⟨can x a,rfl⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨y,rfl⟩ : ∃ y, can x y = a := Submodule.mkQ_surjective _ _
      exact (can_zero p (p*y)).mpr (dvd_mul_right ..)
  rw [width_exact hp hf (Submodule.factor_surjective _) he (slice_quiet (mul_ne_zero hp.ne_zero hx)),
    width_slice_prime hp]

lemma width_slice (hp : Prime p) (hx : x ≠ 0) :
    width p (Slice x) = emultiplicity p x := by
  have hm := FiniteMultiplicity.of_prime_left hp hx
  obtain ⟨c,hc,hn⟩ := hm.exists_eq_pow_mul_and_not_dvd
  have hc0 : c ≠ 0 := fun h => hn (by rw [h]; exact dvd_zero _)
  rw [hm.emultiplicity_eq_multiplicity]
  generalize multiplicity p x = n at hc ⊢
  rw [hc]
  clear hc
  induction n with
  | zero =>
    rw [Nat.cast_zero, pow_zero, one_mul]
    exact width_zero (hp.irreducible.coprime_iff_not_dvd.mpr hn) (slice_kill _)
  | succ n ih =>
    rw [pow_succ', mul_assoc, width_slice_step hp (mul_ne_zero (pow_ne_zero n hp.ne_zero) hc0),
      ih, Nat.cast_succ]

lemma pays_slice (hx : x ≠ 0) : Pays x (Slice x) :=
  Pays.of_width hx (slice_quiet hx) (fun _ hp => width_slice hp hx)

omit [IsDomain R] [IsPrincipalIdealRing R] in
lemma Pays.associated {M : Type*} [AddCommGroup M] [Module R M]
    (h : Pays x M) (e : Associated x y) : Pays y M :=
  ⟨ne_zero_of_dvd_ne_zero h.ne e.symm.dvd, h.short, h.cost_eq.trans (bill_associated e)⟩

variable {M : Type*} [AddCommGroup M] [Module R M]

open Submodule

omit [IsDomain R] [IsPrincipalIdealRing R] in
private lemma diag {M L : Type*} [AddCommGroup M] [Module R M] [AddCommGroup L] [Module R L]
    {ι : Type*} [Fintype ι] (t : Basis ι R M) (v : Basis ι R L)
    (f : L →ₗ[R] M) (e : M ≃ₗ[R] L) (d : ι → R) (h : ∀ i, f (v i) = d i • t i) :
    Associated (∏ i, d i) (LinearMap.det (f ∘ₗ e.toLinearMap)) := by
  classical
  have eq := t.det.map_smul_univ d t
  have hh : f ∘ v = (fun i => d i • t i) := funext h
  rw [t.det_self, smul_eq_mul, mul_one, ← hh, Basis.det_comp_basis] at eq
  rw [← eq]
  exact LinearMap.associated_det_comp_equiv _ _ _

/-- Determinant calculates divisor of quotient (cf. the proof of
`Submodule.natAbs_det_equiv` in mathlib, also using Smith form). -/
lemma pays_quotient [Module.Free R M] [Module.Finite R M]
    (N : Submodule R M) (e : M ≃ₗ[R] N) :
    Pays (LinearMap.det (N.subtype ∘ₗ e.toLinearMap)) (M ⧸ N) := by
  classical
  have h := e.symm.finrank_eq
  let b := Module.Free.chooseBasis R M
  let d := smithNormalFormCoeffs b h
  have h0 : Pays (∏ i, d i) (M ⧸ N) :=
    (pays_pi _ (fun i => pays_slice (smithNormalFormCoeffs_ne_zero b h i))).congr
      (N.quotientEquivPiSpan b h).symm
  let t := smithNormalFormTopBasis b h
  let v := smithNormalFormBotBasis b h
  exact h0.associated (diag t v N.subtype e d (smithNormalFormBotBasis_def b h))

lemma pays_det [Module.Free R M] [Module.Finite R M]
    (f : M →ₗ[R] M) (h : LinearMap.det f ≠ 0) :
    Pays (LinearMap.det f) (M ⧸ f.range) :=
  pays_quotient _ (LinearEquiv.ofInjective f (by
    rwa [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff, LinearMap.ker_eq_bot] at h))

section Basis
variable {L : Type*} [AddCommGroup L] [Module R L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma pays_basis_det (f : M →ₗ[R] L) (b : Basis ι R M) (d : Basis ι R L)
    (h : d.det (f ∘ b) ≠ 0) :
    Pays (d.det (f ∘ b)) (L ⧸ f.range) := by
  have := Module.Free.of_basis d
  have := Module.Finite.of_basis d
  rw [Basis.det_comp_basis] at h ⊢
  have hp := pays_det _ h
  rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top] at hp
  exact hp

lemma pays_span (b : Basis ι R M) (v : ι → M)
    (h : b.det v ≠ 0) :
    Pays (b.det v) (M ⧸ Submodule.span R (Set.range v)) := by
  let f := b.constr R v
  have hv : v = f ∘ b := funext fun i => (b.constr_basis R v i).symm
  rw [hv] at h ⊢
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top]
  exact pays_basis_det f b b h

end Basis

omit [IsPrincipalIdealRing R] in
lemma length_ring_top (hp : Prime p) : length R R = ⊤ := by
  let f := LinearMap.mul R R p
  have hf : Function.Injective f := fun _ _ h => mul_left_cancel₀ hp.ne_zero h
  have he : Function.Exact f f.range.mkQ :=
    LinearMap.exact_iff.mpr (Submodule.ker_mkQ _)
  have hlen := length_eq_add_of_exact _ _ hf (mkQ_surjective _) he
  by_contra h
  have hzero : length R (R ⧸ f.range) = 0 :=
    le_antisymm ((ENat.add_le_add_iff_left h).mp (by rw [← hlen, add_zero])) bot_le
  have := length_eq_zero_iff.mp hzero
  obtain ⟨x,hx⟩ := (he 1).mp (Subsingleton.elim ..)
  exact hp.not_isUnit (IsUnit.of_mul_eq_one x hx)

omit [IsPrincipalIdealRing R] in
lemma killed_of_length (hp : Prime p) (h : length R M ≠ ⊤) (m : M) :
    ∃ x : R, x ≠ 0 ∧ x • m = 0 := by
  by_contra! h'
  let f : R →ₗ[R] M := LinearMap.toSpanSingleton R M m
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun x hx => by_contra fun h0 => h' x h0 hx
  exact h (top_unique ((length_ring_top hp).symm.le.trans (length_le_of_injective f hf)))

omit [IsPrincipalIdealRing R] in
lemma det_ne_zero_of_length [Module.Free R M] [Module.Finite R M] (hp : Prime p) (f : M →ₗ[R] M)
    (h : length R (M ⧸ f.range) ≠ ⊤) : LinearMap.det f ≠ 0 := by
  classical
  let b := Module.Free.chooseBasis R M
  choose d hd he using fun i => killed_of_length hp h (f.range.mkQ (b i))
  have hh (i) : d i • b i ∈ f.range :=
    (Quotient.mk_eq_zero _).mp (show f.range.mkQ (d i • b i) = 0 from by rw [map_smul, he])
  choose v hv using hh
  have hdet := b.det_comp f v
  rw [show f ∘ v = (fun i => d i • b i) from funext hv,
    AlternatingMap.map_smul_univ, b.det_self, smul_eq_mul, mul_one] at hdet
  intro he
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => hd i) (by rw [hdet, he, zero_mul])

section DVR
variable [IsLocalRing R]

lemma Quiet.width_eq (hp : Prime p) (h : Quiet R M) : width p M = length R M := by
  obtain ⟨n,c,⟨a,b,he⟩,h⟩ := h.split hp
  have hc : IsUnit c :=
    (isUnit_of_mul_isUnit_right
      ((IsLocalRing.isUnit_or_isUnit_of_add_one he).resolve_left
        (fun h => hp.not_isUnit (isUnit_of_mul_isUnit_right h))))
  exact width_eq_length ⟨n, fun x => hc.smul_eq_zero.mp (by rw [← mul_smul, mul_comm, h])⟩

lemma Pays.length_eq (h : Pays x M) (hp : Prime p) : length R M = emultiplicity p x :=
  (h.short.quiet.width_eq hp).symm.trans (h.width_eq hp)

/-- Over a DVR with prime `p`, the length of a square cokernel is the
multiplicity of `p` in the determinant (including infinity). -/
lemma length_coker [Module.Free R M] [Module.Finite R M]
    (hp : Prime p) (f : M →ₗ[R] M) :
    length R (M ⧸ f.range) = emultiplicity p (LinearMap.det f) := by
  by_cases h : LinearMap.det f = 0
  · rw [h, _root_.emultiplicity_zero_right]
    exact not_ne_iff.mp fun hc => det_ne_zero_of_length hp f hc h
  exact (pays_det f h).length_eq hp

variable {L : Type*} [AddCommGroup L] [Module R L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma length_coker_basis (hp : Prime p) (f : M →ₗ[R] L)
    (b : Basis ι R M) (d : Basis ι R L) :
    length R (L ⧸ f.range) = emultiplicity p (d.det (f ∘ b)) := by
  have := Module.Free.of_basis d
  have := Module.Finite.of_basis d
  rw [Basis.det_comp_basis, ← length_coker hp, LinearMap.range_comp, LinearEquiv.range,
    Submodule.map_top]

lemma length_quotient_span (hp : Prime p) (b : Basis ι R M) (v : ι → M) :
    length R (M ⧸ span R (Set.range v)) = emultiplicity p (b.det v) := by
  let f := b.constr R v
  rw [show v = f ∘ b from funext (fun i => (b.constr_basis R v i).symm),
    Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top]
  exact length_coker_basis hp f b b

lemma length_coker_matrix (hp : Prime p) (A : Matrix ι ι R) :
    length R ((ι → R) ⧸ A.toLin'.range) = emultiplicity p A.det := by
  rw [length_coker hp, LinearMap.det_toLin']

end DVR
end Pay
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
