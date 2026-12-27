module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FaltingsShort
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationWeilTate
import OAI.NumberTheory.BirchSwinnertonDyer.Inertia

/-!
# Primitive alternating forms and elliptic determinant
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage

open Module Function Common
open scoped TensorProduct

section

variable (p : Nat.Primes) {T : Type} [AddCommGroup T] [Module ℤ_[p] T]
  {ι : Type}

private lemma norm_tmul_le (a : Basis ι ℤ_[p] T)
    (u : ℚ_[p] ⊗[ℤ_[p]] T →ₗ[ℚ_[p]] ℚ_[p]) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, ‖u (1 ⊗ₜ a i)‖ ≤ c) (x : T) : ‖u (1 ⊗ₜ x)‖ ≤ c := by
  let L := (u.restrictScalars ℤ_[p]).comp (TensorProduct.mk _ _ _ 1)
  have hx : x ∈ Submodule.span ℤ_[p] (Set.range a) := by rw [Basis.span_eq]; trivial
  change ‖L x‖ ≤ c
  induction hx using Submodule.span_induction with
  | zero => simpa
  | mem x hx => obtain ⟨i,rfl⟩ := hx; exact h i
  | add x y _ _ ih jh =>
      rw [map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih jh)
  | smul b x _ ih =>
      rw [map_smul, Algebra.smul_def, norm_mul]
      exact (mul_le_mul_of_nonneg_right (PadicInt.norm_le_one b) (norm_nonneg _)).trans
        (by simpa using ih)

private lemma max_pair [Nonempty ι] [Fintype ι] (a : Basis ι ℤ_[p] T)
    (b : ℚ_[p] ⊗[ℤ_[p]] T ≃ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ_[p]] T →ₗ[ℚ_[p]] ℚ_[p])) :
    ∃ x y : T, b (1 ⊗ₜ x) (1 ⊗ₜ y) ≠ 0 ∧
      ∀ v w : T, ‖b (1 ⊗ₜ v) (1 ⊗ₜ w)‖ ≤ ‖b (1 ⊗ₜ x) (1 ⊗ₜ y)‖ := by
  obtain ⟨⟨i,j⟩,_,h⟩ := Finset.univ.exists_max_image
    (fun t : ι × ι ↦ ‖b (1 ⊗ₜ a t.1) (1 ⊗ₜ a t.2)‖) Finset.univ_nonempty
  refine ⟨a i,a j,?_,?_⟩
  · intro hz
    apply (a.baseChange ℚ_[p]).ne_zero i
    apply b.injective
    apply (a.baseChange ℚ_[p]).ext
    intro k
    simpa [Basis.baseChange_apply,hz] using h (i,k) (Finset.mem_univ _)
  · intro v w
    refine norm_tmul_le p a (b (1 ⊗ₜ v)) (norm_nonneg _) (fun l ↦ ?_) w
    exact norm_tmul_le p a (b.toLinearMap.flip (1 ⊗ₜ a l)) (norm_nonneg _)
      (fun k ↦ h (k,l) (Finset.mem_univ _)) v

end

private lemma integral_form (A : AV ℚ) (hd : 0 < A.dim) (p : Nat.Primes) :
    ∃ e : A.Tp p →+ A.Tp p →+ ℤ_[p],
      (∃ x y, e x y = 1) ∧
      (∀ x, e x x = 0) ∧
      (∀ σ x y, e (A.ρT p σ x) (A.ρT p σ y) = (cyc ℚ p σ).val * e x y) := by
  obtain ⟨b,hb,hgal⟩ := A.exists_symplectic p
  have : Nonempty (Fin (finrank ℤ_[p] (A.Tp p))) := by
    rw [GS.finrank_Tp]
    exact ⟨⟨0,by omega⟩⟩
  obtain ⟨x,y,hne,h⟩ := max_pair p (finBasis ..) b
  let c := b (1 ⊗ₜ x) (1 ⊗ₜ y)
  let E (v w : A.Tp p) : ℤ_[p] := ⟨b (1 ⊗ₜ v) (1 ⊗ₜ w) / c, by
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr hne)).mpr (h v w)⟩
  have hr (v w w') : E v (w+w') = E v w + E v w' := by
    apply PadicInt.ext
    simp [E, TensorProduct.tmul_add, add_div]
  let e := AddMonoidHom.mk' (fun v ↦ AddMonoidHom.mk' (E v) (hr v)) (by
    intro v v'
    apply AddMonoidHom.ext
    intro w
    apply PadicInt.ext
    change (E (v+v') w : ℚ_[p]) = ↑(E v w + E v' w)
    simp [E, TensorProduct.tmul_add, add_div])
  have he (x y) : (e x y : ℚ_[p]) = b (1 ⊗ₜ x) (1 ⊗ₜ y) / c := rfl
  refine ⟨e,⟨x,y,PadicInt.ext (div_self hne)⟩,?_,?_⟩
  · intro x
    apply PadicInt.ext
    rw [he,hb,zero_div]
    rfl
  · intro σ x y
    apply PadicInt.ext
    rw [PadicInt.coe_mul, he, he, ← GS.ρV_tmul, ← GS.ρV_tmul, hgal, mul_div_assoc]
    rfl

-- Same lift-of-right-inverse device as Tate.exists_char (WeilTate).
private lemma lower_pair {n : ℕ} {T V : Type} [AddCommGroup T] [AddCommGroup V]
    [Module (ZMod n) V] (q : T →+ V) (hq : Surjective q)
    (h : ∀ x, q x = 0 → ∃ y : T, n • y = x) (e : T →+ T →+ ZMod n) :
    ∃ b : V →ₗ[ZMod n] V →ₗ[ZMod n] ZMod n, ∀ x y, b (q x) (q y) = e x y := by
  obtain ⟨s,hs⟩ := hq.hasRightInverse
  have lift {X : Type} [AddCommGroup X] (f : T →+ X →+ ZMod n) :
      ∃ g : V →+ X →+ ZMod n, ∀ x, g (q x) = f x := by
    have hf : q.ker ≤ f.ker := by
      intro x hx
      obtain ⟨y,rfl⟩ := h x hx
      rw [AddMonoidHom.mem_ker, map_nsmul]
      ext
      simp [nsmul_eq_mul]
    exact ⟨_,q.liftOfRightInverse_comp_apply s hs ⟨f,hf⟩⟩
  obtain ⟨f,hf⟩ := lift e
  obtain ⟨g,hg⟩ := lift f.flip
  let g' : V →+ V →ₗ[ZMod n] ZMod n :=
    AddMonoidHom.mk' (fun x ↦ (g.flip x).toZModLinearMap n) (by intros; ext; simp)
  refine ⟨g'.toZModLinearMap n,fun x y ↦ ?_⟩
  change g (q y) (q x) = _
  rw [hg, AddMonoidHom.flip_apply, hf]

variable (A : GS ℚ) [A.IsAV]

lemma primitive_pair (hd : 0 < A.dim) (n : ℕ) [NeZero n] (p : Nat.Primes) (k : ℕ)
    (hn : n = p.val ^ k) :
    ∃ b : A.Short n →ₗ[ZMod n] A.Short n →ₗ[ZMod n] ZMod n,
      (∃ x y, b x y = 1) ∧
      (∀ x, b x x = 0) ∧
      (∀ σ x y, b (A.ρₙ n σ x) (A.ρₙ n σ y) = (cycMod ℚ n σ).val * b x y) := by
  obtain ⟨e,⟨x,y,hxy⟩,halts,hgal⟩ := integral_form ⟨A,inferInstance⟩ hd p
  subst n
  let q : A.Tp p →+ A.Short (p.val^k) := Tate.proj k
  have hq : Surjective q := A.surjective_proj p k
  have hact (σ z) : q (A.ρT p σ z) = A.ρₙ _ σ (q z) := rfl
  let r : ℤ_[p] →+* _ := PadicInt.toZModPow k
  let e' := AddMonoidHom.mk' (fun z ↦ r.toAddMonoidHom.comp (e z)) (by intros; ext; simp)
  obtain ⟨b,hb⟩ := lower_pair q hq
    (fun z hz ↦ (z.apply_eq_zero_iff k).mp (congrArg Subtype.val hz)) e'
  change ∀ x y, b (q x) (q y) = r (e x y) at hb
  refine ⟨b,⟨q x,q y,by rw [hb,hxy,map_one]⟩,?_,?_⟩
  · intro x
    obtain ⟨z,rfl⟩ := hq x
    rw [hb,halts,map_zero]
  · intro σ x y
    obtain ⟨v,rfl⟩ := hq x
    obtain ⟨w,rfl⟩ := hq y
    rw [← hact, ← hact, hb, hb, hgal, map_mul, cyc_toZModPow]

lemma pair_basis {R M : Type} [CommRing R] [Finite R] [AddCommGroup M] [Finite M] [Module R M]
    (hc : Nat.card M = Nat.card R ^ 2) (e : M →ₗ[R] M →ₗ[R] R)
    (halt : ∀ x, e x x = 0) (x y : M) (h : e x y = 1) :
    Nonempty (Basis (Fin 2) R M) ∧
      ∀ f : M →ₗ[R] M, LinearMap.det f = e (f x) (f y) := by
  let L := LinearMap.pi ![e.flip y, e x]
  have hs : Surjective L := by
    intro v
    use v 0 • x + v 1 • y
    ext i
    fin_cases i <;> simp [L,h,halt]
  have hi : Injective L := by
    have : Nat.card M = Nat.card (Fin 2 → R) := by simpa [Nat.card_fun]
    obtain ⟨φ⟩ := Finite.card_eq.mp this
    exact (Finite.injective_iff_surjective_of_equiv φ).mpr hs
  let b := Basis.ofEquivFun (LinearEquiv.ofBijective L ⟨hi,hs⟩)
  refine ⟨⟨b⟩,fun f ↦ ?_⟩
  have hx : x = b 0 := by
    apply b.ext_elem
    intro i
    rw [Basis.repr_self_apply, Basis.ofEquivFun_repr_apply]
    fin_cases i <;> simp [L,h,halt]
  have hy : y = b 1 := by
    apply b.ext_elem
    intro i
    rw [Basis.repr_self_apply, Basis.ofEquivFun_repr_apply]
    fin_cases i <;> simp [L,h,halt]
  rw [hx,hy] at h ⊢
  have h' : e (b 1) (b 0) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa [LinearMap.add_apply,halt,h] using halt (b 1 + b 0)
  rw [← LinearMap.det_toMatrix b f, Matrix.det_fin_two,
    ← b.sum_repr (f (b 0)), ← b.sum_repr (f (b 1))]
  simp only [LinearMap.toMatrix_apply, Fin.sum_univ_two, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, halt, h, h']
  ring

private lemma elliptic_det (hd : A.dim = 1) (n : ℕ) [NeZero n] (p : Nat.Primes) (k : ℕ)
    (hn : n = p.val ^ k) :
    Nonempty (Basis (Fin 2) (ZMod n) (A.Short n)) ∧
      ∀ σ, LinearEquiv.det (A.ρₙ n σ) = cycMod ℚ n σ := by
  obtain ⟨e,⟨x,y,he⟩,halt,h⟩ := primitive_pair A (by omega) n p k hn
  obtain ⟨hb,hdet⟩ := pair_basis (by simp [GS.card_short,hd]) e halt x y he
  refine ⟨hb,fun σ ↦ Units.ext ?_⟩
  rw [LinearEquiv.coe_det, hdet]
  simpa [he] using h σ x y

theorem basis_short (hd : A.dim = 1) (n : ℕ) (p : Nat.Primes) (k : ℕ)
    (hn : n = p.val ^ k) :
    Nonempty (Module.Basis (Fin 2) (ZMod n) (A.Short n)) := by
  subst n
  exact (elliptic_det A hd _ p k rfl).1

theorem det_ρₙ (hd : A.dim = 1) (n : ℕ) [NeZero n] (p : Nat.Primes) (k : ℕ)
    (hn : n = p.val ^ k) (σ : GalAbs ℚ) :
    LinearEquiv.det (A.ρₙ n σ) = cycMod ℚ n σ := by
  exact (elliptic_det A hd _ p k hn).2 σ

theorem surjective_det_ρₙ (hd : A.dim = 1) (n : ℕ) (p : Nat.Primes) (k : ℕ)
    (hn : n = p.val ^ k) :
    Surjective (fun σ ↦ LinearEquiv.det (A.ρₙ n σ)) := by
  subst n
  intro z
  have h : z ∈ (ratPlace p).inertia.map (cycMod ℚ ((ratPlace p).p.val^k)) := by
    rw [inertia_cycMod_prime_pow]
    trivial
  obtain ⟨σ,_,he⟩ := h
  exact ⟨σ,(det_ρₙ A hd _ p k rfl σ).trans he⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage
