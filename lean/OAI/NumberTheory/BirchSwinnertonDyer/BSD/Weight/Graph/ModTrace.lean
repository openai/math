module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Str
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.Module.Lattice

/-!
# Trace congruence and cancellation

Reduce rational traces modulo ℓⁿ. This works without torsion-freeness
of integral cohomology. For scalar weighting over the sheets of a
cover, cancel their number in characteristic zero before reducing.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Graph
open BSD.Plate Function
public noncomputable section

section

variable {I : Type} {T : Type*} [Fintype T]
  {Q : Type} [Field Q]

private lemma fixed_sum [Fintype I] [Nonempty I]
    (move : T → I → I) (unique : ∀ i, Bijective (fun t ↦ move t i))
    (v : T → Q) (x : Q) (hv : ∀ t i, move t i = i → v t = x) :
    ∑ t, (Nat.card {i // move t i = i} : Q) * v t = Fintype.card T * x := by
  classical
  have a t : (Nat.card {i // move t i = i} : Q) * v t =
      ∑ i, if move t i = i then v t else 0 := by
    rw [← Finset.sum_filter]
    simp [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp_rw [a]
  have b i : (∑ t, if move t i = i then v t else 0) = x := by
    obtain ⟨t,ht⟩ := (unique i).surjective i
    dsimp only at ht
    rw [Finset.sum_eq_single t,_root_.ite_eq_left ht,hv t i ht]
    · exact fun _ _ h ↦ _root_.ite_eq_right fun e ↦ h ((unique i).injective (e.trans ht.symm))
    · simp
  rw [Finset.sum_comm]
  simp [b,Fintype.card_congr (Equiv.ofBijective _ (unique (Classical.ofNonempty : I)))]


/-- Weight scalar identities using matching reduced weights,
cancelling in characteristic zero. -/
lemma scalar_sum [Fintype I] (i₀ : I)
    (S : I → Type) [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (move : ∀ i, T → S i → S i)
    (unique : ∀ i s, Bijective (fun t ↦ move i t s))
    {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]
    [CharZero Q] [Algebra R Q]
    (r : Q →ₗ[R] W) (hr : Surjective r)
    (q : ℕ) (H : I → Q) (w : T → W) (c : T → S i₀ → R)
    (fixed : ∀ i t s, move i t s = s → w t = r (H i))
    (deck : ∀ s s', ∃ g : Equiv.Perm (S i₀), ∀ t t', move i₀ t' s' = g (move i₀ t s) →
      c t' s' = c t s ∧ w t' = w t)
    (scalar : ∀ t, q * ((Nat.card {s // move i₀ t s = s} : Q) -
      ∑ s, algebraMap R Q (c t s)) =
      ∑ i, (Nat.card {s // move i t s = s} : Q))
    (e : S i₀) :
    q • (r (H i₀) - ∑ t, c t e • w t) = r (∑ i, H i) := by
  choose a ha using hr
  let v t := a (w t)
  have fix i := fixed_sum (move i) (unique i) v (a (r (H i))) (fun t s h ↦
    congrArg a (fixed i t s h))
  let cost s := ∑ t, algebraMap R Q (c t s) * v t

  let eqv s := Equiv.ofBijective _ (unique i₀ s)
  have total : (∑ s, cost s) = Fintype.card T * cost e := by
    have inv s : cost s = cost e := by
      obtain ⟨g,hg⟩ := deck s e
      let k := (eqv s).trans (g.trans (eqv e).symm)
      apply Fintype.sum_equiv k
      intro t
      obtain ⟨h₁,h₂⟩ := hg t (k t) ((eqv e).apply_symm_apply _)
      simp only [v,h₁,h₂]
    rw [show cost = fun _ ↦ cost e from funext inv]
    simp [Fintype.card_congr (eqv e)]
  have lifted : q * (a (r (H i₀)) - cost e) = ∑ i, a (r (H i)) := by
    have : Nonempty T := ⟨(eqv e).symm e⟩
    apply mul_left_cancel₀ (show (Fintype.card T : Q) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)
    rw [mul_left_comm, mul_sub, ← total, Finset.mul_sum]
    simp_rw [← fix]
    rw [show (∑ s, cost s) = ∑ t, (∑ s, algebraMap R Q (c t s)) * v t by
          simp_rw [Finset.sum_mul]; exact Finset.sum_comm,
      ← Finset.sum_sub_distrib,Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [← sub_mul,← mul_assoc,scalar,Finset.sum_mul]
  replace lifted := congrArg r lifted
  rw [← nsmul_eq_mul,map_nsmul,map_sub,ha] at lifted
  simp only [cost, v, ← Algebra.smul_def, map_sum, map_smul, ha] at lifted
  rw [map_sum]
  exact lifted

end

section
variable {R Q W : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [Field Q] [Algebra R Q] [IsFractionRing R Q] [AddCommGroup W] [Module R W]

private lemma trace_zero
    {V : Type} [AddCommGroup V] [Module R V] [Module Q V] [IsScalarTower R Q V]
    (L : Submodule R V) [L.IsLattice Q]
    (r : Q →ₗ[R] W) (m : ℕ) (hr : r (m : Q) = 0)
    (f : V →ₗ[Q] V) (h : ∀ x : L, ∃ y : L, f x = m • (y : V)) :
    r (LinearMap.trace Q V f) = 0 := by
  classical
  let b := Module.Free.chooseBasis R L
  let c := b.extendOfIsLattice Q
  rw [LinearMap.trace_eq_matrix_trace Q c,Matrix.trace,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨y,hy⟩ := h (b i)
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
  change r (c.coord i (f (_))) = 0
  rw [Module.Basis.extendOfIsLattice_apply,hy]
  let g := r.comp (((c.coord i).restrictScalars R).comp (m • L.subtype))
  have hg : g = 0 := by
    apply b.ext
    intro j
    change r (c.coord i (m • (b j : V))) = 0
    rw [map_nsmul,← Module.Basis.extendOfIsLattice_apply (K := Q),Module.Basis.coord_apply,
      Module.Basis.repr_self,Finsupp.single_apply]
    split
    · simpa using hr
    · simp
  exact DFunLike.congr_fun hg y


/-- Congruence from a spanning integral module. No freeness needed. -/
lemma str_congr
    {I V : DG} [Module R I] [Module R V] [Module Q V]
    [V.Linear Q] [IsScalarTower R Q V] [Module.Finite R I]
    (u : I.Hom V) (hu : u.Linear R)
    (hsp : Submodule.span Q (Set.range u) = ⊤)
    (r : Q →ₗ[R] W) (m : ℕ) (hr : r (m : Q) = 0)
    {f g : V.Hom V} (hf : f.Linear Q) (hg : g.Linear Q)
    (h : ∀ x, ∃ y, f (u x) - g (u x) = m • u y) :
    r (str Q f) = r (str Q g) := by
  rw [str_eq hf,str_eq hg,← sub_eq_zero,← map_sub,← map_sub]
  let L := LinearMap.range hu.map
  have : L.IsLattice Q :=
    ⟨Module.Finite.iff_fg.mp (Module.Finite.range _),hsp⟩
  apply trace_zero L _ m hr
  rintro ⟨_,x,rfl⟩
  obtain ⟨y,hy⟩ := h x
  refine ⟨⟨u (I.odd y),_,rfl⟩,?_⟩
  change V.odd (f (u x)) - V.odd (g (u x)) = m • u (I.odd y)
  rw [← map_sub,hy,map_nsmul,DG.Hom.odd_apply₀]

end



variable {ℓ : ℕ} [Fact ℓ.Prime]

lemma eq_of_mod (x y : ℚ_[ℓ])
    (h : ∀ (n : ℕ), 0 < n → ∀ {W : Type} [AddCommGroup W] [Module ℤ_[ℓ] W]
      (r : ℚ_[ℓ] →ₗ[ℤ_[ℓ]] W), Surjective r → r ↑(ℓ^n) = 0 → r x = r y) :
    x = y := by
  have bound (n : ℕ) (hn : 0 < n) : ‖x-y‖ ≤ ‖(ℓ : ℚ_[ℓ])‖ ^ n := by
    let L := Submodule.span ℤ_[ℓ] {(↑(ℓ ^ n) : ℚ_[ℓ])}
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.eq L).mp
      (h n hn L.mkQ L.mkQ_surjective
        ((Submodule.Quotient.mk_eq_zero L).mpr (Submodule.subset_span rfl))))
    rw [← ha,Algebra.smul_def,norm_mul,Nat.cast_pow,norm_pow]
    exact mul_le_of_le_one_left (by positivity) a.norm_le_one
  by_contra he
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr (sub_ne_zero.mpr he))
    (Padic.norm_p_lt_one (p := ℓ))
  refine hn.not_ge ((bound (n+1) (by omega)).trans ?_)
  rw [pow_succ]
  exact mul_le_of_le_one_right (by positivity) Padic.norm_p_lt_one.le

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Graph
