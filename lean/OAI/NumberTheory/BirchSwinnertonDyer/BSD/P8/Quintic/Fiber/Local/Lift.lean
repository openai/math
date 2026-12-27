module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Local.Cyclic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Congruence.Congruence
import Mathlib.FieldTheory.Finite.Trace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Fixed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FinitePoints

/-!
# Lifting the cyclic resolution
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Local

open BSD.Common Neron.Congruence Function Finset TensorProduct

/-- Cyclic ring-action data. Preserve under stable quotients.
A trace-one element gives the partition used for exactness on modules. -/
structure Frame (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (d : ℕ) where
  σ : S →ₐ[R] S
  period : σ.toRingHom ^ d = 1
  e : ℕ → S
  next : ∀ i, σ (e i) = e (i + 1)
  last : e d = e 0
  one : ∑ i ∈ range d, e i = 1

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
  {d₀ : ℕ} (D : Frame R S d₀) (G : GS R)

namespace Frame

abbrev φ : AddMonoid.End (G.pts S) := G.mapPts D.σ

lemma φ_period : D.φ G ^ d₀ = 1 :=
  action_period _ _ D.σ.comp_algebraMap D.period

variable {T : Type} [CommRing T] [Algebra R T]

lemma φ_map (E : Frame R T d₀) (f : S →ₐ[R] T) (hf : ∀ x, E.σ (f x) = f (D.σ x))
    (x : G.pts S) :
    G.mapPts f (D.φ G x) = E.φ G (G.mapPts f x) := by
  change G.mapPts f (G.mapPts D.σ x) = G.mapPts E.σ (G.mapPts f x)
  rw [GS.mapPts_mapPts, GS.mapPts_mapPts, show E.σ.comp f = f.comp D.σ from AlgHom.ext hf]

lemma iter_intertwine {S₀ T₀ : Type} [CommRing S₀] [CommRing T₀] (σ : S₀ →+* S₀)
    (τ : T₀ →+* T₀) (f : S₀ → T₀) (hf : ∀ x, τ (f x) = f (σ x))
    (i : ℕ) (x : S₀) : (τ ^ i) (f x) = f ((σ ^ i) x) := by
  induction i with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ i ih =>
    rw [pow_succ', pow_succ']
    exact (congrArg τ ih).trans (hf _)

def descend (f : S →ₐ[R] T) (hs : Surjective f)
    (τ : T →ₐ[R] T) (hf : ∀ x, τ (f x) = f (D.σ x)) : Frame R T d₀ where
  σ := τ
  period := RingHom.ext fun y => by
    obtain ⟨x, rfl⟩ := hs y
    rw [iter_intertwine D.σ.toRingHom _ f hf d₀ x, D.period]
    rfl
  e i := f (D.e i)
  next i := by rw [hf, D.next]
  last := congrArg f D.last
  one := by rw [← map_sum, D.one, map_one]

def quot (J : Ideal S) (h : J ≤ J.comap D.σ) : Frame R (S ⧸ J) d₀ :=
  D.descend (Ideal.Quotient.mkₐ R J) (Ideal.Quotient.mkₐ_surjective _ _)
    (Ideal.quotientMapₐ J D.σ h) (fun _ => rfl)

lemma quot_σ_mk (J : Ideal S) (h : J ≤ J.comap D.σ) (x : S) :
    (D.quot J h).σ (Ideal.Quotient.mk J x) = Ideal.Quotient.mk J (D.σ x) := rfl

lemma resolves_tensor (M : Type) [AddCommGroup M] [Module R M] (J : Ideal S)
    (h : J ≤ J.comap D.σ) :
    Resolves d₀ ((GS.idealMap D.σ h).rTensor M).toAddMonoidHom := by
  apply resolves_of_partition _ _ (fun i => DistribSMul.toAddMonoidHom _ (D.e i))
  · intro i x
    change (GS.idealMap D.σ h).rTensor M (D.e i • x) =
      D.e (i + 1) • (GS.idealMap D.σ h).rTensor M x
    induction x with
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
    | tmul z m =>
      rw [smul_tmul', LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, smul_tmul']
      congr 1
      exact Subtype.ext (show D.σ (D.e i * _) = _ * D.σ (z : S) by rw [map_mul, D.next])
  · rw [D.last]
  · intro x
    change ∑ i ∈ range d₀, D.e i • x = _
    rw [← sum_smul, D.one, one_smul]

lemma square_lift [G.IsSmooth] (E : Frame R T d₀)
    (f : S →ₐ[R] T) (hs : Surjective f) (hf : ∀ x, E.σ (f x) = f (D.σ x))
    (hq : (RingHom.ker f) ^ 2 = ⊥)
    (hk : (G.mapPts f).ker = G.reductionKernel (RingHom.ker f))
    (b : Bool) (x) (hx : d d₀ (D.φ G) (!b) x = 0)
    (y) (hy : d d₀ (E.φ G) b y = G.mapPts f x) :
    ∃ z, d d₀ (D.φ G) b z = x ∧ G.mapPts f z = y := by
  let J := RingHom.ker f
  have h : J ≤ J.comap D.σ := fun z (hz : f z = 0) =>
    show f (D.σ z) = 0 by rw [← hf, hz, map_zero]
  let e := G.sqLog J hq
  let u := (G.reductionKernel J).subtype.comp e.symm.toAddMonoidHom
  refine lift_d _ _ u _ ?_ (D.φ_map G E f hf)
    (Subtype.val_injective.comp e.symm.injective) ?_
    (G.surjective_map_nilpotent _ _ hs ⟨_, hq⟩)
    (D.φ_period G) (D.resolves_tensor _ J h) b x hx y hy
  · intro t
    have h' := G.sqLog_map hq D.σ h hq (e.symm t)
    rw [AddEquiv.apply_symm_apply] at h'
    exact congrArg Subtype.val ((congrArg e.symm h'.symm).trans (e.symm_apply_apply _))

  · intro z
    change z ∈ (G.mapPts f).ker ↔ _
    rw [hk]
    constructor
    · intro hz
      exact ⟨_, congrArg Subtype.val (e.symm_apply_apply ⟨z, hz⟩)⟩
    · rintro ⟨a, rfl⟩
      exact (e.symm a).property

/-- Lift cyclic acyclicity from the special fiber. -/
lemma resolves_lift [G.IsSmooth] [IsLocalRing S]
    (π : S) [IsAdicComplete (Ideal.span {π}) S] (hπ : D.σ π = π)
    (J : Ideal S) (hJ : J ≤ J.comap D.σ) (hj : Ideal.span {π} = J)
    (hs : Resolves d₀ ((D.quot J hJ).φ G)) :
    Resolves d₀ (D.φ G) := by
  intro b x hx
  let H := G.bc (algebraMap R S)
  have hj' : modulus π 1 = J := by simpa [modulus]
  have hd n : modulus π n ≤ (modulus π n).comap D.σ :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr <| show D.σ (π ^ n) ∈ modulus π n by
      rw [map_pow, hπ]
      exact Ideal.mem_span_singleton_self _)
  let U n := D.quot _ (hd n)
  have h1 : Resolves d₀ ((U 1).φ G) := by
    cases hj'
    exact hs
  let xn n := red H π n x
  have he n c z : red H π n (d d₀ (D.φ G) c z) = d d₀ ((U n).φ G) c (red H π n z) :=
    map_d _ _ (D.φ_map G (U n) (Ideal.Quotient.mkₐ _ _) (fun _ => rfl)) _ _
  have he' n : d d₀ ((U n).φ G) (!b) (xn n) = 0 :=
    (he n _ _).symm.trans ((congrArg (red H π n) hx).trans (map_zero _))
  let P n (y : H.pts (O π n)) := d d₀ ((U n).φ G) b y = xn n
  have step n (hn : 1 ≤ n) y (hy : P n y) :
      ∃ z, P (n + 1) z ∧ proj H π n.le_succ z = y := by
    let f : O π (n + 1) →ₐ[R] O π n :=
      { pi π n.le_succ with commutes' := fun _ => rfl }
    exact (U (n + 1)).square_lift G (U n) f (pi_surjective π n.le_succ)
      (by
        intro a
        obtain ⟨c, rfl⟩ := mk_surjective π _ a
        exact (D.quot_σ_mk _ (hd n) c).trans
          (congrArg f (D.quot_σ_mk _ (hd (n + 1)) c)).symm)
      (I_sq π n.le_succ (by omega)) (ker_proj H π n.le_succ)
      b _ (he' _) _ ((show _ = xn n from hy).trans (proj_red H π n.le_succ x).symm)
  obtain ⟨y, hy⟩ := h1 b _ (he' 1)
  obtain ⟨z, _, hz⟩ := red_exists H π Nat.zero_lt_one P step y hy
  exact ⟨z, red_ext H π Nat.zero_lt_one (fun i => (he _ _ _).trans (hz i))⟩

end Frame

lemma resolves_residue_coprime {k K : Type} [Field k] [Field K] [Finite k] [Finite K]
    (G : GS k) [G.IsSmooth] [G.FiniteType] (f : k →+* K)
    {n : ℕ} (hc : Nat.card K = Nat.card k ^ n)
    (ht : n.Coprime (G.neutralι.onPts k).range.index) : Resolves n (fr G f) := by
  apply resolves_of_finite _ _ (frob_period G f hc)
  intro x hx
  have hn : d n (fr G f) false x = n • x := by
    rw [tr_apply]
    simp_rw [it_fixed (hx := hx)]
    rw [sum_const, card_range]
  let H := (G.neutralι.onPts k).range
  have : ∃ y, d n (fr G f) false y = H.index • x := by
    obtain ⟨z, rfl⟩ := (G.frob_fixed_iff _ _).mp hx
    obtain ⟨t, ht⟩ := H.nsmul_index_mem z
    obtain ⟨y, hy⟩ := trace_neutral G f hc t
    let g : G.pts k →+ G.pt f := G.map f rfl
    exact ⟨y, hy.trans ((congrArg g ht).trans (g.map_nsmul H.index z))⟩
  obtain ⟨y, hy⟩ := this
  obtain ⟨a, b, hab⟩ : IsCoprime (n : ℤ) (H.index : ℤ) :=
    Nat.Coprime.isCoprime ht
  refine ⟨a • x + b • y, ?_⟩
  rw [map_add, map_zsmul, map_zsmul, hn, hy, ← natCast_zsmul, ← natCast_zsmul,
    ← mul_smul, ← mul_smul, ← add_smul, hab, one_smul]

section
open IsLocalRing

variable [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)]
  [Finite (ResidueField R)] [Finite (ResidueField S)]

variable (σ : S →ₐ[R] S)
  (hp : σ.toRingHom ^ d₀ = 1)
  (hr : ∀ x, residue S (σ x) = residue S x ^ Nat.card (ResidueField R))
  (hf : Module.finrank (ResidueField R) (ResidueField S) = d₀)
include hp hr hf

lemma exists_frame : ∃ E : Frame R S d₀, E.σ = σ := by
  let f := algebraMap (ResidueField R) (ResidueField S)
  obtain ⟨x, hx⟩ := Algebra.trace_surjective (ResidueField R) (ResidueField S) 1
  obtain ⟨w, rfl⟩ := residue_surjective x
  let c i := (σ.toRingHom ^ i) w
  have next i : σ (c i) = c (i + 1) := by unfold c; rw [pow_succ']; rfl
  have last : c d₀ = c 0 := by unfold c; rw [hp, pow_zero]
  have hc i : residue S (c i) = residue S w ^ (Nat.card (ResidueField R) ^ i) :=
    (Frame.iter_intertwine _ _ _ (fun x => by rw [qfrob_apply, ← hr]; rfl) i w).symm.trans
      (qfrob_it f i _)
  let u := ∑ i ∈ range d₀, c i
  have hu : σ u = u := by
    unfold u
    simp only [map_sum, next]
    exact add_right_cancel (b := c 0) (by rw [← sum_range_succ', sum_range_succ, last])
  have h : IsUnit u := (residue_ne_zero_iff_isUnit _).mp (by
    unfold u
    simp_rw [map_sum, hc]
    rw [← hf, ← FiniteField.algebraMap_trace_eq_sum_pow, hx, map_one]
    exact one_ne_zero)
  let v : S := ↑h.unit⁻¹
  have hv : σ v = v := h.mul_right_inj.mp (by
    have := congrArg σ (show u * v = 1 from h.mul_val_inv)
    rw [map_mul, hu, map_one] at this
    exact this.trans h.mul_val_inv.symm)
  exact ⟨⟨σ, hp, (fun i => c i * v), (fun i => by rw [map_mul, next, hv]),
    (by rw [last]), (by rw [← sum_mul]; exact h.mul_val_inv)⟩, rfl⟩

lemma resolves_points_coprime [G.IsSmooth] [G.FiniteType]
    (ht : d₀.Coprime ((G.bc (residue R)).neutralι.onPts (ResidueField R)).range.index)
    (π : S) [IsAdicComplete (Ideal.span {π}) S] (hπ : σ π = π)
    (hmax : Ideal.span {π} = maximalIdeal S) :
    Resolves d₀ (G.mapPts σ) := by
  obtain ⟨E, rfl⟩ := exists_frame σ hp hr hf
  have h : maximalIdeal S ≤ (maximalIdeal S).comap E.σ := by
    rw [← hmax]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by
      change E.σ π ∈ Ideal.span {π}; rw [hπ]; exact Ideal.mem_span_singleton_self _))
  apply E.resolves_lift G π hπ _ h hmax
  let f := algebraMap (ResidueField R) (ResidueField S)
  have e : (E.quot _ h).σ.toRingHom = qfrob f := by
    refine RingHom.ext (fun x => ?_)
    obtain ⟨y, rfl⟩ := residue_surjective x
    exact (hr y).trans (qfrob_apply f _).symm
  have ep : (E.quot _ h).φ G = fr (G.bc (residue R)) f :=
    AddMonoidHom.ext fun x => G.map_congr e x
  rw [ep]
  exact resolves_residue_coprime _ _ (by rw [← hf, ← Module.natCard_eq_pow_finrank]) ht

lemma resolves_points [G.IsSmooth] [G.FiniteType]
    (ht : Surjective ((G.bc (residue R)).neutralι.onPts (ResidueField R)))
    (π : S) [IsAdicComplete (Ideal.span {π}) S] (hπ : σ π = π)
    (hmax : Ideal.span {π} = maximalIdeal S) :
    Resolves d₀ (G.mapPts σ) := by
  refine resolves_points_coprime G σ hp hr hf ?_ π hπ hmax
  rw [AddMonoidHom.range_eq_top.mpr ht, AddSubgroup.index_top]
  exact Nat.coprime_one_right _

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Local
