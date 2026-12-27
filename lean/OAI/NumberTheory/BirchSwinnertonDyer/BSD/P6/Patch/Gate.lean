module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Models
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.ThinLocal

/-!
# Local marking costs

Suppose a set of stationary marks satisfies the following tests for the dual
action at a given specialization.

* At every inertia element the action minus 1 is square-zero.
* On the tame relation the matrix coefficient of the inertia value of a
  cocycle is nonsingular.

Then adding these marks for the dual problem (equivalently removing for
the primal) supplies a factor of the full Frobenius determinant per mark
in the volume ideal locally at this specialization.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Nat (Primes)
open Filter Function

variable {R A k : Type} [CommRing R] [CommRing A] [Field k]
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Type} [AddCommGroup M] {p : Primes}

def Trigger (p : Primes) (σ : RepMat G ι k) (r : Tape) : Prop :=
  ∃ q : Primes, q ≠ p ∧ r = tape q ∧ ∀ t, Inertia r t →
    (σ t - 1) ^ 2 = 0 ∧
    (σ (frob r) - ∑ i ∈ Finset.range q.val, σ t ^ i).det ≠ 0

private theorem law_pow [Module R M] {σ : RepMat G ι R} {z : G → ι → M}
    (h : Law σ z) (t : G) (n : ℕ) :
    z (t ^ n) = act (∑ i ∈ Finset.range n, σ t ^ i) (z t) := by
  induction n with
  | zero => simp [h.one]
  | succ n ih => rw [pow_succ, h, ih, map_pow, Finset.sum_range_succ, add_act]

private theorem nil_pow {B : Type} [Ring B] {x : B}
    (h : (x - 1) ^ 2 = 0) (n : ℕ) : x ^ n = 1 + (n : B) * (x - 1) := by
  have he : (x - 1) * x = x - 1 := by rwa [sq, mul_sub, mul_one, sub_eq_zero] at h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, add_mul, one_mul, one_mul, mul_assoc, he]
    abel

open IsLocalRing

variable [TopologicalSpace R] [Tight R] [Algebra ℤ_[p] R]
variable {π : R →+* k} {σ : RepMat G ι R}

/-- From unipotence at the center, p-power order after reduction at the closed point. -/
private theorem residual {t : G} (hu : (pushM π σ t - 1) ^ 2 = 0) :
    pushM (residue R) σ (t ^ p.val) = 1 := by
  have h : π.mapMatrix ((σ t - 1) ^ 2) = 0 := by
    rw [map_pow, map_sub, map_one]; exact hu
  have h' : (residue R).mapMatrix ((σ t - 1) ^ 2) = 0 := by
    ext i j
    exact (residue_eq_zero_iff _).mpr fun unit =>
      (unit.map π).ne_zero (congrFun (congrFun h i) j)
  rw [map_pow, map_sub, map_one] at h'
  rw [map_pow]
  change (pushM (residue R) σ t - 1) ^ 2 = 0 at h'
  rw [nil_pow h']
  let f := (algebraMap (ResidueField R) (Matrix ι ι (ResidueField R)))
  rw [← map_natCast f, ← map_natCast (residue R),
    (residue_eq_zero_iff _).mpr (Tight.prime_mem R p.val), map_zero, zero_mul, add_zero]

private theorem tame [Module R M] {z : G → ι → M} (hz : Trail σ z)
    (h : Light σ) {q : Primes} (hq : q ≠ p)
    (hu : ∀ t, Inertia (tape q) t → (pushM π σ t - 1) ^ 2 = 0)
    {t : G} (ht : Inertia (tape q) t) :
    z (frob (tape q) * t) = z (t ^ q.val * frob (tape q)) := by
  apply hz.eq_of_test
  intro N _ _ _ x hx _
  apply hx.law.eq_of_affine_eq
  obtain ⟨r, hr, hc⟩ := (hx.smallThin_affine h.thin).exists_hom
  have hp := (hr.inertia_iff (tape q) (fun u => ∃ a : ℕ, u ^ (p.val ^ a) = 1)).mp (by
    obtain ⟨b, hb⟩ := hx.law.affine_p_power p
    intro g hg
    refine ⟨1 + b, ?_⟩
    rw [pow_add, pow_one, pow_mul, ← map_pow]
    exact hb _ (residual (hu g hg)))
  obtain ⟨n, hn, ht', e, e'⟩ :=
    (hp.and (ht.and ((hr (frob (tape q) * t)).and (hr (t ^ q.val * frob (tape q)))))).exists
  rw [← e, ← e']
  exact Brand.rotor_frob p q hq (r n) (hc n) hn (f := _) (by simp [frob]) ht'

variable [Module A M] {f : R →+* A}

private theorem Trigger.zero {r : Tape} (h : Trigger p (pushM π σ) r) (hl : Light σ)
    (hf : ∀ x, π x ≠ 0 → IsUnit (f x)) {z : G → ι → M} :
    letI := Module.compHom M f
    Trail σ z → z (frob r)⁻¹ = 0 → ∀ g, DecAt r g → z g = 0 := by
  let := Module.compHom M f
  intro hz he
  have eq := hz.law.mul_inv (frob r)
  rw [he, act_zero, add_zero] at eq
  refine hz.of_inertia_frob hl (Frob.frob r) ?_ eq
  obtain ⟨q, hq, rfl, hu⟩ := h
  intro t ht
  let F := frob (tape q)
  let D := σ F - ∑ i ∈ Finset.range q.val, σ t ^ i
  have rel := tame hz hl hq (fun g hg => (hu g hg).1) ht
  rw [hz.law, hz.law, eq, zero_add, act_zero, add_zero, law_pow hz.law] at rel
  have ker : act D (z t) = 0 := by
    unfold D
    rw [sub_act, sub_eq_zero]; exact rel
  have unit : IsUnit (f.mapMatrix D) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
    apply hf
    unfold D
    rw [RingHom.map_det, map_sub, map_sum]
    simp_rw [map_pow]
    exact (hu t ht).2
  change act (f.mapMatrix D) (z t) = 0 at ker
  obtain ⟨u, eu⟩ := unit
  rw [← one_act (z t) (R := A), ← u.inv_mul, mul_act, eu, ker, act_zero]

theorem Trigger.spur {r : Tape} (h : Trigger p (pushM π σ) r) (hl : Light σ)
    (hf : ∀ x, π x ≠ 0 → IsUnit (f x)) {z : G → ι → M} {v : ι → M} :
    letI := Module.compHom M f
    Trail σ z → z (frob r)⁻¹ = post σ v (frob r)⁻¹ → Spur σ z r v := by
  let := Module.compHom M f
  intro hz he g hg
  exact sub_eq_zero.mp (h.zero hl hf (hz.sub (hl.post v)) (sub_eq_zero.mpr he) g hg)

variable {S B : Finset Tape}

/-- The local addenda, in the style of [the models on tours](Models.lean) but over a
localization, and even for marks which are ramified. -/
private theorem add_marks (hl : Light σ)
    (hf : ∀ x, π x ≠ 0 → IsUnit (f x))
    {L J : Finset Tape} (eb : L ⊆ J)
    (hb : ∀ r ∈ J \ L, Trigger p (pushM π σ) r)
    {E : Screen R (Marks L ι)} {E' : Screen R (Marks J ι)}
    (d : E.Realizes (markQ p S σ L)) (d' : E'.Realizes (markQ p S σ J)) :
    E'.fitt.map f ≤ E.fitt.map f *
      Ideal.span {∏ q ∈ J \ L, f (1 - σ (frob q)⁻¹).det} := by
  let C := J \ L
  let N := Matrix.blockDiagonal (fun q : C => f.mapMatrix (σ (frob q)⁻¹ - 1))
  let w : ι × C → Marks L ι := fun (i, q) => .inl ((frob q)⁻¹, i)
  rw [← Screen.fitt_map, ← Screen.fitt_map]
  refine le_trans (b := ((E.map f).addendum w N).fitt) ?_ ?_
  · let old (q : L) : J := ⟨q, eb q.2⟩
    let extra (q : C) : J := ⟨q, (Finset.mem_sdiff.mp q.2).1⟩
    apply Screen.fitt_le_of_project _ _
      (Sum.elim (Sum.map id (Prod.map old id)) (fun (i, q) => .inr (extra q, i)))
    intro M _ _ z hz
    let := Module.compHom M f
    obtain ⟨hby, he⟩ := ((E.map f).accepts_addendum ..).mp hz
    let y := z ∘ Sum.inl
    obtain ⟨hn, ht⟩ := (d y).mp hby
    let v (q : C) (i) := z (.inr (i, q))
    have seek (q : C) : Spur σ (path y) q (v q) := by
      apply (hb q q.2).spur hl hf hn.toTrail
      refine funext fun i => (congrFun he.symm (i, q)).trans ?_
      rw [act_block, map_sub, map_one, sub_act, one_act]
      rfl
    let u (q : J) := if t : q.val ∈ L then token y ⟨q, t⟩ else
      v ⟨q, Finset.mem_sdiff.mpr ⟨q.2, t⟩⟩
    refine ⟨marks (path y) u, (d' _).mpr ⟨hn, fun q => ?_⟩, ?_⟩
    · rw [path_marks, token_marks]; unfold u
      split
      · rename_i hq; exact ht ⟨q, hq⟩
      · rename_i hq; exact seek ⟨q, Finset.mem_sdiff.mpr ⟨q.2, hq⟩⟩
    · apply funext
      rintro ((_ | ⟨q, i⟩) | ⟨i, q⟩)
      · rfl
      · change u (old q) i = _
        unfold u; rw [_root_.dite_eq_left (show (old q).val ∈ L from q.2)]; rfl
      · change u (extra q) i = _
        unfold u; rw [_root_.dite_eq_right (show (extra q).val ∉ L from (Finset.mem_sdiff.mp q.2).2)]
  · rw [Screen.fitt_addendum]
    refine mul_le_mul_right (Ideal.span_singleton_le_span_singleton.mpr ?_) _
    rw [Matrix.det_blockDiagonal, ← Finset.prod_attach]
    refine Finset.prod_dvd_prod_of_dvd _ _ (fun q _ => ?_)
    rw [← RingHom.map_det, ← neg_sub 1, Matrix.det_neg, map_mul]
    exact dvd_mul_left ..

variable {ρ : RepMat G ι R} {D : Screen R (G × ι)}
  {E : Screen R (Marks B ι)}

/-- The volume of the unmarked screen is bounded by that of the
marked screen times the full determinants, locally at π. -/
theorem Marked.surcharge (e : Marked S ρ B E) (h : Tour p S ρ)
    (b : Qualified p S B) (d : Flat S ρ D)
    (ht : ∀ r ∈ B, Trigger p (pushM π (twin p ρ)) r)
    (hf : ∀ x, π x ≠ 0 → IsUnit (f x)) :
    D.volume.map f ≤ E.volume.map f *
      Ideal.span {∏ q ∈ B, f (1 - twin p ρ (frob q)⁻¹).det} := by
  obtain ⟨X, dx, vx⟩ := e.dual h b
  obtain ⟨Y, dy, vy⟩ := d.dual h
  have sub : opposite p S B ⊆ opposite p S ∅ := by
    intro q hq
    rw [mem_opposite] at hq ⊢
    exact ⟨hq.1, hq.2.1, Finset.notMem_empty _⟩
  have diff : opposite p S ∅ \ opposite p S B = B := by
    ext q
    rw [Finset.mem_sdiff, mem_opposite, mem_opposite]
    constructor
    · rintro ⟨⟨hs, hn, -⟩, h⟩
      by_contra he; exact h ⟨hs, hn, he⟩
    · exact fun hb => ⟨⟨b.sub hb, ne_of_mem_of_not_mem hb b.notMem, Finset.notMem_empty _⟩,
        fun he => he.2.2 hb⟩
  have fee := add_marks h.twin.light hf sub (by rwa [diff]) dx dy
  rwa [vx, vy, diff] at fee

/-- The surcharge detects minimal dimension if a suitable product
of Euler factors is already in the volume locally. -/
theorem Marked.low [IsDomain R] (e : Marked S ρ B E) (h : Tour p S ρ)
    (b : Qualified p S B) (d : Flat S ρ D) {c r : R}
    (hc : c ≠ 0) (hr : π r ≠ 0) (hpay : r * c ∈ D.volume)
    (ht : ∀ q ∈ B, Trigger p (pushM π (twin p ρ)) q)
    (hcost : ∀ (A : Type) [CommRing A] (f : R →+* A),
      (∀ x, π x ≠ 0 → IsUnit (f x)) → f c ∣ ∏ q ∈ B, f (1 - twin p ρ (frob q)⁻¹).det) :
    (E.map π).dim = Fintype.card ι := by
  have := RingHom.ker_isPrime π
  let A := Localization.AtPrime (RingHom.ker π)
  let f := algebraMap R A
  have hf x (hx : π x ≠ 0) : IsUnit (f x) :=
    IsLocalization.map_units A (⟨x, hx⟩ : (RingHom.ker π).primeCompl)
  have ne : f c ≠ 0 :=
    (map_ne_zero_iff _ (IsLocalization.injective A
      (RingHom.ker π).primeCompl_le_nonZeroDivisors)).mpr hc
  have he := e.surcharge h b d ht hf (Ideal.mem_map_of_mem f hpay)
  obtain ⟨z, hz⟩ := hcost A f hf
  rw [map_mul, hz, mul_comm (f c) z, Ideal.mem_mul_span_singleton] at he
  obtain ⟨x, hx, eq⟩ := he
  have vol : E.volume.map f = ⊤ := by
    apply Ideal.eq_top_of_isUnit_mem _ _ (hf r hr)
    rw [← mul_assoc] at eq
    rw [← mul_right_cancel₀ ne eq]
    exact Ideal.mul_mem_right _ _ hx
  rw [← Screen.volume_dim _ (e.size.map π), Screen.volume_map]
  rw [← IsLocalization.lift_comp (S := A) (g := π)
    (fun x : (RingHom.ker π).primeCompl => isUnit_iff_ne_zero.mpr x.2)]
  rw [← Ideal.map_map, vol, Ideal.map_top]

/-! ## A two-dimensional criterion -/

section
open Matrix Polynomial

variable (card : Fintype.card ι = 2) {v : ι → k} (hv : v ≠ 0)
include card hv


private theorem det_eigen {D : Matrix ι ι k} {a : k} (h : act D v = a • v) :
    D.det = a * (D.trace - a) := by
  have e : (D.charpoly).eval a = 0 := by
    rw [eval_charpoly]
    by_contra ne
    exact hv (Matrix.eq_zero_of_mulVec_eq_zero ne (by
      rw [← act_eq, sub_act, scalar_act, h, sub_self]))
  rw [D.charpoly_of_card_eq_two card, eval_add, eval_sub, eval_pow, eval_mul, eval_X,
    eval_C, eval_C] at e
  linear_combination e

private theorem trace_fixed {D : Matrix ι ι k} (h : act D v = v) :
    D.trace = 1 + D.det := by
  rw [det_eigen card hv (a := 1) (by simpa)]
  ring

private theorem sq_fixed {D : Matrix ι ι k} (h : act D v = v) (hd : D.det = 1) :
    (D - 1)^2 = 0 := by
  have ch : D.charpoly = (X - 1)^2 := by
    rw [D.charpoly_of_card_eq_two card, trace_fixed card hv h, hd, map_add, map_one]
    ring
  simpa only [ch, map_pow, map_sub, aeval_X, map_one] using D.aeval_self_charpoly

private theorem comb {F T : Matrix ι ι k} (hF : act F v = v) (hT : act T v = v)
    (hd : T.det = 1) (n : ℕ) :
    (F - ∑ i ∈ Finset.range n, T^i).det = (1 - n) * (F.det - n) := by
  have hp (i : ℕ) : act (T ^ i) v = v := by
    induction i with
    | zero => rw [pow_zero, one_act]
    | succ i ih => rw [pow_succ, mul_act, hT, ih]
  rw [det_eigen card hv (a := 1 - n)]
  · rw [trace_sub, trace_fixed card hv hF, trace_sum]
    simp_rw [trace_fixed card hv (hp _), det_pow, hd, one_pow,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  · rw [sub_act, hF, act_eq, sum_mulVec]
    simp_rw [← act_eq, hp]
    rw [Finset.sum_const, Finset.card_range, sub_smul, one_smul, Nat.cast_smul_eq_nsmul]

/-- If the specialized dual action fixes a line pointwise,
the trigger tests follow from determinant conditions. -/
theorem trigger_fixed [CharZero k] {δ : RepMat G ι k} {q : Primes} (hq : q ≠ p)
    (hi : ∀ t, Inertia (tape q) t → act (δ t) v = v ∧ (δ t).det = 1)
    (hf : act (δ (frob (tape q))⁻¹) v = v)
    (hd : (δ (frob (tape q))).det ≠ q.val) :
    Trigger p δ (tape q) := by
  have he : act (δ (frob (tape q))) v = v := by
    nth_rw 1 [← hf]; rw [← mul_act, ← map_mul, mul_inv_cancel, map_one, one_act]
  refine ⟨q, hq, rfl, fun t ht => ?_⟩
  obtain ⟨ht, htd⟩ := hi t ht
  refine ⟨sq_fixed card hv ht htd, ?_⟩
  rw [comb card hv he ht htd]
  exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast q.prop.ne_one.symm)) (sub_ne_zero.mpr hd)

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
