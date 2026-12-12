module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Trace.Criterion
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Trace.Local
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Trace.Matrix
import Mathlib.Tactic.NoncommRing

/-!
# Infinitesimal trace rigidity

On small neighborhoods, the trace condition tests a bilinear pairing
and yields interpolation by an inner derivation. Then extend using
connectedness and powers.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.Trace

open Filter _root_.Topology Matrix Set

section
variable {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  {n : Type*} [DecidableEq n] [Fintype n] (r : A →* Matrix n n ℂ)

lemma local_inner
    (span : ∀ {x : A} {s : Set A}, s ∈ 𝓝 x → Submodule.span ℂ (r '' s) = ⊤)
    (C : A → Matrix n n ℂ)
    (mul : ∀ g h, C (g*h) = C g * r h + r g * C h)
    (tr : ∃ x : A, ∀ᶠ g in 𝓝 x, trace (C g) = 0) :
    ∃ X : Matrix n n ℂ, ∀ᶠ g in 𝓝 (1 : A), C g = X * r g - r g * X := by
  obtain ⟨x,hx⟩ := tr
  rw [← mul_one x] at hx
  obtain ⟨s,hs,t,ht,hst⟩ := mem_nhds_prod_iff.mp <|
    (continuous_fst.mul continuous_snd).continuousAt (x := (x,1)) hx
  obtain ⟨D,hD⟩ := interp s t r (-C) C r (span hs) (by
    intro g hg h hh
    have e : trace (C (g*h)) = 0 := hst (a := (g,h)) ⟨hg,hh⟩
    rw [mul, trace_add] at e
    rw [Pi.neg_apply, neg_mul, trace_neg]
    exact eq_neg_of_add_eq_zero_right e)
  obtain ⟨X,hX⟩ := deriv_inner D
  refine ⟨X, ?_⟩
  filter_upwards [eventually_eventually_nhds.mpr ht] with g hg
  rw [← hD g hg.self_of_nhds]
  apply hX
  let lhs := D.comp (LinearMap.mulLeft ℂ (r g))
  let rhs := LinearMap.mulLeft ℂ (D (r g)) + (LinearMap.mulLeft ℂ (r g)).comp D
  have : lhs = rhs := by
    have near : {h | h ∈ t ∧ g*h ∈ t} ∈ 𝓝 (1 : A) :=
      inter_mem ht ((continuous_const.mul continuous_id).continuousAt
        (by simpa using (show t ∈ 𝓝 g from hg)))
    refine LinearMap.ext_on (span near) ?_
    rintro _ ⟨h, ⟨hh,hgh⟩, rfl⟩
    change D (r g * r h) = D (r g) * r h + r g * D (r h)
    rw [← map_mul, hD _ hgh, hD _ hg.self_of_nhds, hD _ hh, mul]
  exact DFunLike.congr_fun this

lemma vanish_of_pow
    (span : ∀ {s : Set A}, s ∈ 𝓝 (1 : A) → Submodule.span ℂ (r '' s) = ⊤)
    (C : A → Matrix n n ℂ)
    (mul : ∀ g h, C (g*h) = C g * r h + r g * C h)
    (near : ∀ᶠ g in 𝓝 (1 : A), C g = 0)
    (g : A) (k : ℕ) (hk : k ≠ 0) (pow : C (g^k) = 0) : C g = 0 := by
  have comm : C g * r g = r g * C g := by
    let lhs := LinearMap.mulLeft ℂ (C g)
    let rhs := (LinearMap.mulRight ℂ (C g)).comp ((LinearMap.mulRight ℂ (r g⁻¹)).comp
      (LinearMap.mulLeft ℂ (r g)))
    have nh : ∀ᶠ h in 𝓝 (1 : A), C (g*h*g⁻¹) = 0 :=
      (show Tendsto (fun h => g*h*g⁻¹) (𝓝 1) (𝓝 1) by
        have : Continuous (fun h => g*h*g⁻¹) := by fun_prop
        simpa [ContinuousAt] using this.continuousAt (x := 1)).eventually near
    have eq : lhs = rhs := by
      refine LinearMap.ext_on (span (near.and nh)) ?_
      rintro _ ⟨h, ⟨hh,hgh⟩, rfl⟩
      change C g * r h = r g * r h * r g⁻¹ * C g
      have e : C (g*h) = C (g*h*g⁻¹ * g) := by rw [inv_mul_cancel_right]
      rwa [mul, hh, mul_zero, add_zero, mul, hgh, zero_mul, zero_add,
        map_mul, map_mul] at e
    have e : C g * r g = r g * r g * r g⁻¹ * C g := DFunLike.congr_fun eq _
    rwa [← map_mul, ← map_mul, mul_inv_cancel_right] at e
  have formula (m : ℕ) : C (g^m) * r g = m • (C g * r (g^m)) := by
    induction m with
    | zero => simp [near.self_of_nhds]
    | succ m ih =>
      rw [pow_succ', mul, add_mul, mul_assoc (r g), ih, mul_smul_comm,
        ← mul_assoc (r g), ← comm, mul_assoc, mul_assoc,
        ← map_mul, ← map_mul, ← pow_succ', ← pow_succ, succ_nsmul', add_comm]
  have e := (formula k).symm
  rw [pow, zero_mul, ← Nat.cast_smul_eq_nsmul ℂ] at e
  have e := (smul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr hk)
  rw [← mul_one (C g), ← map_one r, ← mul_inv_cancel (g^k), map_mul, ← mul_assoc, e, zero_mul]

end

public theorem rigid : TraceRigid := by
  intro G _ _ _ H E n _ _ r B h1 hc hd powers cont span add tr
  let p := r.comp H.subtype
  have full {x : H} {s : Set H} (hs : s ∈ 𝓝 x) : Submodule.span ℂ (p '' s) = ⊤ :=
    span_nhds h1 hc hd r cont span hs
  let C (g : H) := B g * p g
  have mul (g h) : C (g*h) = C g * p h + p g * C h := by
    have e : B (g*h) = B g + p g * B h * p g⁻¹ := add g h
    unfold C
    rw [e, add_mul, mul_assoc (p g * B h), ← map_mul, inv_mul_cancel_left,
      map_mul, mul_assoc, mul_assoc]
  obtain ⟨X,hX⟩ := local_inner p full C mul tr
  let D (g : H) := C g - (X * p g - p g * X)
  have mul' (g h) : D (g*h) = D g * p h + p g * D h := by
    unfold D
    rw [mul, map_mul]
    noncomm_ring
  have near : ∀ᶠ g in 𝓝 (1 : H), D g = 0 := hX.mono fun _ => sub_eq_zero.mpr
  refine ⟨X, fun g => ?_⟩
  obtain ⟨k,hk,hg⟩ := powers _ g.property
  have vanish : D (g^k) = 0 :=
    (propagate h1 hc hd (fun h => D h = 0) near.self_of_nhds (near.mono fun a ha b hb =>
      show D (b*a) = 0 by rw [mul', ha, hb, zero_mul, mul_zero, add_zero])).2 _ hg
  have e : B g * p g = X * p g - p g * X :=
    sub_eq_zero.mp (vanish_of_pow p full D mul' near g k hk.ne' vanish)
  calc
    B g = B g * p g * p g⁻¹ := by rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    _ = _ := by
      rw [e, sub_mul, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
      rfl

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.Trace
