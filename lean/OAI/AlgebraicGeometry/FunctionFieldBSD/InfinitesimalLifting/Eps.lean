module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Step
public import Mathlib.RingTheory.RingHom.Flat
import OAI.RingTheory.LocalAlgebra.Factorial

/-! # Epsilon division on a flat local lift -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function
open IsLocalRing

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

namespace Step

variable {B A k R S : Type} [CommRing B] [CommRing A] [Field k]
  [IsLocalRing B] [CommRing R] [CommRing S] (s : Step B A k)

lemma eps_div {f : B →+* R} {x : R} (hf : f.Flat) (hx : f s.ε * x = 0) :
    x ∈ (maximalIdeal B).map f := by
  have hy := OAI.RingTheory.LocalAlgebra.mem_map_colon_of_flat hf (I := ⊥) (x := s.ε)
    (y := x) (by rw [hx]; exact zero_mem _)
  refine Ideal.map_mono ?_ hy
  intro y hy u
  apply s.ne
  exact u.mul_right_eq_zero.mp (Submodule.mem_colon_singleton.mp hy)

lemma eps_div_quot (f : B →+* R) (I : Ideal R)
    (flat : ((Ideal.Quotient.mk I).comp f).Flat)
    (x : R) (hx : x * f s.ε ∈ I) : x ∈ (maximalIdeal B).map f ⊔ I := by
  have e := Ideal.comap_map_of_surjective' (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective ((maximalIdeal B).map f)
  rw [Ideal.mk_ker, Ideal.map_map] at e
  rw [← e, Ideal.mem_comap]
  apply eps_div s flat
  rw [RingHom.comp_apply, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, mul_comm]
  exact hx

lemma eps_ann (f : B →+* R) {I : Ideal R} {x : R}
    (hx : x ∈ (maximalIdeal B).map f ⊔ I) :
    x * f s.ε ∈ I := by
  apply Submodule.mem_colon_singleton.mp
  refine (show (maximalIdeal B).map f ⊔ I ≤ I.colon {f s.ε} from ?_) hx
  refine sup_le (Ideal.map_le_iff_le_comap.mpr (fun x h => ?_)) ?_
  · rw [Ideal.mem_comap, Submodule.mem_colon_singleton, smul_eq_mul, ← map_mul,
      s.socle x h, map_zero]
    exact zero_mem _
  · exact fun x h => Submodule.mem_colon_singleton.mpr (I.mul_mem_right _ h)

lemma split (I : Ideal R) (e a : R) (ha : a ∈ I ⊔ Ideal.span {e}) :
    ∃ x, a - x * e ∈ I := by
  obtain ⟨y, hy, z, hz, eq⟩ := Submodule.mem_sup.mp ha
  obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  exact ⟨x, by rw [← eq, add_sub_cancel_right]; exact hy⟩

lemma functional (f : B →+* R) (I J : Ideal R)
    (gen : J = I ⊔ Ideal.span {f s.ε}) (he : f s.ε ∈ J)
    (flat : ((Ideal.Quotient.mk I).comp f).Flat)
    (g : R →+* S) (ker : (maximalIdeal B).map f ⊔ I ≤ RingHom.ker g) :
    ∃ w : J →ₛₗ[g] S, w ⟨_,he⟩ = 1 := by
  choose x hx using fun a : J => split I (f s.ε) a (gen.le a.2)
  have eq (a : J) (y) (hy : (a : R) - y * f s.ε ∈ I) : g (x a) = g y := by
    rw [← sub_eq_zero, ← map_sub]
    apply ker
    apply s.eps_div_quot f I flat
    convert sub_mem hy (hx a) using 1
    ring
  refine ⟨⟨⟨fun a => g (x a), ?_⟩, ?_⟩, (eq _ 1 (by simp)).trans (map_one g)⟩
  · intro a b
    rw [← map_add]
    apply eq
    rw [Submodule.coe_add, add_mul, add_sub_add_comm]
    exact add_mem (hx a) (hx b)
  · intro r a
    change g _ = g r * g (x a)
    rw [← map_mul]
    apply eq
    rw [Submodule.coe_smul_of_tower, smul_eq_mul, mul_assoc, ← mul_sub]
    exact I.mul_mem_left r (hx a)

lemma mem_of_zero (f : B →+* R) (I J : Ideal R)
    (gen : J = I ⊔ Ideal.span {f s.ε}) (he : f s.ε ∈ J)
    (g : R →+* S) (ker : RingHom.ker g ≤ (maximalIdeal B).map f ⊔ I)
    (w : J →ₛₗ[g] S) (we : w ⟨_,he⟩ = 1)
    (zero : ∀ a : J, (a : R) ∈ I → w a = 0) (a : J) (h : w a = 0) :
    (a : R) ∈ I := by
  obtain ⟨x,hx⟩ := split I (f s.ε) a (gen.le a.2)
  have h0 := zero (a - x • ⟨_,he⟩) hx
  rw [map_sub, w.map_smulₛₗ, we, smul_eq_mul, mul_one, h, sub_eq_zero] at h0
  have gx : x ∈ RingHom.ker g := h0.symm
  rw [← sub_add_cancel (a : R) (x * f s.ε)]
  exact add_mem hx (s.eps_ann f (ker gx))

end Step

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
