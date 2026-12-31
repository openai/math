module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Mist.FogRead
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.Topology.Algebra.UniformRing

/-!
# Embedding a Fog

We construct the isometry first on a dense subset via its graph:
paired values of perfected fractions.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open BLine Study Filter Set Topology

namespace Mist

open Polynomial

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]
variable (d : Disk K)
variable {L : Type} [NormedField L]

section
variable [Algebra K L] (t : L)

private def fractions : Subalgebra K (Fog d × L) where
  carrier := {x | ∃ p q : K[X], aeval (eta d) q ≠ 0 ∧
    x.1 * aeval (eta d) q = aeval (eta d) p ∧ x.2 * aeval t q = aeval t p}
  algebraMap_mem' c := ⟨C c, 1, by simp, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨p,q,nq,e,e'⟩ ⟨r,s,ns,h,h'⟩
    refine ⟨p*s+r*q,q*s,by rw [map_mul]; exact mul_ne_zero nq ns, ?_, ?_⟩
    · rw [map_add, map_mul, map_mul, map_mul, ← e, ← h, Prod.fst_add,
        add_mul, mul_assoc, mul_assoc, mul_comm _ (aeval _ q)]
    · rw [map_add, map_mul, map_mul, map_mul, ← e', ← h', Prod.snd_add,
        add_mul, mul_assoc, mul_assoc, mul_comm _ (aeval _ q)]
  mul_mem' := by
    rintro x y ⟨p,q,nq,e,e'⟩ ⟨r,s,ns,h,h'⟩
    refine ⟨p*r,q*s,by rw [map_mul]; exact mul_ne_zero nq ns, ?_, ?_⟩
    · rw [map_mul, map_mul, ← e, ← h, Prod.fst_mul]
      exact mul_mul_mul_comm ..
    · rw [map_mul, map_mul, ← e', ← h', Prod.snd_mul]
      exact mul_mul_mul_comm ..

private def graph : Subalgebra K (Fog d × L) :=
  haveI := expChar_of_injective_ringHom (algebraMap K (Fog d × L)).injective (ringExpChar K)
  (Subalgebra.perfectClosure (fractions d t) _ (ringExpChar K)).restrictScalars K

private lemma graph_mem (x : Fog d × L) :
    x ∈ graph d t ↔ ∃ n : ℕ, x ^ (ringExpChar K ^ n) ∈ fractions d t :=
  exists_congr fun _ ↦ ⟨fun ⟨y,e⟩ ↦ e ▸ y.property, fun h ↦ ⟨⟨_,h⟩,rfl⟩⟩

private lemma graph_eta : (eta d, t) ∈ graph d t :=
  (graph_mem d t _).mpr ⟨0, by
    rw [pow_zero, pow_one]
    exact ⟨X,1,by simp,by simp,by simp⟩⟩

private lemma norm_aeval
    (hi : ∀ a : K, ‖algebraMap K L a‖ = ‖a‖)
    (ht : ∀ a : K, ‖t - algebraMap K L a‖ = d.g a)
    (p : K[X]) :
    ‖aeval t p‖ = ‖aeval (eta d) p‖ := by
  have h := IsAlgClosed.splits p
  unfold Splits at h
  induction h using Submonoid.closure_induction with
  | one => simp
  | mul _ _ _ _ i j => rw [map_mul, map_mul, norm_mul, norm_mul, i, j]
  | mem _ hp =>
    rcases hp with (⟨a,rfl⟩|⟨a,rfl⟩)
    · rw [aeval_C, aeval_C, hi, norm_embed]
    · simpa using (ht (-a)).trans (eta_norm d (-a)).symm

variable (he : ∀ p : K[X], ‖aeval t p‖ = ‖aeval (eta d) p‖)
include he

private lemma graph_norm (x : Fog d × L) (hx : x ∈ graph d t) :
    ‖x.2‖ = ‖x.1‖ := by
  obtain ⟨n,p,q,nq,e,e'⟩ := (graph_mem d t x).mp hx
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (expChar_pow_pos K (ringExpChar K) n).ne').mp
  apply mul_right_cancel₀ (norm_ne_zero_iff.mpr nq)
  change x.1 ^ (ringExpChar K ^ n) * _ = _ at e
  change x.2 ^ (ringExpChar K ^ n) * _ = _ at e'
  rw [← norm_pow, ← norm_pow, ← norm_mul (x.1 ^ _), e, ← he p, ← he q, ← norm_mul, e']

private lemma graph_dense [IsAlgClosed L] :
    DenseRange (fun x : graph d t ↦ x.val.1) := by
  intro x
  obtain ⟨f,rfl⟩ := see_surj d x
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n,p,q,r⟩ := near_exists d f _ (half_pos hε)
  obtain ⟨nq,y,e,le⟩ := see_reads d f _ _ _ _ r
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq
    (aeval t p / aeval t q) (expChar_pow_pos K (ringExpChar K) n)
  refine ⟨y, ⟨⟨(y,z), (graph_mem d t _).mpr ⟨n,p,q,nq,e, ?_⟩⟩, rfl⟩, le.trans_lt (half_lt_self hε)⟩
  have : aeval t q ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; exact norm_ne_zero_iff.mpr nq)
  exact (eq_div_iff this).mp hz

end

theorem fog_universal [CompleteSpace L] [IsAlgClosed L]
    (i : K →+* L) (hi : ∀ a, ‖i a‖ = ‖a‖)
    (t : L) (ht : ∀ a, ‖t - i a‖ = d.g a) :
    ∃ j : Fog d →+* L, (∀ x, ‖j x‖ = ‖x‖) ∧
      j.comp (algebraMap K _) = i ∧ j (eta d) = t := by
  let := i.toAlgebra
  have he := norm_aeval d t hi ht
  let f := (RingHom.fst ..).comp (graph d t).val.toRingHom
  let g := (RingHom.snd ..).comp (graph d t).val.toRingHom
  have hf : IsUniformInducing f := by
    refine (AddMonoidHomClass.isometry_of_norm f fun x ↦ ?_).isUniformInducing
    change ‖x.val.1‖ = max ‖x.val.1‖ ‖x.val.2‖
    rw [graph_norm d t he _ x.property, max_self]
  have hd : DenseRange f := graph_dense d t he
  have hg : UniformContinuous g := uniformContinuous_snd.comp uniformContinuous_subtype_val
  let j := IsDenseInducing.extendRingHom hf hd hg
  have hj : Continuous j := (uniformContinuous_uniformly_extend hf hd hg).continuous
  have e (x) : j (f x) = g x := (hf.isDenseInducing hd).extend_eq hg.continuous x
  refine ⟨j, fun x ↦ hd.induction_on x (isClosed_eq hj.norm continuous_norm) ?_,
    RingHom.ext (fun a ↦ e (algebraMap K _ a)), e ⟨_,graph_eta d t⟩⟩
  intro a
  rw [e]
  exact graph_norm d t he _ a.property
