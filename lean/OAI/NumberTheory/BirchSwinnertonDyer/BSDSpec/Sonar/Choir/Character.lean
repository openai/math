module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir.Gaussian
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.SS

/-!
# Positive definiteness at the representation-theoretic level

Write semisimple representation Hom ranks as a dot product of
multiplicities indexed by irreducibles. The features simultaneously
witness additivity: linear combinations in the radical give zero for
any additive statistic.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir

open Set MeasureTheory Filter
open scoped Topology

open Trace
open scoped ComplexConjugate InnerProductSpace

structure SplitStatistic {H : Type} [Group H] (t : Rho H → ℂ) : Prop where
  iso {V W} : V.Iso W → t V = t W
  prod (V W) : t (V.prod W) = t V + t W

section Multiplicities

open Classical
open scoped RepNotation

variable {H : Type} [Group H]

private theorem ss_induction {P : Rho H → Prop}
    (h0 : ∀ V, Subsingleton V.carrier → P V)
    (hi : ∀ V, V.Irred → P V)
    (hprod : ∀ V A B, V.Iso (A.prod B) → P A → P B → P V)
    (V : Rho H) (hv : V.Semisimple) : P V := by
  induction hdim : V.dim using Nat.strong_induction_on generalizing V with
  | h n ih =>
    subst n
    rcases subsingleton_or_nontrivial V with h | h
    · exact h0 V h
    by_cases hi' : V.Irred
    · exact hi V hi'
    have hp : ¬ ∀ A : Subrepresentation V.ρ, A = ⊥ ∨ A = ⊤ :=
      fun hf => hi' ((isSimpleOrder_iff _).mpr
        ⟨⟨⊥, ⊤, fun e => (bot_ne_top (α := Submodule ℂ V))
          (congrArg Subrepresentation.toSubmodule e)⟩, hf⟩)
    push Not at hp
    obtain ⟨p,hp1,hp2⟩ := hp
    let A := V.sub p
    let B := V.quotient p
    have ha := hv.sub p
    have hb := hv.quotient p
    have e : V.Iso (A.prod B) :=
      hv.iso_of_char_eq (ha.prod hb) (Rho.SES.sub p).better.char.symm
    have pos : 0 < A.dim :=
      Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr
        (fun h => hp1 (Subrepresentation.toSubmodule_injective h)))
    have lt : A.dim < V.dim :=
      Submodule.finrank_lt (fun h => hp2 (Subrepresentation.toSubmodule_injective h))
    have lt' : B.dim < V.dim := by rw [e.dim_eq, Rho.dim_prod]; omega
    exact hprod V A B e (ih _ lt A ha rfl) (ih _ lt' B hb rfl)

private abbrev Class (H : Type) [Group H] :=
  {f : H → ℂ // ∃ V : Rho H, V.Irred ∧ V.char = f}

private def atom (c : Class H) : Rho H := c.property.choose
private theorem irred (c : Class H) : (atom c).Irred := c.property.choose_spec.1
private theorem char_atom (c : Class H) : (atom c).char = c.val := c.property.choose_spec.2

private theorem expansion :
    ∀ V : Rho H, V.Semisimple → ∀ᶠ s : Finset (Class H) in atTop,
      ∀ t, SplitStatistic t → t V = ∑ c ∈ s, V.homDim (atom c) * t (atom c) := by
  apply ss_induction
  · intro V h
    have e : (V.prod V).Iso V := ⟨(0 : (V.prod V).ρ →ᵣ V.ρ).ofBijective
      ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0, Subsingleton.elim ..⟩⟩⟩
    have z (W : Rho H) : V.homDim W = 0 := by
      have hh := e.homDim_eq (.refl W)
      rw [Rho.homDim_prod_left] at hh
      omega
    refine Eventually.of_forall (fun s t ht => ?_)
    simpa [z, ht.prod] using ht.iso e
  · intro V h
    let c : Class H := ⟨V.char, V, h, rfl⟩
    have e : V.Iso (atom c) :=
      h.semisimple.iso_of_char_eq (irred c).semisimple (char_atom c).symm
    filter_upwards [eventually_finset_mem_atTop c] with s hs
    intro t ht
    rw [Finset.sum_eq_single_of_mem c hs]
    · rw [h.homDim (irred c), _root_.ite_eq_left e, Nat.cast_one, one_mul, ht.iso e]
    · intro b _ hb
      rw [h.homDim (irred b), _root_.ite_eq_right (fun f => hb (Subtype.ext
        ((char_atom b).symm.trans f.char_eq.symm))), Nat.cast_zero, zero_mul]
  · intro V A B e ha hb
    filter_upwards [ha, hb] with s sa sb
    intro t ht
    rw [ht.iso e, ht.prod, sa t ht, sb t ht]
    simp only [e.homDim_eq (.refl _), Rho.homDim_prod_left, Nat.cast_add, add_mul, Finset.sum_add_distrib]

private theorem hom_additive (W : Rho H) : SplitStatistic (fun V => (V.homDim W : ℂ)) where
  iso e := congrArg _ (e.homDim_eq (.refl _))
  prod _ _ := by simp

end Multiplicities

section Features

variable {I : Type} [Fintype I] (X : I → Voice)

/-- Factorization of the pairing through a finite-dimensional Euclidean space. -/
def HasFeatures : Prop :=
  ∃ (K : Type) (_ : Fintype K) (f : (I → ℂ) →ₗ[ℂ] EuclideanSpace ℂ K),
    ∀ a b, pairing X a b = ⟪f b, f a⟫_ℂ

theorem features_of_semisimple {H : Type} [Group H] (V : I → Rho H)
    (hv : ∀ i, (V i).Semisimple)
    (hm : ∀ i j, (V i).homDim (V j) = multiplicity (X i) (X j)) :
    HasFeatures X ∧
    ∀ a, (pairing X a a).re = 0 → ∀ t, SplitStatistic t → ∑ i, a i * t (V i) = 0 := by
  classical
  obtain ⟨s,hs⟩ := (eventually_all.mpr (fun i => expansion (V i) (hv i))).exists
  let f : (I → ℂ) →ₗ[ℂ] EuclideanSpace ℂ s :=
    { toFun := fun a => WithLp.toLp 2 (fun c => ∑ i, a i * (V i).homDim (atom c))
      map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [mul_assoc, Finset.mul_sum] }
  have form (a : I → ℂ) (t) (ht : SplitStatistic t) :
      ∑ i, a i * t (V i) = ∑ c : s, f a c * t (atom c) := by
    simp_rw [fun i => hs i t ht, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_attach]
    simp [f, Finset.sum_mul, mul_assoc]
  have pair (a b) : pairing X a b = ⟪f b, f a⟫_ℂ := by
    rw [pairing, Finset.sum_comm]
    simp_rw [← hm, mul_comm _ (conj _), mul_assoc, ← Finset.mul_sum,
      fun j => form a _ (hom_additive (V j))]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, PiLp.inner_apply]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [RCLike.inner_apply, show f b c = ∑ j, b j * (V j).homDim (atom c) from rfl,
      map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [(hv j).homDim_comm (irred c).semisimple, map_mul, map_natCast]
    ring
  refine ⟨⟨_,_,f,pair⟩, fun a ha t ht => ?_⟩
  rw [pair] at ha
  change RCLike.re ⟪_,_⟫_ℂ = _ at ha
  rw [inner_self_eq_norm_sq] at ha
  have h : f a = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp ha)
  rw [form a t ht, h]
  simp

theorem HasFeatures.positive {X : I → Voice} (hf : HasFeatures X)
    (J : Type) [Fintype J] (a : J → I → ℂ) : (G X a).PosSemidef := by
  obtain ⟨K,_,f,hf⟩ := hf
  let := InnerProductSpace.rclikeToReal ℂ (EuclideanSpace ℂ K)
  have h : G X a = (2:ℝ)⁻¹ • Matrix.gram ℝ (fun j => f (a j)) := by
    ext i j
    rw [G, Matrix.of_apply, hf, Matrix.smul_apply, smul_eq_mul, Matrix.gram_apply,
      real_inner_comm, real_inner_eq_re_inner ℂ, div_eq_inv_mul]
    rfl
  rw [h]
  exact (Matrix.posSemidef_gram ℝ _).smul (by norm_num)

end Features

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir
