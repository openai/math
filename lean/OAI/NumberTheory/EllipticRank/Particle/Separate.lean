module
public import OAI.NumberTheory.EllipticRank.Particle.Ledger
public import OAI.NumberTheory.EllipticRank.Particle.Basic
import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open Finset
open scoped Classical

namespace Desk

variable {X : Type} {D : Desk X} {L : Ledger X}

open OAI.NumberTheory.RankCircuits.NSA

private theorem orthant {I : Type} [Fintype I] (s : Set (I → ℝ))
    (ns : s.Nonempty) (cs : Convex ℝ s) (ks : IsCompact s)
    (h : ∀ f ∈ s, ¬ ∀ i, f i ≤ 0) :
    ∃ p : FProb I, ∀ f ∈ s, 0 < p.eval f := by
  have d : Disjoint (Set.Iic 0) s := Set.disjoint_left.mpr fun _ hf g => h _ g hf
  obtain ⟨φ,u,v,hu,lt,hv⟩ :=
    geometric_hahn_banach_closed_compact (convex_Iic _) isClosed_Iic cs ks d
  have pu : 0 < u := by simpa using hu 0 (by simp)
  have pos (f) (hf : f ∈ s) := pu.trans (lt.trans (hv _ hf))
  have mono {f g : I → ℝ} (le : ∀ i, f i ≤ g i) : φ f ≤ φ g := by
    by_contra! h
    have p : 0 < φ (f - g) := by rw [map_sub]; linarith
    have := hu ((u/φ (f-g)) • (f-g)) (fun i =>
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (le i)))
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ p.ne'] at this
    exact lt_irrefl _ this

  let μ : FMeasure I :=
    ⟨φ, φ.map_add, fun a f => map_smul φ a f, mono,
      univ,fun _ _ h => congrArg φ (funext fun i => h i (mem_univ _))⟩
  have mass : 0 < μ.mass := by
    apply μ.supp_nonempty_iff.mp
    by_contra! e
    obtain ⟨f,hf⟩ := ns
    have h : 0 < μ.eval f := pos _ hf
    simp [μ.eval_eq,e] at h
  exact ⟨μ.normalize mass,fun f hf => by rw [μ.eval_normalize]; exact div_pos (pos _ hf) mass⟩

variable {I : Type}

theorem separate [Fintype I] (p : Point X →ₗ[ℝ] (I → ℝ)) (cp : Continuous p)
    {n} (v : D.Viable L n) (h : D.Ded L n (fun x => ¬ ∀ i, p x i ≤ 0)) :
    ∃ P : FProb I, D.Ded L n (fun x => 0 < P.eval (p x)) := by
  obtain ⟨s,m,w,h⟩ := h
  obtain ⟨P,e⟩ := orthant _ ((v.here m w).image p)
    ((D.convex_locus _).linear_image p)
    ((D.compact_locus _).image cp)
    (by rintro _ ⟨x,hx,rfl⟩; exact h x hx)
  exact ⟨P,s,m,w,fun _ hx => e _ ⟨_,hx,rfl⟩⟩
