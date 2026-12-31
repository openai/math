module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamTools
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Constructors and finite-level estimates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

open Multiplicative

variable {G : Type*} [Group G] [TopologicalSpace G]

theorem coarse_mem (g : G) : g ∈ coarse G := trivial

theorem le_coarse (K : OpenNormalSubgroup G) : K ≤ coarse G :=
  fun g _ => coarse_mem g

namespace Seam

variable {p : Seam G} {K : OpenNormalSubgroup G}

theorem level_coarse : p.Level (coarse G) ↔ ∀ s g, p (s, g) = p (s, 1) := by
  constructor
  · intro h s g
    simpa using h s 1 g (coarse_mem g)
  · exact fun h s g k _ => (h s (g*k)).trans (h s g).symm

theorem Level.same (h : p.Level K) {g g' : G} (hk : g⁻¹ * g' ∈ K) (s) :
    p (s, g) = p (s, g') := Factors.same h hk s

end Seam

theorem Factors.balanced {p : TimeGroup G → ℝ} {K} (h : Factors p K) :
    Factors (balanced p) K :=
  fun s g k hk => congrArg (exp (s.toAdd/2) * ·) (h s g k hk)

variable [IsTopologicalGroup G] [CompactSpace G]

theorem Factors.finite_bound {p : TimeGroup G → ℝ} {K} (h : Factors p K)
    (c : (ℝ → ℝ) → ℝ) : ∃ C, ∀ g, c (traceAt g p) ≤ C := by
  let F (q : G ⧸ K.toOpenSubgroup.toSubgroup) := c (traceAt q.out p)
  obtain ⟨C, hC⟩ := (Set.finite_range F).bddAbove
  refine ⟨C, fun g => hC ?_⟩
  refine ⟨QuotientGroup.mk g, congrArg c (funext fun t => h.same ?_ _)⟩
  exact QuotientGroup.eq.mp (Quotient.out_eq _)

namespace Seam

variable {K : OpenNormalSubgroup G}

def mkOf (p : TimeGroup G → ℝ) (h : Factors p K)
    (hr : ∀ g, Rapid (cone 4) (traceAt g (balanced p))) : Seam G :=
  ⟨p, ⟨K, h⟩, fun j => by
    obtain ⟨C, hC⟩ := h.balanced.finite_bound (rapidSize (cone 4) j)
    exact ⟨C, fun g => ((hr g).bound j).weaken (hC g)⟩⟩

def ofCompact (p : TimeGroup G → ℝ) (h : Factors p K)
    (hs : ∀ g, ContDiff ℝ ∞ (fun t => p (ofAdd t, g)))
    (hc : ∀ g, HasCompactSupport (fun t => p (ofAdd t, g))) : Seam G :=
  mkOf p h (fun g => Rapid.compact
    ((show ContDiff ℝ ∞ (fun t => exp (t/2)) from by fun_prop).mul (hs g))
    (cone_cont _) ((hc g).mul_left))

@[simp] theorem coe_mkOf (p : TimeGroup G → ℝ) (h : Factors p K) (hr) :
    (mkOf p h hr : TimeGroup G → ℝ) = p := rfl
@[simp] theorem coe_ofCompact (p : TimeGroup G → ℝ) (h : Factors p K) (hs hc) :
    (ofCompact p h hs hc : TimeGroup G → ℝ) = p := rfl

end Seam
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
