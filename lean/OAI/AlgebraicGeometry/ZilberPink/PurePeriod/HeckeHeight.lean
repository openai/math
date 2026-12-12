module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.HeightPullback
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Compactify
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.HeightDifferenceCompare
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Ratio

/-!
# Hecke-invariance of height up to O(1)
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Spec AG _root_.AlgebraicGeometry.PSpace
variable {s : PureDomain} {V : PeriodQuotient s}
namespace SNCModel
variable {C : SNCModel V} {N : ℕ} {d : s.D} {i : C.ι}
variable [QForm V.X] [QForm C.T] {e : C.T → Mat s.n}
variable {P : FormEmbedding V}
namespace HeightData
variable (E : HeightData C P)
variable {U : PeriodQuotient s} {S : SNCModel U} {x : S.T} {g : s.G}

omit [QForm V.X] in
private lemma recover {u v : S.T → ℂ} {a : ℂ}
    (h : S.beam P.L u d = a • S.beam P.L v d) :
    u (S.p d) = a * v (S.p d) := by
  rw [SNCModel.beam,SNCModel.beam,← mulVec_smul,← mul_smul] at h
  exact smul_left_injective ℂ P.L.baseGenerator_ne
    (mulVec_injective_of_isUnit (P.L.unit (S.gauge_unit d)) h)

lemma step (hg : g ∈ s.H) :
    ∃ B, ∀ d, QPt (V.p d) → QPt (V.p (g • d)) → E.cost (g • d) ≤ E.cost d + B := by
  obtain ⟨H⟩ := E.gold.bright.hecke _ hg
  obtain ⟨K⟩ := C.knot H
  obtain ⟨B,b⟩ := HeightDifference.compare _ _ (E.chants K)
  refine ⟨B,fun d q q' => ?_⟩
  obtain ⟨i,ni⟩ := P.nonvanishing d
  obtain ⟨j,nj⟩ := P.nonvanishing (g • d)
  obtain ⟨a,h,r⟩ := P.ratio E.gold _ hg d i j ni
  have qp : QPt a := by
    rw [q.fld_eq_bot] at h
    exact qpt_complex.mpr (mem_algebraicClosure_iff.mpr
      ((h.restrictScalars qbar).restrictScalars ℚ))
  have e : E.hint K.right j (K.S.p d) = a * E.hint K.left i (K.S.p d) :=
    recover (P := P) (by
      rw [E.played,r,E.played,one_smul,inv_one,map_one,map_one,one_mulVec,smul_comm E.c a])
  have l := E.read K.left (d := d) (j := i)
  rw [one_smul] at l
  obtain ⟨k,e₁⟩ := l q ni
  obtain ⟨m,e₂⟩ := E.read K.right q' nj
  rw [← e₁,← e₂]
  rw [e] at m
  exact b _ _ (k.adjust (left_ne_zero_of_mul m.1) qp) m

end HeightData

lemma AlgebraicSNCModel.iterate (G : C.AlgebraicSNCModel) (m : QMorph P.φ) {g} (hg : g ∈ s.H) (d : s.D)
    (q : ∀ n : ℕ, QPt (P.φ (V.p (g ^ n • d)))) :
    ∃ B, 0 ≤ B ∧ ∀ n : ℕ, elev (P.φ (V.p (g ^ n • d))) ≤ B * (1 + n : ℝ) := by
  obtain ⟨E⟩ := G.heightData P
  obtain ⟨B,b⟩ := E.step hg
  let D := max (max B (E.cost d)) 0
  have q' (n : ℕ) : QPt (V.p (g ^ n • d)) := fun σ => P.injective (by
    rw [← m.qconj_apply,q n])
  refine ⟨D,le_max_right ..,fun n => (E.lower m (q' n)).trans ?_⟩
  induction n with
  | zero =>
    simp only [pow_zero,one_smul,Nat.cast_zero,add_zero,mul_one]
    exact (le_max_right ..).trans (le_max_left ..)
  | succ n ih =>
    have t := q' (n+1)
    rw [pow_succ',mul_smul] at t ⊢
    refine (b _ (q' n) t).trans ?_
    have : B ≤ D := (le_max_left ..).trans (le_max_left ..)
    rw [Nat.cast_succ]
    linarith

end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
