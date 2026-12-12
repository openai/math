module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthData.Solutions
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Variety
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.PolynomialGrowth
import OAI.AlgebraicGeometry.ZilberPink.AG.AffineEmbed
import OAI.AlgebraicGeometry.ZilberPink.AG.Proper

/-!
# Barometric coordinates
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthData

open OAI.NumberTheory.Transcendence Analytic Geo AG Set Filter _root_.Topology
open PurePeriod PeriodBounds.MarkedSystems

variable (H : Hall)

def sensors : Finset H.A := (Algebra.FiniteType.out (R := H.E) (A := H.A)).choose

def bar (x : H.Pt) (i : sensors H) := x i

lemma bar_ci : ClosedImm (bar H) := by
  refine hall_coord_imm H _ ?_
  rw [Subtype.range_val]
  exact (Algebra.FiniteType.out (R := H.E) (A := H.A)).choose_spec

lemma bar_emb : IsClosedEmbedding (bar H) := (bar_ci H).isClosedEmbedding

lemma bar_sa {k} : SA k (bar H) := SA.pi fun _ => air_iff.mp SA.self _

def pressure (x : H.Pt) := 2 + ‖bar H x‖

lemma pressure_two (x) : 2 ≤ pressure H x := le_add_of_nonneg_right (norm_nonneg _)

lemma pressure_compact (t : ℝ) : IsCompact {x | pressure H x ≤ t} := by
  convert (bar_emb H).isCompact_preimage (isCompact_closedBall 0 (t-2)) using 1
  ext
  simp [pressure, Metric.mem_closedBall, le_sub_iff_add_le']

lemma pressure_cont : Continuous (pressure H) :=
  continuous_const.add (bar_emb H).continuous.norm

lemma pressure_sa {k} : SA k (pressure H) := by
  have := bar_sa H (k := k)
  unfold pressure
  sadef

variable {X : Type} [SACoord X]

structure Mild (b : X → ℝ) (p : X → H.Pt) : Prop where
  sa : SA univ p
  bar : Soft ⊤ b (bar H ∘ p)

variable {H} {b : X → ℝ} {p : X → H.Pt}

lemma mild {H : Hall} {p : X → H.Pt} (sa : SA univ p)
    (h : ∀ a, Soft ⊤ b (fun x => p x a)) : Mild H b p :=
  ⟨sa,Soft.pi fun i => h i⟩

lemma Mild.press (h : Mild H b p) : Soft ⊤ b (pressure H ∘ p) :=
  (Soft.const _).add h.bar.norm

lemma Mild.reg (h : Mild H b p) {f : H.Pt → ℂ} (m : Morph f) :
    SA univ (f ∘ p) ∧ Soft ⊤ b (f ∘ p) := by
  obtain ⟨P,e⟩ := m.exists_poly (bar_ci H)
  rw [← funext e]
  clear e
  unfold Function.comp
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval_C]
    exact ⟨by sadef,Soft.const _⟩
  | add p q ih ij =>
    simp only [map_add]
    exact ⟨ih.1.add ij.1,ih.2.add ij.2⟩
  | mul_X q i ih =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact ⟨ih.1.mul (air_iff.mp h.sa _),ih.2.mul (h.bar.apply i)⟩

lemma Mild.val (h : Mild H b p) (a) : Soft ⊤ b (fun x => p x a) :=
  (h.reg (morph_hall H a)).2

lemma Mild.transport (h : Mild H b p) {J : Hall} (v : Hom H J) : Mild J b (v.pt ∘ p) :=
  mild (air_iff.mpr fun a => air_iff.mp h.sa (v.ψ a)) fun a => h.val (v.ψ a)

lemma Mild.pull (h : Mild H b p) {Y : Type} [SACoord Y] {q : Y → X} (sq : SA univ q) :
    Mild H (b ∘ q) (p ∘ q) :=
  ⟨h.sa.comp sq,h.bar.comp tendsto_top⟩
