module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Gauge
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Late
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.MeshInd
import Mathlib.Tactic.Linarith

/-!
# Making a gauge on one component, up to mesh error

Use nested prefix projectors. Mesh values increasing through
`[0,a]`; at each step adjust the gauge diagonally.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

open scoped Ac

variable {B : Cloud}
variable {X : B.N}
local notation "Pu" => B.R.stored.Supports ⊥

local notation "Δ" => B.W.Delay

local notation "σ" => fun t => B.W.scalar t X

namespace Stair
variable [B.Central] (p : B.W.Mat X X) (r : ℝ)

/-- Price step on the tail. -/
private def A : B.W.Mat X X := p + (aid _ - p) ≫ₐ (σ r)
private def H : B.W.Mat X X := (aid _ - p) + p ≫ₐ (σ r)

private lemma early (q) (e : p ≫ₐ q = q) :
    H p r ≫ₐ q = q ≫ₐ σ r := by
  rw [H, Mor.add_seq, Mor.sub_seq, Mor.aid_seq, e, sub_self, zero_add,
    Mor.seq_assoc, B.W.scalar_seq, ← Mor.seq_assoc, e]

private lemma late (q) (e : q ≫ₐ p = p) :
    (aid _ - q) ≫ₐ A p r = σ r ≫ₐ (aid _ - q) := by
  have hp : (aid _ - q) ≫ₐ p = 0 := by rw [Mor.sub_seq, Mor.aid_seq, e, sub_self]
  rw [A, Mor.seq_add, hp, zero_add, ← Mor.seq_assoc, Mor.seq_sub, hp, sub_zero,
    Mor.seq_aid, B.W.scalar_seq]

private lemma swap (q) (e : q ≫ₐ p = p ≫ₐ q) :
    (aid _ - q) ≫ₐ A p r = A p r ≫ₐ (aid _ - q) := by
  rw [Mor.seq_sub, Mor.sub_seq, Mor.seq_aid, Mor.aid_seq, A, Mor.seq_add, Mor.add_seq, e]
  have l : q ≫ₐ (aid _ - p) = (aid _ - p) ≫ₐ q := by
    rw [Mor.seq_sub, Mor.sub_seq, Mor.seq_aid, Mor.aid_seq, e]
  rw [← Mor.seq_assoc q, l, Mor.seq_assoc, Mor.seq_assoc, B.W.scalar_seq]

private lemma cancel (hp : p ≫ₐ p = p) : H p r ≫ₐ A p r = σ r := by
  rw [A]
  rw [Mor.seq_add, early p r p hp, ← Mor.seq_assoc,
    Mor.seq_sub, early p r p hp, Mor.seq_aid, H, add_sub_cancel_right,
    ← Mor.add_seq, add_sub_cancel, Mor.aid_seq]

private def advance (hp : p ≫ₐ p = p) (sp : Pu p) (hr : 0 ≤ r) (G : Gauge X) :
    Gauge X where
  g := A p r ≫ₐ G.g
  h := G.h ≫ₐ H p r
  k := G.k + r
  nonneg := add_nonneg G.nonneg hr
  pg := (sp.add (((B.R.stored.supports_aid ..).sub sp).seq (scalar_pure ..))).seq G.pg
  ph := G.ph.seq (((B.R.stored.supports_aid ..).sub sp).add (sp.seq (scalar_pure ..)))
  hg := by
    rw [Mor.seq_assoc, ← Mor.seq_assoc (H ..), cancel p r hp, B.W.scalar_seq,
      ← Mor.seq_assoc, G.hg, B.W.scalar_add G.nonneg hr]

/-- Estimates at stair height t (mold [0,a]). -/
structure Bounds (p : ℝ → B.W.Mat X X) (c a δ t : ℝ) (G : Gauge X) : Prop where
  fee : G.k = c*t
  lo b (hb : b ∈ Set.Icc 0 a) : Δ ((aid _ - p b) ≫ₐ G.g) (c*min b t)
  hi b (hb : b ∈ Set.Icc 0 a) : Δ (G.h ≫ₐ p b) (c*(t-b-δ))

theorem climb (p : ℝ → B.W.Mat X X) {c a δ : ℝ}
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hd : 0 < δ)
    (hp : ∀ b ∈ Set.Icc 0 a, Pu (p b) ∧
      ∀ l ∈ Set.Icc 0 a, p b ≫ₐ p l = p (min b l)) :
    ∃ G, Bounds p c a δ a G := by
  apply mesh_ind ha hd (fun t => ∃ G, Bounds p c a δ t G)
  · refine ⟨Gauge.one X, ?_, ?_, ?_⟩
    · rw [mul_zero]; rfl
    · exact fun b _ => Wires.delay_nonpos (mul_nonpos_of_nonneg_of_nonpos hc (min_le_right ..))
    · exact fun b hb => Wires.delay_nonpos
        (mul_nonpos_of_nonneg_of_nonpos hc (by linarith [hb.1]))
  rintro t u ht htu hu hstep ⟨G,hg⟩
  let r := c*(u-t)
  have hr : 0 ≤ r := mul_nonneg hc (by linarith)
  have hin : t ∈ Set.Icc 0 a := ⟨ht,htu.le.trans hu⟩
  obtain ⟨st,et⟩ := hp t hin
  have idem := et t hin
  rw [min_self] at idem
  have sc := (B.W.period_scalar r X).delay
  refine ⟨advance (p t) r idem st hr G, ?_, ?_, ?_⟩
  · change G.k + _ = _
    rw [hg.fee]; dsimp [r]; linarith
  · intro b hb
    change Δ ((aid _ - p b) ≫ₐ A (p t) r ≫ₐ G.g) _
    have eb := (hp b hb).2 t hin
    rw [← Mor.seq_assoc]
    rcases le_total b t with l|l
    · rw [swap _ _ _ (by rw [eb, et b hb, min_comm]), Mor.seq_assoc]
      apply dL
      exact (hg.lo b hb).mono (by rw [min_eq_left l, min_eq_left (l.trans htu.le)])
    · rw [min_eq_right l] at eb
      rw [late _ _ _ eb, Mor.seq_assoc]
      refine (sc.seq (hg.lo b hb)).mono ?_
      rw [min_eq_right l]
      exact (mul_le_mul_of_nonneg_left (min_le_right ..) hc).trans (by dsimp [r]; linarith)
  · intro b hb
    rcases le_total b t with l|l
    · change Δ ((G.h ≫ₐ H (p t) r) ≫ₐ p b) _
      rw [Mor.seq_assoc, early _ _ _ (by rw [et b hb, min_eq_right l]), ← Mor.seq_assoc]
      exact ((hg.hi b hb).seq sc).mono (by dsimp [r]; linarith)
    · exact Wires.delay_nonpos (mul_nonpos_of_nonneg_of_nonpos hc (by linarith))

end Stair

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise
