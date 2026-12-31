module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Quarto
import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Kernel

/-!
# Unary deals for rectangular gauges
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Scale Grid

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]


variable {P : Packets K} {b : ℕ → ℝ}
    {E : Point} {s : Space (Pole K) (Seam K)}
    {M : Model s E} {m : ℕ} {C : ℝ}
    {low : Paint K → ℝ → Set M.V}
    {I : Type} {d : I → Paint K} {x : ℕ}

lemma PrintOK.deal
    (h : PrintOK b E M.W m C low)
    (hs : s.bed = P.bed b)
    (hd : ∀ i, Quarto P b (d i))
    {e} (he : Quarto P b e)
    {c} (v : s.Valid x d e c)
    {z w} (hw : w ∈ M.W e) (read : M.Read x d e c z w)
    {H : ℝ} (hH : 2 ≤ H)
    (a : ℤ) {r : ℝ} (hr : 1 ≤ r) (hz : ∀ i, a • z i ∈ low (d i) r) :
    E.Force (C * Raw.vol P b e / H)
      (fun t => t • a • w ∈ low e (H ^ C * r)) := by
  refine h.patch he x v.1.1 ?_ hr _ (zsmul_mem hw a) ?_ hH
  · change (P.bed b).pole _ = _
    rw [← hs, Space.pole_whole]
    exact v.1.2
  intro p hp
  obtain ⟨par,agr⟩ := v.2 p hp
  let d' := c.pick p e d
  let y := a • c.pick p 0 z
  have hz' : Quarto P b d' ∧ y ∈ low d' r := by
    unfold y d' Card.pick
    cases c.src p with
    | none => exact ⟨he, by simpa using (h.ball he).zero hr⟩
    | some i => exact ⟨hd i,hz i⟩
  refine ⟨(d'.1 x - e.1 x) ⊔ 0, y, ?_, ?_, ?_⟩
  · exact agr.off.mono le_sup_right (sup_le (le_abs_self _) (abs_nonneg _))
  · change y ∈ low (blend x e d') r
    exact h.larger hz'.1 ((blend_parallel ..).2.trans he.1) (le_blend_right par) hr hz'.2
  · unfold y
    rw [← smul_sub]
    exact zsmul_mem (read p hp) a

lemma PrintOK.deals
    {J : Type} [Finite J]
    (h : PrintOK b E M.W m C low)
    (hs : s.bed = P.bed b)
    (hd : ∀ i, Quarto P b (d i))
    {e : J → Paint K} (he : ∀ j, Quarto P b (e j))
    {c : J → _} (v : ∀ j, s.Valid x d (e j) (c j))
    {z} {w : J → M.V} (hw : ∀ j, w j ∈ M.W (e j))
    (read : ∀ j, M.Read x d (e j) (c j) z (w j))
    {H : ℝ} (hH : 2 ≤ H) (limit : C * (∑ᶠ j, Raw.vol P b (e j)) ≤ H)
    (a : ℤ) {r : ℝ} (hr : 1 ≤ r) (hz : ∀ i, a • z i ∈ low (d i) r) :
    E.Force 1 (fun t => ∀ j, t • a • w j ∈ low (e j) (H ^ C * r)) := by
  let := Fintype.ofFinite J
  have g := Point.Force.pi <| fun j =>
    h.deal hs hd (he j) (v j) (hw j) (read j) hH a hr hz
  refine g.mono ?_
  rw [← Finset.sum_div, ← Finset.mul_sum]
  rw [finsum_eq_sum_of_fintype] at limit
  exact (div_le_one (by linarith)).mpr limit

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
