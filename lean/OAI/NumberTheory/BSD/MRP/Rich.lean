module

public import OAI.NumberTheory.BSD.MRP.Recording
public import OAI.NumberTheory.BSD.C05.Sep.Rich

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD

open HeckeWeil.AR ShaFiniteness Stage Obj Filter
open scoped Real

abbrev Sep.Record.liftPerm {C : Stage} [C.Full] {K : ℝ} {n : ℕ}
    (r : Sep.Record C K n) (J : Type) (s : r.S) : Equiv.Perm (J × r.P) :=
  (Equiv.refl J).prodCongr (r.π s)

namespace MRP

/-- Quantitative output after recording. Absolute rank units. -/
structure Stencil.RichOut {C : Stage} [C.Full] [C.Tensor] {K : ℝ} {n : ℕ}
    (r : Sep.Record C K n) {R : Type} [Fintype R] [LinearOrder R]
    {Y : C.Obj} {ok : R → r.S → Prop} [∀ t s, Decidable (ok t s)]
    (D : Stencil Y ok) (ε : ℝ) : Prop where
  laws : D.Laws r.X
  bounds : D.Bounds r.flag (ε * √n)
  simple (t : R) : Simple (D.grade r.flag t)
  cap (t : R) : InCap (-(K * √n)) (K * √n) (D.grade r.flag t)
  cost : ∑ t, permCost (r.π ∘ Subtype.val) (D.grade r.flag t) ≤ (C.pi r.X).vol * Y.vol * K
  lower : (C.pi r.X).vol * Y.vol * n / (2 * K) ≤
    ∑ t, (sectors (D.lanes r.X t)).pooled n (r.π ∘ Subtype.val) (D.grade r.flag t)

/-- Choose approximation tolerance; then complexity bound; then take n
sufficiently large. Works for all choices of separating flag/positions as
in `Sep.Record`, and all choices of local data. -/
class RichRecording : Prop where
  estimate {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε)
      (J Ω : Type) [Fintype J] [Nonempty J] [Fintype Ω] [LinearOrder Ω] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, ∀ᶠ n in atTop,
      ∀ {C : Stage} [C.Full] [C.Tensor] [C.TensorFlat] [C.TensorVol]
        [C.Rational] [Catalyst C]
        (r : Sep.Record C K n)
        {B : Bank C (J × r.P)} {D : B.Spans Ω},
        D.Valid →
        (∀ k, Approximates B.left B.right (D.prefixCut k) m δ) →
        (D.stencil (r.liftPerm J)).RichOut r ε


theorem Stencil.RichOut.build
    {C : Stage} [C.Full] [C.Tensor] {K ε : ℝ} {n : ℕ}
    {r : Sep.Record C K n} {R : Type} [Fintype R] [LinearOrder R]
    {Y : C.Obj} {ok : R → r.S → Prop} [∀ t s, Decidable (ok t s)]
    {D : Stencil Y ok} (l : D.Laws r.X) (h : D.Bounds r.flag (ε * √n))
    (hl : (C.pi r.X).vol * Y.vol * n / (2 * K) ≤
      ∑ t, (sectors (D.lanes r.X t)).pooled n (r.π ∘ Subtype.val) (D.grade r.flag t)) :
    D.RichOut r ε where
  laws := l
  bounds := h
  simple t := by
    refine (r.simple.finite.image (fun U => D.gradeCut U t)).subset ?_
    rintro _ ⟨s,rfl⟩
    exact ⟨_, ⟨s,rfl⟩, (l.cut_grade _ _ _).symm⟩
  cap t := by
    constructor
    · rw [anchor_le_iff, l.cut_grade, anchor_le_iff.mp r.cap.1, l.gradeCut_top]
    · rw [le_anchor_iff]
      intro _ ha
      rw [l.cut_grade, le_anchor_iff.mp r.cap.2 _ ha, l.gradeCut_bot]
  cost := (l.perm _ _).trans
    ((mul_le_mul_of_nonneg_left r.cost Y.vol_nonneg).trans_eq (by ring))
  lower := hl

end MRP
end OAI.NumberTheory.BSD
