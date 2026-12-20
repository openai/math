module

public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Eval.Sandwich
public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Eval.Split
import OAI.NumberTheory.BSD.RADCOM.C12.Line.Product
import OAI.NumberTheory.BSD.RADCOM.C12.Line.HN
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic
import OAI.NumberTheory.BSD.RADCOM.HMat.Ren.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv

/-! Endpoint bounds and sandwiches for the specialization. -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C12.CalBase

open Coh Sheet CategoryTheory Filter
open scoped Quaternion

variable {W D : Coh} {a : ℕ} {I : Type} [Fintype I] {Z Z' : Type*}
  {c : CalBase W a I Z} {κ : Type*} {p : c.Germ κ}
  {r : κ → Z' → Z} {H : Ultrafilter κ} {s : Z' → ℍ}
  (T : Tower)

namespace Germ

private lemma endpoint_swap (m) : (endpoint {3} m).ren swap = endpoint {1} m := by
  rw [endpoint, ← Nat.cast_smul_eq_nsmul ℝ, HMat.ren_smul,
    HMat.ren_diagId swap.injective.injOn, Nat.cast_smul_eq_nsmul, Finset.image_singleton]
  rfl

private lemma endpoint_add (m) : endpoint {1,3} m = endpoint {1} m + endpoint {3} m := by
  unfold endpoint
  rw [show ({1,3} : Finset ℕ) = {1} ∪ {3} by decide, HMat.diagId_union (by simp), smul_add]

namespace Good

variable [T.Bridge] [W.Core] [W.C.Linear KB] (h : p.Good r H s)
include h

lemma pair_slope (i j ρ τ) {u v : HMat ℕ} (hu : u.Width {1}) (hv : v.Width {3}) :
    ∀ᶠ k in H, W.slope ((p.pairPen T r i j ρ τ k).obj (u+v)) =
      W.slope ((p.unaryPen T r i ρ k).obj u) *
      W.slope ((p.unaryPen T r j τ k).obj (v.ren swap)) := by
  filter_upwards [h.pair_line T i j hu hv] with k e
  dsimp only [pairPen, Stencil.eval, pairRow]
  rw [e]
  exact (h.product k _ _).choose_spec.slope (h.ex ..) (h.ex ..) _ _

variable [CubeLaw] [T.Levels]

lemma sandwich (i ρ) : Sandwich W H (p.unaryPen T r i ρ) {1} where
  toEvEx := Stencil.evEx _ h.tendsto (fun k => h.ex k _)
  toEvLinear := Stencil.evLinear _ h.tendsto (fun k => h.lin k _)
  bundle k _ := (h.ex k _).bundle _
  rank k _ := h.rank k _ _
  bounds m := by
    obtain ⟨b,hb⟩ := h.slopes ρ i m
    refine ⟨b, ?_⟩
    filter_upwards [hb, h.unary_pic T i m,
      h.tendsto.eventually (Stencil.line_neg (c.axis T i) (endpoint_width {1} m).allowed)]
      with k a e g
    dsimp only [unaryPen, pen, Stencil.eval]
    change (p.unaryE T i k).line _ = -(p.unaryE T i k).line _ at g
    change ((p.unaryE T i k).line (endpoint {1} m)).pic = _ at e
    have z : (p.unaryRow r ρ k).Ex := h.ex k _
    rw [g, z.slope_congr e,
      z.slope_congr (m := -c.unaryLine (m • p.basisTest k i))
        (l := -(p.unaryE T i k).line (endpoint {1} m)) (by rw [map_neg,map_neg,e]),
      SLaw.upper_iff, SLaw.lower_iff]
    exact a

lemma sandwich_pair (i j ρ τ) : Sandwich W H (p.pairPen T r i j ρ τ) {1,3} where
  toEvEx := Stencil.evEx _ h.tendsto (fun k => h.ex_pair k _ _)
  toEvLinear := Stencil.evLinear _ h.tendsto (fun k => h.lin_pair k _ _)
  bundle k _ := (h.ex_pair k _ _).bundle _
  rank k _ := h.rank_pair k _ _ _
  bounds m := by
    obtain ⟨a,ha⟩ := (h.sandwich T i ρ).bounds m
    obtain ⟨b,hb⟩ := (h.sandwich T j τ).bounds m
    refine ⟨a+b, ?_⟩
    have hx := endpoint_width {1} m
    have hy := endpoint_width {3} m
    filter_upwards [ha, hb, h.pair_slope T i j ρ τ hx hy, h.pair_slope T i j ρ τ hx.neg hy.neg]
      with k x y s t
    rw [endpoint_add, s, neg_add, t, HMat.ren_neg, endpoint_swap, neg_add]
    exact ⟨x.1.mul y.1, x.2.mul y.2⟩

lemma usable [Pen.Steps] [T.Laws] : p.Usable r (p.unaryE T) H where
  secure _ := Stencil.secure _ h.tendsto
  adm i ρ := (h.sandwich T i ρ).admissible

end Good
end Germ
end OAI.NumberTheory.BSD.RADCOM.C12.CalBase
