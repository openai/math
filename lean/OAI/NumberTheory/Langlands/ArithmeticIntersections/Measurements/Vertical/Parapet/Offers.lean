module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Upgrade
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Rail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Read
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Brace

/-!
# Piecewise price bids by exact excess over profile
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter _root_.MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]

variable [Finite L] {D : Stage p N κ} {M : Model D.rawData}
variable {w v : World D} {a : Apt N} {C : Cell Plane} {t s b : ℝ}
variable {x y : M.A w t} {X Y Z : Raw p Ls}
variable {F B : Plane → ℝ}
variable [Engine] [Nontrivial N] [Good M]

private lemma band_rep (hx : (M.cuts w t a).On C x) (hv : C.CompactVert) :
    Poss x (fun v X => v.Compact X) := by
  obtain ⟨_,g⟩ := exists_grade x
  obtain ⟨_,hr,le⟩ := exists_stripe hv
  obtain ⟨v,h,X,⟨hi,lo⟩,e⟩ := stripe_poss g (by linarith) (hx.mono le)
  exact ⟨_,h,X,⟨_,_,_,_,hi.1,lo.1⟩,e⟩

lemma raise_eval (hc : ¬C.IsCentral) (hv : C.CompactVert) (f g : Price) :
    Raise M C (eval f) (eval g) := by
  intro hi w a t x hx r hr
  obtain ⟨v,h,X,k,e⟩ := band_rep ((M.cuts w t a).on_proj C x) hv
  rw [Good.map_cuts] at e
  have ho : (M.cuts v t a).On C (M.val v t X) := e ▸ CellCuts.on_proj ..
  have hg := (secured_at (d := D.rawData) a X (s := t) g).mpr ((read_iff_stock k hc ho g).mpr
    (e ▸ (Stock.proj_iff.mpr (hx.map h.le))))
  have l := Data.Compact.live k t
  obtain ⟨u,hu,hf⟩ := (brace k hc ho).increment l (f := vert t 0 + f) hg (r := r) (by
    have nz : 0 ≤ ∫ q in C, (eval f q - eval g q)⁺ ∂(Λ Plane) :=
      integral_nonneg fun _ => posPart_nonneg _
    refine lt_of_eq_of_lt ?_ ((ENNReal.ofReal_lt_ofReal_iff (nz.trans_lt hr)).mpr hr)
    rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => posPart_nonneg _)]
    simp [posPart_def])
  refine ⟨u,Data.Cost.free_trans h hu,Stock.proj_iff.mp ?_⟩
  rw [← Good.map_trans h.le hu.le, ← Good.map_cuts, e, Good.map_val _ l]
  exact .of_forall fun q _ => (read_iff_level (Data.Compact.extend k hu.le) t ..).mp
    ((secured_at (d := D.rawData) a X f).mp hf) q

lemma raise_piecewise (hc : ¬C.IsCentral) (hv : C.CompactVert)
    (hF : PiecewisePrice F) (hB : PiecewisePrice B) : Raise M C F B := by
  obtain ⟨r,k⟩ := hv
  exact hF.pair (P := fun E => Raise M E F B) hB Raise.glue hc fun _ he _ _ hf hb =>
    (raise_eval (fun e => hc (e.mono he)) ⟨r,fun _ hq => k _ (he hq)⟩ _ _).congr hf.symm hb.symm

theorem buy_piecewise (hc : ¬C.IsCentral) (hv : C.CompactVert)
    (hF : PiecewisePrice F) (hi : IntegrableOn F C (Λ Plane))
    (a) (x : M.A w t) : Buy a x C F := by
  obtain ⟨r,k⟩ := hv
  exact buy hc hi (fun _ he b => raise_piecewise (fun e => hc (e.mono he))
    ⟨r,fun _ hq => k _ (he hq)⟩ hF (.const b)) _ _

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
