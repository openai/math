module

public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.LevelAgreement

/-!
# Descent from the rival scale
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard ReturnEstimates
open scoped Matrix.Norms.Elementwise

namespace Query

lemma first_bill : ∀ᵂ M, ∀ {q : Query} {σ : Chart q.A} {x : Space q.A} {v : q.Notes},
    ☆(q.First σ x v) →
      ∀ {l : Tier}, l.wide q.price → l.high q.price → RootPay l σ := by
  eventually M =>
  intro q σ x v h l w hi
  refine ⟨_,_,w,hi,?_⟩
  transfer [h]; exact h.size

lemma discount (l : Bridges) : ∀ᵂ M, ∀ {q : Query} {b σ τ θ p v u},
    q.PairedData b σ τ θ p v u → Subpower u q.price := by
  eventually M =>
  intro q b σ τ θ p v u d
  have eq := ‡(confluence l) d
  obtain ⟨π,y,ep,ey⟩ : ∃ (π : Selector q.A q.B) (y : Space q.A),
      ☆(π = Sum.inl) ∧ ☆(y = p ∘ π) := by transfer; exact ⟨_,_,rfl,rfl⟩
  obtain ⟨r,h⟩ := ‡(l.captures) d.size (strongLow d.huge) y
  have mem := h.mem
  have e := ‡(l.projection) d.sizeB (strongLow d.huge) π
    (by transfer [ep]; rw [ep]; exact Sum.inl_injective)
    d.low h (by transfer [ey]; exact ey)
  refine Subpower.of_le
    (‡RootPay.complexity (strongLow d.huge) h.pay (Z := ✧q.Z) ?_)
    (by transfer; exact le_rfl)
  transfer [eq,mem,ep,e]
  rw [ep] at e
  exact ⟨_,mem,e.symm.trans eq⟩

lemma descend (l : Bridges) : ∀ᵂ M, ∀ {q : Query} {b}, q.Profile b →
    ∀ {σ : Chart q.A} {x : Space q.A} {v : q.Notes}, ☆(q.First σ x v) →
      ∀ {u}, Huge u → Poly u q.price → Poly u (vnorm v) → Subpower u (q.scale v) := by
  eventually M =>
  intro q b a σ x v h u hu price vp
  obtain ⟨τ,θ,p,d⟩ := ‡(enter l) a h hu vp (‡first_bill h price price)
  have low := ‡(discount l) d
  apply low.max
  obtain ⟨π,j,ep,ej⟩ : ∃ (π : Map q.X q.A) (j : Patch q.X),
      ☆(q.π = π) ∧ ☆(q.j = j) := by transfer; exact ⟨_,_,rfl,rfl⟩
  obtain ⟨H,hH,k⟩ := ‡(cheap l) q.X a.ready a.fin.mt a.sweep a.exp u hu a.size
    (π := π) (j := j) (x := x)
    (by transfer [ep,ej,h]; rw [← ep,← ej]; exact h.area) (‡first_bill h low low)
  apply (hH.add (.one hu) hu).of_le
  transfer [ep,ej,h,k]
  rw [← ep,← ej] at k
  obtain ⟨w,c,le⟩ := k
  exact (h.min w c).trans (add_le_add_left le _)

lemma limited (l : Bridges) : ∀ᵂ M, ∀ {q : Query} {b}, q.Profile b →
    ∀ {σ : Chart q.A} {x : Space q.A} {v : q.Notes}, ☆(q.First σ x v) →
      Standard q.price ∧ Limited (vnorm v) := by
  eventually M =>
  intro q b a σ x v h
  have nn : 0 ≤ (q.price : ★ ℝ) := by transfer; positivity
  have lim : Limited (q.scale v) :=
    (limited_iff (nn.trans (le_max_left ..))).mpr fun hu =>
      lt_irrefl _ ((‡(descend l) a h hu
        (Poly.self.of_le (le_max_left ..)) (Poly.self.of_le (le_max_right ..))).lt hu)
  exact ⟨(lim.of_le nn (le_max_left ..)).standard,
    lim.of_le (by transfer; exact norm_nonneg _) (le_max_right ..)⟩

end Query
end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
