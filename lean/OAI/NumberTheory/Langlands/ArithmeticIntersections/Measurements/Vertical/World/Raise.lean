module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Layer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Bid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Piecewise
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LambdaCells

/-!
# Improving layers on cells

Glues along a cut by running the two bids in succession.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace World

open Assembly Assembly.Model _root_.MeasureTheory Filter

variable [Engine] {p : ℕ} [Fact p.Prime] {N L : Type}
variable [Nontrivial N] [Finite L] {D : Stage p N (.fixed L)}
variable {u v w : World D} {a : Apt N} {c d : Cell Plane}
variable {x y : D.model.A w 0} {q : Plane} {b b' : ℝ}

variable {F G : Plane → ℝ}

/-- Layers on a region. -/
def Layers (a : Apt N) (x : D.model.A w 0) (s : Set Plane) (F : Plane → ℝ) : Prop :=
  ∀ᵐ q ∂volume, q ∈ s → Layer a x q (F q)

variable {s t : Set Plane}

lemma Layers.subset (h : Layers a x s F) (ht : t ⊆ s) : Layers a x t F :=
  h.mono fun _ h hq => h (ht hq)

lemma Layers.le (h : Layers a x s F) (hle : ∀ q ∈ s, G q ≤ F q) : Layers a x s G :=
  h.mono fun _ h hq => (h hq).mono (hle _ hq)

lemma Layers.map (h : Layers a x s F) (hle : w ≤ v) :
    Layers a (D.model.map hle x) s F := h.mono fun _ h hq => (h hq).map _

/-- Can raise by bidding the integral. -/
def Raise (D : Stage p N (.fixed L)) (F G : Plane → ℝ) (c : Cell Plane) : Prop :=
  ∀ ⦃w : World D⦄ {a} {x : D.model.A w 0}, Layers a x c G →
    w.Bid (∫ q in c, (F q - G q)⁺ ∂(Λ Plane))
      (fun _ hv => Layers a (D.model.map hv x) c F)

open Cell

lemma Raise.cut {z : Plane} (h : c.CanCut z b)
    (hi : IntegrableOn (fun q => (F q - G q)⁺) c (Λ Plane))
    (h₁ : Raise D F G (c.cut z b h))
    (h₂ : Raise D F G (c.cut (-z) (-b) h.neg)) : Raise D F G c := by
  intro w a x hx
  have k := subdivision_cut h
  rw [k.integral_eq_sum Λ_ac hi,Fintype.sum_bool]
  refine (h₁ (hx.subset (cut_le h))).bind fun v hv h₁ =>
    (h₂ ((hx.map hv).subset (cut_le h.neg))).map fun u hu h₂ => ?_
  have h₁ := h₁.map hu
  rw [Good.map_trans] at h₁ h₂
  filter_upwards [h₁,h₂,k.cover] with q h₁ h₂ hk hq
  obtain ⟨_|_,-,h⟩ := hk hq
  · exact h₂ h
  · exact h₁ h

lemma Raise.by_pieces (hc : ¬c.IsCentral)
    (hi : IntegrableOn (fun q => (F q - G q)⁺) c (Λ Plane))
    (hF : PiecewisePrice F) (hG : PiecewisePrice G)
    (h : ∀ d ≤ c, ∀ f g : Price,
      Set.EqOn F (eval f) d → Set.EqOn G (eval g) d → Raise D F G d) :
    Raise D F G c := by
  have glue : Gluable (fun d => d ≤ c → Raise D F G d) := by
    intro d _ _ k h₁ h₂ hd
    exact cut k (hi.mono_set hd) (h₁ ((cut_le k).trans hd)) (h₂ ((cut_le k.neg).trans hd))
  exact hF.pair hG glue hc (fun _ _ f g hf hg hd => h _ hd f g hf hg) le_rfl


end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
