module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Total

/-!
# Uniformity of rewrite, hence term evaluation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat BSD.P3.Radial
open scoped Classical

variable {C : Type*} [Category* C] [Abelian C] [Length C]
variable {I : Type} [Fintype I] {κ : Type*}

lemma Net.shape_wr {X : C} (N : Net I X) (e r a) :
    (N.wr e r a).Shape (lane N.c e a (a + r) 0) :=
  N.shape_lane e (N.range ..) (fun _ h => N.spec h r a) (N.filtered e r a)

variable {X : κ → C}

lemma Geometry.uniform_lane (D : ∀ k, Geometry I (X k))
    {M : ∀ k, LM I (End (X k))} {c : I → ℝ} (hc : ∀ k, (D k).c = c)
    {e a b d} (h : ∀ k, (M k).Shape (lane (D k).c e a b d)) : Uniform M := by
  cases isEmpty_or_nonempty κ
  · exact Uniform.of_shape .diagonal (fun k => isEmptyElim k)
  rename_i hκ
  have hpos : ∀ i, 0 < c i := hc hκ.some ▸ (D hκ.some).pos
  exact Uniform.of_shape (proper_lane hpos e a b d) (fun k => hc k ▸ h k)

namespace Net

variable (N : ∀ k, Net I (X k)) {c : I → ℝ}

lemma uniform_wr (hc : ∀ k, (N k).c = c) (e r a) :
    Uniform (fun k => (N k).wr e r a) :=
  Geometry.uniform_lane (fun k => (N k).toGeometry) hc (fun k => (N k).shape_wr e r a)

lemma uniform_eval (hc : ∀ k, (N k).c = c) (t : Term I) :
    Uniform (fun k => (N k).eval t) := by
  induction t with
  | negOne => simp only [map_neg, map_one]; exact Uniform.one.neg
  | cut => simp only [eval_cut, Geometry.cut_eq]; exact Uniform.diagonal _
  | wr => simp only [eval_wr]; exact uniform_wr N hc _ _ _
  | add _ _ h k => simp only [map_add]; exact h.add k
  | mul _ _ h k => simp only [map_mul]; exact h.mul k

end Net

variable [Length.Complete C]
variable {G : ∀ k, Grid (End (X k))} {P : ∀ k, (G k).Pair} {c : Bool → ℝ}

lemma Loss.uniform {M : ∀ k, LM Bool (End (X k))}
    {d i a b} (hc : ∀ k, (P k).geo.c = c)
    (hl : ∀ k, Loss (P k) (M k) d) (hs : ∀ k, (P k).strip i a b * M k = M k) :
    Uniform M :=
  Geometry.uniform_lane (fun k => (P k).geo) hc (fun k => (hl k).shape (hs k))

lemma Slot.uniform_write {r} (U : ∀ k, Slot (P k) r)
    (hc : ∀ k, (P k).geo.c = c) (i a) : Uniform (fun k => (U k).write i a) :=
  Loss.uniform hc (fun k => (U k).filtered i a) (fun k => (U k).range i a)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
