module
import OAI.NumberTheory.Langlands.MassBasic

public import OAI.NumberTheory.Langlands.DG.Stem.Bay.SpanFF

/-!
# Paid exact maps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Stem.Bay

open CategoryTheory DGCat Filter


open Topology CategoryTheory.Limits

variable {I : Type} {U : UFrame I}


variable (b c : Bay U)

structure Pays (f : b.germ.Obj → c.germ.Obj) : Prop where
  high (p X) : (∀ᶠ i in U.f, (b.P i).High p (X i)) → ∀ᶠ i in U.f, (c.P i).High p (f X i)
  low (p X) : (∀ᶠ i in U.f, (b.P i).Low p (X i)) → ∀ᶠ i in U.f, (c.P i).Low p (f X i)
  mass : ∃ k : ℝ, 0 ≤ k ∧ ∀ X, ∀ᶠ i in U.f, (c.P i).mass (f X i) ≤ k * (b.P i).mass (X i)

variable {b c} {f : b.germ.Obj → c.germ.Obj} {X : b.germ.Obj}

lemma Pays.bulk (h : Pays b c f) (x : b.Bulk X) : c.Bulk (f X) := by
  obtain ⟨k,p,K⟩ := h.mass
  obtain ⟨⟨l,u,e⟩,a,uX⟩ := x
  exact ⟨⟨l,u,(h.high _ _ (e.mono fun _ => And.left)).and
    (h.low _ _ (e.mono fun _ => And.right))⟩,
    k*a, ((K X).and uX).mono fun _ t => t.1.trans (mul_le_mul_of_nonneg_left t.2 p)⟩

lemma Pays.gone (h : Pays b c f) (x : b.Gone X) : c.Gone (f X) := by
  obtain ⟨k,p,K⟩ := h.mass
  refine ⟨h.bulk x.1, ?_⟩
  have t := (show Tendsto (fun i => (b.P i).mass (X i)) U.f (𝓝 0) from x.2).const_mul k
  rw [mul_zero] at t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    (Eventually.of_forall fun i => (c.P i).mass_nonneg _) (K _)

variable [RoofLaw] [BUP.Law] [U.CI]

/-- Compatibility on the priced part. -/
def Costs (b c : Bay U) (f : b.germ.Obj → c.germ.Obj)
    (g : b.sea.Obj → c.sea.Obj) : Prop :=
  ∀ {X V}, b.Tickets X V → c.Tickets (f X) (g V)

variable {g : b.sea.Obj → c.sea.Obj} (h : Pays b c f) (e : Costs b c f g)
include h e

lemma Pays.cost :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ V, c.price.mass (g V) ≤ k * b.price.mass V := by
  obtain ⟨k,p,K⟩ := h.mass
  refine ⟨k,p,fun V => ?_⟩
  obtain ⟨X,⟨i⟩⟩ := b.matchNow.valid.exists_rep V
  have t := (b.ticketsRep X).iso (.refl _) i
  exact le_of_tendsto_of_tendsto (e t).mass (t.mass.const_mul k) (K _)

variable [b.Coins] [c.Coins] {p : ℝ} {V : b.sea.Obj}

lemma Pays.high_sea (x : b.price.High p V) : c.price.High p (g V) :=
  let ⟨_,u,k⟩ := high_ticket x
  (e u).high (h.high _ _ k)

lemma Pays.low_sea (x : b.price.Low p V) : c.price.Low p (g V) :=
  let ⟨_,u,k⟩ := low_ticket x
  (e u).low (h.low _ _ k)

end OAI.NumberTheory.Langlands.DG.Stem.Bay
