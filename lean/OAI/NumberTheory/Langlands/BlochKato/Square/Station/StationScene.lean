module

public import OAI.NumberTheory.Langlands.BlochKato.Square.StationAut
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scene

/-!
# Nominal action lifts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section

open ArithmeticIntersections.Packet

variable {C : Canopy} {D : DivSys} {O : Orchard C D}

namespace Station

variable {G : Grove O} {F : Fam D} (S : Station G F)

variable [MulAction Sym C.Crown]

def Nominal [Scene F] : Prop :=
  ∀ (g : Sym) x, S.view (g • x) = g • S.view x

theorem nominal_lift (sym : HasSymLifts) (h : Acts G Sym) :
    ∃ _ : Scene F, S.Nominal := by
  obtain ⟨f,hf⟩ := S.lifts sym h
  exact ⟨⟨f⟩,hf⟩

variable [Scene F] {x y : F} {s : Set Wire}

theorem supports (h : S.Nominal) (hx : Supports s x) :
    Supports s (S.view x) := by
  intro g hg
  rw [← h, hx g hg]

theorem apart (h : S.Nominal) (hxy : Apart x y) :
    Apart (S.view x) (S.view y) := by
  obtain ⟨s,t,l,m,a,b,d⟩ := hxy
  exact ⟨s,t,l,m,S.supports h a,S.supports h b,d⟩

theorem reflects (h : S.Nominal) (hx : x ≤ F.scalar 0)
    (hs : Supports s (S.view x)) : Supports s x := by
  intro g hg
  have h' : g • x ≤ g • F.scalar 0 := (F.ren g).iso.monotone hx
  rw [smul_scalar] at h'
  apply S.eq_of_view h' hx
  rw [h, hs g hg]

theorem focused (h : S.Nominal)
    (hf : ∀ x : C.Crown, ∃ s, Local s ∧ Supports s x) : F.Focused := by
  intro x hx
  obtain ⟨p,hp⟩ := hx
  have hden : F.cut (-p) x ≤ F.scalar 0 := by
    rw [F.cut_le_iff, F.cut_scalar, neg_neg, add_zero]
    exact hp
  obtain ⟨s,l,hs⟩ := hf (S.view (F.cut (-p) x))
  refine ⟨s,l,fun g hg => (F.cut (-p)).injective ?_⟩
  rw [← smul_cut]
  exact S.reflects h hden hs g hg

end Station

end OAI.NumberTheory.Langlands.BlochKato.Square
