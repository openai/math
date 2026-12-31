module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SolutionStatement

/-!
# Replacing determinant triples
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
open Workshop SatakeEq

universe u v

variable [_root_.OAI.NumberTheory.Langlands.FundamentalCurve.HaveStabilizers]

attribute [local instance] Display.field Display.number

def Replaced (s : Set Display.{v}) (d : Display.{u}) : Prop :=
  ∀ [d.B.Valid] [d.T.Valid],
    d.t.Equations motionWeight (motionPlacements d.T.K d.g.ι) d.a.roots →
    ∃ t, display d.g d.T d.a t ∈ s ∧
      t.Equations motionWeight (motionPlacements d.T.K d.g.ι) d.a.roots

lemma replace {s : Set Display.{u}} {s' : Set Display.{v}}
    (h : DeterminantCharge s) (k : ∀ d ∈ s, Replaced s' d) :
    DeterminantCharge s' := by
  intro B _ T _ F _ _ ι n hn π hπ Φ hΦ
  obtain ⟨a,b⟩ := h T ι hn π hπ hΦ
  refine ⟨a,?_⟩
  intro m hm hm'
  obtain ⟨c,e,r,t,⟨d,hd⟩,u⟩ := b hm hm'
  rw [← r] at u
  obtain ⟨t',w,u'⟩ := @k (display d.config T c t) hd ‹B.Valid› ‹T.Valid› u
  exact ⟨c,e,r,t',⟨d,w⟩,by rw [← r]; exact u'⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
