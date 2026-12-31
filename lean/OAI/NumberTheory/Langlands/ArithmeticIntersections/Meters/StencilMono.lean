module

public import OAI.NumberTheory.Langlands.StrongStencil
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.MultiStencil
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical.PhysicalStencil
import OAI.NumberTheory.Langlands.MovesBasic

/-! # Stencil antitonicity -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
open Digit

@[expose] def Stencil.Weeds {K : LabelKit} {σ : Samples K} (d : Stencil σ) : Prop :=
  ∀ p S, Antitone (d p S)

lemma Stencil.Weeds.multi {σ : Samples finiteKit} {d : Stencil σ}
    (h : d.Weeds) {K : LabelKit} (R : RateAtlas K) : (d.multi R).Weeds := by
  intro p S V W hs A x hx
  cases hx with
  | mk w y hy => exact Multi.mk w y (h p S hs _ hy)

namespace Physical
lemma stencil_weeds : stencil.Weeds := by
  intro p S V W hs A x hx
  cases hx with
  | mk D y hy => exact Motion.mk D y (hy.mono hs)

end Physical

namespace Ordinary
lemma stencil_weeds (o : OrdFrame) : (stencil o).Weeds := by
  intro p S V W hs A x hx
  cases hx with
  | mk D y hy => exact Motion.mk D y (hy.mono hs)

end Ordinary

section
variable {p : ℕ} [Fact p.Prime]
variable {D : Type} [AddCommGroup D] {U : (Tilt p (Cp p)) → DShell p D}
  {S : Study (Tilt p (Cp p))} {V W : Set (BLine (Tilt p (Cp p)))}

private lemma weeds_spread_mono {B} (h : Spread W U B) (hs : V ⊆ W) : Spread V U B :=
  fun z hz y hy => h z (hs hz) y (hs hy)

private lemma weeds_shows_mono {a b e B} (h : ShowsWith S W U a b e B) (hs : V ⊆ W) :
    ShowsWith S V U a b e B := by
  rcases h with ⟨X,g,hX,hb,hg,he,hd⟩ | ⟨X,g,hX,hb,hg,he,hd⟩
  · exact .fst X g hX hb (hg.mono hs) (fun z hz => he z (hs hz)) (weeds_spread_mono hd hs)
  · exact .snd X g hX hb (hg.mono hs) (fun z hz => he z (hs hz)) (weeds_spread_mono hd hs)

private lemma weeds_wide_mono {L : ℕ → Type} [∀ i, AddCommGroup (L i)]
    {s : Digit.Scale} {y : (Tilt p (Cp p)) → OShell p L} (h : WideMovesOn s S W y) (hs : V ⊆ W) :
    WideMovesOn s S V y := by
  rcases h with h | ⟨⟨a,b,e,c,t⟩,g,f⟩
  · exact .inl (h.mono hs)
  · exact .inr ⟨⟨a,b,e,c,t.mono fun _ hi => weeds_shows_mono hi hs⟩,
      fun x hx => g x (hs hx),fun z hz => f z (hs hz)⟩

end

namespace Ordinary
lemma strong_weeds (o : OrdFrame) : (strong o).Weeds := by
  intro p S V W hs A x hx
  cases hx with
  | mk D y hy q => exact MotionPlus.mk D y (weeds_wide_mono hy hs) fun z hz => q z (hs hz)

end Ordinary

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
