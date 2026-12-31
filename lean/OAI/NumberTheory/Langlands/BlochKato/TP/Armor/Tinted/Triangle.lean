module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Tinted.Form
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Chevron

/-!
# Triangle equation on the nose (at any common bill)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open Studio

open Fabric

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
variable {F : Fabric R (Paint K)}
variable {p : ℕ} [Fact p.Prime] {x y : ℕ} {e : Seam K} {d : Paint K}
variable {G : Fabric R (Paint K)} {m n : ℕ} {L : GField} {d' : Paint K}
variable {l h b : ℝ} {S : Finset (Place ℚ)}
variable {I : Type} [Fintype I] [DecidableEq I] {ρ : AbsGal ℚ → Matrix I I ℤ_[p]}
variable {f : Matrix I I (F.Op F {seam x y e} d)}

variable {z : ℕ} {e' e'' : Seam K} {d'' : Paint K}
variable {g : Matrix I I (F.Op F {seam y z e'} d')}
variable {w : Matrix I I (F.Op F {seam x z e''} d'')}

lemma Tinted.triangle (hf : Tinted m ρ f) (hg : Tinted m ρ g) (hw : Tinted m ρ w)
    (hr : Sound ρ S) (hc : Clips (p^m) F) (ha : Echo F) (hb : Chevron F)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (he : Neat e) (he' : Neat e') (he'' : Neat e'')
    (ht : Triad e.flip e' e'')
    {C} (hm : Ringing F C)
    (cf : F.Covers {seam x y e} C) (cg : F.Covers {seam y z e'} C)
    (cw : F.Covers {seam x z e''} C)
    {t} (hl : d'+d ≤ t) (hl' : d'' ≤ t) (i k : I) :
    (∑ j, ((f i j).restrict cf).comp ((g j k).restrict cg)).pay hl =
      ((w i k).restrict cw).pay hl' := by
  let L := hr.banner m
  apply ((ha.hears hxy he cf hm L).and (ha.hears hyz he' cg hm L)).detect
  rintro D cd ⟨⟨σ,cs⟩,⟨τ,ct⟩⟩
  obtain ⟨a,h₁⟩ := L.surjective_proj σ
  obtain ⟨b,h₂⟩ := L.surjective_proj τ
  have cst := hb.hue hxy hyz hxz he he' he'' ht cs ct
  have h₃ : L.proj (a*b) = σ*τ := by rw [map_mul, h₁,h₂]
  rw [Op.restrict_pay, Op.restrict_pay, Op.restrict_restrict]
  exact ((hf.dot hg hr le_rfl he he' cf cg cd cs ct h₁ h₂ i k).pay hl).unique
    ((hw.eval hr le_rfl he'' _ cst h₃ i k).pay hl') hc

