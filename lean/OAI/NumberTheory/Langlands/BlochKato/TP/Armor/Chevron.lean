module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Echo
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Triad

/-!
# Color refinement of a triangle guard
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open Studio

open Fabric

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
variable {F : Fabric R (Paint K)} {x y : ℕ} {e : Seam K}

structure Chevron (F : Fabric R (Paint K)) : Prop where
  corner {x y z : ℕ} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    {e f g : Seam K} (he : Neat e) (hf : Neat f) (hg : Neat g)
    (h : Triad e.flip f g) :
    F.Covers {seam x z g} {seam x y e, seam y z f}

omit [MeasurableSpace K] [BorelSpace K] in
lemma triad_hue {f g} (h : Triad e.flip f g) (L : GField) (σ τ : L.G) :
    Triad (e.piece L σ).flip (f.piece L τ) (g.piece L (σ*τ)) := by
  rw [Seam.flip_piece, triad_iff]
  intro u v hu hv
  have cu := e.flip.monoHue_piece L σ⁻¹ u hu.ne'
  have cv := f.monoHue_piece L τ v hv.ne'
  rw [Seam.piece_apply, ite_eq_left cu] at hu ⊢
  rw [Seam.piece_apply, ite_eq_left cv] at hv ⊢
  have cw : color K L (u⁻¹ * v) = σ*τ := by rw [map_mul,map_inv,cu,cv,inv_inv]
  rw [Seam.piece_apply, ite_eq_left cw]
  exact triad_iff.mp h u v hu hv


lemma pairCover {C} {a b : Paint K} (ha : F.Covers {a} C) (hb : F.Covers {b} C) :
    F.Covers {a,b} C := by
  apply Covers.ofGuards
  rintro c (rfl|hc) hn
  · exact ha.guard (F.guard_mem (Set.mem_singleton _) hn)
  · exact hb.guard (F.guard_mem hc hn)

lemma Chevron.hue (hc : Chevron F) {z : ℕ} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    {f g : Seam K} (he : Neat e) (hf : Neat f) (hg : Neat g) (h : Triad e.flip f g)
    {C} {L : GField} {σ τ : L.G}
    (h₁ : F.Covers {seam x y (e.piece L σ)} C)
    (h₂ : F.Covers {seam y z (f.piece L τ)} C) :
    F.Covers {seam x z (g.piece L (σ*τ))} C :=
  (hc.corner hxy hyz hxz (he.piece ..) (hf.piece ..) (hg.piece ..)
    (triad_hue h L σ τ)).trans (pairCover h₁ h₂)

