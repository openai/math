module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Tint
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Cash

/-!
# Elementary fixing and restriction rules
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open Studio

open Fabric

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
variable {F : Fabric R (Paint K)}
variable {p : ℕ} [Fact p.Prime] {x y : ℕ} {e : Seam K} {d : Paint K}
variable {G : Fabric R (Paint K)} {m n : ℕ} {r : AbsGal ℚ → ℤ_[p]}
variable {C : Set (Paint K)} {L : GField} {σ : L.G} {d' : Paint K}
variable {f : F.Op F {seam x y e} d}

/-- A finite quotient suffices to read r. -/
def Focus (m : ℕ) (r : AbsGal ℚ → ℤ_[p]) (L : GField) : Prop :=
  ∀ g h, L.proj g = L.proj h →
    PadicInt.toZModPow m (r g) = PadicInt.toZModPow m (r h)

lemma Focus.mono (hr : Focus m r L) {L' : GField} (h : L ≤ L') : Focus m r L' :=
  fun _ _ e => hr _ _ (by simpa only [GField.res_proj] using congrArg (GField.res h) e)

lemma lower_cast (hn : n ≤ m) {a : ℤ_[p]} {k : ℤ} (he : PadicInt.toZModPow m a = k) :
    PadicInt.toZModPow n a = k := by
  rw [← PadicInt.zmod_cast_comp_toZModPow n m hn, RingHom.comp_apply, he, map_intCast]

lemma Focus.lower (hr : Focus m r L) (hn : n ≤ m) : Focus n r L := by
  intro g h e
  rw [← PadicInt.zmod_cast_comp_toZModPow n m hn,
    RingHom.comp_apply, RingHom.comp_apply, hr g h e]

lemma Focus.rev (hr : Focus m r L) : Focus m (fun g => r g⁻¹) L :=
  fun _ _ e => hr _ _ (by rw [map_inv, map_inv, e])

lemma Mark.pay (hf : Mark m r f) (h : d ≤ d') : Mark m r (f.pay h) where
  nn := hf.nn.trans h
  paint hn hl k hk := by
    rw [Op.restrict_pay, hf.paint hn hl k hk, zpay, Op.pay_pay]

lemma Mark.restrict (hf : Mark m r f) {e' : Seam K} (hn : 0 ≤ e') (hl : e' ≤ e) :
    Mark m r (f.restrict (edgeCover F x y hn hl)) where
  nn := hf.nn
  paint hn' hl' k hk := by
    rw [Op.restrict_restrict]
    exact hf.paint hn' (hl'.trans hl) k hk

/-- Cover by a piece. -/
lemma hueCover (F : Fabric R (Paint K)) (x y : ℕ) (hn : 0 ≤ e) (L : GField) (σ : L.G) :
    F.Covers {seam x y e} {seam x y (e.piece L σ)} :=
  edgeCover _ _ _ (Seam.piece_nonneg hn _ _) (Seam.piece_le hn _ _)

/-- Evaluation on a piece. -/
lemma Mark.hue (hf : Mark m r f) (hr : Focus m r L) (hn : 0 ≤ e) {g} (hg : L.proj g = σ)
    {k : ℤ} (hk : PadicInt.toZModPow m (r g) = k) :
    f.restrict (hueCover F x y hn L σ) = k • (Op.id F _).pay hf.nn :=
  hf.paint (Seam.piece_nonneg hn _ _) (Seam.piece_le hn _ _) k fun z hz =>
    (hr _ _ ((e.monoHue_piece L σ z hz).trans hg.symm)).trans hk


lemma Mark.hueCash (hf : Mark m r f) (hr : Focus m r L) (hn : 0 ≤ e)
    {g} (hg : L.proj g = σ) (h : F.Covers {seam x y e} C)
    (hc : F.Covers {seam x y (e.piece L σ)} C) :
    Cash (f.restrict h) (PadicInt.toZModPow m (r g)) := by
  obtain ⟨k,hk⟩ := ZMod.intCast_surjective (PadicInt.toZModPow m (r g))
  refine ⟨hf.nn, k, hk, ?_⟩
  rw [← Op.restrict_restrict f (hueCover F x y hn L σ) hc,
    hf.hue hr hn hg hk.symm, zres, Op.restrict_pay, Op.restrict_id]

lemma revCover (F : Fabric R (Paint K)) (x y : ℕ) (e : Seam K) :
    F.Covers {seam x y e} {seam y x e.flip} := by
  rw [Seam.seam_flip]
  exact Covers.refl F _

lemma ofRevCover (F : Fabric R (Paint K)) (x y : ℕ) (e : Seam K) :
    F.Covers {seam y x e.flip} {seam x y e} := by
  rw [Seam.seam_flip]
  exact Covers.refl F _


lemma Mark.ofRev {g : F.Op F {seam y x e.flip} d}
    (hg : Mark m (fun σ => r σ⁻¹) g) :
    Mark m r (g.restrict (ofRevCover F x y e)) where
  nn := hg.nn
  paint {e'} hn hl k hk := by
    have hc : 0 ≤ e'.flip := Seam.flip_nonneg.mpr hn
    have hl' := Seam.flip_mono hl
    have he := hg.paint hc hl' k (fun z hz => by
      rw [Seam.flip_apply] at hz
      rw [← map_inv]; exact hk _ (right_ne_zero_of_mul hz))
    rw [Op.restrict_restrict, ← Op.restrict_restrict g (edgeCover F y x hc hl')
      (ofRevCover F x y e'), he, zres, Op.restrict_pay, Op.restrict_id]

lemma Mark.rev (hf : Mark m r f) :
    Mark m (fun σ => r σ⁻¹) (f.restrict (revCover F x y e)) where
  nn := hf.nn
  paint {e'} hn hl k hk := by
    have hc : 0 ≤ e'.flip := Seam.flip_nonneg.mpr hn
    have hl' : e'.flip ≤ e := (Seam.flip_mono hl).trans (Seam.flip_flip e).le
    have he := hf.paint hc hl' k (fun z hz => by
      rw [Seam.flip_apply] at hz
      simpa only [map_inv, inv_inv] using hk _ (right_ne_zero_of_mul hz))
    rw [Op.restrict_restrict, ← Op.restrict_restrict f (edgeCover F x y hc hl')
      (ofRevCover F y x e'), he, zres, Op.restrict_pay, Op.restrict_id]

