module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Mark

/-!
# Detection law and uniqueness for ordinary motion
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

/-- Colors jointly detect the singleton seam. -/
structure Spark (F : Fabric R (Paint K)) : Prop where
  detect {G : Fabric R (Paint K)} {x y} (hne : x ≠ y)
    {e : Seam K} {l h b : ℝ} (he : e.Sash l h b)
    (L : GField) {d} {f g : G.Op F {seam x y e} d}
    (eq : ∀ σ, f.restrict (hueCover F x y he.nonneg L σ) =
               g.restrict (hueCover F x y he.nonneg L σ)) : f = g

variable {l h b : ℝ}

lemma Mark.unique (hf : Mark m r f) {g : F.Op F {seam x y e} d} (hg : Mark m r g)
    (hs : Spark F) (hr : Focus m r L)
    (hne : x ≠ y) (he : e.Sash l h b) : f = g := by
  apply hs.detect hne he L
  intro σ
  obtain ⟨γ,hγ⟩ := L.surjective_proj σ
  obtain ⟨k,hk⟩ := ZMod.intCast_surjective (PadicInt.toZModPow m (r γ))
  rw [hf.hue hr he.nonneg hγ hk.symm, hg.hue hr he.nonneg hγ hk.symm]


/-- Equivariance with respect to any operator (at the slot). This also
handles varying coefficient digits and transition maps between them.
The detection hypothesis is only needed on the final target. -/
lemma Mark.natural (hf : Mark m r f) {g : G.Op G {seam x y e} d'} (hg : Mark n r g)
    (hs : Spark G) (hr : Focus (max m n) r L) (hne : x ≠ y) (he : e.Sash l h b)
    {a t : Paint K} (w : F.Op G {seam x y e} a) (hl : d+a ≤ t) (hl' : a+d' ≤ t) :
    (w.comp f).pay hl = (g.comp w).pay hl' := by
  apply hs.detect hne he L
  intro σ
  obtain ⟨γ,hγ⟩ := L.surjective_proj σ
  obtain ⟨k,hk⟩ := ZMod.intCast_surjective (PadicInt.toZModPow (max m n) (r γ))
  rw [Op.restrict_pay, Op.restrict_pay,
    Op.restrict_comp w f _ (hueCover F x y he.nonneg L σ),
    Op.restrict_comp g w _ (hueCover G x y he.nonneg L σ)]
  have hlm := le_max_left m n
  have hln := le_max_right m n
  apply natural_scalar k hf.nn hg.nn _ _ _ hl hl'
  · exact hf.hue (hr.lower hlm) he.nonneg hγ (lower_cast hlm hk.symm)
  · exact hg.hue (hr.lower hln) he.nonneg hγ (lower_cast hln hk.symm)


lemma op_eq_of_zero_guard (h : F.Guard C 0) (f g : G.Op F C d) : f = g := by
  have hz {d} (x : F.slot C d) : x = 0 :=
    (F.up_self C d x).symm.trans (h.zero le_rfl (add_zero _).le x)
  ext a t ha x
  exact (hz _).trans (hz _).symm

/-- A single field's color checks suffice. -/
lemma Mark.of_hue (hs : Spark F) (hc : Clips (p^m) F)
    (hne : x ≠ y) (he : e.Sash l h b) (L : GField)
    (check : ∀ (σ : L.G) (g), L.proj g = σ →
      Cash (f.restrict (hueCover F x y he.nonneg L σ)) (PadicInt.toZModPow m (r g))) :
    Mark m r f where
  nn := (check _ 1 rfl).nn
  paint {e'} hn hl k hk := by
    apply hs.detect hne (he.subedge hn hl) L
    intro σ
    by_cases h0 : ∀ z, e'.piece L σ z = 0
    · have h' : e'.piece L σ = 0 := by ext z; exact h0 z
      apply op_eq_of_zero_guard
      apply F.guard_mem _ le_rfl
      simp [h']
    push Not at h0
    obtain ⟨z,hz⟩ := h0
    have hz' : e' z ≠ 0 :=
      ((lt_of_le_of_ne (Seam.piece_nonneg hn L σ z) (Ne.symm hz)).trans_le
        (Seam.piece_le hn L σ z)).ne'

    have hpiece := edgeCover F x y (Seam.piece_nonneg hn L σ) (Seam.piece_mono hl L σ)
    rw [zres, Op.restrict_pay, Op.restrict_id, Op.restrict_restrict,
      ← Op.restrict_restrict f (hueCover F x y he.nonneg L σ) hpiece]
    exact ((check σ _ (e'.monoHue_piece L σ z hz)).restrict hpiece).realizes hc
      (hk z hz').symm

