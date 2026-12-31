module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Rhythm.Linked
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Prism
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Rhythm.VistaLeg

/-!
# Testing vault equalities by color

A compatible family of tests on branches and tags, indexed by finite
levels and local Galois elements.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue

open Studio DC BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R₀ : Type} [Ring R₀]
  {p : ℕ} [Fact p.Prime] {W : Warp R₀ (Paint K)}
  {V : Venue p W}

namespace Rhythm

variable (g : V.Rhythm)


include g in
lemma tag_res {E F : GField} (h : E ≤ F) {σ : F.G} {n s}
    (tag : V.Tagged n s F σ) : V.Tagged n s E (GField.res h σ) := by
  have le : V.pc F σ ≤ V.pc E (GField.res h σ) :=
    seam_mono _ _ (((V.e.monoHue_piece F σ).res h).le_piece (Seam.piece_le g.nn F σ))
  exact ⟨tag.nonneg.trans le,
    fun d => (tag.le d).trans ((W.F _).den_mono _ (by gcongr))⟩

variable (I J : Gap p)

abbrev stamp (F : GField) (r s : F.G) : g.vault I J :=
  g.deposit I J (Duet.tag p F r s)

def xpay : AinfC p →+* g.vault I J :=
  (g.deposit I J).comp (Duet.x p)

abbrev zed : g.vault I J := g.xpay I J (z p)

lemma sum_stamp (F : GField) : ∑ r, ∑ s, g.stamp I J F r s = 1 := by
  simp only [stamp, ← map_sum]
  rw [Duet.sum_tag,map_one]

def testAt (F : GField) (v : Gp p) : Ideal (g.vault I J) where
  carrier := {a | ∀ (r s : F.G) (i : V.Box), V.Tagged i.n i.s F (label p F r s v) →
    g.pay I J i (a * g.stamp I J F r s) = 0}
  zero_mem' _ _ _ _ := by rw [zero_mul,map_zero]
  add_mem' ha hb _ _ _ hi := by rw [add_mul,map_add,ha _ _ _ hi,hb _ _ _ hi,add_zero]
  smul_mem' _ _ ha _ _ _ hi := by rw [smul_eq_mul,mul_assoc,map_mul,ha _ _ _ hi,mul_zero]

lemma test_mono {E F : GField} (h : E ≤ F) (v) :
    g.testAt I J E v ≤ g.testAt I J F v := by
  intro a ha r s i hi
  have tag := g.tag_res h hi
  rw [res_label] at tag
  rw [stamp, ← Duet.tag_res p h, mul_comm (Duet.tag ..), map_mul (g.deposit I J),
    ← mul_assoc a, map_mul, ha _ _ i tag, zero_mul]

variable {I J}

lemma cancel_zed (F : GField) (σ : F.G) (n : ℕ) (a : g.vault I J)
    (h : ∀ (i : V.Box), i.n = n → V.Tagged i.n i.s F σ →
      g.pay I J i (g.zed I J * a) = 0) :
    ∀ (i : V.Box), i.n = n → V.Tagged i.n i.s F σ → g.pay I J i a = 0 :=
  g.through_cancel F σ (p_ne p) a n h

namespace Linked

variable {g} {b : ℝ} (hl : g.Linked b)

include hl in
lemma stamp_zero (F : GField) (σ r s : F.G) (i : V.Box)
    (tag : V.Tagged i.n i.s F σ) (h : ∀ v, label p F r s v ≠ σ)
    (a : g.vault I J) :
    g.pay I J i (a * g.stamp I J F r s) = 0 := by
  rw [stamp, pay_mul_dep, hl.support i F σ r s tag h,mul_zero]

variable (I J)

include hl

def prism : R.Prism GField (Gp p) (g.zed I J) where
  view := g.testAt I J
  mono := g.test_mono I J
  saturated F v a ha r s i hi :=
    g.cancel_zed F _ i.n _ (fun j _ hj => by rw [← mul_assoc]; exact ha r s j hj)
      i rfl hi
  detect F a ha := by
    apply hl.detect F
    intro i σ tag
    rw [← mul_one a, ← g.sum_stamp I J F]
    simp only [Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
    by_cases h : ∃ v, label p F r s v = σ
    · obtain ⟨v,rfl⟩ := h
      exact ha v r s i tag
    exact hl.stamp_zero F σ r s i tag (not_exists.mp h) a

end Linked
end Rhythm
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue
