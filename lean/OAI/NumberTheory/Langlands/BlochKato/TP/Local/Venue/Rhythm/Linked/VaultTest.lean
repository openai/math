module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Rhythm.Resolved

/-!
# The BKF test in the vault: masks are read correctly
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue

open Studio DC BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R₀ : Type} [Ring R₀]
  {p : ℕ} [Fact p.Prime] {W : Warp R₀ (Paint K)}
  {V : Venue p W}


namespace Rhythm.Linked

open TopologicalSpace

variable {g : V.Rhythm} {b : ℝ} (hl : g.Linked b) (I J : Gap p) (j : ℤ)

abbrev test : Test p (g.vault I J) where
  x := g.xpay I J
  y := g.ypay I J j
  mask := (hl.enough I J).mask

private lemma narrow {R : Type} [CommRing R] (mask : Clopens (Gp p) → R)
    (h : ∀ U W, mask (U ⊓ W) = mask U * mask W) {U W : Clopens (Gp p)} (hw : W ≤ U)
    {a x : R} (hx : x ∣ mask U * a) : x ∣ mask W * a := by
  rw [← inf_eq_left.mpr hw,h,mul_assoc]
  exact dvd_mul_of_dvd_right hx _

private lemma clear {R : Type} [CommRing R] (z : R)
    (a t : R) (x : Localization.Away z)
    (h : algebraMap R _ t ∣ x * algebraMap R _ a) :
    ∃ (k : ℕ) (c : R), algebraMap R _ (t*c) = algebraMap R _ (z^k * a) * x := by
  obtain ⟨w,e⟩ := h
  obtain ⟨k,c,hc⟩ := IsLocalization.Away.surj z w
  refine ⟨k,c,?_⟩
  rw [map_mul,← hc,← mul_assoc,← e,map_mul,map_pow]
  ring

private def Unpaid (F : GField) (σ : F.G) (n : ℕ) (a : g.vault I J) : Prop :=
  ∀ i : V.Box, i.n = n → V.Tagged i.n i.s F σ → g.pay I J i a = 0

variable {I J}

private lemma settle {F : GField} {σ : F.G} {n : ℕ} {a : g.vault I J} (k : ℕ)
    (h : Unpaid I J F σ n ((g.zed I J)^k * a)) : Unpaid I J F σ n a := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ',mul_assoc] at h
    exact ih (g.cancel_zed F σ n _ h)

private lemma reads_mask (hw : W.Flat p)
    (F : GField) (σ r s : F.G) (U : Clopens (Gp p))
    (hu : ∀ v, label p F r s v = σ → v ∈ U)
    (n : ℕ) (a : g.vault I J)
    (ha :
      let T := hl.test I J j
      (p : T.S)^n ∣ T.mask U * T.loc a) :
    Unpaid I J F σ n (a * g.stamp I J F r s) := by
  by_cases match_ : ∃ v, label p F r s v = σ
  swap
  · exact fun i _ tag => hl.stamp_zero F σ r s i tag (not_exists.mp match_) a
  obtain ⟨v,rfl⟩ := match_
  let S : Set F.G := {F.localProj (base p) v}
  have sub : ico p F S ≤ U := fun u h => hu u
    (label_eq_iff.mpr ((Set.mem_singleton_iff.mp (mem_ico.mp h)).trans
      (label_eq_iff.mp rfl)))
  let T := hl.test I J j
  have hw' : T.loc ↑(p^n : ℕ) ∣ T.mask (ico p F S) * T.loc a :=
    narrow T.mask (hl.enough I J).mask_inf sub (by rw [map_natCast,Nat.cast_pow]; exact ha)
  obtain ⟨k,c,hc⟩ := clear (g.zed I J) a _ _ hw'
  have show_ := ((hl.enough I J).shows_iff (hl.resolves I J F S)).mpr hc
  apply settle k
  intro i hn tag
  have hz := (show_ v).1 (mem_ico.mpr (Set.mem_singleton _)) r s i tag
  rw [sub_mul,map_sub,sub_eq_zero] at hz
  rw [← mul_assoc, ← hz,mul_assoc _ c]
  ext z
  rw [pay_natCast_mul,← hn,killed hw]
  rfl

lemma badge_mask (hw : W.Flat p) (i : V.Box)
    (F : GField) (σ : F.G) (tag : V.Tagged i.n i.s F σ)
    (r s : F.G) (U : Clopens (Gp p))
    (hu : ∀ v, label p F r s v = σ → v ∈ U)
    (a : g.vault I J)
    (ha :
      let T := hl.test I J j
      (p : T.S)^i.n ∣ T.mask U * T.loc a) :
    g.pay I J i a * (i.l (badge p F r).ind * i.r (badge p F s).ind) = 0 := by
  rw [← g.run_tag, ← pay_mul_dep]
  exact hl.reads_mask j hw F σ r s U hu i.n a ha i rfl tag

end Rhythm.Linked
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue
