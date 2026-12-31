module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Rhythm.PrismView
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Rhythm.Blend

/-!
# Masks in the prism
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue

open Studio DC BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R₀ : Type} [Ring R₀]
  {p : ℕ} [Fact p.Prime] {W : Warp R₀ (Paint K)}
  {V : Venue p W}

namespace Rhythm

variable (g : V.Rhythm)


variable (I J : Gap p)
local notation "T" => WittVector.teichmuller p

@[expose] public def ypay (i : ℤ) : AinfC p →+* g.vault I J :=
  (g.deposit I J).comp (Duet.y p i)

lemma stamp_self (F : GField) (r s : F.G) :
    g.stamp I J F r s * g.stamp I J F r s = g.stamp I J F r s := by
  rw [stamp,← map_mul,Duet.tag_mul_self]

lemma stamp_mul {F : GField} {r s r' s' : F.G} (h : (r,s) ≠ (r',s')) :
    g.stamp I J F r s * g.stamp I J F r' s' = 0 := by
  rw [stamp,stamp,← map_mul,Duet.tag_tag p h,map_zero]

open Classical

private def emblem (F : GField) (S : Set F.G) (σ : F.G) : g.vault I J :=
  ∑ r, ∑ s, if r⁻¹ * σ * s ∈ S then g.stamp I J F r s else 0

private lemma emblem_stamp (F : GField) (S : Set F.G) (σ r s : F.G) :
    g.emblem I J F S σ * g.stamp I J F r s =
      if r⁻¹ * σ * s ∈ S then g.stamp I J F r s else 0 := by
  simp only [emblem, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_eq_single r, Finset.sum_eq_single s, stamp_self]
  · intro s' _ h
    rw [stamp_mul _ _ _ (by simpa),ite_self]
  · simp
  · intro r' _ h
    refine Finset.sum_eq_zero fun s' _ => ?_
    rw [stamp_mul _ _ _ (by simp [h]),ite_self]
  · simp

variable {g} {b : ℝ} (hl : g.Linked b) (F : GField)

public lemma Linked.mask_lift
    {c : TiltO p} (hc : c ≠ 0) (cost : 4*(b/I.slow) * F.toll ⟨p,Fact.out⟩ < tv c)
    (S : Set F.G) :
    ∃ a, (hl.prism I J).Shows F (ico p F S) (g.xpay I J (T c)) a := by
  obtain ⟨a,ha⟩ := hl.blend_colors F (g.emblem I J F S) hc cost
  refine ⟨a, fun v => ⟨?_,?_⟩⟩
  · intro hv r s i hi
    rw [sub_mul,map_sub, map_mul, ha i _ hi, ← map_mul,
      mul_assoc, emblem_stamp, ite_eq_left, xpay, RingHom.comp_apply, sub_self]
    rwa [← label_eq_iff.mp rfl]
  · intro hv r s i hi
    rw [map_mul, ha i _ hi, ← map_mul, mul_assoc, emblem_stamp, ite_eq_right, mul_zero, map_zero]
    rwa [← label_eq_iff.mp rfl]

public lemma Linked.power_mask
    (m : ℕ) (cost : 4*(b/I.slow) * F.toll ⟨p,Fact.out⟩ < m)
    (S : Set F.G) :
    ∃ a, (hl.prism I J).Shows F (ico p F S) ((g.zed I J) ^ m) a := by
  change ∃ a, (hl.prism I J).Shows F (ico p F S) ((g.xpay I J (T (Tilt.pFlat p))) ^ m) a
  rw [← map_pow, ← map_pow]
  exact hl.mask_lift I J F (pow_ne_zero m (p_ne p)) (by
    simpa [tv_pow (p_ne p)] using cost) S

public lemma Linked.resolves (S : Set F.G) :
    (hl.prism I J).Resolves F (ico p F S) :=
  let ⟨m,hm⟩ := exists_nat_gt (4*(b/I.slow) * F.toll ⟨p,Fact.out⟩)
  let ⟨a,ha⟩ := hl.power_mask I J F m hm S
  ⟨_, a, m, dvd_refl _, ha⟩

public lemma Linked.enough :
    (hl.prism I J).Enough := by
  intro U
  obtain ⟨F,S,rfl⟩ := (eventually_ico U).exists
  exact ⟨F,hl.resolves I J F S⟩

end Rhythm
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue
