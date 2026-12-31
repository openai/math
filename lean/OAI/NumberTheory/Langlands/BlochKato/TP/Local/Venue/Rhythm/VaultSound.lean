module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Rhythm.Linked.VaultTest
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Rhythm.Shuttle
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Rhythm.Image
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Close

/-!
# Soundness of the vault test from exact image estimates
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


variable {g} {I J : Gap p}

local notation "f" => g.deposit I J

private lemma Fits.pays {j} {u v} (h : g.Fits I J j u v) :
    g.Pays j (f u) (f v) := by
  intro z
  obtain ⟨w,hw⟩ := h (LinearMap.mem_range_self _ z)
  refine ⟨w,?_⟩
  rw [pay_deposit, pay_deposit,map_mul,Hom.mul_f,LinearMap.comp_apply,hw,
      ← LinearMap.comp_apply,← Hom.mul_f,← map_mul,← mul_assoc,Duet.gap_mul_self]

private lemma FitsAll.dvd {u v} (h : g.FitsAll I J u v) (hs : (f u).Stable) :
    f u ∣ f v :=
  g.X.stable_dvd hs (fun n d _ ht => (h n d ht).pays)

private lemma FitsAll.dvd_pow {u v} {k : ℕ} (h : g.FitsAll I J (u ^ k) v) (hs : (f u).Stable) :
    (f u)^k ∣ f v :=
  pay_pow hs _ (fun n d _ ht => by rw [← map_pow]; exact (h n d ht).pays)


private lemma assoc {A : Type} [CommRing A] {a b : A} (hr : IsRegular a)
    (h : a ∣ b) (k : b ∣ a) : Associated a b := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,hv⟩ := k
  have e : u*v=1 := hr.left (by dsimp; rw [← mul_assoc,← hv,mul_one])
  exact ⟨⟨u,v,e,(mul_comm ..).trans e⟩,rfl⟩

namespace Linked

variable {b : ℝ} (hl : g.Linked b)
variable {i : ℤ}

local notation "T" => WittVector.teichmuller p
local notation "B" => hl.test I J i
local notation "H" => b / I.slow

private lemma denom {a : TiltO p} (ha : a ≠ 0) :
    ∃ n : ℕ, (B).x (T a) ∣ (B).Z ^ n :=
  let ⟨n,h⟩ := R.teich_denom ha
  ⟨n,(map_pow (B).x (z p) n) ▸ map_dvd (B).x h⟩

public lemma mask {S : Finset (TopologicalSpace.Clopens (Gp p))} (F : GField)
    (h : ∀ U ∈ S, ∃ s, ico p F s = U) {a : TiltO p} (ha : a ≠ 0)
    (hc : 4*H * F.toll ⟨p,Fact.out⟩ < tv a) : (B).MaskBound S ((B).x (T a)) := by
  refine ⟨hl.denom ha, fun U hU => ?_⟩
  obtain ⟨s,rfl⟩ := h U hU
  obtain ⟨c,hc⟩ := hl.mask_lift I J F ha hc s
  exact ⟨c,((hl.enough I J).shows_iff (hl.resolves I J F s)).mp hc⟩

private lemma stable : (B).Z.Stable :=
  (g.tight_x (p_ne p)).stable I J

variable (hw : W.Flat p) (sh : g.Shuttle I J i (b / I.slow))
include sh

public lemma ratio {a : TiltO p} (ha : a ≠ 0) (h : H < tv a) :
    (B).RatioBound ((B).x (T a)) := by
  refine ⟨hl.denom ha, fun k => ?_⟩
  have := (sh.zY a h k).dvd_pow ((g.tight_x (p_ne p)).stable I J)
  rw [map_mul,map_pow] at this
  exact this

private lemma ratio' : ∃ c, (B).RatioBound c :=
  let ⟨n,hn⟩ := exists_nat_gt H
  ⟨_,hl.ratio sh (pow_ne_zero n (p_ne p)) (by simpa [tv_pow (p_ne p)])⟩

private lemma ratio_rev : ∃ c : ℕ, ∀ k : ℕ, (B).Y^k ∣ (B).Z^(k+c) := by
  obtain ⟨c,hc⟩ := exists_nat_gt H
  refine ⟨c, fun k => ?_⟩
  have := (sh.yZ c k hc).dvd_pow ((g.tight_y (p_ne p) i).stable I J)
  rw [map_pow] at this
  exact this

include hw

public lemma clean {j : ℤ} (h : H < (p:ℝ)^j) : (B).Clean j := by
  intro k hk
  have hp : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hk := h.trans_le (zpow_le_zpow_right₀ hp.le hk)
  have hs := (g.tight_xi hw k).stable I J
  exact assoc hs.regular ((sh.xLeg k hk).dvd hs)
    ((sh.yLeg k hk).dvd ((g.tight_yxi hw i k).stable I J))


private lemma close (j : ℕ) (hj : H < (p:ℝ)^(j:ℤ)) : (B).Close := by
  refine R.close B j (hl.stable.regular) (hl.ratio' sh) ?_
  intro a a' v ha hv
  obtain ⟨F,hF⟩ := sh.leg a a' v ha hv j hj
  obtain ⟨k,hk⟩ := exists_nat_gt (4*H * F.toll ⟨p,Fact.out⟩)
  let s := ({F.localProj (base p) v} : Set F.G)
  obtain ⟨m,hm⟩ := hl.power_mask I J F k hk s
  refine ⟨ico p F s, k+k, (B).Z^k * m,
    mem_ico.mpr (Set.mem_singleton _), ?_, ?_⟩
  · rw [pow_add,map_mul,map_mul,mul_assoc]
    exact congrArg _ (((hl.enough I J).shows_iff (hl.resolves I J F s)).mp hm)
  refine hl.mask_power F k hk v hm ((g.tight_xi hw j).stable I J) ?_
  intro r s n d t ht
  have h := (hF r s n d ht).pays
  rw [map_mul,map_sub] at h
  exact h

public lemma sound : (B).Sound := by
  have hp : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt H hp
  rw [← zpow_natCast] at hj
  exact ⟨g.regular_p hw, (g.tight_x (p_ne p)).regular_mod hw, g.complete hw I J,
    (hl.enough I J).mask_bot,(hl.enough I J).mask_top,
    (hl.enough I J).mask_inf,(hl.enough I J).mask_compl,
    hl.close hw sh j hj, hl.ratio' sh, hl.ratio_rev sh, j, hl.clean hw sh hj⟩

end Linked

end Rhythm
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue
