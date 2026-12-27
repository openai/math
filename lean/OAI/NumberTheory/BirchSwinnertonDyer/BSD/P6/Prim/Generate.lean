module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Whole

/-!
# Realizing primaries
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

variable [Palette] {d D : ℕ}

variable {a b : Gauss ℤ} {g h : GalAbs ℚ} {q : Primes}

structure Stamps (g : GalAbs ℚ) (a : Gauss ℤ) : Prop where
  mem : g ∈ gSub
  betaMod {d : ℕ} : d ≠ 0 → (gNorm a).Coprime d → (Prim.betaMod d g).val = gCast _ a

theorem Stamps.mul (hg : Stamps g a) (hh : Stamps h b) : Stamps (g*h) (a*b) where
  mem := gSub.mul_mem hg.mem hh.mem
  betaMod hd hc := by
    rw [map_mul, Nat.coprime_mul_iff_left] at hc
    rw [betaMod_mul, skewU_pos hg.mem, Units.val_mul, hg.betaMod hd hc.1, hh.betaMod hd hc.2,
      map_mul]

theorem Stamps.star (hg : Stamps g a) : Stamps (qbarConj * g * qbarConj⁻¹) (star a) where
  mem := by rw [← gChar_eq_one, map_mul, map_mul, map_inv, (gChar_eq_one _).mpr hg.mem]; simp
  betaMod hd hc := by
    rw [gNorm_star] at hc
    rw [betaMod_conjugate _ _ hg.mem, val_skewU, skew_conj, hg.betaMod hd hc, gCast_star]

theorem Stamps.beta (hg : Stamps g a) (p : Primes) (hp : (gNorm a).Coprime p.val) :
    (Prim.beta p g).val = gCast _ a :=
  gRed_ext p fun n => by
    rw [gRed_cast, gRed_beta, hg.betaMod (pow_ne_zero _ p.prop.ne_zero) (hp.pow_right _)]

theorem SplitFrob.stamps (h : SplitFrob q a) : Stamps (ratPlace q).arithFrob a :=
  ⟨h.frob,fun _ hc => h.betaMod (by rwa [h.norm,q.prop.coprime_iff_not_dvd] at hc)⟩

theorem IsInert.stamps (h : IsInert q) : Stamps ((ratPlace q).arithFrob ^ 2) (-q.val) where
  mem := by rw [← gChar_eq_one,map_pow,(gChar_eq_neg _).mpr h.frob]; norm_num
  betaMod _ hc := h.chip (by
    rw [gNorm_neg,gNorm_natCast,sq,Nat.coprime_mul_iff_left,
      q.prop.coprime_iff_not_dvd] at hc
    exact hc.1)

theorem normalize_primary (ha : (gNorm a).Coprime gConductor) :
    ∃ b u g, IsMain b ∧ gNorm u = 1 ∧ a = b * u ∧ Stamps g b := by
  induction hn : gNorm a using Nat.strong_induction_on generalizing a with
  | h n ih =>
    subst n
    by_cases ho : gNorm a = 1
    · exact ⟨1,a,1,isMain_one,ho,(one_mul _).symm,gSub.one_mem,by intros; simp⟩
    obtain ⟨q,hq⟩ : ∃ q : Primes, q.val ∣ gNorm a := by
      obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd ho
      exact ⟨⟨q,hq⟩,hd⟩
    obtain ⟨b,g,hb,hg,hd,hn⟩ : ∃ b g, IsMain b ∧ Stamps g b ∧ b ∣ a ∧ 1 < gNorm b := by
      have hs : Sound q := sound_iff.mpr (q.prop.coprime_iff_not_dvd.mp (ha.of_dvd_left hq))
      rcases split_or_inert hs with ⟨π,h⟩ | h
      · rcases h.split.dvd_gNorm.mp hq with hd|hd
        · exact ⟨_,_,h.main,h.stamps,hd,h.norm.symm ▸ q.prop.one_lt⟩
        exact ⟨_,_,h.main.star,h.stamps.star,hd,h.split.star.norm.symm ▸ q.prop.one_lt⟩
      · exact ⟨_,_,h.main,h.stamps,h.dvd_gNorm.mp hq,by
          simp; exact q.prop.one_lt⟩
    obtain ⟨c,rfl⟩ := hd
    rw [map_mul,Nat.coprime_mul_iff_left] at ha
    have hn' : gNorm c ≠ 0 := by
      intro hz; rw [hz] at ha; exact gConductor_gt_one.ne' (by simpa using ha.2)
    have hl : gNorm c < gNorm (b*c) := by
      rw [map_mul]
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hn') hn
    obtain ⟨b',u,g',hb',hu,rfl,hg'⟩ := ih _ hl ha.2 rfl
    exact ⟨_,_,_,hb.mul hb',hu,(mul_assoc ..).symm,hg.mul hg'⟩

theorem beta_realize (ha : IsMain a) : ∃ g, Stamps g a := by
  obtain ⟨b,u,g,hb,hu,rfl,hg⟩ := normalize_primary ha.coprime
  rw [(hb.mul_iff.mp ha).eq_one hu,mul_one]
  exact ⟨g,hg⟩

theorem IsMain.mainAt (ha : IsMain a) [NeZero d] (hc : (gNorm a).Coprime d) :
    MainAt d a := by
  obtain ⟨g,hg⟩ := beta_realize ha
  exact ⟨chip d g,(hg.betaMod (NeZero.ne d) hc).symm⟩

theorem mainAt_iff [NeZero d] (hd : gConductor ∣ d) :
    MainAt d a ↔ IsMain a ∧ (gNorm a).Coprime d :=
  ⟨fun h => ⟨h.of_dvd hd,h.coprime⟩, fun h => h.1.mainAt h.2⟩

theorem mem_mainGroup_of_mainAt {x : GLabel d} (hx : gCast _ a = x.val)
    (ha : MainAt d a) : x ∈ mainGroup d := by
  obtain ⟨y,hy⟩ := ha
  rw [Units.ext (hx.symm.trans hy)]; exact y.prop

theorem IsMain.mem_mainGroup [NeZero d] (ha : IsMain a) {x : GLabel d}
    (hx : gCast _ a = x.val) : x ∈ mainGroup d := by
  apply mem_mainGroup_of_mainAt hx
  apply ha.mainAt
  rw [← isUnit_gCast_mod_norm,hx]; exact x.isUnit

theorem isMain_of_paint [NeZero d] (hd : gConductor ∣ d) {x : Paint d}
    (hx : gCast _ a = x.val.val) : IsMain a :=
  ((mainAt_iff hd).mp ⟨x,hx⟩).1

theorem mem_mainGroup_of_drop [NeZero D] (hd : gConductor ∣ d) (h : d ∣ D)
    {x : GLabel D} (hx : dropLabel h x ∈ mainGroup d) : x ∈ mainGroup D := by
  have : NeZero d := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne D) h⟩
  obtain ⟨a,ha⟩ := gCast_mod_surjective D x.val
  exact (isMain_of_paint hd (x := ⟨_,hx⟩) (a := a) (by
    rw [← gMod_cast h,ha]; rfl)).mem_mainGroup ha

theorem mem_mainGroup [NeZero d] (hd : gConductor.Coprime d) (x : GLabel d) :
    x ∈ mainGroup d := by
  obtain ⟨a,h,ha⟩ := exists_mainAt hd x.val
  exact IsMain.mem_mainGroup h ha

theorem betaMod_onto [NeZero d] (hd : gConductor.Coprime d) (x : GLabel d) :
    ∃ g ∈ gSub, betaMod d g = x := by
  obtain ⟨g,h⟩ := mem_mainGroup hd x
  exact ⟨g,g.prop,h⟩

private theorem beta_lift {p : Primes} (u : (Gauss ℤ_[p])ˣ)
    (h : ∀ n, redLabel p n u ∈ mainGroup _) :
    ∃ g ∈ gSub, beta p g = u := by
  let S (n : ℕ) := {g | g ∈ gSub ∧ redLabel p n (beta p g) = redLabel p n u}
  have hc (n : ℕ) : IsClosed (S n) := gSub.isClosed.inter
    (isClosed_eq ((continuous_redLabel ..).comp (continuous_beta p)) continuous_const)
  have he (n : ℕ) : (S n).Nonempty := by
    obtain ⟨g,he⟩ := h n
    exact ⟨g,g.prop,(redLabel_beta ..).trans he⟩
  have hd (n : ℕ) : S (n+1) ⊆ S n := by
    rintro g ⟨hg,h⟩
    refine ⟨hg,?_⟩
    simpa [dropLabel_red] using
      congrArg (dropLabel (pow_dvd_pow _ (Nat.le_succ n))) h
  obtain ⟨g,hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hd he (hc 0).isCompact hc
  rw [Set.mem_iInter] at hg
  exact ⟨g,(hg 0).1,redLabel_ext p fun n => (hg n).2⟩

theorem beta_onto {p : Primes} (hp : Sound p) (u : (Gauss ℤ_[p])ˣ) :
    ∃ g ∈ gSub, beta p g = u :=
  beta_lift u fun n => mem_mainGroup
    ((p.prop.coprime_iff_not_dvd.mpr (sound_iff.mp hp)).symm.pow_right n) _

private theorem pow_mem_mainGroup [NeZero d] (x : GLabel d) :
    x ^ Nat.card (GLabel gConductor) ∈ mainGroup d := by
  have h := dvd_mul_right d gConductor
  obtain ⟨y,rfl⟩ := dropLabel_surjective h x
  let N := Nat.card (GLabel gConductor)
  have e : y^N ∈ mainGroup _ := by
    apply mem_mainGroup_of_drop dvd_rfl (dvd_mul_left ..)
    rw [map_pow, pow_card_eq_one']
    exact Subgroup.one_mem _
  rw [← map_pow]
  exact (dropPaint h ⟨_,e⟩).prop

theorem beta_power (p : Primes) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ u : (Gauss ℤ_[p])ˣ, ∃ g ∈ gSub, beta p g = u ^ N := by
  refine ⟨Nat.card (GLabel gConductor), Nat.card_pos.ne', fun u => beta_lift _ fun n => ?_⟩
  rw [map_pow]
  exact pow_mem_mainGroup _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
