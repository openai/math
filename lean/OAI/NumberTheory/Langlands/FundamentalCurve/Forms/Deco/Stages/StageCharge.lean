module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Stages.StageTrop
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Charges

/-! Dominance certificates descend, per entry, preserving the catalog. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Stages

open CategoryTheory Sites Filter

variable {k : Type} [Field k] {R : CommAlgCat.{0} k} {d : Deco R}
variable {U : Stages d} {s t : U.S} {B : CommAlgCat.{0} k} {f : B ⟶ R}

lemma res_eq {x y : U.O s} (e : U.toMer s x = U.toMer s y) :
    ∀ᶠ t in atTop, ∃ p : s ≤ t, U.res p x = U.res p y := by
  filter_upwards [toMer_zero (x := x - y) (by rw [map_sub, e, sub_self])] with t ht
  obtain ⟨p,h⟩ := ht
  exact ⟨p, sub_eq_zero.mp (by rw [← map_sub,h])⟩

lemma rr (p : s ≤ t) (x) : U.toMer t (U.res p x) = U.toMer s x :=
  ConcreteCategory.congr_hom (U.res_toMer p) _

lemma ri (p : s ≤ t) (x) : U.res p (U.inc s x) = U.inc t x :=
  ConcreteCategory.congr_hom (U.inc_res p) _

lemma mr (s) (x) : U.toMer s (U.inc s x) = d.mer x :=
  ConcreteCategory.congr_hom (U.inc_toMer s) _

variable (U) in
lemma ratio {a b : R} (hb : IsUnit (d.mer b)) {v} (hv : IsUnit v) {e : ℕ}
    (h : d.mer a = d.mer b * v ^ e) :
    ∀ᶠ t in atTop, IsUnit (U.inc t b) ∧ ∃ w, U.toMer t w = v ∧
      IsUnit w ∧ U.inc t a = U.inc t b * w ^ e := by
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp (hb.mul hv)
  obtain ⟨s,⟨w,hw⟩,⟨c,hc⟩⟩ := ((U.toMer_surj v).and (U.toMer_surj u)).exists
  filter_upwards [
    res_eq (x := U.inc s a) (y := U.inc s b * w ^ e) (by
      rw [mr,map_mul,mr,map_pow,hw,h]),
    res_eq (x := U.inc s b * w * c) (y := 1) (by
      rw [map_mul,map_mul,mr,hw,hc,hu,map_one])] with t ha hc
  obtain ⟨p,ha⟩ := ha
  obtain ⟨_,hc⟩ := hc
  rw [map_mul,map_mul,ri,map_one] at hc
  rw [map_mul,ri,ri,map_pow] at ha
  obtain ⟨hb,hv⟩ := IsUnit.mul_iff.mp (isUnit_iff_exists_inv.mpr ⟨_,hc⟩)
  exact ⟨hb,U.res p w,(rr p w).trans hw,hv,ha⟩

lemma trop_rr (p : s ≤ t) (x) :
    Trop.map (U.toMer t).hom (Trop.map (U.res p).hom x) = Trop.map (U.toMer s).hom x := by
  conv => rhs; rw [← U.res_toMer p]
  exact (Trop.map_comp ..).symm

variable (U) in
lemma charges {A D q} (h : Charges A (f ≫ d.mer) D q) :
    ∀ᶠ s in atTop, ∃ y, Charges A (f ≫ U.inc s) y q ∧ Trop.map (U.toMer s).hom y = D := by
  induction h with
  | @pair a b _ ha hb hu _ he _ hv h =>
    filter_upwards [U.ratio (a := f a) (b := f b) hu hv h] with s h
    obtain ⟨bu,w,ew,wu,r⟩ := h
    exact ⟨_, .pair ha hb bu he wu r, (Trop.map_pair ..).trans (congrArg _ ew)⟩
  | @nonpos D _ hD ht =>
    obtain ⟨s,y,e⟩ := (U.trop_surj D).exists
    filter_upwards [trop_le (a := y) (b := 0) (by rw [e,map_zero]; exact hD)] with t h
    obtain ⟨p,le⟩ := h
    rw [map_zero] at le
    exact ⟨_,.nonpos le ht,(trop_rr p _).trans e⟩
  | add _ _ a b =>
    filter_upwards [a,b] with t ha hb
    obtain ⟨_,ha,rfl⟩ := ha
    obtain ⟨_,hb,rfl⟩ := hb
    exact ⟨_,ha.add hb,map_add ..⟩
  | smul _ hp a =>
    filter_upwards [a] with t ha
    obtain ⟨_,ha,rfl⟩ := ha
    exact ⟨_,ha.smul hp,map_smul ..⟩

public theorem covers_iff {c : Cost B} {D q} :
    c.Covers (f ≫ d.mer) (Trop.map (U.toMer s).hom D) q ↔
      ∃ t, ∃ p : s ≤ t, c.Covers (f ≫ U.inc t) (Trop.map (U.res p).hom D) q := by
  constructor
  · intro h
    obtain ⟨t,⟨y,hy,e⟩,p⟩ := ((U.charges h.2).and (eventually_ge_atTop s)).exists
    obtain ⟨r,p',hr⟩ := (trop_le ((trop_rr p D).trans e.symm).le).exists
    have le : Trop.map (U.res (p.trans p')).hom D ≤ Trop.map (U.res p').hom y := by
      rw [show U.res (p.trans p') = U.res p ≫ U.res p' from (Reg.resO_resO ..).symm]
      exact (Trop.map_comp ..).trans_le hr
    refine ⟨r,p.trans p',?_⟩
    have g := (show c.Covers _ _ _ from ⟨h.1,hy⟩).post (U.res p')
    rw [Category.assoc, U.inc_res] at g
    exact g.le le le_rfl
  · rintro ⟨t,p,g⟩
    have h := g.post (U.toMer t)
    rwa [Category.assoc, U.inc_toMer, trop_rr] at h

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Stages
