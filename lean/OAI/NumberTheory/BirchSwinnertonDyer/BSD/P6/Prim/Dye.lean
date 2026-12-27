module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Norm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Fill

/-!
# Distributions on primary labels
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

open Finset

variable [Palette] {u : Gauss ℤ} {m D k : ℕ}

abbrev dye (u : Gauss ℤ) (a : Paint m) := thetaQ u (badge a)

theorem gal_dye [NeZero m] (u : Gauss ℤ) (a : Paint m) (g : GalAbs ℚ) :
    g (dye u a) = dye (skew g u) (chip m g * skewPaint g a) := by
  rw [dye,gal_thetaQ,gal_badge]

theorem safe_badge [NeZero m] (hd : gConductor ∣ m) (hc : (gNorm u).Coprime m)
    (a : Paint m) : Safe u (badge a) :=
  smul_badge_ne (lt_of_lt_of_le gConductor_gt_one
    (Nat.le_of_dvd (NeZero.pos m) hd)) a hc

theorem dye_ne [NeZero m] (hd : gConductor ∣ m) (hc : (gNorm u).Coprime m)
    (a : Paint m) : dye u a ≠ 0 :=
  (safe_badge hd hc a).theta_ne _

namespace Spray

omit [Palette] in
private lemma calc_prod {X Y : Type} (s : Finset X) (i : X → Y)
    (hi : Function.Injective i) (p : Y → Prop) (hp : ∀ y, p y ↔ ∃ x ∈ s, i x = y)
    (f : Y → Qa) :
    ∏ x ∈ s, f (i x) = ∏ᶠ y : {y // p y}, f y.val := by
  let j (x : s) : {y // p y} := ⟨i x,(hp _).mpr ⟨_,x.prop,rfl⟩⟩
  have hj : Function.Bijective j := by
    refine ⟨fun _ _ e => Subtype.ext (hi (congrArg Subtype.val e)),?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨x,hx,rfl⟩ := (hp y).mp hy
    exact ⟨⟨x,hx⟩,rfl⟩
  rw [←finprod_comp_equiv (Equiv.ofBijective j hj), finprod_eq_prod_of_fintype]
  exact (prod_attach s (fun x => f (i x))).symm

variable [NeZero m] [NeZero D]
    (hD : D = k*m) (h : m ∣ D) (hd : gConductor ∣ m) (hu : Mild u)
    (hc : (gNorm u).Coprime D) (a : Paint m)

include hD hd hu hc

lemma norm_fill :
    ∏ x ∈ fill h a, thetaQ u (tor D x) = dye u a := by
  rw [calc_prod _ _ (tor_injective (NeZero.ne D)) _ (fiber hD h a)]
  have hk : k ∣ D := hD ▸ dvd_mul_right ..
  exact theta_norm_nat ⟨qbarComplex⟩ _ hu (ne_zero_of_dvd_ne_zero (NeZero.ne D) hk)
    (hc.of_dvd_right hk) (safe_badge hd (hc.of_dvd_right h) a)

lemma norm_cut {π r : Gauss ℤ} (e : π*r=k) {b : Paint m} (hb : b.val.val = gCast _ π) :
    ∏ x ∈ cut h a π, thetaQ u (tor D x) = dye u (a/b) := by
  rw [calc_prod _ _ (tor_injective (NeZero.ne D)) _ (fiber_cut hD h e hb.symm a)]
  have hk : k ∣ D := hD ▸ dvd_mul_right ..
  refine theta_normQ hu (right_ne_zero_of_mul (a:=π) ?_) ?_
    (safe_badge hd (hc.of_dvd_right h) (a/b))
  · rw [e]; exact_mod_cast ne_zero_of_dvd_ne_zero (NeZero.ne D) hk
  · have hr : gNorm r ∣ gNorm (k:Gauss ℤ) := map_dvd _ ⟨π,e.symm.trans (mul_comm ..)⟩
    rw [gNorm_natCast] at hr
    exact ((hc.of_dvd_right hk).pow_right _).of_dvd_right hr

omit hD hu hc [NeZero m] in
lemma norm_filter (s : Finset (Gd D))
    (hs : ∀ x, x ∈ s ↔ x ∈ fill h a ∧ IsUnit x) :
    ∏ b : Paint D with dropPaint h b = a, dye u b =
      ∏ x ∈ s, thetaQ u (tor D x) := by
  refine prod_bij (fun b _ => b.val.val) ?_
    (fun _ _ _ _ e => Subtype.ext (Units.ext e)) ?_ (fun _ _ => rfl)
  · intro b hb
    obtain rfl := (mem_filter.mp hb).2
    rw [hs, mem_fill]; exact ⟨rfl,b.val.isUnit⟩
  · intro x hx
    obtain ⟨hm,hu⟩ := (hs _).mp hx
    exact ⟨refiner h a hd hm hu,mem_filter.mpr
      ⟨mem_univ _,Subtype.ext (Units.ext ((mem_fill ..).mp hm))⟩,rfl⟩

end Spray
open Spray

theorem dye_norm [NeZero D] (hD : D = k*m) (h : m ∣ D) (hd : gConductor ∣ m)
    (hk : ∀ q : Primes, q.val ∣ k → q.val ∣ m)
    (hu : Mild u) (hc : (gNorm u).Coprime D) (a : Paint m) :
    ∏ b : Paint D with dropPaint h b = a, dye u b = dye u a := by
  have : NeZero m := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne D) h⟩
  rw [norm_filter h hd a (fill h a),norm_fill hD h hd hu hc]
  refine fun x => (and_iff_left_of_imp fun hx => ?_).symm
  exact (unit_iff hD h a hx).mpr (Nat.coprime_of_dvd fun q hq ha hb =>
    hq.coprime_iff_not_dvd.mp ((pick_coprime h a hx).of_dvd_left ha) (hk ⟨q,hq⟩ hb))

variable {q : Primes} [NeZero D] (hD : D = q.val*m) (h : m ∣ D)
    (hd : gConductor ∣ m) (hq : ¬ q.val ∣ m)
    (hu : Mild u) (hc : (gNorm u).Coprime D) (a : Paint m)

include hD hd hq hu hc
open Classical

theorem dye_norm_inert (hi : IsInert q) :
    ∏ b : Paint D with dropPaint h b = a, dye u b =
      dye u a / dye u (a / chip m ((ratPlace q).arithFrob^2)) := by
  have : NeZero m := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne D) h⟩
  rw [eq_div_iff (dye_ne hd (hc.of_dvd_right h) _),
    norm_filter h hd a (fill h a \ cut h a (-q.val)),
    ←norm_cut hD h hd hu hc a (by simp : (-q.val:Gauss ℤ) * -1 = _) (hi.chip hq),
    prod_sdiff (show cut h a _ ⊆ _ from filter_subset _ _), norm_fill hD h hd hu hc]
  intro x
  rw [mem_sdiff,mem_cut]
  refine and_congr_right (fun hx => ?_)
  rw [and_iff_right hx,unit_iff hD h a hx,Nat.coprime_comm,q.prop.coprime_iff_not_dvd,
    hi.dvd_gNorm]

theorem dye_norm_split {π : Gauss ℤ} (hs : SplitFrob q π) :
    let f := chip m (ratPlace q).arithFrob
    ∏ b : Paint D with dropPaint h b = a, dye u b =
      dye u a * dye u (a / (f * star f)) / (dye u (a/f) * dye u (a/star f)) := by
  intro f
  have : NeZero m := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne D) h⟩
  have hi := hs.split
  have e : π * star π = q.val := hi.mul_star
  have e1 : f.val.val = gCast _ π := hs.chip hq
  have e2 : (star f).val.val = gCast _ (star π) := by rw [gCast_star,←e1]; rfl
  have e3 : (f * star f).val.val = gCast _ (π * star π) := by rw [map_mul,←e1,←e2]; rfl
  have ne := dye_ne hd (hc.of_dvd_right h)
  have sub : cut h a π ∪ cut h a (star π) ⊆ fill h a :=
    union_subset (filter_subset ..) (filter_subset ..)
  have int : cut h a π ∩ cut h a (star π) = cut h a (π * star π) := by
    ext x
    rw [mem_inter,mem_cut,mem_cut,mem_cut]
    exact ⟨fun ⟨⟨h,g⟩,_,k⟩ => ⟨h,hi.coprime.mul_dvd g k⟩, fun ⟨h,d⟩ =>
      ⟨⟨h,dvd_trans (dvd_mul_right ..) d⟩,h,dvd_trans (dvd_mul_left ..) d⟩⟩
  rw [eq_div_iff (mul_ne_zero (ne _) (ne _)),
    norm_filter h hd a (fill h a \ (cut h a π ∪ cut h a (star π))),
    ←norm_cut hD h hd hu hc a e e1,
    ←norm_cut hD h hd hu hc a ((mul_comm ..).trans e) e2,
    ←prod_union_inter, ←mul_assoc,prod_sdiff sub,int,norm_fill hD h hd hu hc,
    norm_cut hD h hd hu hc a ((mul_one _).trans e) e3]
  intro x
  rw [mem_sdiff,mem_union,mem_cut,mem_cut]
  refine and_congr_right (fun hx => ?_)
  rw [and_iff_right hx,and_iff_right hx,unit_iff hD h a hx,Nat.coprime_comm,
    q.prop.coprime_iff_not_dvd,hi.dvd_gNorm]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
