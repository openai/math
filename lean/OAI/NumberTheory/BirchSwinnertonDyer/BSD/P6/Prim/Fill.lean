module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Generate

/-!
# Refining badges
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

variable [Palette] {m D k : ℕ}

namespace Spray

def fill [NeZero D] (h : m ∣ D) (a : Paint m) : Finset (Gd D) :=
  Finset.univ.filter (fun x => gMod h x = a.val.val)

@[simp] theorem mem_fill [NeZero D] (h : m ∣ D) (a : Paint m) (x) :
    x ∈ fill h a ↔ gMod h x = a.val.val := by simp [fill]

theorem fiber [NeZero D] (hD : D = k*m) (h : m ∣ D) (a : Paint m) (P) :
    k • P = badge a ↔ ∃ x ∈ fill h a, tor D x = P := by
  constructor
  · intro hp
    obtain ⟨x,rfl⟩ := (tor_range (NeZero.ne D) P).mpr (by
      rw [hD,mul_comm,mul_smul,hp]; exact smul_tor _)
    rw [tor_drop hD (NeZero.ne D)] at hp
    exact ⟨x,(mem_fill ..).mpr (tor_injective
      (ne_zero_of_dvd_ne_zero (NeZero.ne D) h) hp),rfl⟩
  · rintro ⟨x,hx,rfl⟩
    rw [tor_drop hD (NeZero.ne D),(mem_fill ..).mp hx]; rfl

def pick {D : ℕ} (x : Gd D) : Gauss ℤ := (gCast_mod_surjective D x).choose

@[simp] theorem pick_spec (x : Gd D) : gCast _ (pick x) = x :=
  (gCast_mod_surjective D x).choose_spec

theorem divide [NeZero D] (hD : D = k*m) {π r : Gauss ℤ} (hk : π*r=k) (x : Gd D) :
    π ∣ pick x ↔ m • cm r (tor D x) = 0 := by
  have h : r*m ≠ 0 := right_ne_zero_of_mul (a:=π) (by
    rw [← mul_assoc,hk,←Nat.cast_mul,←hD]
    exact_mod_cast NeZero.ne D)
  rw [cm_tor,←map_nsmul,map_eq_zero_iff _ (tor_injective (NeZero.ne D))]
  rw [nsmul_eq_mul,←mul_assoc,mul_comm _ (gCast _ r)]
  rw [←mul_dvd_mul_iff_left h]
  rw [show r*m*π = D by rw [mul_comm _ π, ←mul_assoc,hk,←Nat.cast_mul,←hD],
    ←gCast_mod_eq_zero,map_mul,map_mul,map_natCast,pick_spec]

theorem cm_comp {π r : Gauss ℤ} (hk : π*r=k) (P) : cm π (cm r P) = k • P := by
  change (cm π * cm r) P = _
  rw [← map_mul,hk,map_natCast]
  simp

theorem div_fiber [NeZero m] {π : Gauss ℤ} {b : Paint m} (hb : gCast _ π = b.val.val)
    (a : Paint m) (P) :
    P = badge (a/b) ↔ cm π P = badge a ∧ m • P = 0 := by
  have h := cm_badge b (a/b) π hb
  rw [mul_div_cancel] at h
  rw [←h]
  constructor
  · rintro rfl; exact ⟨rfl,smul_tor _⟩
  · rintro ⟨hc,hp⟩
    obtain ⟨x,rfl⟩ := (tor_range (NeZero.ne m) P).mpr hp
    rw [badge,cm_tor,cm_tor,hb,(tor_injective (NeZero.ne m)).eq_iff] at hc
    rw [b.val.isUnit.mul_right_inj] at hc
    rw [hc]; rfl

open Classical in
def cut [NeZero D] (h : m ∣ D) (a : Paint m) (π : Gauss ℤ) :=
  (fill h a).filter (fun x => π ∣ pick x)

@[simp] theorem mem_cut [NeZero D] (h : m ∣ D) (a : Paint m) (π : Gauss ℤ) (x : Gd D) :
    x ∈ cut h a π ↔ x ∈ fill h a ∧ π ∣ pick x := by simp [cut]

theorem fiber_cut [NeZero D] (hD : D = k*m) (h : m ∣ D) {π r : Gauss ℤ}
    (hk : π*r=k) {b : Paint m} (hb : gCast _ π = b.val.val) (a : Paint m) (P) :
    cm r P = badge (a/b) ↔ ∃ x ∈ cut h a π, tor D x = P := by
  have : NeZero m := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne D) h⟩
  rw [div_fiber hb,cm_comp hk, fiber hD h]
  simp_rw [mem_cut,divide hD hk]
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,h⟩; exact ⟨x,⟨hx,h⟩,rfl⟩
  · rintro ⟨x,⟨hx,h⟩,rfl⟩; exact ⟨⟨x,hx,rfl⟩,h⟩

theorem pick_coprime [NeZero D] (h : m ∣ D) (a : Paint m) {x} (hx : x ∈ fill h a) :
    (gNorm (pick x)).Coprime m := by
  rw [←isUnit_gCast_mod_norm, ←gMod_cast h, pick_spec,(mem_fill ..).mp hx]
  exact a.val.isUnit

theorem unit_iff [NeZero D] (hD : D = k*m) (h : m ∣ D) (a : Paint m)
    {x} (hx : x ∈ fill h a) :
    IsUnit x ↔ (gNorm (pick x)).Coprime k := by
  subst D
  have he := isUnit_gCast_mod_norm (d:=k*m) (pick x)
  rwa [pick_spec,Nat.coprime_mul_iff_right,and_iff_left (pick_coprime h a hx)] at he

def refiner [NeZero D] (h : m ∣ D) (a : Paint m) (hd : gConductor ∣ m)
    {x} (hx : x ∈ fill h a) (hu : IsUnit x) : Paint D :=
  ⟨hu.unit, mem_mainGroup_of_drop hd h (by
    rw [show dropLabel h hu.unit = a.val from Units.ext ((mem_fill ..).mp hx)]
    exact a.prop)⟩

end Spray
open Spray

/-- Every refining lift is primary if the levels have the same support. -/
theorem badge_lift [NeZero D] (hD : D = k*m) (hd : gConductor ∣ m)
    (hk : ∀ q : Primes, q.val ∣ k → q.val ∣ m) (a : Paint m)
    {P} (hP : k • P = badge a) :
    ∃ b : Paint D, badge b = P ∧ dropPaint (show m ∣ D from hD ▸ dvd_mul_left ..) b = a := by
  have h : m ∣ D := hD ▸ dvd_mul_left ..
  obtain ⟨x,hx,rfl⟩ := (fiber hD h a P).mp hP
  have hu : IsUnit x := (unit_iff hD h a hx).mpr (Nat.coprime_of_dvd fun q hq ha hb =>
    hq.coprime_iff_not_dvd.mp ((pick_coprime h a hx).of_dvd_left ha) (hk ⟨q,hq⟩ hb))
  exact ⟨refiner h a hd hx hu,rfl,Subtype.ext (Units.ext ((mem_fill ..).mp hx))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
