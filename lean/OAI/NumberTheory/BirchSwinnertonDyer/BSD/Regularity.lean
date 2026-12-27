module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Leg
public import OAI.NumberTheory.BirchSwinnertonDyer.Descends

/-!
# Leg test for regularity

An element of `Mer` comes from `AInf` iff its evaluation at every leg is regular.
We also prepare a version (`LegsDetect.extend`) for a disk.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

variable {p : Nat.Primes}

namespace Common.Hodge.AInf

/-- Approximate divisibility by d, on paying a small extra factor. -/
private lemma d_dvd_mul {j : ℤ} {a : AInf p} (h : ∀ k < j, xi p k ∣ a) (i : ℤ) :
    d p j ∣ d p i * a := by
  rcases le_or_gt j i with le | lt
  · exact dvd_mul_of_dvd_left (d_dvd_d p le) _
  have ij : i ≤ j := lt.le
  clear lt
  induction j, ij using Int.leInduction with
  | base => exact dvd_mul_right _ _
  | succ j _ ih =>
    obtain ⟨r,e⟩ := ih (fun k hk => h k (by omega))
    have dv := dvd_mul_of_dvd_right (h j (by omega)) (d p i)
    rw [e] at dv
    have dr := ((xi_prime p j).dvd_or_dvd dv).resolve_left
      (mt ((xi_dvd_d p j j).mp) (lt_irrefl _))
    rw [e, ← d_mul_xiProd p (show j ≤ j+1 by omega), xiProd_one]
    exact mul_dvd_mul_left _ dr

private lemma red_d_dvd {j : ℤ} {a : AInf p} (h : ∀ k < j, xi p k ∣ a) :
    red (d p j) ∣ red a := by
  let q (i : ℤ) : ℝ := (p : ℝ)^i / (p - 1 : ℝ)
  let v := Tilt.v (red a).val
  have le (i : ℤ) : (q j : WithTop ℝ) ≤ ↑(q i) + v := by
    rw [show (↑(q j) : WithTop ℝ) = _ from (valp_red_d p j).symm,
      show (↑(q i) : WithTop ℝ) = _ from (valp_red_d p i).symm]
    unfold v
    rw [← AddValuation.map_mul]
    refine (valp_le_iff_dvd p _ (red (d p i) * red a)).mpr ?_
    exact (map_mul red ..).symm ▸ map_dvd red (d_dvd_mul h i)
  refine (valp_le_iff_dvd p _ _).mp ?_
  change Tilt.v _ ≤ v
  rw [valp_red_d]
  change (q j : WithTop ℝ) ≤ v
  generalize v = v at *
  induction v using WithTop.recTopCoe with
  | top => exact le_top
  | coe v =>
    rw [WithTop.coe_le_coe]
    by_contra! hv
    have hp : (1 : ℝ) < p := by exact_mod_cast p.2.one_lt
    obtain ⟨i,hi,-⟩ := exists_mem_Ioc_zpow (mul_pos (sub_pos.mpr hv) (sub_pos.mpr hp)) hp
    have lt : q i < q j - v := (div_lt_iff₀ (sub_pos.mpr hp)).mpr hi
    exact (le i).not_gt (by rw [← WithTop.coe_add, WithTop.coe_lt_coe]; exact lt_sub_iff_add_lt.mp lt)

/-- Divisibility by d can be tested on all lower leg factors. -/
lemma d_dvd_iff (j : ℤ) (a : AInf p) : d p j ∣ a ↔ ∀ i < j, xi p i ∣ a := by
  refine ⟨fun h i hi => (xi_dvd_d_of_lt p hi).trans h, fun h => ?_⟩
  refine (pair (red_d_ne_zero p j)).closed a (fun n => ?_)
  induction n generalizing a with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := red_d_dvd h
    obtain ⟨b,rfl⟩ := red_surjective p b
    obtain ⟨c,hc⟩ := (red_eq_zero (a - d p j * b)).mp (by rw [map_sub, hb, map_mul, sub_self])
    have hd (i) (hi : i < j) : xi p i ∣ c := by
      rw [← (pair (red_xi_ne_zero p i)).cancel', ← hc]
      exact dvd_sub (h i hi) (dvd_mul_of_dvd_left (xi_dvd_d_of_lt p hi) _)
    obtain ⟨e,he⟩ := ih c hd
    refine ⟨b + p * e, ?_⟩
    rw [pow_succ', mul_add, ← sub_sub, hc, mul_left_comm _ (p : AInf p), ← mul_sub]
    exact mul_dvd_mul_left _ he

end Common.Hodge.AInf

namespace P4.Disk

open Common Hodge

section
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Divisibility by d can be tested on the low legs. -/
def LegsDetect (d : R) (j : ℤ) (e : ∀ i, i < j → R →+* BDRPlus p) : Prop :=
  ∀ a, (∀ i hi, e i hi d ∣ e i hi a) → d ∣ a

lemma legsDetect_d (p : Nat.Primes) (j : ℤ) :
    LegsDetect (AInf.d p j) j (fun i _ => legPlus p i) := by
  intro a h
  rw [AInf.d_dvd_iff]
  intro i hi
  exact (thick_legPlus p i).reflects a
    ((map_dvd _ (AInf.xi_dvd_d_of_lt p hi)).trans (h i hi))

namespace LegsDetect
variable {d : R} {j : ℤ} {e : ∀ i, i < j → R →+* BDRPlus p}

lemma extend (h : LegsDetect d j e) {f : R →+* S} (t : Thick p d f)
    (e' : ∀ i, i < j → S →+* BDRPlus p) (he : ∀ i hi a, e' i hi (f a) = e i hi a) :
    LegsDetect (f d) j e' := by
  intro b hb
  obtain ⟨n,a,ha⟩ := t.clears b
  have hd : d ∣ a := by
    apply h
    intro i hi
    rw [← he, ← he, ← sub_sub_self ((p : S)^n * b) (f a)]
    rw [map_sub]
    refine dvd_sub ?_ (map_dvd _ ha)
    rw [map_mul]
    exact dvd_mul_of_dvd_right (hb i hi) _
  have ht := dvd_add ha (map_dvd f hd)
  rw [sub_add_cancel] at ht
  exact (t.unit.pow n).dvd_mul_left.mp ht

/-- Regularity test. -/
lemma regular (h : LegsDetect d j e) (f : R →+* S) (hd : IsUnit (f d))
    (ev : ∀ i, i < j → S →+* BDR p)
    (he : ∀ i hi a, ev i hi (f a) = algebraMap _ _ (e i hi a))
    (x : S) (hx : ∀ i hi, ev i hi x ∈ BDR.plus p)
    (n : ℕ) (hn : f d ^ n * x ∈ Set.range f) :
    x ∈ Set.range f := by
  induction n with
  | zero => simpa only [pow_zero, one_mul] using hn
  | succ n ih =>
    obtain ⟨a,ha⟩ := hn
    have dv : d ∣ a := by
      apply h
      intro i hi
      obtain ⟨b,hb⟩ := (BDR.mem_plus p _).mp (hx i hi)
      refine ⟨(e i hi d)^n * b, BDRPlus.inj p ?_⟩
      rw [map_mul, map_mul, map_pow, hb, ← he, ← he,
        ha, map_mul, map_pow, pow_succ', mul_assoc]
    obtain ⟨b,rfl⟩ := dv
    rw [map_mul, pow_succ', mul_assoc] at ha
    exact ih ⟨b, hd.mul_left_cancel ha⟩

end LegsDetect
end

namespace Mer

lemma mem_of_regular (x : Mer p) (h : ∀ i, eval p i x ∈ BDR.plus p) :
    x ∈ Set.range (of p) := by
  obtain ⟨j,n,a,ha⟩ := clear x
  exact (legsDetect_d p j).regular _ (isUnit_d p j) (fun i _ => eval p i)
    (fun i _ => eval_of p i) x (fun i _ => h i) n ⟨a,ha.symm⟩

lemma mem_iff (x : Mer p) : x ∈ Set.range (of p) ↔ ∀ i, eval p i x ∈ BDR.plus p :=
  ⟨by
    rintro ⟨a,rfl⟩ i
    exact (BDR.mem_plus p _).mpr ⟨_, (eval_of p i a).symm⟩,
   mem_of_regular x⟩

lemma unit_of_regular {x : Mer p} (u : IsUnit x)
    (h : ∀ i, ∃ v : (BDRPlus p)ˣ, eval p i x = algebraMap _ _ (v : BDRPlus p)) :
    ∃ w : (AInf p)ˣ, x = of p w := by
  obtain ⟨x,rfl⟩ := u
  have ex : (x : Mer p) ∈ Set.range (of p) := by
    refine mem_of_regular _ fun i => ?_
    obtain ⟨v,hv⟩ := h i
    exact (BDR.mem_plus p _).mpr ⟨_,hv.symm⟩
  have ey : (↑(x⁻¹) : Mer p) ∈ Set.range (of p) := by
    refine mem_of_regular _ fun i => ?_
    obtain ⟨v,hv⟩ := h i
    refine (BDR.mem_plus p _).mpr ⟨↑(v⁻¹), (x.isUnit.map (eval p i)).mul_left_cancel ?_⟩
    rw [← map_mul, hv, ← map_mul, Units.mul_inv, Units.mul_inv, map_one, map_one]
  obtain ⟨a,ha⟩ := ex
  obtain ⟨b,hb⟩ := ey
  have hu : a * b = 1 := of_injective p (by rw [map_mul, ha, hb, Units.mul_inv, map_one])
  exact ⟨Units.mkOfMulEqOne a b hu, ha.symm⟩

variable {ι κ : Type*}

lemma descends_iff (M : Matrix ι κ (Mer p)) :
    M.Descends (of p) ↔
      ∀ i, (M.map (eval p i)).Descends (algebraMap (BDRPlus p) (BDR p)) :=
  ⟨fun h i => h.map_of_comm (legPlus p i) _ (RingHom.ext (eval_of p i)),
    fun h => .of_entry fun k l => mem_of_regular _ (fun i => (h i).entry k l)⟩

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma descends_iso_iff (A : MIso ι κ (Mer p)) :
    A.Descends (of p) ↔
      ∀ i, (A.map (eval p i)).Descends (algebraMap (BDRPlus p) (BDR p)) :=
  ⟨fun h i => h.map_of_comm (legPlus p i) _ (RingHom.ext (eval_of p i)),
    fun h => .of_injective (of_injective p)
      ((descends_iff _).mpr fun i => (h i).val)
      ((descends_iff _).mpr fun i => (h i).inv)⟩

lemma sameLattice_iff {α : Type*} [Fintype α] [DecidableEq α]
    (A : MIso ι κ (Mer p)) (B : MIso ι α (Mer p)) :
    A.SameLattice (of p) B ↔
      ∀ i, (A.map (eval p i)).SameLattice (algebraMap (BDRPlus p) (BDR p))
        (B.map (eval p i)) := by
  unfold MIso.SameLattice
  rw [descends_iso_iff]
  simp only [MIso.map_mul, MIso.map_symm]

end Mer
end P4.Disk
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
