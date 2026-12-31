module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Tri
public import OAI.NumberTheory.Langlands.Fr.FramedAPI

import OAI.NumberTheory.Langlands.Cyc.Contact
import OAI.NumberTheory.Langlands.Witt.Frame.FrameLocal
import OAI.NumberTheory.Langlands.Witt.BracketTheory

/-! Elementary moduli. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital

open ArithmeticGeometry.Langlands
open Cyc Digit Fr LatticeModifications.Period

variable {p : ℕ} [Fact p.Prime]
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "emb" => algebraMap A R

def modulus (I : Finset ℕ) (z : K p) : A := ∏ i ∈ I, geom (step i z)
def coeff (n : ℕ) (z : K p) : A := E (step (-(n : ℤ)) z)

variable {d : ℝ} {z : K p}
local notation "ρ" => Witt.Frame.red p (K p)

@[simp] theorem modulus_singleton (i : ℕ) (z : K p) :
    modulus {i} z = geom (step i z) := by simp [modulus]

theorem ok_num (n : ℕ) : OK ((p : A)^n) := by
  simpa [OK] using (((isUnit_iff_ne_zero.mpr
    (by exact_mod_cast (Nat.Prime.ne_zero Fact.out) : (p : ℚ_[p]) ≠ 0)).map
    (algebraMap _ R)).pow n)

theorem ord_num [DegreeAPI p] (n : ℕ) :
    ord (emb ((p : A)^n)) = n := by
  simpa [Padic.valuation_pow] using (ord_padic ((p : ℚ_[p])^n))

theorem red_geom (h : Disk z) : ρ (emb (geom z)) = p := by
  rw [Witt.Frame.algebraMap_eq, Witt.Frame.red_of, Witt.Laurent.map_of, h.residue_geom,
    map_natCast]

variable (I : Finset ℕ)

theorem red_modulus (h : Disk z) :
    ρ (emb (modulus I z)) = ρ (emb ((p : A)^I.card)) := by
  simp [modulus, red_geom (h.step _)]

theorem ok_modulus (h : Disk z) : OK (modulus I z) := by
  rw [OK, Witt.Frame.isUnit_iff, red_modulus I h, ← Witt.Frame.isUnit_iff]
  exact ok_num _

theorem ord_modulus [DegreeAPI p] (h : Disk z) :
    ord (emb (modulus I z)) = I.card := by
  rw [← ord_num (p := p)]; unfold ord
  rw [red_modulus I h]

theorem deg_row [DegreeAPI p] (h : Disk z) (c : A) :
    deg (tri c 1 (modulus I z)) = I.card := by
  rw [deg, tri_det ok_one (ok_modulus I h), one_mul, ord_modulus I h]

theorem J_mul {x y a b : A} (hx : x ∈ J d a) (hy : y ∈ J d b) :
    x*y ∈ J d (a*b) := by
  obtain ⟨u,hu⟩ := mem_J.mp hx
  obtain ⟨v,hv⟩ := mem_J.mp hy
  refine mem_J.mpr ⟨u*v, ?_⟩
  rw [show x*y - a*b*(u*v) = x*(y-b*v) + (x-a*u)*(b*v) by ring]
  exact add_mem (Ideal.mul_mem_left _ _ hv) (Ideal.mul_mem_right _ _ hu)

theorem J_mul_eq {x y a b : A} (hx : J d x = J d a) (hy : J d y = J d b) :
    J d (x*y) = J d (a*b) :=
  le_antisymm
    (J_le.mpr <| J_mul (J_le.mp hx.le) (J_le.mp hy.le))
    (J_le.mpr <| J_mul (J_le.mp hx.ge) (J_le.mp hy.ge))

theorem J_B (z : K p) : J d (geom z) = J d (B z) :=
  le_antisymm (J_dvd ⟨_,(B_mul z).symm⟩) (J_dvd ⟨_, rfl⟩)

theorem J_sub {x y : A} (h : x-y ∈ Cyc.ideal p d) : J d x = J d y :=
  le_antisymm
    (J_le.mpr <| mem_J.mpr ⟨1, by simpa⟩)
    (J_le.mpr <| mem_J.mpr ⟨1, by simpa using neg_mem h⟩)

theorem J_shallow (hz : Good z) (hd : ∀ i ∈ I, d ≤ (p : ℝ)^i * v z) :
    J d (modulus I z) = J d ((p : A)^I.card) := by
  induction I using Finset.induction with
  | empty => simp [modulus]
  | @insert i I hi ih =>
    rw [Finset.card_insert_of_notMem hi, pow_succ', modulus, Finset.prod_insert hi]
    refine J_mul_eq ?_ (ih (fun j hj => hd j (Finset.mem_insert_of_mem hj)))
    rw [J_B]; apply J_sub
    exact (hz.step _).tall_v.mono (by simpa [v_step] using hd i (Finset.mem_insert_self ..))

theorem J_short (hz : Good z) (hd : d ≤ v z) :
    J d (modulus I z) = J d ((p : A)^I.card) :=
  J_shallow I hz fun _ _ => hd.trans <|
    le_mul_of_one_le_left hz.vpos.le (one_le_pow₀ (one_lt_p p).le)

theorem J_mul_depth {x y a : A} {d' : ℝ} (hx : x ∈ J d a) (hy : y ∈ J d' a) :
    x*y ∈ J (d+d') a := by
  obtain ⟨u,hu⟩ := mem_J.mp hx
  obtain ⟨v,hv⟩ := mem_J.mp hy
  refine mem_J.mpr ⟨x*v+y*u-a*u*v, ?_⟩
  rw [show x*y - a*(x*v+y*u-a*u*v) = (x-a*u)*(y-a*v) by ring, Cyc.ideal, add_div]
  exact Witt.mul_mem_bracket hu hv

theorem J_pow_depth {x a : A} (hx : x ∈ J d a) {n : ℕ} (hn : 0 < n) :
    x^n ∈ J (n*d) a := by
  induction n, hn using Nat.le_induction with
  | base => simpa
  | succ n _ ih => simpa [pow_succ, add_mul] using J_mul_depth ih hx

theorem J_anti {d' : ℝ} {a : A} (h : d ≤ d') : J d' a ≤ J d a :=
  sup_le_sup le_rfl (Cyc.ideal_anti h)

theorem J_long (hz : Good z) {n : ℕ} (hn : 0 < n) (hd : d ≤ n * v z)
    {r : ℕ} (hr : I.card * n ≤ r) :
    (p : A)^r ∈ J d (modulus I z) := by
  apply J_anti hd; apply Ideal.mem_of_dvd _ (pow_dvd_pow (p:A) hr)
  rw [pow_mul]; apply J_pow_depth _ hn
  rw [J_short I hz le_rfl]
  exact J_self

theorem E_next (h : Disk z) : E (step 1 z) = E z ^ p := by
  rw [E,E, ← map_pow]
  congr 1
  simp only [add_pow_char, one_pow]
  congr 1
  apply Subtype.ext
  change _ = (clip z).val^p
  rw [(h.step _).clip_val, h.clip_val, step_one]

theorem orth_ideal (hz : Good z) (i : ℕ) (hi : ∀ j ∈ I, i < j) :
    ∃ D, Cyc.ideal p D ≤ principal (geom (step i z)) ⊔ principal (modulus I z) := by
  let w := step i z
  have hw : Good w := hz.step _
  let L := principal (geom w) ⊔ principal (modulus I z)
  let f := Ideal.Quotient.mk L
  have key (x : A) : f x = 0 ↔ x ∈ L := Ideal.Quotient.eq_zero_iff_mem
  have gw : f (geom w) = 0 := (key _).mpr (principal_le.mp le_sup_left)
  have mw : f (modulus I z) = 0 := (key _).mpr (principal_le.mp le_sup_right)
  have later (j : ℕ) (hj : i < j) : f (E (step j z)) = 1 := by
    induction j,hj using Nat.le_induction with
    | base =>
      rw [Nat.cast_succ, add_comm, step_add]
      change f (E (step 1 w)) = 1
      rw [E_next hw.disk]
      apply sub_eq_zero.mp
      rw [← map_one f, ← map_sub, ← geom_sum_mul, map_mul, ← geom, gw, zero_mul]
    | succ j _ ih =>
      rw [Nat.cast_add, Nat.cast_one, add_comm, step_add, E_next (hz.step _).disk,
        map_pow, ih, one_pow]
  have pe : (f (p : A))^I.card = 0 := by
    rw [← mw, modulus, map_prod, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [geom, later j (hi j hj)]
  let t := (clip w ^ (p-1)) ^ I.card
  let D : ℝ := I.card * v w
  refine ⟨D, fun x hx => L.mem_of_dvd (a := WittVector.teichmuller p t) ?_ ?_⟩
  · have ht : Depth p t (D / Real.log p) := by
      simp only [Depth, Cyc.pRad_log, D, ← mul_neg, Real.exp_nat_mul, t, norm_pow_eq,
        hw.disk.clip_norm, hw.exp]
    apply (Witt.mem_bracket_iff_dvd_of_scaled t ht ?_ x).mp hx
    have hv : Depth p t.val (D / Real.log p) := ht
    exact ⟨_,mul_inv_cancel₀ hv.ne_zero, hv.inv⟩
  · apply (key _).mp
    have e := hw.disk.tail_spec
    rw [e,map_add,map_mul, add_eq_zero_iff_eq_neg] at gw
    unfold t
    rw [map_pow, map_pow, gw, neg_pow, mul_pow, pe]
    ring

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital
