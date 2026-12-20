module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Fraction
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Axis
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Zone
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.RatMul

/-! # Calibration at one finite sector

For a scalar realizing the sector budget (compensated at infinity),
calibration and the sharp pole bound identify its domain. Next,
a column argument identifies a joint domain in order to deduce
integrality of any matrix paid at that sector.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Prim

open Sheet Sheet.Ob Sheet.Arr Mold Mold.Mat Budget
variable {W : Coh} [W.Strict] {F : NF} (P : W.Prim F)
variable {X Y : Mold} {A : X.Mat Y} {z : ℕ → KB}

lemma frac_rat (a : A.Prim F) :
    W.Rational (P.frac.obj X) (P.frac.obj Y) (P.frac.map A) := by
  rw [P.frac_obj, P.frac_obj, P.frac_map a]
  exact P.rational a

lemma frac_d (a : A.Prim F) {h : ℝ} (p : 0 ≤ h)
    (pay : Pays (h • Bill.atRP none) (entries A)) :
    -(h * W.r (P.frac.obj X)) ≤
      W.d (W.domain (P.frac.obj X) (P.frac.obj Y) (P.frac.map A)) := by
  rw [P.frac_obj, P.frac_obj, P.frac_map a]
  have e := P.pole_le a p pay
  rw [(P.rational a).pole_eq, (P.neutral a.src).eq, zero_sub] at e
  exact neg_le.mp e

lemma frac_rat_num (a : (num z).Prim F) : W.Rational 1 1 (P.frac.map (num z)) := by
  simpa only [P.frac.obj_one] using P.frac_rat a

namespace Calibrated

variable {P} {p : Nat.Primes} {v : Abs (some p)} {q : W.Place} {t : ℝ}

section
omit [W.Strict]
lemma degree (h : P.Calibrated v q) (t : ℝ) :
    (t • (v.restr F).zone.bill).deg = q.weight * t := by
  simp [h.weight, mul_comm]

lemma clear (h : P.Calibrated v q) (a : A.Raw F) (ht : 0 ≤ t)
    (pay : Pays (t • (v.restr F).zone.bill) (entries A)) :
    ∃ z, Realizes F ((q.weight*t) • Bill.atRP none - t • (v.restr F).zone.bill) z ∧
      (num z).Prim F ∧ (z • A).Prim F := by
  rw [← h.degree]
  exact a.clear ((v.restr F).over_zone.bill.smul _) (smul_nonneg ht (Zone.bill_nonneg _)) pay

lemma exists_realizes (h : P.Calibrated v q) (ht : 0 ≤ t) :
    ∃ z, Realizes F ((q.weight*t) • Bill.atRP none - t • (v.restr F).zone.bill) z ∧
      (num z).Prim F := by
  obtain ⟨z,r,pr,-⟩ := h.clear (prim_id basic_one).raw ht
    (((basic_one.good F).pays).mono (smul_nonneg ht (Zone.bill_nonneg _)))
  exact ⟨z,r,pr⟩

end

lemma axis (h : P.Calibrated v q) (ht : 0 ≤ t)
    (r : Realizes F ((q.weight*t) • Bill.atRP none - t • (v.restr F).zone.bill) z)
    (pr : (num z).Prim F) :
    W.Isom (W.domain 1 1 (P.frac.map (num z))) (q.line (-t)) (P.frac.map (num z)) ∧
    (W.incl (W.domain 1 1 (P.frac.map (num z))) 1).im ⊔ (W.incl (q.line (-t)) 1).im =
      (1 : W.C.Ob).full := by
  have low : Low v (-t) (scalar z) := by
    simpa [Bill.atRP_apply, Zone.bill_here] using r.low v
  obtain ⟨i,c⟩ := Place.specializes_axis (q := q) (P.frac_rat_num pr) ht (fun _ s l => by
    rw [P.frac_map pr]
    exact h.reads s l pr low)
  refine ⟨i.isom (P.frac.iso_num pr.raw r.nz) ?_, c⟩
  rw [q.d_line, mul_neg]
  have pay : Pays ((q.weight*t) • Bill.atRP none) (entries (num z)) := by
    rw [entries_num]
    exact r.pays.mono (sub_le_self _ (smul_nonneg ht (Zone.bill_nonneg _)))
  simpa using P.frac_d pr (mul_nonneg q.pos.le ht) pay

/-- A sharp first coordinate fixes the joint domain. -/
private lemma column {M N : W.C.Ob} {f g : W.G.Arr}
    (r : W.Rational M M f) (g_on : g :ₒ W.η.ob M ⟶ W.η.ob N) (n : W.Bundle N)
    (pair : W.Rational M (M ⊞ N) (f.pair g))
    (d : W.d (W.domain M M f) ≤ W.d (W.domain M (M ⊞ N) (f.pair g))) :
    W.Integral (W.domain M M f) N g := by
  have x := (W.integral_fst r.left n).comp pair.integral
  have y := (W.integral_snd r.left n).comp pair.integral
  have f_on := r.on
  rwₒ [Arr.fst_comp_pair] at x
  rwₒ [Arr.snd_comp_pair] at y
  rwa [((r.integral_iff pair.below).mp x).eq_of_d d] at y

omit [W.Strict] in
/-- Remove a precomposed isomorphism. -/
lemma _root_.OAI.NumberTheory.BSD.RADCOM.Coh.Isom.without_pre {M N L : W.C.Ob} {f g : W.G.Arr}
    (i : W.Isom M N f) (s : f.tgt = g.src) (a : W.Integral M L (g ⊚ f)) :
    W.Integral N L g := by
  have k := a.comp i.inv.toIntegral
  rwa [Arr.comp_assoc, i.iso.comp_inv, Arr.comp_id s.symm] at k

omit [W.Strict] in
/-- Remove a postcomposed isomorphism. -/
lemma _root_.OAI.NumberTheory.BSD.RADCOM.Coh.Isom.without_post {M N L : W.C.Ob} {f g : W.G.Arr}
    (i : W.Isom M N f) (s : g.tgt = f.src) (a : W.Integral L N (f ⊚ g)) :
    W.Integral L M g := by
  have k := i.inv.toIntegral.comp a
  rwa [← Arr.comp_assoc, i.iso.inv_comp, Arr.id_comp s] at k

private lemma pay_from (h : P.Calibrated v q) (ht : 0 ≤ t)
    (a : A.Raw F) (pay : Pays (t • (v.restr F).zone.bill) (entries A)) :
    W.Integral (q.line (-t) * P.frac.obj X) (P.frac.obj Y) (P.frac.map A) := by
  obtain ⟨z,r,pr,za⟩ := h.clear a ht pay
  have ix : X.id.Prim F := prim_id a.src
  have zx := ix.smul pr
  have col := zx.pair za
  have payx := ((a.src.good F).pays).mono (smul_nonneg ht (Zone.bill_nonneg (v.restr F).zone))
  have paycol := ent_pair (ent_smul r.pays payx) (ent_smul r.pays pay)
  rw [sub_add_cancel] at paycol

  have pair := P.frac_rat col
  have dp := P.frac_d col (mul_nonneg q.pos.le ht) paycol
  rw [P.frac.map_pair zx.raw za.raw, P.frac.obj_add] at pair dp

  have x := P.frac.neutral a.src
  have iso := (h.axis ht r pr).1.mul (W.isom_id x.bundle)
  have c := (P.frac_rat_num pr).domain_mul_id x.bundle
  rw [one_mul] at c
  have sx := P.frac.map_smul pr.raw ix.raw
  rw [P.frac.map_id a.src] at sx
  rw [← c, ← sx] at iso

  have u := column (P.frac_rat zx) (P.frac.map_on _) (P.frac.bundle a.tgt) pair (by
    rw [iso.d, (q.isLine _).d_mul, x.eq, q.d_line, zero_add, mul_neg, neg_mul]
    exact dp)
  apply iso.without_pre (by wt)
  have ez := a.global.toGood.comp_id.smul z
  rw [← Mat.comp_smul] at ez
  rw [← P.frac.map_comp a zx.raw, ← P.frac.map_congr za.raw ez.symm]
  exact u

/-- Integrality for a sector budget at any calibrated place. -/
lemma pay_here (h : P.Calibrated v q)
    (a : A.Raw F) (pay : Pays (t • (v.restr F).zone.bill) (entries A)) :
    W.Integral (P.frac.obj X) (q.line t * P.frac.obj Y) (P.frac.map A) := by
  rcases lt_or_ge t 0 with ht|ht
  · have zero : A ≈ₘ 0 := by
      filter_upwards [pay.zero_of_neg (by rw [h.degree]; exact mul_neg_of_pos_of_neg q.pos ht)]
        with D w
      ext i j
      exact w _ ⟨i,j,rfl⟩
    rw [P.frac.map_eq_zero_of_same a zero]
    have i := W.integral_zero (P.frac.bundle a.src)
      ((q.isLine t).bundle.mul (P.frac.bundle a.tgt))
    rwa [(q.isLine t).eta_ob] at i
  · have i := (q.isLine t).integral (h.pay_from ht a pay)
    rwa [← mul_assoc, ← q.add, add_neg_cancel, q.zero, one_mul] at i

end Calibrated
end OAI.NumberTheory.BSD.RADCOM.Coh.Prim
