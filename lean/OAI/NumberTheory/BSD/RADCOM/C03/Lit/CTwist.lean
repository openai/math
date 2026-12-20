module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Pay
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Lit
import OAI.NumberTheory.BSD.RADCOM.Tactic.Chase

/-! # Calibrated twists

One calibration suffices to define all lines; then match each calibration.
Cover is forced via the two transverse domains arising from calibration.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Prim

open Sheet Sheet.Ob Sheet.Arr Mold Mold.Mat Budget
variable {W : Coh} [W.Strict] {F : NF} (P : W.Prim F)

private structure Kit where
  line : Bill → W.C.Ob
  isLine {d} : d.Over F → W.Line (line d)
  zero : line 0 = 1
  add {d e} : d.Over F → e.Over F → line (d+e) = line d * line e
  degree {d} : d.Over F → W.d (line d) = d.deg
  pay {X Y : Mold} {M : X.Mat Y} {d : Bill} :
    M.Raw F → d.Over F → Pays d (entries M) →
    W.Integral (P.frac.obj X) (line d * P.frac.obj Y) (P.frac.map M)

variable {P} {p : Nat.Primes} {v : Abs (some p)} {q : W.Place}
variable {d e : Bill} {A B : W.C.Ob}

section Build

variable (h : P.Calibrated v q)

/-- Candidate from transport along a realized scalar. -/
private def Candidate (_ : P.Calibrated v q) (d : Bill) (A : W.C.Ob) : Prop :=
  ∃ (t : ℝ), ∃ z, Realizes F (t • (v.restr F).zone.bill - d) z ∧
    W.Isom A (q.line t) (P.frac.map (num z))

private lemma exists_candidate (hd : d.Over F) : ∃ A, Candidate h d A := by
  let t := d.deg / q.weight
  obtain ⟨z,r⟩ := exists_realizes (((v.restr F).over_zone.bill.smul t).sub hd) (by
    rw [Bill.deg_sub, h.degree, mul_comm, div_mul_cancel₀ _ q.pos.ne', sub_self])
  have i := P.frac.iso_num r.raw r.nz
  have a := W.transport_isom (q.isLine t).bundle (by
    rw [(q.isLine t).eta, Arr.src_inv, (P.frac.map_num_on z).tgt]) i.inv
  exact ⟨_,t,z,r,by simpa only [i.inv_inv] using a.inv⟩

variable {h}

private lemma Candidate.line (a : Candidate h d A) : W.Line A := by
  obtain ⟨t,z,_,i⟩ := a
  exact ⟨i.left,i.on.src.symm.trans (P.frac.map_num_on z).src⟩

private lemma Candidate.degree (a : Candidate h d A) : W.d A = d.deg := by
  obtain ⟨t,z,r,i⟩ := a
  rw [i.d,q.d_line, ← h.degree, ← _root_.sub_eq_zero, ← Bill.deg_sub]
  exact r.deg

private lemma Candidate.add (a : Candidate h d A) (b : Candidate h e B) :
    Candidate h (d+e) (A*B) := by
  obtain ⟨t,z,r,i⟩ := a
  obtain ⟨s,w,r',j⟩ := b
  refine ⟨t+s,z*w, ?_, ?_⟩
  · rw [add_smul, ← sub_add_sub_comm]; exact r.mul r'
  · rw [q.add, P.frac.map_num_mul r.raw r'.raw]
    convert i.mul j using 1
    rw [mul_eq_comp, (P.frac.map_num_on z).src, (P.frac.map_num_on w).tgt, Ob.id_one, one_mul, mul_one]

private lemma Candidate.pay {X Y : Mold} {M : X.Mat Y} (a : Candidate h d A)
    (m : M.Raw F) (pay : Pays d (entries M)) :
    W.Integral (P.frac.obj X) (A * P.frac.obj Y) (P.frac.map M) := by
  obtain ⟨t,z,r,i⟩ := a
  apply (i.mul (W.isom_id (P.frac.bundle m.tgt))).without_post (by wt)
  have p := ent_smul r.pays pay
  rw [sub_add_cancel] at p
  have k := h.pay_here (m.smul r.raw) p
  rw [P.frac.map_smul r.raw m, mul_eq_comp, P.frac.map_tgt, (P.frac.map_num_on z).src,
    Ob.id_one, one_mul] at k
  exact k

private lemma Candidate.zero (a : Candidate h 0 A) : A = 1 := by
  have k := a.pay (prim_id basic_one).raw (basic_one.good F).pays
  rw [P.frac.map_id basic_one, P.frac.obj_one, mul_one] at k
  exact ((show W.Below 1 A from ⟨k⟩).eq_of_d (by simp [a.degree])).symm

private lemma Candidate.unique (a : Candidate h d A) (b : Candidate h d B)
    (hd : d.Over F) : A = B := by
  obtain ⟨U,u⟩ := exists_candidate h hd.neg
  have l := a.add u
  have r := u.add b
  rw [add_neg_cancel] at l
  rw [neg_add_cancel] at r
  exact (mul_one A).symm.trans (by rw [← r.zero, ← mul_assoc, l.zero, one_mul])

private lemma exists_kit (h : P.Calibrated v q) : Nonempty P.Kit := by
  have ex (d : Bill) : ∃ A, d.Over F → Candidate h d A := by
    by_cases hd : d.Over F
    · obtain ⟨A,a⟩ := exists_candidate h hd
      exact ⟨A, fun _ => a⟩
    · exact ⟨1, fun d => (hd d).elim⟩
  choose L k using ex
  exact ⟨{
    line := L
    isLine := fun hd => (k _ hd).line
    zero := (k _ Bill.over_zero).zero
    add := fun hd he => (k _ (hd.add he)).unique ((k _ hd).add (k _ he)) (hd.add he)
    degree := fun hd => (k _ hd).degree
    pay := fun m hd => (k _ hd).pay m
  }⟩

end Build

namespace Kit
variable (K : P.Kit)

private lemma scalar (hd : d.Over F) (he : e.Over F)
    {z : ℕ → KB} (based : Based F (Budget.scalar z)) (pay : Pays (e-d) (Budget.scalar z)) :
    W.Integral (K.line d) (K.line e) (P.frac.map (num z)) := by
  have k := (K.isLine hd).integral (K.pay (raw_num based pay.paid) (he.sub hd)
    (by rw [entries_num]; exact pay))
  rw [P.frac.obj_one, mul_one, mul_one, ← K.add hd (he.sub hd), add_sub_cancel] at k
  exact k

private lemma mono (hd : d.Over F) (he : e.Over F) (le : d ≤ e) :
    W.Below (K.line d) (K.line e) := by
  have k := K.scalar hd he realizes_one.based ((realizes_one (g := (F : Ground))).pays.mono (sub_nonneg.mpr le))
  constructor
  rw [P.frac.map_num_one] at k
  rw [(K.isLine hd).eta]
  exact k

private lemma below (hd : d.Over F) (le : d ≤ 0) : W.Below (K.line d) 1 := by
  rw [← K.zero]
  exact K.mono hd Bill.over_zero le

private lemma agree_neg (h : P.Calibrated v q) {t : ℝ} (ht : 0 ≤ t) :
    K.line (-(t • (v.restr F).zone.bill)) = q.line (-t) ∧
    (W.incl (K.line (-((q.weight*t) • Bill.atRP none))) 1).im ⊔
      (W.incl (K.line (-(t • (v.restr F).zone.bill))) 1).im = (1 : W.C.Ob).full := by
  have arch := ((Bill.over_atRP (g := (F : Ground)) none).smul (q.weight*t)).neg
  have sect := ((v.restr F).over_zone.bill.smul t).neg
  have ba := K.below arch (neg_nonpos.mpr
    (smul_nonneg (mul_nonneg q.pos.le ht) (Bill.atRP_nonneg _)))
  have bs := K.below sect (neg_nonpos.mpr (smul_nonneg ht (Zone.bill_nonneg _)))
  obtain ⟨z,r,pr⟩ := h.exists_realizes ht
  obtain ⟨i,c⟩ := h.axis ht r pr
  have pay := K.scalar arch sect r.based (by rw [neg_sub_neg]; exact r.pays)
  -- The domain identifies with the negative archimedean line.
  have E := (((P.frac_rat_num pr).integral_iff ba).mp (pay.grow bs)).eq_of_d (by
    rw [i.d, q.d_line, K.degree arch]; simp)
  rw [← E] at i c
  -- Thus its image identifies the negative sector line as well.
  have E' := (i.below pay).eq_of_d (by
    rw [q.d_line, K.degree sect, Bill.deg_neg, h.degree, mul_neg])
  rw [← E']
  exact ⟨rfl,c⟩

private lemma agree (h : P.Calibrated v q) (t : ℝ) :
    K.line (t • (v.restr F).zone.bill) = q.line t := by
  rcases le_total t 0 with ht|ht
  · simpa only [neg_smul, neg_neg] using (K.agree_neg h (neg_nonneg.mpr ht)).1
  · have inv : q.line (-t) * q.line t = 1 := by rw [← q.add, neg_add_cancel, q.zero]
    have sect := (v.restr F).over_zone.bill.smul t
    rw [← mul_one (K.line _), ← inv, ← mul_assoc, ← (K.agree_neg h ht).1,
      ← K.add sect sect.neg, add_neg_cancel, K.zero, one_mul]

private lemma split (hd : d.Over F) (he : e.Over F) (h : 0 ≤ d ⊔ e)
    (k : 0 ≤ (d ⊓ e).deg) :
    ∃ x, Based F (Budget.scalar x) ∧ Pays d (Budget.scalar x) ∧ Pays e (Budget.scalar (1-x)) := by
  have val (x : ℕ → Unit → KB) : values x = Budget.scalar (fun D => x D ()) := by
    ext D z
    exact ⟨fun ⟨(),h⟩ => h.symm, fun h => ⟨(),Eq.symm h⟩⟩
  obtain ⟨x,b,p,r⟩ := val_split hd he k (x := fun _ (_ : Unit) => 1)
    (by rw [val]; exact sc_one) (by rw [val]; apply Pays.mono _ h; exact sc_one)
  rw [val] at b p r
  exact ⟨_,b,p,r⟩

private lemma im_le_sup {b : Bill} (hd : d.Over F) (he : e.Over F) (h : d ⊔ e = 0)
    (hb : b.Over F) (hb0 : b ≤ 0) (k : b.deg ≤ (d ⊓ e).deg) :
    (W.incl (K.line b) 1).im ≤ (W.incl (K.line d) 1).im ⊔ (W.incl (K.line e) 1).im := by
  obtain ⟨x,bx,px,py⟩ := split (hd.sub hb) (he.sub hb)
    (by rw [← sup_sub, h]; exact sub_nonneg.mpr hb0)
    (by rw [← inf_sub, Bill.deg_sub]; exact sub_nonneg.mpr k)
  have by' := sc_sub (x := 1) sc_one bx
  have u := K.scalar hb hd bx px
  have v := K.scalar hb he by' py
  have d' := K.below hd (le_sup_left.trans h.le)
  have e' := K.below he (le_sup_right.trans h.le)
  have E := (u.grow d').lift_add (v.grow e')
  rw [← u.incl_lift d', ← v.incl_lift e',
    ← P.frac.map_num_add (raw_num bx px.paid) (raw_num by' py.paid), add_sub_cancel,
    P.frac.map_num_one, ← (K.isLine hb).eta] at E
  change W.incl (K.line b) 1 = _ at E
  chase +typing only [E]

private lemma cover (hc : P.Calibrated v q) (hd : d.Over F) (he : e.Over F) (h : d ⊔ e = 0) :
    (W.incl (K.line d) 1).im ⊔ (W.incl (K.line e) 1).im = (1 : W.C.Ob).full := by
  let t := max (-(d ⊓ e).deg) 0 / q.weight
  have p : 0 ≤ t := div_nonneg (le_max_right _ _) q.pos.le
  have k : -(q.weight * t) ≤ (d ⊓ e).deg := by
    rw [mul_comm, div_mul_cancel₀ _ q.pos.ne', neg_le]
    exact le_max_left _ _
  apply le_antisymm (by wt)
  rw [← (K.agree_neg hc p).2]
  exact sup_le
    (K.im_le_sup hd he h ((Bill.over_atRP none).smul _).neg
      (neg_nonpos.mpr (smul_nonneg (mul_nonneg q.pos.le p) (Bill.atRP_nonneg _)))
      (by simpa using k))
    (K.im_le_sup hd he h ((v.restr F).over_zone.bill.smul _).neg
      (neg_nonpos.mpr (smul_nonneg p (Zone.bill_nonneg _)))
      (by rwa [Bill.deg_neg, hc.degree]))

end Kit

end OAI.NumberTheory.BSD.RADCOM.Coh.Prim

namespace OAI.NumberTheory.BSD.RADCOM.Coh

open Budget

/-- Literal coordinates on the basic shapes. -/
public structure RawLit (W : Coh) (g : Ground) extends
    W.Reading Mold.Basic (fun A => A.Raw g), W.Twist g where
  integral {X Y : Mold} {A : X.Mat Y} {d : Bill} :
    A.Raw g → d.Over g → Pays d (entries A) →
    W.Integral (obj X) (line d * obj Y) (map A)

namespace Prim

public lemma exists_rawLit {W : Coh} [W.Strict] {F : NF} (P : W.Prim F) (r : P.Ready) :
    ∃ L : W.RawLit F, ∀ {p : Nat.Primes} (v : Abs (some p)) (q : W.Place),
      P.Calibrated v q → ∀ t : ℝ, L.line (t • (v.restr F).zone.bill) = q.line t := by
  obtain ⟨_,_,_,h⟩ := r
  obtain ⟨K⟩ := exists_kit h
  exact ⟨{
    toReading := P.frac
    line := K.line
    isLine := K.isLine
    line_zero := K.zero
    line_add := K.add
    monotone := K.mono
    d_line := K.degree
    cover := K.cover h
    integral := K.pay
  }, fun _ _ hc => K.agree hc⟩

end Prim
end OAI.NumberTheory.BSD.RADCOM.Coh
