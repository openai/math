module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Access
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile.Ring

/-!
# Rectangle cancellation

We transfer regularity to the limit using only elementary
regular-sequence power arguments at rectangle stages.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
open Common.Hodge

variable {p : Nat.Primes}
section

private lemma safe_X : Safe (plus ⊥ (p:Bi p)) (amb p).X := by
  simpa [Safe,plus,Ideal.mem_span_singleton] using Bi.cancel_X (p := p)

private lemma safe_px (b : ℕ) : Safe (plus ⊥ ((amb p).X^b)) (p:Bi p) :=
  safe_p.cross (safe_X.pow b)

variable {A : Chart p} {s : Sample p}

private lemma safe_P (b : ℕ) :
    Safe (plus (plus ⊥ ((amb p).X^b)) (p:Bi p)) (A.P false s) := by
  simp only [plus,bot_sup_eq]
  rw [sup_comm, ← Ideal.span_insert]
  exact Bi.cancel_product _ _ _ _

private lemma box_cancel_p {a b} {z}
    (hz : (p:Bi p)*z ∈ box (a+1) b (A.P false s)) :
    z ∈ box a b (A.P false s) := by
  have e (a) : box a b (A.P false s) =
      plus (plus (plus ⊥ ((amb p).X^b)) (A.P false s)) ((p:Bi p)^a) := by
    rw [box,Ideal.span_insert,Ideal.span_insert]
    simp only [plus,bot_sup_eq]
    ac_rfl
  rw [e] at hz ⊢
  exact ((safe_px b).cross (safe_P b)).cancel hz

private lemma box_cancel_X {a b} {z}
    (hz : (amb p).X*z ∈ box a (b+1) (A.P false s)) :
    z ∈ box a b (A.P false s) := by
  have e (b) : box a b (A.P false s) =
      plus (plus (plus ⊥ ((p:Bi p)^a)) (A.P false s)) ((amb p).X^b) := by
    rw [box,Ideal.span_insert,Ideal.span_insert]
    simp only [plus,bot_sup_eq]
    ac_rfl
  rw [e] at hz ⊢
  refine ((safe_p.lift safe_X a).cross ?_).cancel hz
  have h := (safe_px 1).lift (safe_P (A := A) (s := s) 1) a
  simp only [plus,pow_one,bot_sup_eq] at h ⊢
  rwa [sup_comm]

end

abbrev L (h : EdgeProfile p) : (basis h).Limit h.R := (presents p).lim h

variable (h k : EdgeProfile p)

lemma incl_x (a) : (L h).incl ((amb p).x a) = h.x a :=
  (presents p).incl_x h a

lemma incl_y (a) : (L h).incl ((amb p).y a) = h.y a :=
  (presents p).incl_y h a

lemma incl_X : (L h).incl (amb p).X = h.X := incl_x h _

lemma xy_wk0 (a : Wk0 p) : h.x (algebraMap _ _ a) = h.y (algebraMap _ _ a) := by
  rw [← incl_x,← incl_y,(amb p).agree]

lemma res_incl (e : k ≤ h) (a) : h.res k e ((L h).incl a) = (L k).incl a :=
  (presents p).res_incl h k e a

lemma cont (e : k ≤ h) : (L h).Cont (L k) (h.res k e) :=
  (presents p).cont h k e

lemma pi_res (e : k ≤ h) (i : (basis h).Stage) (j : (basis k).Stage)
    (le : i.ideal ≤ j.ideal) {x a} (hx : (L h).π i x = i.q a) :
    (L k).π j (h.res k e x) = j.q a := by
  obtain ⟨i',hi'⟩ := cont h k e j
  obtain ⟨u,d,d'⟩ := exists_le_le i i'
  obtain ⟨b,hb⟩ := (L h).approx u x
  have h1 := (L h).lower_q d hb
  rw [← (L h).pi_incl] at hb
  rw [hi' ((L h).lower d' hb), res_incl, (L k).pi_incl]
  exact Ideal.Quotient.eq.mpr (le (Ideal.Quotient.eq.mp (h1.symm.trans hx)))

lemma pi_x (i : (basis h).Stage) (a) :
    (L h).π i (h.x a) = i.q ((amb p).x a) := by
  rw [← incl_x,(L h).pi_incl]

lemma pi_y (i : (basis h).Stage) (a) :
    (L h).π i (h.y a) = i.q ((amb p).y a) := by
  rw [← incl_y,(L h).pi_incl]

lemma pi_X (i : (basis h).Stage) : (L h).π i h.X = i.q (amb p).X := pi_x ..

lemma subsingleton_zero : Subsingleton (0 : EdgeProfile p).R := by
  refine subsingleton_of_zero_eq_one ((L _).ext fun i => ?_)
  simpa using (i.zero_iff.mpr i.openIdeal.zero).symm

private lemma stage (i : (basis h).Stage) (a b : ℕ) :
    ∃ (A : Chart p) (s : Sample p), A.P false s ∈ i.ideal ∧ Open h (box a b (A.P false s)) := by
  obtain ⟨k,e,f⟩ := i.openIdeal.falls
  obtain ⟨A,hk⟩ := (Chart.stable_profile k).exists
  obtain ⟨s,hs,gs⟩ := ((f A hk).and (box_open e hk a b)).exists
  exact ⟨A,s,hs _,gs _⟩

lemma emb_p : (L h).Embedded (p : h.R) := by
  rw [← map_natCast (L h).incl]
  refine (L h).embedded_incl _ fun i => ?_
  obtain ⟨a,b,c⟩ := i.openIdeal.cuts
  obtain ⟨A,s,hs,o⟩ := stage h i (a+1) b
  exact ⟨⟨_,o⟩,fun y hy => box_le.mpr ⟨hs,c⟩ (box_cancel_p hy)⟩

lemma emb_X : (L h).Embedded h.X := by
  rw [← incl_X]
  refine (L h).embedded_incl _ fun i => ?_
  obtain ⟨a,b,c⟩ := i.openIdeal.cuts
  obtain ⟨A,s,hs,o⟩ := stage h i a (b+1)
  exact ⟨⟨_,o⟩,fun y hy => box_le.mpr ⟨hs,c⟩ (box_cancel_X hy)⟩

lemma nil_p (i) : IsNilpotent ((L h).π i p) := by
  obtain ⟨a,b,c⟩ := i.openIdeal.cuts
  rw [map_natCast]
  exact ⟨_,c.zeroP⟩

lemma nil_X (i) : IsNilpotent ((L h).π i h.X) := by
  obtain ⟨a,b,c⟩ := i.openIdeal.cuts
  rw [pi_X]
  exact ⟨_,c.zeroX⟩

lemma embMod_X (a : ℕ) : (L h).EmbeddedMod ((p:h.R)^a) h.X := by
  intro i
  obtain ⟨_,b,c⟩ := i.openIdeal.cuts
  obtain ⟨A,s,hs,o⟩ := stage h i a (b+1)
  let j : (basis h).Stage := ⟨_,o⟩
  refine ⟨j, fun y hy => ?_⟩
  obtain ⟨k,e,f⟩ := exists_le_le i j
  obtain ⟨z,hz⟩ := (L h).approx k y
  have cj : Cuts j.ideal a (b+1) := box_cuts ..
  rw [map_pow,map_natCast,cj.zeroP,zero_dvd_iff,map_mul,pi_X,(L h).lower_q f hz,
    ← map_mul,j.zero_iff] at hy
  have le : box a b (A.P false s) ≤ plus i.ideal ((p:Bi p)^a) :=
    box_le.mpr ⟨Submodule.mem_sup_left hs,
      Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr dvd_rfl),
      Submodule.mem_sup_left c.2⟩
  obtain ⟨u,hu⟩ := mem_plus.mp (le (box_cancel_X hy))
  rw [(L h).lower_q e hz, Ideal.Quotient.eq.mpr hu,map_mul,
    map_pow,map_natCast,map_pow,map_natCast]
  exact dvd_mul_right ..

lemma embMod_pow (a n : ℕ) : (L h).EmbeddedMod ((p:h.R)^a) (h.X^n) := by
  induction n with
  | zero => exact fun i => ⟨i,by simp⟩
  | succ n ih =>
    intro i
    obtain ⟨j,hj⟩ := ih i
    obtain ⟨k,hk⟩ := embMod_X h a j
    exact ⟨k,fun y hy => hj y (hk _ (by rwa [← mul_assoc,← pow_succ']))⟩

lemma emb_of_mem {u : h.R} {n : ℕ} (hu : h.X^n ∈ Ideal.span {(p:h.R),u}) :
    (L h).Embedded u := by
  obtain ⟨v,w,eq⟩ := Ideal.mem_span_pair.mp hu
  intro i
  obtain ⟨a,ha⟩ := nil_p h i
  obtain ⟨j,hj⟩ := embMod_pow h a (n*a) i
  refine ⟨j,fun y hy => ?_⟩
  rw [← zero_dvd_iff, ← ha, ← map_pow]
  apply hj
  obtain ⟨r,er⟩ := sub_dvd_pow_sub_pow (h.X^n) (v*p) a
  rw [show h.X^n-v*p=w*u from by rw [← eq,add_sub_cancel_left],
    sub_eq_iff_eq_add] at er
  rw [pow_mul,er,add_mul,show w*u*r*y=w*r*(u*y) by ring,
    map_add,map_mul,hy,mul_zero,zero_add]
  exact map_dvd _ (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (dvd_mul_left ..) _) _)

lemma closed_pair (n : ℕ) (y : h.R)
    (hy : ∀ i, (L h).π i y ∈ Ideal.span {(p:i.Q),((L h).π i h.X)^n}) :
    y ∈ Ideal.span {(p:h.R),h.X^n} := by
  obtain ⟨s,hs⟩ := stage_seq h
  exact (L h).closed_pair (emb_p h) (by simpa using embMod_pow h 1 n) hs
    (fun i => by simpa using hy i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
