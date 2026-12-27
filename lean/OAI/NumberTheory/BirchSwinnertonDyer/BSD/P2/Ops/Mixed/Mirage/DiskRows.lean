module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Mirage.Detector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Mirage.Jets
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Norm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Divisor


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Mirage

open Finset Function
variable {K : Type} [Fintype K] [DecidableEq K] {P : K → Pencil}


open Polynomial
open scoped Classical

def poly (Q : Pencil) (g : Q.Gen) : Q.USec →ₗ[Qbar] Qbar[X] :=
  (Finsupp.linearCombination Qbar fun m : Q.Mon =>
    if g = m.gen then X^m.x else 0).comp Q.uEquiv.toLinearMap

@[simp] theorem poly_mon (Q : Pencil) (g : Q.Gen) (m) :
    poly Q g (Q.uMon m) = if g = m.gen then X^m.x else 0 := by simp [poly]

section Uni
variable {Q : Pencil} (g : Q.Gen) {s : Q.USec} {d : ℕ}


private theorem x_le (m : Q.Mon) : m.x ≤ Q.weight m := by unfold PencilData.weight; omega

theorem poly_degree (hs : s.Pure (fun _ => d)) : (poly Q g s).natDegree ≤ d := by
  rw [← s.sum_uMon,map_sum]
  apply natDegree_sum_le_of_forall_le
  intro m hm
  have w := (Sec.pure_uni_iff ..).mpr hs m (Finsupp.mem_support_iff.mp hm)
  rw [map_smul,poly_mon]
  apply (natDegree_smul_le ..).trans
  split
  · simpa [← w] using x_le m
  · simp

theorem poly_coeff (hs : s.Pure (fun _ => d)) (m : Q.Mon) (ne : s.uni m ≠ 0) :
    (poly Q m.gen s).coeff m.x = s.uni m := by
  conv_lhs => rw [← s.sum_uMon,map_sum,finsetSum_coeff]
  rw [sum_eq_single_of_mem m (Finsupp.mem_support_iff.mpr ne)]
  · simp
  · intro n hn hne
    rw [map_smul,poly_mon]
    split
    · rename_i e
      have w := (Sec.pure_uni_iff ..).mpr hs
      have : m.x ≠ n.x := by
        intro h
        have hw := (w m ne).trans (w n (Finsupp.mem_support_iff.mp hn)).symm
        simp [PencilData.weight,e,h] at hw
        exact hne (PencilMon.ext e h hw).symm
      simp [this]
    · simp


theorem poly_X (s : Q.USec) : poly Q g (s * Q.uX) = poly Q g s * X := by
  induction s using Sec.induction_on with
  | zero => simp
  | add _ _ h k => simp [add_mul,h,k]
  | smul _ _ h => simp [h]
  | mon m =>
    have e : Q.uMon (m ()) * Q.uX = Q.uMon ((m ()).shift 1 0) := by
      apply Sec.uni_injective
      rw [Pencil.uX, Sec.uni_uMon_mul_uMon, Q.times_mX, Sec.uni_uMon]
    rw [Q.ofMon_unit,e,poly_mon,poly_mon]
    simp [PencilMon.shift,pow_succ]


theorem poly_Y (s : Q.USec) : poly Q g (s * Q.uY) = poly Q g s := by
  induction s using Sec.induction_on with
  | zero => simp
  | add _ _ h k => simp [add_mul,h,k]
  | smul _ _ h => simp [h]
  | mon m =>
    have e : Q.uMon (m ()) * Q.uY = Q.uMon ((m ()).shift 0 1) := by
      apply Sec.uni_injective
      rw [Pencil.uY, Sec.uni_uMon_mul_uMon, Q.times_mY, Sec.uni_uMon]
    rw [Q.ofMon_unit,e,poly_mon,poly_mon]
    simp [PencilMon.shift]


theorem poly_linearForm (s : Q.USec) (z) (L : ℕ) :
    poly Q g (s * Q.linearForm z ^ L) = poly Q g s * (X - C z)^L := by
  induction L with
  | zero => simp
  | succ L h =>
    rw [pow_succ,pow_succ,← mul_assoc,← mul_assoc,← h]
    generalize s * _ = t
    rw [Pencil.linearForm,mul_sub,mul_smul_comm,map_sub,map_smul,poly_Y,poly_X,mul_sub]
    rw [smul_eq_C_mul,mul_comm (C z)]


def fiber (Q : Pencil) (z) := (Q.finite_affineFiber z).toFinset

@[simp] theorem mem_fiber {z} {p : Q.Point} :
    p ∈ fiber Q z ↔ Q.y0 p = 1 ∧ Q.x0 p = z :=
  Set.Finite.mem_toFinset _

theorem card_fiber {z} (hz : Q.Clean z) : (fiber Q z).card = Q.deg :=
  (Set.ncard_eq_toFinset_card _ (Q.finite_affineFiber z)).symm.trans hz

@[expose] def disk (Q : Pencil) (z : Qbar) (g : Q.Gen) (j : ℕ) : Row Q :=
  (lcoeff _ j).comp ((taylor z).comp (poly Q g))

theorem disk_read (z j) (s : Q.USec) :
    disk Q z g j s = (taylor z (poly Q g s)).coeff j := by rfl

theorem disk_zero (z) (s : Q.USec) : disk Q z g 0 s = (poly Q g s).eval z := by
  simp [disk_read]

/-- Degree-independent dependence of disk measurements on the fiber jets
in each homogeneous grade. -/
theorem disk_vanish (full : Q.IsFull) {z} (hz : Q.Clean z)
    (hs : s.Pure (fun _ => d)) (L : ℕ)
    (h : ∀ p ∈ fiber Q z, (L : ℕ∞) ≤ s.order () p)
    {j} (hj : j < L) :
    disk Q z g j s = 0 := by
  rcases lt_or_ge d L with small|big
  · rw [vanish_degree hs _ _ h, map_zero]
    rw [card_fiber hz,mul_comm _ L]
    exact Nat.mul_lt_mul_of_pos_right small Q.deg_pos
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le' big
  obtain ⟨t,-,eq⟩ := full c L (Q.linearForm z ^ L) s
    (by convert (Q.pure_linearForm z).pow L using 1; ext; simp) hs
    (pow_ne_zero _ (Q.linearForm_ne_zero _)) (by
      intro p
      rw [← Q.order_unit,← Q.order_unit, Sec.order_pow]
      by_cases hp : p ∈ Q.affineFiber z

      · rw [hz.order_linearForm hp, nsmul_one]
        exact h p (mem_fiber.mpr hp)
      · rw [not_ne_iff.mp (mt (Q.order_linearForm_ne_zero z p).mp hp),smul_zero]
        exact bot_le)
  rw [disk_read,eq,poly_linearForm,
    taylor_mul,taylor_pow,map_sub,taylor_X,taylor_C,add_sub_cancel_right]
  rw [coeff_mul_X_pow',_root_.ite_eq_right (not_le_of_gt hj)]

theorem disk_Y (z) (j) (L) (s : Q.USec) :
    disk Q z g j (Q.uY ^ L * s) = disk Q z g j s := by
  rw [mul_comm]
  simp only [disk,LinearMap.comp_apply]
  induction L with
  | zero => simp
  | succ L ih => rw [pow_succ, ← mul_assoc,poly_Y,ih]

end Uni

variable {L : ℕ}

@[expose] def fibers (P : K → Pencil) (z : K → Qbar) : Patch P := fun i => fiber (P i) (z i)

abbrev Gens (P : K → Pencil) := ∀ i, (P i).Gen

@[expose] def disks (z : K → Qbar) (g : Gens P) (j : K → ℕ) : Rows P :=
  fun i => disk (P i) (z i) (g i) (j i)


theorem see_pad (z) (g : Gens P) (j : K → ℕ) (s : Sec P) (d) (T : Finset K) :
    see (disks z g j) (pad P d T * s) = see (disks z g j) s := by
  induction T using Finset.induction_on with
  | empty => simp [pad]
  | insert i T hi ih =>
    rw [← ih]
    simp only [pad]
    rw [prod_insert hi, mul_assoc, ← Sec.incl_uY, ← map_pow]
    rw [see_axis _ i,see_axis _ i, axis_mul]
    exact disk_Y ..

abbrev peers (P : K → Pencil) (z : K → Qbar) : Finset (Pt P) :=
  Fintype.piFinset (fibers P z)

abbrev diskData (z) (g : Gens P) (j) := see (disks z g j)
abbrev entry (z) (g : Gens P) := diskData z g 0

abbrev through (p : Pt P) (j : K → ℕ) := box p (fun i => j i + 1)

variable {v : AbsPlace} {z : K → Qbar}

omit [DecidableEq K] in
theorem abs_form (f : Sec P →ₗ[Qbar] Qbar) (t : Sec P) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ m ∈ t.support, v.abs (f (Sec.ofMon P m)) ≤ b) :
    v.abs (f t) ≤ norm v t * b := by
  conv_lhs => rw [← t.sum_ofMon,map_sum]
  by_cases hv : v.IsArch
  · apply (v.abs.sum_le ..).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (sum_coeff_le hv t) hb)
    rw [sum_mul]
    apply sum_le_sum
    intro m hm
    rw [map_smul,smul_eq_mul,map_mul]
    exact mul_le_mul_of_nonneg_left (h m hm) (v.abs.nonneg _)
  · apply AbsPlace.abs_sum_le_of_not_isArch hv (mul_nonneg (norm_nonneg ..) hb)
    intro m hm
    rw [map_smul,smul_eq_mul,map_mul]
    exact mul_le_mul (coeff_le_norm ..) (h m hm) (v.abs.nonneg _) (norm_nonneg ..)

theorem aff_peer {p : Pt P} (hp : p ∈ peers P z) : affine p :=
  fun i => (mem_fiber.mp (Fintype.mem_piFinset.mp hp i)).1

private theorem match_pure (g : Gens P) (j) (s : Sec P) :
    ∃ d t, Sec.Pure t d ∧ diskData z g j t = diskData z g j s ∧
      ∀ p : Pt P, affine p → through p j t = through p j s := by
  have pp d : (pad P d univ).Pure d := by simpa using pad_pure (P := P) d univ
  induction s using Sec.induction_on with
  | zero => exact ⟨0,0,Sec.pure_zero _ _,rfl,by simp⟩
  | mon m => exact ⟨_,_,Sec.pure_ofMon _ _,rfl,by simp⟩
  | smul c _ h =>
    obtain ⟨d,t,pt,e,f⟩ := h
    exact ⟨_,_,pt.smul c,by simp [e],fun p hp => by simp [f p hp]⟩
  | add _ _ a b =>
    obtain ⟨d,t,pt,e,f⟩ := a
    obtain ⟨D,T,h,E,F⟩ := b
    refine ⟨_,pad P D univ * t + pad P d univ * T,
      ((pp D).mul pt).add (by rw [add_comm]; exact (pp d).mul h), ?_,fun p hp => ?_⟩
    · rw [map_add,map_add,← e,← E,see_pad,see_pad]
    · rw [map_add,map_add,map_mul,map_mul,box_pad hp,box_pad hp,one_mul,one_mul,f p hp,F p hp]

theorem fiber_zero (full : ∀ i, (P i).IsFull) (hz : ∀ i, (P i).Clean (z i))
    {j} {s : Sec P} (h : ∀ p ∈ peers P z, through p j s = 0) (g : Gens P) :
    diskData z g j s = 0 := by
  obtain ⟨_,t,pt,e,f⟩ := match_pure (z := z) g j s
  rw [← e]
  apply vanish_rows pt _ (atRow (fibers P z) (fun i => j i+1))
  · intro a
    let p : Pt P := fun i => (a i).1
    have hp : p ∈ peers P z := Fintype.mem_piFinset.mpr fun i => (a i).1.2
    rw [← map_zero (see (trows p fun i => (a i).2))]
    exact box_eq.mp (show through p j t = through p j 0 by
      rw [f p (aff_peer hp),h p hp,map_zero]) _ fun i => (a i).2.isLt
  intro i u hu k
  exact disk_vanish (g i) (full i) (hz i) hu _
    (fun p hp => le_order_trow.mpr fun n hn => k (⟨_,hp⟩,⟨_,hn⟩)) (Nat.lt_succ_self _)

theorem through_zero {p : Pt P} {s : Sec P} (h : ptEval p s = 0) :
    through p 0 s = 0 := by
  exact deep.box (l := 0) (deep_one h) (by simp)

/-- Base tuple safely in the unit disk. -/
structure Interior (v : AbsPlace) (z : K → Qbar) (A : ℝ) : Prop where
  nn : 0 ≤ A
  unit (i) : v.abs (z i) ≤ 1
  room (i) : v.IsArch → v.abs (z i) + Real.exp (-A) ≤ 1

omit [DecidableEq K] in
theorem abs_disk {A} (hz : Interior v z A) (g : Gens P) (j) (s : Sec P) :
    v.abs (diskData z g j s) ≤ norm v s * Real.exp ((∑ i, (j i : ℝ))*A) := by
  apply abs_form _ _ (Real.exp_nonneg _)
  intro m _
  rw [see_ofMon,map_prod,sum_mul,Real.exp_sum]
  apply prod_le_prod₀ (fun _ _ => v.abs.nonneg _)
  intro i _
  rw [disks,disk_read,poly_mon]
  split
  · exact mono_inside (hz.unit i) hz.nn (hz.room i) _ _
  · rw [map_zero,coeff_zero,map_zero]
    exact Real.exp_nonneg _

theorem coeff_arch {s : Sec P} {d} (hs : s.Pure d) {D} (deg : ∀ i, d i ≤ D)
    (hv : v.IsArch) {b ε ρ : ℝ}
    (he : 0 ≤ ε) (hρ : Real.exp (-ε) < ρ)
    (h : ∀ z, (∀ i, v.abs (z i) < ρ) → ∀ g, v.abs (entry z g s) ≤ Real.exp b)
    (m) :
    v.abs (s.coeff m) ≤ Real.exp (b + Fintype.card K*(D*ε)) := by
  let g i := (m i).gen
  let t i (z : {z // v.abs z < ρ}) := disk (P i) z.val (g i) 0
  rw [← see_coeff]
  apply change_rows hs _ t (fun S a => v.abs a ≤ Real.exp (b + S.card*(D*ε)))
  · intro z
    simp only [card_empty,Nat.cast_zero,zero_mul,add_zero]
    exact h _ (fun i => (z i).2) g
  intro i S hi u hu k
  rw [coeffRow_apply]
  by_cases ne : u.uni (m i) = 0
  · rw [ne,map_zero]; exact Real.exp_nonneg _
  rw [← poly_coeff hu (m i) ne, card_insert_of_notMem hi,Nat.cast_add,
    Nat.cast_one,add_mul,one_mul,← add_assoc,Real.exp_add]
  have k' z (_ : Real.exp (-ε) < v.abs z) (hz : v.abs z < ρ) :
      v.abs ((poly (P i) (g i) u).eval z) ≤ Real.exp (b + S.card*(D*ε)) := by
    rw [← disk_zero]; exact k ⟨z,hz⟩
  have k'' := circle_read hv (Real.exp_pos _) hρ k' (m i).x
  rw [Real.exp_neg,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at k''
  apply k''.trans
  rw [Real.exp_nat_mul (n := D)]
  have hw := (Sec.pure_uni_iff ..).mpr hu _ ne
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (Real.one_le_exp he) ((x_le _).trans (hw.trans_le (deg i))))
      (Real.exp_nonneg _)

structure Residue (v : AbsPlace) (Z : K → Finset Qbar) : Prop where
  unit (i) : ∀ z ∈ Z i, v.abs z = 1
  sep (i) : ∀ z ∈ Z i, ∀ w ∈ Z i, z ≠ w → v.abs (z-w) = 1

private theorem grid_coeff {s : Sec P} {d} (hs : s.Pure d) {Z : K → Finset Qbar}
    {L} (big : ∀ i, d i < (Z i).card * L)
    (ok : Qbar → Prop) (h0 : ok 0)
    (read : ∀ i (f : Qbar[X]), f.natDegree < (Z i).card * L →
      (∀ z ∈ Z i, ∀ j < L, ok ((taylor z f).coeff j)) → ∀ n, ok (f.coeff n))
    (h : ∀ z, (∀ i, z i ∈ Z i) → ∀ j, (∀ i, j i < L) → ∀ g, ok (diskData z g j s))
    (m) :
    ok (s.coeff m) := by
  let g i := (m i).gen
  let t i (a : Z i × Fin L) := disk (P i) a.1 (g i) a.2
  rw [← see_coeff]
  apply change_rows hs _ t (fun _ => ok)
  · intro a; exact h _ (fun i => (a i).1.2) _ (fun i => (a i).2.isLt) g
  intro i S _ u hu k
  rw [coeffRow_apply]
  by_cases ne : u.uni (m i) = 0
  · rwa [ne]
  rw [← poly_coeff hu (m i) ne]
  apply read i _ ((poly_degree _ hu).trans_lt (big i))
  intro z hz j hj
  exact k (⟨_,hz⟩,⟨_,hj⟩)

theorem disk_detect {s : Sec P} {d} (hs : s.Pure d) {Z : K → Finset Qbar}
    {L} (big : ∀ i, d i < (Z i).card * L)
    (h : ∀ z, (∀ i, z i ∈ Z i) → ∀ j, (∀ i, j i < L) → ∀ g, diskData z g j s = 0) :
    s = 0 := by
  ext m
  rw [Sec.coeff_zero,Finsupp.zero_apply]
  exact grid_coeff hs big (fun a => a = 0) rfl (fun i f lt k n => by
    rw [taylor_vanish (Subtype.val_injective (p := fun z => z ∈ Z i)) (L := L) (by simpa)
      (fun z => k z z.2),coeff_zero]) h m

theorem coeff_finite {s : Sec P} {d} (hs : s.Pure d) {Z} (res : Residue v Z)
    (hv : ¬v.IsArch) {L} (big : ∀ i, d i < (Z i).card * L)
    {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ z, (∀ i, z i ∈ Z i) → ∀ j, (∀ i, j i < L) → ∀ g, v.abs (diskData z g j s) ≤ b)
    (m) :
    v.abs (s.coeff m) ≤ b := by
  exact grid_coeff hs big (fun a => v.abs a ≤ b) (by simpa)
    (fun i _ lt => residue_read hv (res.unit i) (res.sep i) lt hb) h m

theorem entry_near {w : K → Qbar} {A b : ℝ}
    (near : ∀ i, v.abs (w i - z i) ≤ Real.exp (-A) / 2)
    {g : Gens P} {s : Sec P}
    (h : ∀ j, v.abs (diskData z g j s) ≤ Real.exp (b + (∑ i, (j i : ℝ))*A)) :
    v.abs (entry w g s) ≤ Real.exp (b + Fintype.card K) := by
  let z' (S : Finset K) (i) := if i ∈ S then w i else z i
  suffices ∀ (S : Finset K) j, (∀ i ∈ S, j i = 0) →
      v.abs (diskData (z' S) g j s) ≤ Real.exp (b + (∑ i, (j i : ℝ))*A + S.card) by
    simpa [show z' univ = w by ext; simp [z']] using this univ 0 (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty => simpa [z'] using h
  | insert i S hi ih =>
    intro j hj
    have hj0 := hj i (mem_insert_self ..)
    let u := poly (P i) (g i) (axis (disks (z' S) g j) i s)
    rw [see_one_axis (i := i) (r := disks (z' S) g j) (by simp +contextual [disks,z'])]

    rw [disks,hj0,disk_zero, show z' (insert i S) i = w i by simp [z'],
      card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,← add_assoc]
    apply inside_read v u (near i)
    intro n
    have e : (∑ k, (update j i n k : ℝ)) = (∑ k, (j k : ℝ)) + n := by
      rw [← sum_erase_add _ _ (mem_univ i),update_self]
      congr 1
      conv_rhs => rw [← sum_erase_add _ _ (mem_univ i),hj0,Nat.cast_zero,add_zero]
      exact sum_congr rfl fun k hk => by simp [(mem_erase.mp hk).1]
    have hn := ih (update j i n) (by
      intro k hk
      rw [update_of_ne (ne_of_mem_of_not_mem hk hi)]
      exact hj k (mem_insert_of_mem hk))
    rw [see_one_axis (i := i) (r := disks (z' S) g j) (by simp +contextual [disks]),
      disks,update_self,disk_read,show z' S i = z i by simp [z',hi],e] at hn
    exact hn.trans_eq (congrArg _ (by ring))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Mirage
