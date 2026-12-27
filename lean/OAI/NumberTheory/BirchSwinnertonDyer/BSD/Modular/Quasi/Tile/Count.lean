module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Tile.Move
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Tile.Base

/-!
Completion of Tile laws. Counting multiplicities in the right-factorization
step, then induction on the index. Symbols and Hecke are integral
(no division).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

namespace Tile

open Matrix

open Auto

variable {s : Spec} {q r : Nat.Primes} {A : Type*} [AddCommGroup A]
variable {X : Raw A} {k k' : Khat} {M N B : Mat} {x y : Vec}

section Multiplicity
variable {H : Sq (ZMod q)}

private theorem none_iff :
    H *ᵥ dir (q:=q) none = 0 ↔ col H = 0 := by
  simp [dir,col,funext_iff]

private theorem some_iff (i : ZMod q) :
    H *ᵥ dir (q:=q) (some i) = 0 ↔ ∀ a, H a 0*i+H a 1=0 := by
  simp [dir,funext_iff]

private theorem kernel_unique (hd : H.det = 0) (hh : H ≠ 0) :
    ∃! i : Dir q, H *ᵥ dir i = 0 := by
  by_cases h : col H = 0
  · refine ⟨none,none_iff.mpr h,?_⟩
    rintro (_|i) g
    · rfl
    · exfalso; apply hh; ext a b
      have e : H a 0 = 0 := congrFun h a
      fin_cases b
      · exact e
      · simpa [e] using (some_iff i).mp g a
  obtain ⟨a,ha⟩ : ∃ a, H a 0 ≠ 0 := by
    by_contra! g; exact h (funext g)
  refine ⟨some (-H a 1/H a 0),(some_iff _).mpr ?_,?_⟩
  · intro b
    rw [add_eq_zero_iff_eq_neg, ← mul_div_assoc, div_eq_iff ha]
    rw [det_fin_two] at hd
    have aux (i : Fin 2) : i=0 ∨ i=1 := by omega
    rcases aux a with rfl|rfl <;> rcases aux b with rfl|rfl
    · ring
    · linear_combination hd
    · linear_combination -hd
    · ring
  · rintro (_|i) g
    · exact (h (none_iff.mp g)).elim
    · congr 1
      rw [eq_div_iff ha,mul_comm,← add_eq_zero_iff_eq_neg]
      exact (some_iff _).mp g a

private theorem shadow_zero (M) (k : Khat) : shadow q k M = 0 ↔ castM (ZMod q) M = 0 := by
  rw [shadow]
  refine ⟨fun h => ?_, fun e => by rw [e,zero_mul]⟩
  rw [← mul_one (castM _ M), ← GL2.mat_one,
    ← mul_inv_cancel (reduceK q (k q)), GL2.mat_mul,← mul_assoc,h,zero_mul]

private def extra (s : Spec) (q : Nat.Primes) (f : Mat → A) (M : Mat) : A :=
  if q ∉ s.U ∧ castM (ZMod q) M = 0 then f M else 0

private theorem count (s : Spec) (q : Nat.Primes) (k : Khat) (M : Mat) (f : Mat → A)
    (h : f M ≠ 0 → (shadow q k M).det = 0 ∧ (q ∈ s.U → col (shadow q k M) ≠ 0)) :
    ∑ i ∈ dirs s q, trim k i f M = f M + q.val • extra s q f M := by
  rcases eq_or_ne (f M) 0 with hf|hf
  · simp [trim,extra,hf]
  obtain ⟨hd,hc⟩ := h hf
  unfold trim extra
  simp only [← shadow_zero M k]
  rcases eq_or_ne (shadow q k M) 0 with e|e
  · have nu : q ∉ s.U := fun t => hc t (by rw [e];rfl)
    simp [dirs,e,nu,Dir,add_smul,add_comm]
  obtain ⟨i,hi,uniq⟩ := kernel_unique hd e
  have hi' : i ∈ dirs s q := by
    unfold dirs
    split
    · rename_i t
      exact Finset.mem_erase.mpr ⟨by rintro rfl; exact hc t (none_iff.mp hi), Finset.mem_univ _⟩
    · exact Finset.mem_univ _
  rw [Finset.sum_eq_single_of_mem i hi', _root_.ite_eq_left hi]
  · simp [e]
  · intro j _ hj
    exact _root_.ite_eq_right fun t => hj (uniq j t)

private theorem crossing_scale {a : ℤ} (ha : a ≠ 0) (M) (x y) :
    crossing ((a • M)*edge x y) = crossing (M*edge x y) := by
  rw [mul_edge,mul_edge,crossing_edge,crossing_edge,smul_mulVec,smul_mulVec,
      side_scale _ ha,side_scale _ ha]

private theorem label_scale (hq : Odd q.val) (n : ℕ) (x y : Vec) (M : Mat) :
    label x y (2*((q.val*n:ℕ):ℤ)) ((q.val:ℤ) • M) =
      if q.val ∣ n then label x y (2*((n/q.val:ℕ):ℤ)) M else 0 := by
  have g : (q.val:ℤ) ≠ 0 := by exact_mod_cast q.property.ne_zero
  have h : Solid ((q.val:ℤ) • M) ↔ Solid M := by
    unfold Solid
    refine forall_congr' fun _ => forall_congr' fun _ => ?_
    change Odd ((q.val:ℤ)*_) ↔ _
    rw [Int.odd_mul, and_iff_right (by exact_mod_cast hq)]
  simp only [label,h,crossing_scale g,det_smul,Fintype.card_fin,pow_two,Nat.cast_mul,
    mul_left_comm (2:ℤ) q.val,mul_assoc,mul_right_inj' g]
  by_cases hd : q.val ∣ n
  · rw [_root_.ite_eq_left hd]
    have eq : (2:ℤ)*n = q.val * (2*((n/q.val:ℕ):ℤ)) := by
      rw [mul_left_comm]; congr 1; exact_mod_cast (Nat.mul_div_cancel' hd).symm
    simp only [eq,mul_right_inj' g]
  rw [_root_.ite_eq_right hd]
  refine _root_.ite_eq_right fun t => ?_
  have d : q.val ∣ 2*n := by
    exact_mod_cast (show (q.val:ℤ) ∣ 2*n from ⟨_,t.2.symm⟩)
  have qtwo := (Nat.prime_dvd_prime_iff_eq q.property Nat.prime_two).mp
    ((q.property.dvd_mul.mp d).resolve_right hd)
  rw [qtwo,Nat.odd_iff] at hq
  omega

private theorem total_extra (hX : Tuned s X) (hq : q ∉ s.S)
    (x y) (k : Khat) (n : ℕ) :
    ∑ᶠ M, extra s q (dot (paint s X k) x y (2*((q.val*n:ℕ):ℤ))) M =
      if q ∉ s.U ∧ q.val ∣ n then P s X (n/q.val) x y k else 0 := by
  by_cases hu : q ∈ s.U
  · simp [extra,hu]
  let f := extra s q (dot (paint s X k) x y (2*((q.val*n:ℕ):ℤ)))
  have re : ∑ᶠ M, f ((q.val:ℤ) • M) = ∑ᶠ M, f M := by
    refine reindex _ (qscale_injective q) (fun M h => ?_) (fun _ => rfl)
    unfold f extra at h
    split at h
    · rename_i t
      obtain ⟨N,e⟩ := (zero_mod_iff ..).mp t.2
      exact ⟨_,e.symm⟩
    · contradiction
  rw [← re]
  have val (M : Mat) : f ((q.val:ℤ) • M) =
      if q.val ∣ n then dot (paint s X k) x y (2*((n/q.val:ℕ):ℤ)) M else 0 := by
    unfold f extra
    rw [_root_.ite_eq_left ⟨hu,(zero_mod_iff ..).mpr ⟨_,rfl⟩⟩,dot,label_scale (odd_prime hq),
      paint_scale hX hq hu]
    split
    · rfl
    · rw [zero_smul]
  rw [finsum_congr val]
  by_cases hd : q.val ∣ n
  · rw [_root_.ite_eq_left ⟨hu,hd⟩]; simp only [_root_.ite_eq_left hd]; rfl
  · simp [hd]

end Multiplicity

theorem recurrence {n : ℕ} {Y : Raw A} (hX : Tuned s X) (hq : q ∉ s.S)
    (hY : Central Y) (hR : Record s X n Y) (hx : Mixed x) (hy : Mixed y)
    (k : Khat) :
    eval (operator s q Y) x y k = P s X (q.val*n) x y k +
      if q ∉ s.U ∧ q.val ∣ n then q.val • P s X (n/q.val) x y k else 0 := by
  let f := dot (paint s X k) x y (2*((q.val*n:ℕ):ℤ))
  let g := extra s q f
  have hf : Function.HasFiniteSupport f := dot_support _ hx hy _
  have hg : Function.HasFiniteSupport g := hf.subset (by
    intro M h e
    exact h (by simp [g, extra,e]))
  let r : A →+ A := ⟨⟨(q.val • ·),smul_zero _⟩,smul_add _⟩
  have c (M) : ∑ i ∈ dirs s q, trim k i f M = f M + r (g M) := by
    refine count s q k M f ?_
    intro t
    constructor
    · have l : label x y (2*((q.val*n:ℕ):ℤ)) M ≠ 0 := fun e => t (by simp only [f,dot,e,zero_smul])
      rw [shadow,det_mul,det_castM,(label_ne l).2.1]; simp
    · exact fun u => column_ne X u (fun e => t (by simp [f,dot,e]))
  have hr : Function.HasFiniteSupport fun M => r (g M) :=
    hg.subset (fun _ h e => h (by simp [e]))
  rw [move hq hY hR hx hy, finsum_congr c, finsum_add_distrib hf hr,
    ← map_finsum r hg, total_extra hX hq]
  split <;> simp [r, P, ink, f]

/-- Integral-symbol projection family, intertwining good operators. -/
private structure Family (s : Spec) (n : ℕ) (R : Raw A → Raw A) : Prop where
  central (X : Raw A) : Tuned s X → Central (R X)
  natural (q : Nat.Primes) (X : Raw A) : R (operator s q X) = operator s q (R X)
  record (X : Raw A) : Tuned s X → Record s X n (R X)

private theorem family (s : Spec) (n : ℕ) : ∃ R : Raw A → Raw A, Family s n R := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 1 with rfl|hn
    · refine ⟨fun X => 4 • X, fun X hX => hX.central.smul _, ?_, ?_⟩
      · intro q X; rw [map_nsmul]
      · intro X hX x y hx hy k
        exact base_tile hX hx hy k
    by_cases d : ∃ q ∈ s.S, q.val ∣ n
    · obtain ⟨q,h,m,rfl⟩ := d
      refine ⟨fun _ => 0, fun _ _ => .zero, by simp, ?_⟩
      intro X _ x y hx hy k
      exact delete X k h m x y
    have nz : n ≠ 0 := by rintro rfl; exact d ⟨_,s.two,dvd_zero _⟩
    obtain ⟨p,hp,m,rfl⟩ := Nat.exists_prime_and_dvd hn
    let q : Nat.Primes := ⟨p,hp⟩
    have hq : q ∉ s.S := fun h => d ⟨q,h,dvd_mul_right ..⟩
    have lt : m < p*m := lt_mul_of_one_lt_left
      (Nat.pos_of_ne_zero (right_ne_zero_of_mul nz)) hp.one_lt
    obtain ⟨R,hR⟩ := ih m lt
    obtain ⟨T,hT⟩ := ih (m/q.val) ((Nat.div_le_self ..).trans_lt lt)
    refine ⟨fun X => operator s q (R X) +
      -(if q ∉ s.U ∧ q.val ∣ m then q.val • T X else 0), ?_, ?_, ?_⟩
    · intro X hX
      apply (operator_central s q (hR.central _ hX)).add
      apply Central.neg
      split
      · exact (hT.central _ hX).smul _
      · exact .zero
    · intro r X
      have e := DFunLike.congr_fun (operator_commute (A:=A) s q r).eq (R X)
      rw [end_mul_apply,end_mul_apply] at e
      rw [map_add,hR.natural,e,map_neg]
      split
      · rw [map_nsmul,hT.natural]
      · rw [map_zero]
    · intro X hX x y hx hy k
      rw [eval, Raw.add_apply, Raw.neg_apply, ← eval,
        recurrence hX hq (hR.central _ hX) (hR.record _ hX) hx hy k]
      split
      · rw [Raw.smul_apply, ← eval, ← hT.record _ hX x y hx hy k, add_neg_cancel_right]
      · rw [Raw.zero_apply,neg_zero,add_zero,add_zero]

theorem laws (hX : Tuned s X) (k : Khat) : Laws s X k := by
  refine ⟨base_tile hX left_mix right_mix k,
    fun _ h n => delete X k h n left right, ?_⟩
  intro q h n
  obtain ⟨R,hR⟩ := family (A:=A) s n
  rw [stripe_p,hR.record _ (hX.operator' q) left right left_mix right_mix, hR.natural]
  exact recurrence hX h (hR.central _ hX) (hR.record _ hX) left_mix right_mix k

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Tile
