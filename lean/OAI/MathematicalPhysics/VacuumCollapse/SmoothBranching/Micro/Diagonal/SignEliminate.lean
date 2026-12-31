module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.Diagonal.SignStreams

/-!
# Diagonalization: high-order elimination

Two exact shears per iteration. If the off-diagonal entries have
filtered order m ≤ 1/2, this improves them by half an order at
the expense of one time derivative.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.Diagonal

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix RealArith

open Filter Set Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

section
variable {A : Type} [Ring A] (i : Bool) (z : Stream A) (X : Mat (Stream A))

lemma split_mul {R : Type} [Ring R] (V W : Mat R) (j k) :
    (V*W) j k = V j i * W i k + V j (!i) * W (!i) k := by
  rw [mul_two]; cases i
  · rfl
  · exact add_comm ..

lemma sv : (shear i z).val i i = 1 ∧ (shear i z).val i (!i) = z ∧
    (shear i z).val (!i) i = 0 ∧ (shear i z).val (!i) (!i) = 1 := by
  cases i <;> exact ⟨rfl,rfl,rfl,rfl⟩

lemma se : ((shear i z)⁻¹).val = (shear i (-z)).val := by cases i <;> rfl

lemma sweep :
    change (shear i z) X i i = X i i + z * X (!i) i ∧
    change (shear i z) X (!i) (!i) = X (!i) (!i) - X (!i) i * z ∧
    change (shear i z) X (!i) i = X (!i) i ∧
    change (shear i z) X i (!i) =
      (z.d + (X i (!i) + z * X (!i) (!i))) - (X i i + z * X (!i) i)*z := by
  simp only [change, split_mul i, se, D_apply, Matrix.add_apply, sv, Stream.d_one,
    Stream.d_zero, one_mul, zero_mul, mul_neg, mul_one, mul_zero, add_zero, zero_add,
    sub_eq_add_neg]
  exact ⟨trivial, add_comm .., trivial, add_comm ..⟩

end

variable {n : ℕ} {I : Type}

/-- Sweep targeting the entry in row i, using a gap inverse. -/
noncomputable def cut (i : Bool) (J : S n I) (X : G n I) : Change n I :=
  shear i (J * X i (!i))

noncomputable def step (J : Bool → S n I) (X : G n I) : Change n I :=
  cut true (J true) X * cut false (J false) X

noncomputable def finish (J : Bool → S n I) (X : G n I) :
    ℕ → Change n I → Change n I
| 0, s => s
| k+1, s => finish J X k (step J (change s X) * s)

variable [Fintype I]

lemma Acts.finish [QuantAPI] {b : Budget} {T : Hy (Set ℝ)}
    {X : Hy (ℝ → G n I)} {J : Hy (ℝ → Bool → S n I)} {s : Hy (ℝ → Change n I)}
    {k : ℕ} (h : Acts b T (k+1) s) (hx : Running b T k X)
    (hj : ∀ i, Honest b T k (fun t => J t i)) :
    Acts b T 1 (fun t => finish (J t) (X t) k (s t)) := by
  induction k generalizing s with
  | zero => simp only [Diagonal.finish]; exact h
  | succ k ih =>
    have one (i) : Acts b T (k+1) (fun t =>
        Diagonal.cut i (J t i) (Diagonal.change (s t) (X t))) :=
      .shear i ((hj i).mul (h.change hx (by omega) i (!i)))
    simp only [Diagonal.finish]
    exact ih (((one true).mul (one false)).mul h.cut) hx.cut (fun i => (hj i).cut)

variable [DecidableEq I]

structure Slot (b : Budget) (k : ℕ) (w : Hy (WC n I)) (l : Hy (Bool → MSym n I I))
    (X : Hy (G n I)) : Prop where
  gen (i : Bool) : SingleGen b (w.p i) (l i) (X i i).val true
  firm (i : Bool) : Firm b k 1 (X i i)

structure Leak (b : Budget) (k : ℕ) (m : ℝ) (x : Hy (S n I)) : Prop where
  val : Ps b 0 x.val
  loose : Loose b k m x

structure Reduced (b : Budget) (k : ℕ) (w : Hy (WC n I)) (l : Hy (Bool → MSym n I I))
    (m : ℝ) (X : Hy (G n I)) : Prop extends Slot b k w l X where
  leak (i : Bool) : Leak b k m (X i (!i))

def invSym (w : WC n I) (i : Bool) : MSym n I I :=
  fun z => (-Complex.I * pol i / (2*w.H z)) • 1

structure Gap (b : Budget) (k : ℕ) (w : Hy (WC n I)) (i : Bool) (J : Hy (S n I)) : Prop where
  pos : ∀ z : Hy (PS n), 1 ≺[b] brk z.2 → Ev (0 < w.H z)
  quant : Quant b (-1) (1/2) (invSym w i) J.val true
  firm : Firm b k (-1) J

variable {b : Budget} {k : ℕ} {w : Hy (WC n I)} {l : Hy (Bool → MSym n I I)}
variable {m : ℝ} {X : Hy (G n I)} {i : Bool} {J : Hy (S n I)}

lemma Gap.restrict (h : Gap b k w i J) {j} (hj : j ≤ k := by omega) :
    Gap b j w i J := ⟨h.pos,h.quant,h.firm.cut hj⟩

lemma Slot.restrict (h : Slot b k w l X) {j} (hj : j ≤ k := by omega) :
    Slot b j w l X := ⟨h.gen,fun i => (h.firm i).cut hj⟩

omit [DecidableEq I] in
lemma Leak.restrict {x : Hy (S n I)} (h : Leak b k m x) {j} (hj : j ≤ k := by omega) :
    Leak b j m x := ⟨h.val,h.loose.cut hj⟩

lemma invSym_id (w : WC n I) (i : Bool) (z : PS n) (hz : 0 < w.H z) :
    (oscSym (w.p i) z - oscSym (w.p (!i)) z) * invSym w i z = 1 := by
  have h : (w.H z : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  simp only [oscSym, invSym, ← sub_smul, smul_mul_assoc, one_mul, smul_smul]
  convert one_smul ℂ _ using 2
  simp only [WC.p, pol_not]
  push_cast
  field_simp
  have hp : (pol i : ℂ)^2 = 1 := by exact_mod_cast pol_sq i
  ring_nf
  simp [Complex.I_sq,hp]

variable [QuantAPI]

lemma Slot.residual [EgAPI] (h : Slot b k w l X) (g : Gap b k w i J) :
    Loose b k (-(1/2)) (1 - (X i i - X (!i) (!i))*J) := by
  apply (Firm.one.sub (((h.firm i).sub (h.firm (!i))).mul g.firm).order).drop
  have q := ((h.gen i).principal.sub (h.gen (!i)).principal).gain (1/2)
  rw [← zero_sub]
  apply Quant.psZero
  exact ((Quant.id (g := 1/2)).sub (q.comp g.quant).order).congrHigh fun z hz =>
    (g.pos z hz).mono fun p => by
      simp only [Pi.sub_apply, Pi.zero_apply, invSym_id _ _ _ p, sub_self]

lemma Slot.cut [EgAPI]
    (h : Slot b k w l X) (g : Gap b (k+1) w i J)
    (t : Leak b (k+1) m (X i (!i))) (o : Leak b k (1/2) (X (!i) i))
    (hm : m ≤ 1/2) :
    Slot b k w l (change (cut i J X) X) ∧
    Leak b k (m-1/2) (change (cut i J X) X i (!i)) := by
  have z := g.firm.loose.mul t.loose
  have zv := g.firm.val.comp t.val
  constructor
  · constructor
    · intro p
      rcases show p = i ∨ p = !i from by cases p <;> cases i <;> decide with rfl | rfl
      · simp only [Diagonal.cut, sweep]
        exact { h.gen p with quant := (h.gen p).quant.addPs (zv.comp o.val) }
      · simp only [Diagonal.cut, sweep, sub_eq_add_neg]
        exact { h.gen _ with quant := (h.gen _).quant.addPs (o.val.comp zv).neg }
    · intro p
      rcases show p = i ∨ p = !i from by cases p <;> cases i <;> decide with rfl | rfl
      · simp only [Diagonal.cut, sweep]
        exact (h.firm _).add (.of_loose (z.cut.mul o.loose) (by rarith [hm]))
      · simp only [Diagonal.cut, sweep]
        exact (h.firm _).sub (.of_loose (o.loose.mul z.cut) (by rarith [hm]))

  · suffices e : Loose b k (m-1/2) (change (Diagonal.cut i J X) X i (!i)) from
      ⟨e.val.order (by rarith [hm]), e⟩
    have split {A : Type} [Ring A] (a d t o J e : A) :
        e + (t + (J*t)*d) - (a+(J*t)*o)*(J*t) =
        (e + (1-(a-d)*J)*t - (d*(J*t)-(J*t)*d)) - ((J*t)*o)*(J*t) := by
      simp only [sub_mul, one_mul, add_mul, mul_assoc]
      abel
    simp only [Diagonal.cut, sweep, split]
    have comm := (h.firm (!i)).comm z.cut (a := fun p => -Complex.I * w.p (!i) p)
      ((h.gen (!i)).principal.gain (1/2))
    exact (((z.slope k (by omega)).order.add
      ((h.residual g.restrict).mul t.loose.cut).order).sub comm.order).sub
      (((z.cut.mul o.loose).mul z.cut).order (by rarith [hm]))

omit [DecidableEq I] in
lemma Leak.order {x : Hy (S n I)} (h : Leak b k m x) {r : ℝ} (hm : m ≤ r) :
    Leak b k r x := ⟨h.val,h.loose.order hm⟩

lemma Reduced.step [EgAPI] (h : Reduced b (k+1) w l m X)
    {J : Hy (Bool → S n I)} (g : ∀ i, Gap b (k+1) w i (J i)) (hm : m ≤ 1/2) :
    Reduced b k w l (m-1/2) (change (step J X) X) := by
  obtain ⟨s,t⟩ := h.toSlot.restrict.cut (g false) (h.leak false)
    (((h.leak true).restrict).order hm) hm
  have saved : ∀ i J (X : G n I), change (cut i J X) X (!i) i = X (!i) i :=
    fun i _ _ => (sweep i _ _).2.2.1
  have saved' : ∀ J (X : G n I), change (cut false J X) X true false = X true false :=
    saved false
  have t' : Leak b (k+1) m (change (cut false (J false) X) X true false) := by
    simp only [saved']
    exact h.leak true
  obtain ⟨s',t''⟩ := s.cut (g true) t' (t.order (by rarith [hm])) hm
  simp only [Diagonal.step, change_mul]
  unfold cut at *
  simp only [Bool.not_true, saved'] at s' t''
  refine ⟨s', ?_⟩
  rintro (_|_)
  · have same : ∀ z (X : G n I), change (shear true z) X false true = X false true :=
      fun _ _ => (sweep true _ _).2.2.1
    simp only [Bool.not_false,same]
    exact t
  · exact t''

abbrev level : Bool → ℝ := signLevel (1/2)

structure Codec (b : Budget) (w : Hy (WC n I)) (s : Hy (Change n I)) : Prop where
  enc (i j : Bool) : Quant b (level j) 1 (fun z => w.encSym (1/2) i j z • 1)
    (s.val i j).val true
  dec (i j : Bool) : Quant b (-level i) 1 (fun z => w.decSym (1/2) i j z • 1)
    ((s⁻¹).val i j).val true
  direct (i j : Bool) : Firm b 1 (level j) (s.val i j)
  inverse (i j : Bool) : Firm b 1 (-level i) ((s⁻¹).val i j)

variable {s : Hy (Change n I)}

lemma Codec.frameGood (hs : Codec b w s) (hw : SignBase b w) :
    GoodFrame b (1/2) w (frame s) where
  base := hw
  qD i j := by simp only [frame,bentry_base]; exact hs.enc i j
  qE i j := by simp only [frame,bentry_base]; exact hs.dec i j
  psDdot i j := by
    simp only [frame,bentry_base]
    exact ((hs.direct i j).slope 0 (by decide)).val
  psEdot i j := by
    simp only [frame_Edot,bentry_base]
    exact ((hs.inverse i j).slope 0 (by decide)).val

omit [QuantAPI] in
lemma left_shear {A : Type} [Ring A] (i : Bool) (z : Stream A)
    (X : Mat (Stream A)) (p q : Bool) :
    ((shear i z).val * X) p q = X p q + (if p = i then z else 0) * X (!p) q := by
  rcases show p = i ∨ p = !i from by cases p <;> cases i <;> decide with rfl | rfl

  · rw [split_mul p, (sv _ _).1, one_mul, (sv _ _).2.1, ite_eq_left rfl]
  · rw [split_mul i, (sv _ _).2.2.1, zero_mul, (sv _ _).2.2.2, one_mul, zero_add,
      ite_eq_right (by cases i <;> decide), zero_mul, add_zero]

omit [QuantAPI] in
lemma right_shear {A : Type} [Ring A] (i : Bool) (z : Stream A)
    (X : Mat (Stream A)) (p q : Bool) :
    (X * (shear i z).val) p q = X p q + X p (!q) * (if q = i then 0 else z) := by
  rcases show q = i ∨ q = !i from by cases q <;> cases i <;> decide with rfl | rfl
  · rw [split_mul q, (sv _ _).1, mul_one, (sv _ _).2.2.1, ite_eq_left rfl]
  · rw [split_mul i, (sv _ _).2.1, (sv _ _).2.2.2, mul_one, Bool.not_not,
      ite_eq_right (by cases i <;> decide), add_comm]

lemma Codec.shear (h : Codec b w s) (i : Bool) {z : Hy (S n I)}
    (hv : Ps b (-1) z.val) (hz : Firm b 1 0 z) :
    Codec b w (shear i z * s) := by
  constructor
  · intro p q
    simp only [Units.val_mul,left_shear]
    by_cases hp : p = i
    · simp only [hp, ite_true]
      exact (h.enc i q).addPs (hv.comp (h.direct _ _).val)
    · simp only [ite_eq_right hp, zero_mul, add_zero]
      exact h.enc p q

  · intro p q
    simp only [mul_inv_rev, Units.val_mul,se,right_shear]
    by_cases hp : q = i
    · simp only [hp, ite_true, mul_zero, add_zero]
      exact h.dec p i
    · simp only [ite_eq_right hp]
      exact (h.dec p q).addPs ((h.inverse _ _).val.comp hv.neg)
  · intro p q
    simp only [Units.val_mul,left_shear]
    by_cases hp : p = i
    · simp only [hp, ite_true]
      exact (h.direct i q).add (hz.mul (h.direct _ _)).order
    · simp only [ite_eq_right hp, zero_mul, add_zero]
      exact h.direct p q
  · intro p q
    simp only [mul_inv_rev, Units.val_mul,se,right_shear]
    by_cases hp : q = i
    · simp only [hp, ite_true, mul_zero, add_zero]
      exact h.inverse p i
    · simp only [ite_eq_right hp]
      exact (h.inverse p q).add ((h.inverse _ _).mul hz.neg).order

lemma Codec.cut (h : Codec b w s) (g : Gap b (k+1) w i J)
    (t : Leak b (k+1) m (X i (!i))) (hm : m ≤ 1/2) :
    Codec b w (cut i J X * s) :=
  h.shear i (g.firm.val.comp t.val).order (.of_loose
    (g.firm.loose.mul t.loose).cut (by rarith [hm]))

variable [EgAPI]

lemma Reduced.finish (hs : Codec b w s) (h : Reduced b k w l m (change s X))
    {J : Hy (Bool → S n I)} (g : ∀ i, Gap b k w i (J i)) (hm : m ≤ 1/2) :
    Codec b w (finish J X k s) ∧
    Reduced b 0 w l (m - k/2) (change (finish J X k s) X) := by
  induction k generalizing m s with
  | zero =>
    simp only [Diagonal.finish, Nat.cast_zero, zero_div, sub_zero]
    exact ⟨hs,h⟩
  | succ k ih =>
    simp only [Diagonal.finish, Nat.cast_succ]
    rw [show m - ((k:ℝ)+1)/2 = m - 1/2 - k/2 by ring]
    apply ih
    · simp only [Diagonal.step,mul_assoc]
      exact (hs.cut (g false) (h.leak false) hm).cut (g true) (h.leak true) hm
    · simp only [change_mul]
      exact h.step g hm
    · exact fun i => (g i).restrict
    · rarith [hm]

lemma Reduced.deep (h : Reduced b 0 w l (1/2 - k/2) X) :
    DeepSigned b k w l (base X) where
  jp i := (h.gen i).jp
  principal := by
    refine Quant.ofBlocks ?_
    intro i j
    simp only [bentry_base]
    by_cases hij : i = j
    · simp only [hij,sentry_sdiag]; exact (h.gen j).principal
    · simp only [sentry_sdiag_ne _ hij]
      simp only [show j = !i from by cases i <;> cases j <;> first | rfl | contradiction]
      exact (h.leak i).val.quant
  multi hk := by
    refine ⟨fun i => (h.gen i).jp, fun i => (h.gen i).jl, ?_⟩
    refine Quant.ofBlocks ?_
    intro i j
    simp only [bentry_base]
    by_cases hij : i = j
    · simp only [hij,sentry_sdiag]; exact (h.gen j).quant
    · simp only [sentry_sdiag_ne _ hij]
      simp only [show j = !i from by cases i <;> cases j <;> first | rfl | contradiction]
      have hk' : 3 ≤ (k:ℝ) := by exact_mod_cast hk
      exact (h.leak i).loose.val.quant (by rarith [hk'])
  off {i j} hij := by
    simp only [bentry_base, show j = !i from by cases i <;> cases j <;> first | rfl | contradiction]
    exact (h.leak i).loose.val.order

omit [EgAPI] in
lemma Reduced.seed (h : Slot b k w l X)
    (hf : ∀ i : Bool, Firm b k 1 (X i (!i)))
    (hp : ∀ i : Bool, Ps b 0 (X i (!i)).val) :
    Reduced b k w l (1/2) X :=
  ⟨h, fun i => ⟨hp i,(hf i).drop (hp i).order⟩⟩

theorem eliminate (hs : Codec b w s) (hw : SignBase b w)
    (h : Reduced b k w l (1/2) (change s X))
    {J : Hy (Bool → S n I)} (g : ∀ i, Gap b k w i (J i)) :
    GoodFrame b (1/2) w (frame (finish J X k s)) ∧
    DeepSigned b k w l ((frame (finish J X k s)).signed (base X)) := by
  obtain ⟨a,c⟩ := h.finish hs g le_rfl
  simp only [frame_signed]
  exact ⟨a.frameGood hw,c.deep⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.Diagonal
