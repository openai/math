module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.BN.World

/-!
# Free taps and physical valuation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter
open scoped RealInnerProductSpace Topology

namespace BSD.H.BN

open World

variable {ι K : Type} [NontriviallyNormedField K] {z : Zoom ι} {v : View K z}
variable {w r : World v} {x y : Run v}

/-- `x` is freely available at `p` with intercept `b`. -/
def Cheap (w : World v) (p : ι → Point) (b : ℝ) (x : Run v) : Prop :=
  Free w (tap x fun i => (p i,b))

variable {p q : ι → Point} {a b : ℝ}

lemma tpos (t : Temp) : 0 < (t : ℝ) := by positivity

lemma temp_iff {t : Temp} {p : Flat.TF Point K}
    (h : LocalTF t p) {x : K} :
    p.logVal x ≤ ↑(-a/(t:ℝ)) ↔ Deep a x := by
  rw [h.temp.le_iff (tpos _), div_mul_cancel₀ _ (tpos t).ne']
  rfl

namespace Cheap

lemma mono (h : Cheap w p b x) (l : w ≤ r) : Cheap r p b x :=
  Free.mono h l

lemma of_mem (h : ∀ᶠ i in z.ul, (x i,p i,b) ∈ w.t i) :
    Cheap w p b x :=
  Free.of_le (tap_le.mpr h)

lemma congr (h : Cheap w p b x)
    (e : ∀ᶠ i in z.ul, x i = y i) (f : p =ᶠ[z.ul] q) :
    Cheap w q b y := by
  intro r l
  apply (h l).of_smaller
  apply tap_le.mpr
  filter_upwards [e,f] with i e f
  simp [e,f]

lemma change_pos (h : Cheap w p b x) (f : p =ᶠ[z.ul] q) :
    Cheap w q b x :=
  h.congr (.of_forall fun _ => rfl) f

lemma lower (h : Cheap w p b x) (l : a ≤ b) :
    Cheap w p a x := by
  apply Free.import_taps h
  intro r _ mem
  apply Cap.of_le
  filter_upwards [tap_le.mp mem] with i hi
  exact le_of_eq (Bose.price_lower _ _ _ _ (tpos _) hi l)

lemma neg (h : Cheap w p b x) : Cheap w p b (-x) := by
  apply Free.import_taps h
  intro r _ mem
  apply Cap.of_le
  filter_upwards [tap_le.mp mem] with i hi
  exact le_of_eq (Bose.price_neg _ _ _ _ hi)

lemma add (h : Cheap w p b x) (k : Cheap w p b y) :
    Cheap w p b (x+y) := by
  apply Free.import_taps (Free.append h k)
  intro r _ mem
  apply Cap.of_le
  filter_upwards [tap_le.mp (left.trans mem),tap_le.mp (right.trans mem)] with i hi ki
  exact le_of_eq (Bose.price_add _ _ _ _ hi ki)

lemma mul (h : Cheap w p a x) (k : Cheap w p b y) :
    Cheap w p (a+b) (x*y) := by
  apply Free.import_taps (Free.append h k)
  intro r _ mem
  apply Cap.of_le
  filter_upwards [tap_le.mp (left.trans mem),tap_le.mp (right.trans mem)] with i hi ki
  exact le_of_eq (Bose.price_mul _ _ _ _ hi ki)

lemma row (u : ι → Row) (h : ∀ᶠ i in z.ul, loc (u i) = (p i,b)) :
    Cheap w p b (fun i => Signal.X (u i)) := by
  intro r _
  apply Cap.of_le
  filter_upwards [h] with i hi
  unfold price joint factor
  simp only [append_t, tap_t, List.cons_append, List.nil_append, ← hi]
  exact le_of_eq (Bose.price_row _ _ _ _ _)

lemma held {a : Sym v}
    (h : ∀ᶠ i in z.ul, (v.s i).bg.Holds (p i) (a i))
    (k : ∀ᶠ i in z.ul, ∀ l, Deep b (a i l)) :
    Cheap w p b (sym v a) := by
  intro r _
  apply Cap.of_le
  filter_upwards [h,k,v.ok] with i hi ki ok
  apply le_of_eq
  apply Bose.price_held _ _ _ _ hi
  intro l
  exact (temp_iff ok).mpr (ki l)

lemma scalar {c : K} (h : Deep b c) :
    Cheap w p b (algebraMap K (Run v) c) := by
  rw [← (sym v).commutes]
  exact held (.of_forall fun _ _ _ _ => rfl) (.of_forall fun _ _ => h)

lemma zero : Cheap w p b 0 := by simpa using scalar (p := p) (w := w) (Deep.zero b)
lemma one : Cheap w p 0 1 := by simpa using scalar (p := p) (w := w) Deep.one

lemma prod {J : Type*} {s : Finset J} {x : J → Run v} {d : J → ℝ}
    (h : ∀ j ∈ s, Cheap w p (d j) (x j)) :
    Cheap w p (∑ j ∈ s, d j) (∏ j ∈ s, x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one (w := w) (p := p))
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    simp only [Finset.mem_insert, forall_eq_or_imp] at h
    exact h.1.mul (ih h.2)

lemma root (h : Cheap w p a x) {m : ℕ} (hm : m ≠ 0)
    (k : Cheap w p (m*b) (x^m)) : Cheap w p b x := by
  rcases le_total b a with l|l
  · exact h.lower l
  apply Free.import_taps (Free.append h k)
  intro r _ mem
  apply Cap.of_limit (z.grow.const_div_atTop ((m-1:ℝ)*(b-a)))
  filter_upwards [tap_le.mp (left.trans mem),tap_le.mp (right.trans mem)] with i hi ki
  rw [Pi.zero_apply, zero_add]
  exact Bose.price_root _ _ _ _ (tpos _) (Nat.pos_of_ne_zero hm) hi ki l

lemma deep {c : K} (h : Cheap w p b (algebraMap K (Run v) c)) (hw : w.Sound) :
    Deep b c := by
  obtain ⟨i,good,ok⟩ := ((Free.toll h).sound hw |>.and v.ok).exists
  apply (temp_iff ok).mp
  apply Bose.le_of_const _ _ _ _ (a := (p i,b)) good
  rw [append_t, tap_t, scalar_signal]; simp

end Cheap

/-- Physical valuation ≥ b. -/
def Val (w : World v) (c : ι → Base) (b : ℝ) (x : Run v) : Prop :=
  ∀ a < b, Cheap w (locs c) a x

def Bounded (w : World v) (c : ι → Base) (x : Run v) : Prop :=
  ∃ b, Val w c b x

variable {c : ι → Base}

lemma Cheap.val (h : Cheap w (locs c) b x) : Val w c b x :=
  fun _ le => h.lower le.le

namespace Val

lemma mono (h : Val w c b x) (l : w ≤ r) : Val r c b x :=
  fun _ le => (h _ le).mono l

lemma lower (h : Val w c b x) (l : a ≤ b) : Val w c a x :=
  fun _ le => h _ (le.trans_le l)

lemma of_lt (h : ∀ a < b, Val w c a x) : Val w c b x := by
  intro a l
  obtain ⟨_,l₁,l₂⟩ := exists_between l
  exact h _ l₂ _ l₁

lemma bounded (h : Val w c b x) : Bounded w c x := ⟨_,h⟩

lemma scalar {k : K} (h : Deep b k) : Val w c b (algebraMap K (Run v) k) :=
  (Cheap.scalar h).val

lemma deep {k : K} (h : Val w c b (algebraMap K (Run v) k)) (hw : w.Sound) :
    Deep b k :=
  .of_forall_lt fun _ l => (h _ l).deep hw

lemma zero : Val w c b 0 := Cheap.zero.val
lemma one : Val w c 0 1 := Cheap.one.val

lemma add (h : Val w c b x) (k : Val w c b y) : Val w c b (x+y) :=
  fun _ l => (h _ l).add (k _ l)

lemma neg (h : Val w c b x) : Val w c b (-x) :=
  fun _ l => (h _ l).neg

lemma sub (h : Val w c b x) (k : Val w c b y) : Val w c b (x-y) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

lemma mul (h : Val w c a x) (k : Val w c b y) : Val w c (a+b) (x*y) := by
  intro d l
  obtain ⟨e,el,er⟩ := exists_between (show d-b < a by linarith)
  exact ((h _ er).mul (k (d-e) (by linarith))).lower (by linarith)

lemma pow (h : Val w c b x) (m : ℕ) : Val w c (m*b) (x^m) := by
  induction m with
  | zero => simp; exact one
  | succ m ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact ih.mul h

lemma of_pow {m : ℕ} (hm : m ≠ 0) (hx : Bounded w c x)
    (h : Val w c (m*b) (x^m)) : Val w c b x := by
  obtain ⟨a,hx⟩ := hx
  obtain ⟨e,le⟩ := exists_lt a
  exact fun _ l =>
    (hx _ le).root hm (h _ (mul_lt_mul_of_pos_left l (by positivity)))

end Val

namespace Bounded

lemma mono (h : Bounded w c x) (l : w ≤ r) : Bounded r c x := by
  obtain ⟨_,h⟩ := h
  exact (h.mono l).bounded

lemma cheap (h : Bounded w c x) : ∃ b, Cheap w (locs c) b x := by
  obtain ⟨b,h⟩ := h
  obtain ⟨a,l⟩ := exists_lt b
  exact ⟨_,h _ l⟩

lemma scalar (k : K) : Bounded w c (algebraMap K (Run v) k) :=
  (Val.scalar (.of_log k)).bounded

lemma zero : Bounded w c 0 := ⟨0,.zero⟩
lemma one : Bounded w c 1 := Val.one.bounded

lemma add (h : Bounded w c x) (k : Bounded w c y) : Bounded w c (x+y) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,k⟩ := k
  exact ((h.lower (min_le_left a b)).add (k.lower (min_le_right a b))).bounded

lemma mul (h : Bounded w c x) (k : Bounded w c y) : Bounded w c (x*y) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,k⟩ := k
  exact (h.mul k).bounded

end Bounded

def bounded (w : World v) (c : ι → Base) : Subalgebra K (Run v) where
  carrier := {x | Bounded w c x}
  add_mem' := Bounded.add
  mul_mem' := Bounded.mul
  algebraMap_mem' := Bounded.scalar

/-- Physical agreement, in the seminorm. -/
def Like (w : World v) (c : ι → Base) (x y : Run v) : Prop :=
  ∀ b, Val w c b (x-y)

variable {x' y' : Run v}

namespace Like

lemma mono (h : Like w c x y) (l : w ≤ r) : Like r c x y :=
  fun _ => (h _).mono l

lemma refl : Like w c x x := by intro; rw [sub_self]; exact .zero

lemma congr (h : ∀ᶠ i in z.ul, x i = y i) : Like w c x y := by
  intro b
  refine Cheap.val (Cheap.zero.congr ?_ EventuallyEq.rfl)
  filter_upwards [h] with i e
  simp [e]

lemma symm (h : Like w c x y) : Like w c y x :=
  fun b => by simpa using (h b).neg

lemma trans (h : Like w c x y) (k : Like w c y y') : Like w c x y' :=
  fun b => by simpa using (h b).add (k b)

lemma val (h : Like w c x y) (k : Val w c b x) : Val w c b y := by
  simpa using (h.symm b).add k

lemma bounded (h : Like w c x y) (k : Bounded w c x) : Bounded w c y := by
  obtain ⟨_,k⟩ := k
  exact (h.val k).bounded

lemma add (h : Like w c x x') (k : Like w c y y') :
    Like w c (x+y) (x'+y') := by
  intro b
  rw [add_sub_add_comm]
  exact (h b).add (k b)

lemma neg (h : Like w c x x') : Like w c (-x) (-x') := by
  intro b
  rw [show -x - -x' = x' - x by abel]
  exact h.symm b

lemma sub (h : Like w c x x') (k : Like w c y y') :
    Like w c (x-y) (x'-y') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add k.neg

lemma mul_right (h : Like w c x x') (k : Bounded w c y) :
    Like w c (x*y) (x'*y) := by
  obtain ⟨b,k⟩ := k
  intro a
  rw [← sub_mul]
  simpa using (h (a-b)).mul k

lemma mul_left (h : Like w c y y') (k : Bounded w c x) :
    Like w c (x*y) (x*y') := by
  rw [mul_comm x, mul_comm x]; exact h.mul_right k

lemma mul (h : Like w c x x') (k : Like w c y y')
    (hx : Bounded w c x) (hy : Bounded w c y) :
    Like w c (x*y) (x'*y') :=
  (h.mul_right hy).trans (k.mul_left (h.bounded hx))

end Like

end BSD.H.BN

end OAI.NumberTheory.BirchSwinnertonDyer
