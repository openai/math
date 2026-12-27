module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Frame

/-!
# The square of a frame chart

Regular functions only; we work directly with their power series.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Lens

open PowerSeries Filter Real
open scoped Classical

variable {P : Pencil} (e : P.Lens)

/-- (x,y) ↦ series at y, holding x fixed -/
abbrev Plane := e.FieldOfView → e.FieldOfView → Qbar⟦X⟧

def rightGen (i : P.Ray) : e.Plane := fun _ y ↦ e.beam y i

def leftGen (i : P.Ray) : e.Plane := fun x _ ↦ C (e.c x i)

def ring : Subalgebra Qbar e.Plane :=
  Algebra.adjoin Qbar (Set.range e.rightGen ∪ Set.range e.leftGen)

abbrev R := ↥e.ring

def right (i : P.Ray) : e.R := ⟨e.rightGen i, Algebra.subset_adjoin (.inl ⟨_,rfl⟩)⟩

def left (i : P.Ray) : e.R := ⟨e.leftGen i, Algebra.subset_adjoin (.inr ⟨_,rfl⟩)⟩

def delta (i : P.Ray) := e.right i - e.left i

def J : Ideal e.R := Ideal.span (Set.range e.delta)


lemma delta_mem (i) : e.delta i ∈ e.J := Ideal.subset_span ⟨_,rfl⟩

def eval (x y : e.FieldOfView) : e.R →ₐ[Qbar] Qbar⟦X⟧ where
  toFun f := f.val x y
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

def value (x y : e.FieldOfView) : e.R →ₐ[Qbar] Qbar where
  __ := constantCoeff.comp (e.eval x y).toRingHom
  commutes' r := show constantCoeff (C r) = r by simp

lemma constant_eval (x y f) : constantCoeff (e.eval x y f) = e.value x y f := rfl

lemma eval_algebraMap (x y a) : e.eval x y (algebraMap Qbar _ a) = C a := rfl

lemma ext {f g : e.R} (h : ∀ x y, e.eval x y f = e.eval x y g) : f = g :=
  Subtype.ext (funext fun x ↦ funext (h x))

lemma eval_right (x y i) : e.eval x y (e.right i) = e.beam y i := rfl

lemma eval_left (x y i) : e.eval x y (e.left i) = C (e.c x i) := rfl

lemma value_right (x y i) : e.value x y (e.right i) = e.c y i := rfl

lemma value_left (x y i) : e.value x y (e.left i) = e.c x i := by
  simp [← constant_eval, eval_left]

lemma value_delta (x y i) : e.value x y (e.delta i) = e.c y i - e.c x i := by
  rw [delta, map_sub, value_right, value_left]

lemma eval_T (x i) : e.eval x x (e.delta i) = e.T x i := rfl


lemma R_induction {p : e.R → Prop}
    (right : ∀ i, p (e.right i)) (left : ∀ i, p (e.left i))
    (scalar : ∀ a, p (algebraMap Qbar _ a))
    (add : ∀ f g, p f → p g → p (f + g)) (mul : ∀ f g, p f → p g → p (f * g))
    (f : e.R) : p f := by
  refine Algebra.adjoin_induction (p := fun x hx ↦ p ⟨x,hx⟩)
    ?_ scalar (fun _ _ _ _ ↦ add _ _) (fun _ _ _ _ ↦ mul _ _) f.2
  rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact right i
  · exact left i

lemma retract (f : e.R) :
    ∃ g, f - g ∈ e.J ∧ ∀ x y, e.eval x y g = C (e.value x x f) := by
  induction f using e.R_induction with
  | right i => exact ⟨_, e.delta_mem i, fun _ _ ↦ rfl⟩
  | left i => exact ⟨e.left i, by simp, fun _ _ ↦ by rw [value_left]; rfl⟩
  | scalar a => exact ⟨algebraMap Qbar _ a, by simp, fun _ _ ↦ by rw [AlgHom.commutes]; rfl⟩
  | add f g hf hg =>
    obtain ⟨a, ha, ea⟩ := hf
    obtain ⟨b, hb, eb⟩ := hg
    exact ⟨a+b, by rw [add_sub_add_comm]; exact e.J.add_mem ha hb,
      fun _ _ ↦ by rw [map_add, ea, eb, map_add, map_add]⟩
  | mul f g hf hg =>
    obtain ⟨a, ha, ea⟩ := hf
    obtain ⟨b, hb, eb⟩ := hg
    exact ⟨a*b, e.J.mul_sub_mul_mem ha hb, fun _ _ ↦ by rw [map_mul, ea, eb, map_mul, map_mul]⟩

lemma vanishes (f : e.R) (h : ∀ x, e.value x x f = 0) : f ∈ e.J := by
  obtain ⟨g,hg,eg⟩ := e.retract f
  have : g = 0 := e.ext fun _ _ ↦ by rw [eg, h, map_zero, map_zero]
  rwa [this, sub_zero] at hg

lemma obtain_right {k} {s} (hs : P.At k s) :
    ∃ f, ∀ x y, e.eval x y f = e.raw y k s := by
  choose j n _ hd using (e.decompose (k := k))
  refine ⟨∑ i : P.HMon k, (s.uni i.1) • (e.right (j i) * e.right e.binary ^ n i), fun x y ↦ ?_⟩
  conv_rhs => rw [← hs.sum]
  simp_rw [map_sum, map_smul, map_mul, map_pow, eval_right, hd]


/-- Homogeneous representation on the diagonal. -/
lemma repr (f : e.R) :
    ∃ k s, P.At k s ∧ ∀ x, constantCoeff (e.raw x k s) = e.value x x f := by
  induction f using e.R_induction with
  | right i => exact ⟨_, _, P.at_star i, fun _ ↦ rfl⟩
  | left i => exact ⟨_, _, P.at_star i, fun _ ↦ by rw [value_left]; rfl⟩
  | scalar a =>
    refine ⟨_, _, (e.at_pow 0).smul a, fun x ↦ ?_⟩
    rw [map_smul, raw_pow, Algebra.smul_def, mul_one, AlgHom.commutes]
    change constantCoeff (C a) = a
    simp
  | add f g hf hg =>
    obtain ⟨k, s, hs, es⟩ := hf
    obtain ⟨l, t, ht, et⟩ := hg
    exact ⟨_, _, (hs.times (e.at_pow l)).add ((e.at_pow k).times ht),
      fun x ↦ by rw [map_add, raw_mul, raw_mul, raw_pow, raw_pow, mul_one,
        one_mul, map_add, es, et, map_add]⟩
  | mul f g hf hg =>
    obtain ⟨k, s, hs, es⟩ := hf
    obtain ⟨l, t, ht, et⟩ := hg
    exact ⟨_, _, hs.times ht, fun x ↦ by rw [raw_mul, map_mul, es, et, map_mul]⟩


lemma constant_pow (x : e.FieldOfView) (k s n) :
    constantCoeff (e.raw x (n*k) (s^n)) = constantCoeff (e.raw x k s) ^ n := by
  simp [constant_raw, mul_pow, mul_comm n k, pow_mul]

/-- Patch on an affine curve by division. -/
lemma patch (full : P.IsFull) (I : Ideal e.R) (hI : e.J ≤ I)
    (h : ∀ x, ∃ f ∈ I, e.value x x f = 1) : 1 ∈ I := by
  rcases isEmpty_or_nonempty e.FieldOfView with empty|⟨⟨z⟩⟩
  · exact hI (e.vanishes _ (fun x ↦ isEmptyElim x))
  obtain ⟨f, hf, hz⟩ := h z
  obtain ⟨k, s, hs, es⟩ := e.repr f
  have sne : s ≠ 0 := by
    intro he
    rw [← es, he, map_zero, map_zero] at hz
    exact zero_ne_one hz
  have avoid (A : Finset P.Point) :
      ∃ g, g - 1 ∈ I ∧ ∀ x : e.FieldOfView, x.1 ∈ A → e.value x x g = 0 := by
    induction A using Finset.induction_on with
    | empty => exact ⟨1, by simp, by simp⟩
    | @insert a A _ ih =>
      obtain ⟨g, hg, eg⟩ := ih
      by_cases ha : P.uVal a e.edge = 0
      · refine ⟨g, hg, ?_⟩
        rintro ⟨x, hx⟩ hxa
        rcases Finset.mem_insert.mp hxa with rfl|hxA
        · exact (hx ha).elim
        · exact eg _ hxA
      obtain ⟨j, hj, ej⟩ := h ⟨a,ha⟩
      have : 1-j-1 ∈ I := by rw [sub_sub_cancel_left]; exact I.neg_mem hj
      refine ⟨(1-j)*g, by simpa using I.mul_sub_mul_mem this hg, ?_⟩
      rintro ⟨x, hx⟩ hxa
      rcases Finset.mem_insert.mp hxa with rfl|hxA
      · rw [map_mul, map_sub, map_one, ej, sub_self, zero_mul]
      · rw [map_mul, eg _ hxA, mul_zero]
  obtain ⟨g, hg, eg⟩ := avoid s.zeros.support
  obtain ⟨l, t, ht, et⟩ := e.repr g
  let r := t * e.edge
  have van (x) (hx : x ∈ s.zeros.support) : 1 ≤ r.order () x := by
    rw [Order.one_le_iff_ne_zero, P.order_ne_zero_iff]
    unfold r
    rw [map_mul, mul_eq_zero]
    refine or_iff_not_imp_right.mpr (fun hh ↦ ?_)
    apply (e.constant_raw_zero ⟨x,hh⟩ l t).mp
    rw [et, eg _ hx]
  let n := k + s.zeros.support.sup s.zeros
  obtain ⟨m, hm⟩ : ∃ m, n*(l+1) = m+k := by
    refine ⟨n*(l+1)-k, (Nat.sub_add_cancel ?_).symm⟩
    rw [mul_add, mul_one]
    omega
  have hr : P.At (m+k) (r^n) := by rw [← hm]; exact (ht.times e.at_edge).power n
  have ge (x) : s.order () x ≤ (r^n).order () x := by
    rw [← hs.zeros_eq sne, Sec.order_pow, nsmul_eq_mul]
    by_cases hx : s.zeros x = 0
    · rw [hx, Nat.cast_zero]; exact zero_le
    replace hx := Finsupp.mem_support_iff.mpr hx
    refine (Nat.cast_le.mpr ((Finset.le_sup hx).trans (Nat.le_add_left _ k))).trans ?_
    exact le_mul_of_one_le_right' (van x hx)
  simp_rw [P.order_unit] at ge
  obtain ⟨u, hu, eu⟩ := full m k s _ hs hr sne ge
  obtain ⟨v, ev⟩ := e.obtain_right hu
  have hd : g^n - v*f ∈ I := by
    refine hI (e.vanishes _ (fun x ↦ ?_))
    rw [map_sub, sub_eq_zero, map_pow, map_mul, ← es,
      ← e.constant_eval x x v, ev, ← map_mul, ← raw_mul,
      ← eu, ← hm, constant_pow]
    unfold r
    rw [raw_mul, raw_edge, mul_one, et]
  have hw : g^n ∈ I := by
    simpa using I.add_mem hd (I.mul_mem_left v hf)
  obtain ⟨a, ha⟩ : g - 1 ∣ g^n - 1 := by simpa using sub_dvd_pow_sub_pow g 1 n
  have hm' : g^n - 1 ∈ I := by rw [ha, mul_comm]; exact I.mul_mem_left _ hg
  simpa using I.sub_mem hw hm'

def shifted (x : e.FieldOfView) (j : P.Ray) : e.R :=
  e.right j - algebraMap Qbar _ (e.c x j)

lemma eval_shifted (x j y z) :
    e.eval y z (e.shifted x j) = e.raw z P.very (e.diff x j) := by
  rw [raw_diff]
  rfl

lemma local_relation (full : P.IsFull) (x : e.FieldOfView) {i}
    (hi : e.deriv x i ≠ 0) (j) :
    ∃ H U, e.value x x H = 1 ∧ H * e.shifted x j = U * e.shifted x i := by
  let s := e.diff x i
  have hs := e.at_diff x i
  have ord : s.order () x = 1 := e.order_diff x hi
  have sne : s ≠ 0 := by
    intro he
    rw [P.order_unit, he, map_zero, order_zero] at ord
    exact (by simp : (⊤ : ℕ∞) ≠ 1) ord
  let n := s.zeros.sum (fun _ l ↦ l) + P.jetCost
  obtain ⟨h, hh, vh⟩ := full.interpolate n s.zeros (Nat.le_mul_of_pos_right _ P.deg_pos)
    (fun y _ ↦ if y = x then e.scale x ^ n else 0)
  have ge (y) : s.order () y ≤ (h * e.diff x j).order () y := by
    rw [Sec.order_mul]
    by_cases hy : y = x
    · rw [hy, ord]
      refine le_add_left ?_
      rw [Order.one_le_iff_ne_zero, P.order_ne_zero_iff]
      exact e.diff_zero ..
    · refine le_add_right ?_
      rw [← hs.zeros_eq sne, P.le_order_iff]
      exact fun l hl ↦ (vh y l hl).trans (_root_.ite_eq_right hy)
  simp_rw [P.order_unit] at ge
  obtain ⟨u, hu, hu'⟩ := full n P.very s _ hs (hh.times (e.at_diff x j)) sne ge
  obtain ⟨H, eH⟩ := e.obtain_right hh
  obtain ⟨U, eU⟩ := e.obtain_right hu
  refine ⟨H, U, ?_, e.ext (fun y z ↦ ?_)⟩
  · have hx : s.zeros x = 1 := by exact_mod_cast (hs.zeros_eq sne x).trans ord
    rw [← constant_eval, eH, constant_raw, ← P.uJet_zero,
      vh x 0 (by rw [hx]; decide), _root_.ite_eq_left rfl]
    exact inv_mul_cancel₀ (pow_ne_zero _ (e.ne_scale x))
  · rw [map_mul, map_mul, eH, eU, eval_shifted, eval_shifted,
      ← raw_mul, ← raw_mul, hu']


def center (x : e.FieldOfView) : Ideal e.R := RingHom.ker (e.value x x)

private lemma combine {A : Type} [CommRing A] (dj di lj li H U H' U' : A)
    (r : H * (dj+lj) = U * (di+li)) (r' : H' * lj = U' * li) :
    U * di + ((li * (U-U') - lj * (H-H')) - (H-1) * dj) = dj := by
  linear_combination -r + r'

lemma cotangent (full : P.IsFull) (x : e.FieldOfView) {i}
    (hi : e.deriv x i ≠ 0) :
    e.J ≤ Ideal.span {e.delta i} ⊔ e.center x * e.J := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨j,rfl⟩
  obtain ⟨H,U,hH,r⟩ := e.local_relation full x hi j
  obtain ⟨H',hH',eH⟩ := e.retract H
  obtain ⟨U',hU',eU⟩ := e.retract U
  let l (k) := e.left k - algebraMap Qbar _ (e.c x k)
  have eq (k) : e.shifted x k = e.delta k + l k :=
    (sub_add_sub_cancel ..).symm
  have ml (k) : l k ∈ e.center x := by
    change e.value x x _ = 0
    simp [l, value_left]
  have mH : H - 1 ∈ e.center x := by
    change e.value x x _ = 0
    rw [map_sub, hH, map_one, sub_self]
  have r' : H' * l j = U' * l i := by
    refine e.ext fun y z ↦ ?_
    have cl (k) : e.eval y z (l k) = C (e.value y y (e.shifted x k)) := by
      conv_rhs => rw [shifted, map_sub, value_right, AlgHom.commutes, map_sub]
      rfl
    rw [map_mul, map_mul, eH, eU, cl, cl, ← map_mul, ← map_mul, r,
      map_mul, map_mul]
  rw [eq, eq] at r
  exact Submodule.mem_sup.mpr ⟨_, Ideal.mem_span_singleton.mpr (dvd_mul_left ..), _,
    sub_mem (sub_mem (Ideal.mul_mem_mul (ml i) hU') (Ideal.mul_mem_mul (ml j) hH'))
      (Ideal.mul_mem_mul mH (e.delta_mem j)),
    combine _ _ _ _ _ _ _ _ r r'⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Lens
