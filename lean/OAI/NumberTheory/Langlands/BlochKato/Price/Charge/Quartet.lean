module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Ruler
import OAI.NumberTheory.Langlands.BlochKato.Price.Pre.Control

/-!
# Operate on one leg in a swap estimate

Change-of-parentheses lemmas tracking prices after a possible local
action at one specified position. "Spectator" lemmas below package how
to apply different contractions to the same product with two factors
to choose from. Used for the swap estimate in proving
`price:arcs:main`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Charge

variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}
  {C : Pre O K s} (q : Charge C)

variable (m : s) {α : Type}

/-- Simultaneously realizable prices upon acting locally at m. -/
def bench (x : α → C.V) : Set (α → ℝ) :=
  {r | ∃ a, ∀ i, q.h (C.act m a (x i)) = r i}

private lemma bench_op {x y : α → C.V}
    (p : Finset s) (hp : m ∈ p) (f g : C.Maps)
    (step : ∀ i, C.op p f (x i) = y i)
    (gf : ∀ j i, C.act j (g j * f j) (x i) = x i) :
    q.bench m x = q.bench m y := by
  classical
  let t := p.erase m
  have he : m ∉ t := Finset.notMem_erase _ _
  have eq (a) (i) :
      q.h (C.act m a (y i)) = q.h (C.act m (a * f m) (x i)) := by
    have e : C.act m a (y i) = C.op t f (C.act m (a * f m) (x i)) := by
      rw [← step i, ← show insert m t = p from Finset.insert_erase hp, C.op_insert he,
        Module.End.mul_apply, C.act_act, C.act_op_comm he]
    rw [e]
    refine le_antisymm (q.op ..) ?_
    refine le_trans ?_ (q.op t g _)
    rw [C.op_op, ← C.act_op_comm he, C.op_fix (fun j _ => gf j i)]
  ext r
  constructor
  · rintro ⟨a, h⟩
    refine ⟨a * g m, fun i => ?_⟩
    rw [eq, mul_assoc, ← C.act_act, gf, h]
  · rintro ⟨a, h⟩
    exact ⟨a * f m, fun i => (eq a i).symm.trans (h i)⟩

variable [Finite α]

lemma bench_braid (x y : α → C.V) :
    q.bench m (fun i => C.t (x i) (y i)) = q.bench m (fun i => C.t (y i) (x i)) := by
  classical
  obtain ⟨t, ht⟩ := C.valid.localize_all (Sum.elim x y)
  let p := insert m t
  have h : (↑t : Set s) ⊆ ↑p := Finset.coe_subset.mpr (Finset.subset_insert ..)
  obtain ⟨a, aobj, ha⟩ := C.seat_all C.valid.support x
  obtain ⟨b, bobj, hb⟩ := C.seat_all C.valid.support y
  refine q.bench_op m p (Finset.mem_insert_self ..)
    (fun j => (C.S j).B (a j) (b j)) (fun j => (C.S j).B (b j) (a j)) ?_ ?_
  · intro i
    rw [C.valid.braid p a b (x := x i) (y := y i)
      ((ht (.inl i)).mono h) ((ht (.inr i)).mono h),
      C.op_fix (fun j _ => hb j i), C.op_fix (fun j _ => ha j i)]
  · intro j i
    rw [(C.S j).braid.gf (a j, b j) (a j, b j)]
    rw [C.valid.nat]
    simp only [Prod.fst_mul, Prod.snd_mul, ← C.act_act, ha, hb]

lemma bench_assoc (x y z : α → C.V) :
    q.bench m (fun i => C.t (C.t (x i) (y i)) (z i)) =
      q.bench m (fun i => C.t (x i) (C.t (y i) (z i))) := by
  classical
  obtain ⟨t, ht⟩ := C.valid.localize_all (Sum.elim x (Sum.elim y z))
  let p := insert m t
  have h : (↑t : Set s) ⊆ ↑p := Finset.coe_subset.mpr (Finset.subset_insert ..)
  obtain ⟨a, -, ha⟩ := C.seat_all C.valid.support x
  obtain ⟨b, -, hb⟩ := C.seat_all C.valid.support y
  obtain ⟨c, -, hc⟩ := C.seat_all C.valid.support z
  refine q.bench_op m p (Finset.mem_insert_self ..)
    (fun j => (C.S j).A (a j) (b j) (c j))
    (fun j => (C.S j).Ainv (a j) (b j) (c j)) ?_ ?_
  · intro i
    rw [C.valid.assoc p a b c (x := x i) (y := y i) (z := z i)
      ((ht (.inl i)).mono h) ((ht (.inr (.inl i))).mono h) ((ht (.inr (.inr i))).mono h),
      C.op_fix (fun j _ => ha j i), C.op_fix (fun j _ => hb j i), C.op_fix (fun j _ => hc j i)]
  · intro j i
    rw [(C.S j).assoc.gf (a j, b j, c j) (a j, b j, c j)]
    simp only [C.valid.nat, Prod.fst_mul, Prod.snd_mul, ← C.act_act, ha, hb, hc]

/-- Carry out an action leaving the second factor as spectator. -/
lemma bench_append {x : α → C.V} {r} (hr : r ∈ q.bench m x) (y : α → C.V) :
    (fun i => r i * q.h (y i)) ∈ q.bench m (fun i => C.t (x i) (y i)) := by
  obtain ⟨a, ha⟩ := hr
  obtain ⟨b, -, hb⟩ := C.seat C.valid.support m y
  exact ⟨(C.S m).t a b, fun i => by rw [C.valid.nat, hb, q.prod, ha]⟩

lemma bench_first (p x : α → C.V) {r}
    (hr : r ∈ q.bench m (fun i => C.t (p i) (x i))) (y : α → C.V) :
    (fun i => r i * q.h (y i)) ∈ q.bench m (fun i => C.t (p i) (C.t (x i) (y i))) := by
  rw [← q.bench_assoc]
  exact q.bench_append m hr y

lemma bench_second (p y : α → C.V) {r}
    (hr : r ∈ q.bench m (fun i => C.t (p i) (y i))) (x : α → C.V) :
    (fun i => r i * q.h (x i)) ∈ q.bench m (fun i => C.t (p i) (C.t (x i) (y i))) := by
  rw [q.bench_braid] at hr
  rw [q.bench_braid, q.bench_assoc, q.bench_braid]
  exact q.bench_append m hr x

end Charge
end OAI.NumberTheory.Langlands.BlochKato.Price

/-!
# Four-cell swap estimate

This is the key coupon calculation used to force ranks on arcs
(`price:arcs:main`).
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Charge

variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}
  {C : Pre O K s} (q : Charge C)

/-- Coupon price in width-d units. -/
def cash (d : ℝ) (x : C.V) : ℝ := q.h x ^ d⁻¹

lemma cash_prod (d : ℝ) (x y : C.V) :
    q.cash d (C.t x y) = q.cash d x * q.cash d y := by
  rw [cash, q.prod, Real.mul_rpow (q.nn _) (q.nn _)]
  rfl

lemma cash_pair {d : ℝ} (hd : 0 < d) {p : Finset I} (hp : Active s p) (hw : q.width p = d)
    {x y} (hx : C.Lives p x) (hy : C.Lives p y) :
    q.cash d (C.pair p x y) = q.cash d x + q.cash d y := by
  unfold cash
  rw [q.pair hp hx hy, hw, soft, ite_eq_right hd.ne', ← Real.rpow_mul, mul_inv_cancel₀ hd.ne',
    Real.rpow_one]
  exact add_nonneg (Real.rpow_nonneg (q.nn _) _) (Real.rpow_nonneg (q.nn _) _)

/-- Price of a pair of copies of one coupon, with bipartite/full/etc choice of tags. -/
lemma pair_dup {p : Finset I} (hp : Active s p) (x) :
    q.h (C.pair p x x) = 2 ^ q.width p * q.h x := by
  let v := C.mark (.tag p 0) + C.mark (.tag p 1)
  have e (y) : C.pair p y y = C.t v y := by
    simp [v, Pre.pair, Pre.tag, Pre.label]
  have h := q.pair hp (C.lives_u p) (C.lives_u p)
  rw [e, q.prod, q.unit, mul_one] at h
  rw [e, q.prod, h]
  by_cases z : q.width p = 0
  · simp [soft, z]
  · simp [soft, z, one_add_one_eq_two]

lemma pair_act_le (p : Finset I) (m : s) (a b) (h : m.val ∈ p ∨ a = b) (x y) :
    q.h (C.pair p (C.act m a x) (C.act m b y)) ≤ q.h (C.pair p x y) := by
  apply q.bill_le
  apply Pre.bill_lin_le (C.note_label_act m (fun i : Bool => .tag p i.toNat)
    (fun i => cond i y x) (fun i => cond i b a) ?_)
  · intro _ _ _ f g e
    rw [Pre.pair, Pre.pair, map_add, map_add]
    exact congrArg₂ _ (e false) (e true)
  · rintro i j
    rcases h with h|rfl
    · cases i <;> cases j <;> simp [h]
    · simp

private lemma pair_zip {l k p : Finset I} (join : ∀ i, i ∈ p ↔ i ∈ l ∨ i ∈ k)
    (b : Bool) (x y) :
    q.h (C.label ((Mark.tag l 0).zip (.tag k b.toNat)) x +
        C.label ((Mark.tag l 1).zip (.tag k (!b).toNat)) y) =
      q.h (C.pair p x y) := by
  let z (i : Bool) := cond i y x
  let m (i : Bool) := (Mark.tag l i.toNat).zip (.tag k (cond i (!b) b).toNat)
  have h : C.note (fun i => C.label (m i) (z i)) =
      C.note (fun i => C.tag p i.toNat (z i)) := by
    rw [C.note_label, C.note_tag]
    congr 1
    apply C.note_mark_eq
    intro i j r
    simp only [m, Mark.zip_apply, Mark.tag_apply, Nat.pair_eq_pair]
    have e : ((cond j (!b) b).toNat = (cond r (!b) b).toNat) ↔ j.toNat = r.toNat := by
      cases b <;> cases j <;> cases r <;> decide
    have hp := join i
    by_cases hl : i.val ∈ l <;> by_cases hk : i.val ∈ k <;>
      simp [hl, hk] at hp
    all_goals simp only [hl, hk, hp, ite_false, ite_true, e]; simp
  apply q.bill_eq
  apply Pre.bill_lin h
  intro _ _ _ f g e
  rw [Pre.pair, map_add, map_add]
  exact congrArg₂ _ (e false) (e true)

private lemma matrix_charge {d : ℝ} (hd : 0 < d) {p : Finset I} (hp : Active s p)
    (hw : q.width p = d)
    (tri : ∀ x y, C.Lives p x → C.Lives p y → q.cash d (x - y) ≤ q.cash d x + q.cash d y)
    {l k : Finset I} (join : ∀ i, i ∈ p ↔ i ∈ l ∨ i ∈ k)
    {m : s} (hm : m.val ∈ l) (act : Bool → (C.S m).R) (z) (v : Bool → C.V)
    (hz : C.Lives p z) (hv : ∀ j, C.Lives p (v j)) :
    let x i j := C.act m (act i) (C.t z (v j))
    q.cash d (x false false) + q.cash d (x true true) ≤
      q.cash d (C.pair l z z) * q.cash d (C.pair k (v false) (v true)) +
        (q.cash d (x false true) + q.cash d (x true false)) := by
  intro x
  -- Rows tagged on l, columns on k; w is our tagged matrix.
  let r (i j : Bool) := (Mark.tag l i.toNat).zip (.tag k j.toNat)
  let w i j := C.label (r i j) (x i j)
  let diag (j : Bool) := w false j + w true (!j)
  have hx i j : C.Lives p (x i j) := (hz.t (hv j)).act ((join m).mpr (.inl hm)) _
  have lives i j : C.Lives p (w i j) :=
    (hx i j).label ((Mark.on_tag_of_subset (fun a ha => (join a).mpr (.inl ha)) _).zip
      (Mark.on_tag_of_subset (fun a ha => (join a).mpr (.inr ha)) _))
  have hdg j : C.Lives p (diag j) := (lives _ _).add (lives _ _)
  -- Each diagonal gives a full tagged sum.
  have cost (j : Bool) : q.cash d (diag j) =
      q.cash d (x false j) + q.cash d (x true (!j)) := by
    rw [← q.cash_pair hd hp hw (hx _ _) (hx _ _)]
    unfold cash; congr 1
    exact q.pair_zip join j _ _
  change q.cash d (x false false) + q.cash d (x true (!false)) ≤
    _ + (q.cash d (x false true) + q.cash d (x true (!true)))
  rw [← cost, ← cost]
  have h := tri _ _ ((hdg false).add (hdg true)) (hdg true)
  rw [add_sub_cancel_right] at h
  refine h.trans (add_le_add_left ?_ _)
  rw [← q.cash_prod]
  -- Thus suffice bounding cost of sum of all four cells.
  -- Each supplied, simultaneously, by corresponding entry of the tagged product:
  -- the action at m depends only on the row label.
  have H : C.note (fun i : Bool × Bool => w i.1 i.2) ≤
      C.note (fun i => C.t (C.tag l i.1.toNat z) (C.tag k i.2.toNat (v i.2))) := by
    refine (C.note_label_act m (fun i : Bool × Bool => r i.1 i.2)
      (fun i => C.t z (v i.2)) (fun i => act i.1) ?_).trans (le_of_eq ?_)
    · intro i j e
      simp only [r, Mark.zip_apply, Nat.pair_eq_pair, Mark.tag_apply, hm, ↓reduceIte] at e
      have h' : Function.Injective Bool.toNat := by
        intro u v
        cases u <;> cases v <;> simp
      exact congrArg act (h' e.1)
    · simp [r, mul_mul_mul_comm]
  apply Real.rpow_le_rpow (q.nn _) _ (inv_nonneg.mpr hd.le)
  apply q.bill_le
  apply Pre.bill_lin_le H
  intro _ _ _ f g e
  have E i j : f (w i j) = g (C.t (C.tag l i.toNat z) (C.tag k j.toNat (v j))) := e (i, j)
  simp only [Pre.pair, diag, map_add, LinearMap.add_apply, E, Bool.not_false,
    Bool.not_true, Bool.toNat_false, Bool.toNat_true]
  ac_rfl

/-- Four-cell swap estimate. Think of `l` as positions where `z` is tagged
and `k` where the two columns are tagged. `hit` says one common operation
at `m` can bring the prices of z * x, z * y respectively to a, b. -/
theorem quartet {d : ℝ} (hd : 0 < d) {p : Finset I} (hp : Active s p) (hw : q.width p = d)
    (tri : ∀ x y, C.Lives p x → C.Lives p y → q.cash d (x - y) ≤ q.cash d x + q.cash d y)
    {l k : Finset I} (join : ∀ i, i ∈ p ↔ i ∈ l ∨ i ∈ k)
    {m : s} (hm : m.val ∈ l)
    {z x y} (hz : C.Lives p z) (hx : C.Lives p x) (hy : C.Lives p y)
    {a b : ℝ} (hit : (fun i : Bool => cond i b a) ∈ q.bench m (fun i => C.t z (cond i y x))) :
    2 * (b ^ d⁻¹ * q.cash d x) ≤
      q.cash d (C.pair l z z) * q.cash d (C.pair k (C.t x y) (C.t y x)) +
      2 * (a ^ d⁻¹ * q.cash d y) := by
  let u (i : Bool) := cond i y x
  let h (i : Bool) := cond i b a
  have hit' : (fun i => h (!i)) ∈ q.bench m (fun i => C.t z (u (!i))) := by
    obtain ⟨t, ht⟩ := hit
    exact ⟨t, fun i => ht (!i)⟩
  obtain ⟨t, ht⟩ := q.bench_second m _ _ hit' u
  obtain ⟨r, hr⟩ := q.bench_first m (fun _ => z) u hit (fun i => u (!i))
  have hn : ∀ i, 0 ≤ h i := by
    obtain ⟨w, hw⟩ := hit
    intro i
    exact le_trans (q.nn _) (hw i).le
  let v i := C.t (u i) (u (!i))
  have act0 (i) : q.cash d (C.act m t (C.t z (v i))) =
      h (!i) ^ d⁻¹ * q.cash d (u i) := by
    unfold cash
    rw [ht i, Real.mul_rpow (hn _) (q.nn _)]
  have act1 (i) : q.cash d (C.act m r (C.t z (v i))) =
      h i ^ d⁻¹ * q.cash d (u (!i)) := by
    unfold cash
    rw [hr i, Real.mul_rpow (hn _) (q.nn _)]
  have hu : ∀ i, C.Lives p (u i) := by
    rintro (_|_)
    exact hx
    exact hy
  have e := q.matrix_charge hd hp hw tri join hm (fun i => cond i r t)
    z v hz (fun i => (hu i).t (hu (!i)))
  dsimp only [cond] at e
  simp only [act0, act1] at e
  rw [two_mul, two_mul]
  exact e

end Charge
end OAI.NumberTheory.Langlands.BlochKato.Price

/-!
# The numerical form of swap
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Charge

variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}
  {C : Pre O K s} (q : Charge C)

/-- One input can feed both columns, if actions agree away from j. -/
lemma pair_extract_le (m j : s) (hw : q.width {j.val} = 0) (input)
    (a : (C.S m).R) (b c : (C.S j).R)
    {x y}
    (hx : C.act m a (C.act j b input) = x)
    (hy : C.act m a (C.act j c input) = y) :
    q.h (C.pair {j.val} x y) ≤ q.h input := by
  rw [← hx, ← hy]
  refine (q.pair_act_le _ _ _ _ (.inr rfl) _ _).trans ?_
  refine (q.pair_act_le _ _ _ _ (.inl (by simp)) _ _).trans ?_
  rw [q.pair_dup (by simp [Active]), hw]
  simp

/-- Orientation (i,m,j). Row tags on i,m (relative width a).
Column tags at j. -/
structure Face [DecidableEq I] (i m j : s) (d a b : ℝ) : Prop where
  pos : 0 < d
  add : a + b = 1
  width : q.width {i.val, m.val, j.val} = d
  row : q.width {i.val, m.val} = a * d
  tri : let p : Finset I := {i.val, m.val, j.val}
        ∀ x y, C.Lives p x → C.Lives p y → q.cash d (x - y) ≤ q.cash d x + q.cash d y

variable {q} [DecidableEq I] {i m j : s} {d a b : ℝ}

private lemma normalize (add : a + b = 1) {D R T S : ℝ}
    (hd : 0 < D) (ht : 0 ≤ T) (hs : 0 ≤ S)
    (h : 2 * (D * T ^ b) ≤ (2 ^ a * D ^ a) * S ^ b + 2 * (R * D ^ b)) :
    (T / D) ^ b ≤ 2 ^ (-b) * (S / (D * D)) ^ b + R / D := by
  apply le_of_mul_le_mul_left _ (show 0 < 2 * D * D ^ b by positivity)
  rw [Real.div_rpow ht hd.le, Real.div_rpow hs (by positivity),
    Real.mul_rpow hd.le hd.le]
  have db := Real.rpow_pos_of_pos hd b
  have e (x : ℝ) (hx : 0 < x) : x ^ a = x * (x ^ b)⁻¹ := by
    rw [show a = 1 + -b by linarith, Real.rpow_add hx, Real.rpow_one, Real.rpow_neg hx.le]
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq (Eq.symm ?_)))
  · field_simp
  · rw [e 2 (by norm_num), e D hd, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    field_simp

private lemma convert_price {x : ℝ} (hd : 0 < d) (hx : 0 ≤ x) (p : ℝ) :
    (x ^ (p * d)) ^ d⁻¹ = x ^ p := by
  rw [← Real.rpow_mul hx, mul_assoc, mul_inv_cancel₀ hd.ne', mul_one]

lemma Face.swap (F : Face q i m j d a b) {D R T S : ℝ}
    (hd : 0 < D) (hr : 0 ≤ R) (ht : 0 ≤ T) (hs : 0 ≤ S)
    {z x y : C.V}
    (lz : C.Lives {i.val, m.val, j.val} z)
    (lx : C.Lives {i.val, m.val, j.val} x)
    (ly : C.Lives {i.val, m.val, j.val} y)
    (hz : q.h z = D ^ (a * d)) (hx : q.h x = T ^ (b * d)) (hy : q.h y = D ^ (b * d))
    (hit : (fun k : Bool => cond k (D ^ d) (R ^ d)) ∈ q.bench m
      (fun k => C.t z (cond k y x)))
    (col : q.h (C.pair {j.val} (C.t x y) (C.t y x)) ≤ S ^ (b * d)) :
    (T / D) ^ b ≤ 2 ^ (-b) * (S / (D * D)) ^ b + R / D := by
  have H := q.quartet F.pos (by simp [Active, Set.insert_subset_iff]) F.width F.tri
    (l := {i.val, m.val}) (k := {j.val}) (by simp [or_assoc])
    (m := m) (by simp) (z := z) (x := x) (y := y)
    (by simpa) (by simpa) (by simpa) hit
  unfold cash at H
  rw [Real.rpow_rpow_inv hd.le F.pos.ne', Real.rpow_rpow_inv hr F.pos.ne', hx, hy,
    q.pair_dup (by simp [Active, Set.insert_subset_iff]), F.row, hz,
    Real.mul_rpow (by positivity) (by positivity),
    convert_price F.pos ht, convert_price F.pos hd.le, convert_price F.pos hd.le,
    convert_price F.pos (by norm_num)] at H
  apply normalize F.add hd ht hs
  refine H.trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) _)
  rw [← convert_price F.pos hs]
  exact Real.rpow_le_rpow (q.nn _) col (inv_nonneg.mpr F.pos.le)

end Charge
end OAI.NumberTheory.Langlands.BlochKato.Price
