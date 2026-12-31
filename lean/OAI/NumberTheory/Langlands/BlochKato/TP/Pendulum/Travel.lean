module

public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Meter
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pendulum.Arm
import Mathlib.Tactic.Linarith

/-!
# Spectator widths and rational replication

An isomorphism version of `REC.Meter`: for actual isomorphisms
we still have linear replication for rational ratios (axis by axis).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pendulum

open Studio.RR REC

variable {R P : Type} [Ring R]
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Fuel P] [Flowing P]

structure Travel (b : ℝ) (A : P → Arm R) : Prop where
  split : ∀ {x y z}, Split b x y z → ((A x).prod (A y)).Turns (A z)
  cancel : ∀ {x x' y z}, Split b x y z → Split b x' y z → (A x).Turns (A x')

namespace Travel

variable {b : ℝ} {A B : P → Arm R} {x y : P}

lemma congr (h : Travel b A) (e : ∀ x, 0 < b + mass x → (A x).Turns (B x)) : Travel b B where
  split s := ((e _ s.left).prod (e _ s.right)).symm.trans ((h.split s).trans (e _ s.top))
  cancel s t := (e _ s.left).symm.trans ((h.cancel s t).trans (e _ t.left))

-- As Meter.eq
lemma equal (h : Travel b A) (hw : 0 < b + mass x) (hw' : b + mass x = b + mass y) :
    (A x).Turns (A y) := by
  obtain ⟨z, xz, yz, hz⟩ : ∃ z, x ≤ z ∧ y ≤ z ∧ mass x < mass z := by
    obtain ⟨t, ht, ht'⟩ := fresh (le_refl (0 : P)) (show (0 : ℝ) ≤ 1 from zero_le_one)
    have xt : x ≤ x ⊔ y := le_sup_left
    have up : x ⊔ y ≤ x ⊔ y + t := by
      exact le_add_of_nonneg_right ht.right
    exact ⟨_, xt.trans up, le_sup_right.trans up, by rw [map_add]; linarith [mass_le xt]⟩
  obtain ⟨u, hu, hu'⟩ := fresh (show 0 ≤ (z - x) ⊔ (z - y) from
    (sub_nonneg.mpr xz).trans le_sup_left) hw.le
  have lx := hu.of_left (sub_nonneg.mpr xz) le_sup_left
  have ly := hu.of_left (sub_nonneg.mpr yz) le_sup_right
  have hy : 0 < b + mass (z - u) := by rw [map_sub]; linarith
  apply h.cancel (y := z - u) (z := z)
  · exact ⟨by rwa [sub_sub_cancel], by rw [sub_sub_cancel, map_sub]; linarith, hw, hy⟩
  · exact ⟨by rwa [sub_sub_cancel], by rw [sub_sub_cancel, map_sub]; linarith,
      hw'.symm ▸ hw, hy⟩

omit [IsOrderedAddMonoid P] in
private lemma fresh_split {z : P} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hz : b + mass z = r + s) :
    ∃ x y, Split b x y z ∧ b + mass x = r ∧ b + mass y = s := by
  obtain ⟨a, ha, ha'⟩ := fresh (le_refl (0 : P)) hs.le
  obtain ⟨d, hd, hd'⟩ := fresh ha.right hr.le
  have x0 : b + mass (z - a) = r := by rw [map_sub]; linarith
  have y0 : b + mass (z - d) = s := by rw [map_sub]; linarith
  refine ⟨_, _, ?_, x0, y0⟩
  exact ⟨by rwa [sub_sub_cancel, sub_sub_cancel],
    by rw [sub_sub_cancel, sub_sub_cancel, ha', hd', hz, add_comm],
    x0.symm ▸ hr, y0.symm ▸ hs⟩

lemma multiple (h : Travel b A) {n : ℕ} (hn : 0 < n) (hw : 0 < b + mass y)
    (eq : b + mass x = n * (b + mass y)) :
    (A x).Turns ((A y).copies n) := by
  induction n, hn using Nat.le_induction generalizing x with
  | base =>
    simp only [Nat.cast_one, one_mul] at eq
    exact (h.equal hw eq.symm).symm.trans (A y).one.symm
  | succ n hn ih =>
    obtain ⟨u, v, s, eu, ev⟩ := fresh_split hw
      (mul_pos (Nat.cast_pos.mpr hn) hw)
      (show b + mass x = _ from eq.trans (by rw [Nat.cast_succ, add_mul, one_mul, add_comm]))
    exact (h.split s).symm.trans (((h.equal s.left eu).prod (ih ev)).trans ((A y).succ n).symm)

omit [Lattice P] [IsOrderedAddMonoid P] [Flowing P] in
private lemma update {b : ℕ → ℝ} {d : ℕ →₀ P} {i : ℕ} {z : P}
    (h : ∀ j, 0 < b j + mass (d j)) (hz : 0 < b i + mass z) (j) :
    0 < b j + mass ((d.update i z) j) := by
  rw [Finsupp.update_apply]
  split
  · subst j; exact hz
  · exact h _

private lemma cut {x y : ℝ} {p q : ℕ} (hq : 0 < q)
    (hy : 0 < y) (eq : x / y * q = p) :
    x = p * (y / q) ∧ y = q * (y / q) := by
  have : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  rw [← eq, mul_assoc, mul_div_cancel₀ _ this, div_mul_cancel₀ _ hy.ne']
  exact ⟨rfl, rfl⟩

private lemma recut {m n p q : ℕ} {t tail : ℝ} (eq : t * q = p)
    (h : m * (t * tail) = n) : (m * p : ℕ) * tail = ((n * q : ℕ) : ℝ) := by
  rw [Nat.cast_mul, Nat.cast_mul, ← eq, ← h]
  ring

/-- Absorb width factors one axis at a time, cutting down to a common
width and adjusting the replication counts. -/
lemma product (b : ℕ → ℝ) (F : (ℕ →₀ P) → Arm R)
    (travels : ∀ (i : ℕ) (d : ℕ →₀ P), (∀ j, 0 < b j + mass (d j)) →
      Travel (b i) (fun t => F (d.update i t)))
    (I : Finset ℕ) (d e : ℕ →₀ P)
    (same : ∀ i ∉ I, d i = e i)
    (hd : ∀ i, 0 < b i + mass (d i)) (he : ∀ i, 0 < b i + mass (e i))
    (rat : ∀ i ∈ I, ∃ p q : ℕ, 0 < p ∧ 0 < q ∧
      (b i + mass (d i)) / (b i + mass (e i)) * q = p)
    (m n : ℕ)
    (bal : m * (∏ i ∈ I, (b i + mass (d i)) / (b i + mass (e i))) = n) :
    ((F d).copies m).Turns ((F e).copies n) := by
  induction I using Finset.induction_on generalizing d e m n with
  | empty =>
    simp only [Finset.prod_empty, mul_one, Nat.cast_inj] at bal
    rw [bal, Finsupp.ext (fun i => same i (by simp))]
    exact .refl _
  | @insert i I hi ih =>
    obtain ⟨p, q, hp, hq, eq⟩ := rat i (Finset.mem_insert_self ..)
    obtain ⟨z, ez⟩ := Meter.have_width (P := P) (b i) ((b i + mass (e i)) / q)
    have hz : 0 < b i + mass z := ez.symm ▸ div_pos (he i) (Nat.cast_pos.mpr hq)
    obtain ⟨ed, ee⟩ := cut hq (he i) eq
    rw [← ez] at ed ee
    have turn := (travels i d hd).multiple hp hz ed
    have turn' := (travels i e he).multiple hq hz ee
    rw [Finsupp.update_self] at turn turn'
    have keep (f : ℕ →₀ P) (j : ℕ) (hj : j ∈ I) : (f.update i z) j = f j := by
      rw [Finsupp.update_apply, ite_eq_right (show j ≠ i from fun e => hi (e ▸ hj))]
    refine Arm.recut turn turn' (ih _ _ ?_ (update hd hz) (update he hz) ?_ _ _ ?_)
    · intro j hj
      rw [Finsupp.update_apply, Finsupp.update_apply]
      split
      · rfl
      · rename_i h; exact same j (by simp [h, hj])
    · intro j hj
      rw [keep d j hj, keep e j hj]
      exact rat j (Finset.mem_insert_of_mem hj)
    · rw [show (∏ j ∈ I, (b j + mass ((d.update i z) j)) /
          (b j + mass ((e.update i z) j))) =
          ∏ j ∈ I, (b j + mass (d j)) / (b j + mass (e j)) from
          Finset.prod_congr rfl fun j hj => by rw [keep d j hj, keep e j hj]]
      rw [Finset.prod_insert hi] at bal
      exact recut eq bal

end Travel

end OAI.NumberTheory.Langlands.BlochKato.TP.Pendulum
