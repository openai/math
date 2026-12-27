module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Mesh

/-!
# The filtration on Laurent series

We establish some tools for manipulation in Laurent series over possibly nonreduced
rings, and then present other rings as Laurent series rings.

In particular `exact_iff`: exact order (with unit leading coefficient) iff strong shift
(two opposite bounds on element and inverse). Also completeness and density.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Function

namespace BSDSpec.Timepiece.Recognition

open HahnSeries
open scoped LaurentSeries

variable {R S : Type*} [CommRing R] [CommRing S]
  {i j : ℤ} {x y : LaurentSeries R}

theorem lv_order (x : R⸨X⸩) : Lv x.order x := fun _ => coeff_eq_zero_of_lt_order

theorem lv_iff (hx : x ≠ 0) : Lv i x ↔ i ≤ x.order := (le_order_iff_forall hx).symm

theorem lv_iff_top : Lv i x ↔ ↑i ≤ x.orderTop := by
  simp [le_orderTop_iff_forall, Lv]

theorem lv_single (i : ℤ) (r : R) : Lv i (single i r) :=
  fun _ h => coeff_single_of_ne h.ne

theorem Lv.zero (i : ℤ) : Lv i (0 : R⸨X⸩) := fun _ _ => coeff_zero

theorem Lv.down (h : Lv i x) (le : j ≤ i) : Lv j x := fun _ hk => h _ (hk.trans_le le)

theorem Lv.sub (hx : Lv i x) (hy : Lv i y) : Lv i (x - y) := by
  intro k hk
  rw [coeff_sub, hx k hk, hy k hk, sub_self]

theorem Lv.one : Lv 0 (1 : R⸨X⸩) := lv_single 0 1

theorem Lv.mul (hx : Lv i x) (hy : Lv j y) : Lv (i + j) (x * y) := by
  rw [lv_iff_top, WithTop.coe_add]
  exact (add_le_add (lv_iff_top.mp hx) (lv_iff_top.mp hy)).trans orderTop_add_le_mul

def laur : Mesh R⸨X⸩ where
  ge := Lv
  down := Lv.down
  zero := Lv.zero
  sub := Lv.sub
  one := Lv.one
  mul := Lv.mul
  separate h := HahnSeries.ext (funext fun i => h (i + 1) i (by omega))
  exhaustive x := ⟨_, lv_order x⟩

theorem laur_ge : laur.ge i x ↔ Lv i x := .rfl

theorem Lv.add (hx : Lv i x) (hy : Lv i y) : Lv i (x + y) := laur.add hx hy

theorem Lv.pow (hx : Lv i x) (n : ℕ) : Lv (i * n) (x ^ n) := laur.pow hx n

theorem Lv.eq (h : Lv i (x - y)) (hj : j < i) : x.coeff j = y.coeff j :=
  sub_eq_zero.mp (by simpa using h j hj)

theorem Lv.step (hx : Lv i x) (h : x.coeff i = 0) : Lv (i + 1) x := by
  intro k hk
  rcases (show k ≤ i by omega).eq_or_lt with rfl | lt
  · exact h
  · exact hx k lt

theorem Lv.split (hx : Lv i x) : Lv (i + 1) (x - single i (x.coeff i)) :=
  (hx.sub (lv_single i _)).step (by simp)

theorem Lv.coeff_mul (hx : Lv i x) (hy : Lv j y) :
    (x * y).coeff (i + j) = x.coeff i * y.coeff j := by
  have e := hx.split.mul hy
  rw [sub_mul] at e
  rw [e.eq (by omega), add_comm i j, coeff_single_mul_add]

/-- Specify coefficients, with a lower bound. -/
theorem exists_series (f : ℤ → R) (i : ℤ) (h : ∀ j < i, f j = 0) :
    ∃ x : R⸨X⸩, ∀ j, x.coeff j = f j :=
  ⟨ofSuppBddBelow f ⟨i, fun j hj => le_of_not_gt fun lt => hj (h j lt)⟩, fun _ => rfl⟩

theorem Mesh.Lim.coeff {u : ℕ → LaurentSeries R} (h : laur.Lim u x) (i : ℤ) :
    ∀ᶠ n in atTop, (u n).coeff i = x.coeff i :=
  (h (i + 1)).mono fun _ e => Lv.eq e (by omega)

theorem laur_complete : (laur (R := R)).Complete := by
  intro u hu
  choose n hn using fun i => eventually_atTop.mp (hu i)
  let f (i : ℤ) := (u (n (i + 1))).coeff i
  have stable (i : ℤ) (m : ℕ) (hm : n i ≤ m) (j : ℤ) (hj : j < i) :
      (u m).coeff j = f j := by
    let k := max m (n (j + 1))
    calc
      _ = (u k).coeff j :=
          (Lv.eq (laur.gap (fun l hl => hn i l (hm.trans hl)) (le_max_left _ _)) hj).symm
      _ = _ := Lv.eq (laur.gap (hn (j + 1)) (le_max_right _ _)) (by omega)
  have hx := lv_order (u (n 0))
  obtain ⟨x, he⟩ := exists_series f (min 0 (u (n 0)).order) (by
    intro j hj
    rw [← stable 0 _ le_rfl j (by omega)]
    exact hx j (by omega))
  refine ⟨x, fun i => (eventually_ge_atTop (n i)).mono fun m hm j hj => ?_⟩
  rw [coeff_sub, he, stable i m hm j hj, sub_self]

/-! ### Exact order -/

theorem Exact.lv (h : Exact i x) : Lv i x := h.1

theorem Exact.strong (h : Exact i x) : laur.Strong i x := by
  have bound (j : ℤ) {z : LaurentSeries R} (hz : Lv (-i + j) z) : Lv j (x * z) := by
    simpa using h.lv.mul hz
  have lift (j : ℤ) (b) (hb : Lv j b) : ∃ a, Lv (-i + j) a ∧ Lv (j + 1) (b - x * a) := by
    obtain ⟨r, hr⟩ := h.2.dvd (a := b.coeff j)
    have hu := lv_single (-i + j) r
    refine ⟨_, hu, Lv.step (Lv.sub hb (bound j hu)) ?_⟩
    rw [coeff_sub, hr]
    have eq := h.lv.coeff_mul hu
    rw [add_neg_cancel_left, coeff_single_same] at eq
    rw [eq, sub_self]
  obtain ⟨y, hy, e⟩ := laur_complete.solve (N := laur) (AddMonoidHom.mulLeft x)
    (fun j => ⟨_, fun _ => bound j⟩) (-i + ·)
    (fun _ _ e => add_le_add le_rfl e) (fun j => ⟨i + j, by omega⟩) lift laur.one
  change x * y = 1 at e
  exact ⟨h.lv, y, by simpa using hy, e, (mul_comm y x).trans e⟩

theorem Mesh.Strong.exact (h : laur.Strong i x) : Exact i x := by
  obtain ⟨hx, y, hy, e, -⟩ := h
  have g := (Lv.coeff_mul hx hy).symm
  rw [e, add_neg_cancel, coeff_one, _root_.ite_eq_left rfl] at g
  exact ⟨hx, ⟨⟨_, _, g, (mul_comm _ _).trans g⟩, rfl⟩⟩

theorem exact_iff : Exact i x ↔ laur.Strong i x := ⟨Exact.strong, Mesh.Strong.exact⟩

theorem exact_single (i : ℤ) {r : R} (h : IsUnit r) : Exact i (single i r) :=
  ⟨lv_single _ _, by simpa⟩

theorem exact_T : Exact 1 (T R) := exact_single _ isUnit_one

namespace Exact

theorem one : Exact 0 (1 : R⸨X⸩) := laur.strong_one.exact

theorem mul (h : Exact i x) (k : Exact j y) : Exact (i + j) (x * y) :=
  (h.strong.mul k.strong).exact

theorem neg (h : Exact i x) : Exact i (-x) := h.strong.neg.exact

theorem inv (h : Exact i x) (e : x * y = 1) : Exact (-i) y := (h.strong.inv e).exact

theorem unit (h : Exact i x) : IsUnit x := h.strong.unit

theorem ne_zero [Nontrivial R] (h : Exact i x) : x ≠ 0 := h.unit.ne_zero

theorem order [Nontrivial R] (h : Exact i x) : x.order = i :=
  le_antisymm (order_le_of_coeff_ne_zero h.2.ne_zero) ((lv_iff h.ne_zero).mp h.lv)

theorem near (h : Exact i x) (k : Lv (i + 1) (y - x)) : Exact i y :=
  ⟨laur.restore (k.down (by omega)) h.1, (k.eq (j := i) (by omega)).symm ▸ h.2⟩

end Exact

/-! ### Density -/

def box (x : R⸨X⸩) (n : ℕ) : R⸨X⸩ :=
  ∑ i ∈ Finset.Icc (-(n : ℤ)) n, single i (x.coeff i)

theorem box_lim (x : R⸨X⸩) : laur.Lim (box x) x := by
  intro j
  filter_upwards [eventually_ge_atTop (max j (-x.order)).toNat] with n hn
  intro i hi
  rw [box, coeff_sub, coeff_sum, Finset.sum_eq_single i]
  · rw [coeff_single_same, sub_self]
  · exact fun k _ h => coeff_single_of_ne (Ne.symm h)
  · intro h
    rw [Finset.mem_Icc] at h
    rw [coeff_single_same, coeff_eq_zero_of_lt_order (by omega)]

@[elab_as_elim]
theorem series_induction {P : LaurentSeries R → Prop} (x)
    (single : ∀ i r, P (HahnSeries.single i r))
    (add : ∀ a b, P a → P b → P (a + b))
    (lim : ∀ u a, laur.Lim u a → (∀ n, P (u n)) → P a) : P x := by
  have zero : P 0 := by simpa using single 0 0
  exact lim _ _ (box_lim x) fun n => Finset.sum_induction _ _ add zero (fun _ _ => single _ _)

/-- The customary partial sums when there are no negative powers. -/
def initial (x : R⸨X⸩) (n : ℕ) : R⸨X⸩ :=
  ∑ k ∈ Finset.range n, single (k : ℤ) (x.coeff k)

theorem Lv.initial_gap (h : Lv 0 x) (n : ℕ) : Lv n (x - initial x n) := by
  induction n with
  | zero => simpa [initial]
  | succ n ih =>
    have e : (initial x n).coeff n = 0 := by
      rw [initial, coeff_sum, Finset.sum_eq_zero]
      intro k hk
      rw [Finset.mem_range] at hk
      exact coeff_single_of_ne (by omega)
    have k := ih.split
    rw [coeff_sub, e, sub_zero, sub_sub] at k
    simpa [initial, Finset.sum_range_succ] using k

theorem initial_lim (h : Lv 0 x) : laur.Lim (initial x) x :=
  fun i => (eventually_ge_atTop i.toNat).mono fun n hn =>
    laur.symm ((h.initial_gap n).down (by omega))

/-!
## Evaluate Laurent series at a uniformizer

Filtered chart theorem, into possibly noncommutative rings (`Mesh.chart`).
-/

namespace Mesh

variable {A B : Type*} [Ring A] [Ring B] {M : Mesh A} {N : Mesh B} {m : ℕ}

/-- Respects the filtration with multiplier `m`. -/
def Scales (M : Mesh A) (N : Mesh B) (m : ℕ) (f : A → B) : Prop :=
  ∀ ⦃i a⦄, M.ge i a → N.ge (m * i) (f a)

private theorem high (hm : 0 < m) (j : ℤ) : ∃ i : ℤ, j ≤ m * i := by
  refine ⟨max j 0, ?_⟩
  calc
    j ≤ 1 * max j 0 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by omega) (by omega)

theorem Scales.tail {f : A → B} (h : M.Scales N m f) (hm : 0 < m) (j : ℤ) :
    ∃ i, ∀ a, M.ge i a → N.ge j (f a) :=
  let ⟨i, hi⟩ := high hm j
  ⟨i, fun _ ha => N.down (h ha) hi⟩

theorem Scales.lim {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B] {f : F}
    (h : M.Scales N m f) (hm : 0 < m) {u a} (hu : M.Lim u a) :
    N.Lim (fun n => f (u n)) (f a) := hu.map N f (h.tail hm)

theorem Scales.strong {F : Type*} [FunLike F A B] [RingHomClass F A B] {f : F}
    (h : M.Scales N m f) {a} (ha : M.Strong i a) : N.Strong (m * i) (f a) := by
  obtain ⟨ha, b, hb, e, e'⟩ := ha
  refine ⟨h ha, f b, by simpa using h hb, ?_, ?_⟩
  · rw [← map_mul, e, map_one]
  · rw [← map_mul, e', map_one]

/-! ### Evaluation -/

private theorem column (hc : M.Complete) (hm : 0 < m) (L : ℤ → R →+ A)
    (hL : ∀ i r, M.ge (m * i) (L i r)) :
    ∃ f : R⸨X⸩ →+ A, (∀ i r, f (single i r) = L i r) ∧ laur.Scales M m f := by
  let cut (x : R⸨X⸩) (n : ℕ) := ∑ i ∈ Finset.Icc (-(n : ℤ)) n, L i (x.coeff i)
  have e (x : R⸨X⸩) : ∃ a, M.Lim (cut x) a := by
    apply hc
    intro j
    obtain ⟨k, hk⟩ := high hm j
    filter_upwards [eventually_ge_atTop (max k (-x.order)).toNat] with n hn
    unfold cut
    rw [← Finset.sum_sdiff_eq_sub (Finset.Icc_subset_Icc (by omega) (by omega))]
    apply M.sum
    intro i hi
    simp only [Finset.mem_sdiff, Finset.mem_Icc] at hi
    by_cases ilt : i < x.order
    · rw [coeff_eq_zero_of_lt_order ilt, map_zero]; exact M.zero _
    · exact M.down (hL ..) (hk.trans (by gcongr; omega))
  choose f hf using e
  have zero : f 0 = 0 := (hf _).eq (M.const 0) (by simp [cut])
  have add a b : f (a + b) = f a + f b :=
    (hf _).eq ((hf a).add (hf b)) (by simp [cut, Finset.sum_add_distrib])
  refine ⟨⟨⟨f, zero⟩, add⟩, ?_, ?_⟩
  · intro i r
    refine (hf _).unique fun j => ?_
    filter_upwards [eventually_ge_atTop (max i (-i)).toNat] with n hn
    have hi : i ∈ Finset.Icc (-(n : ℤ)) n := Finset.mem_Icc.mpr (by omega)
    unfold cut
    rw [Finset.sum_eq_single_of_mem _ hi, coeff_single_same, sub_self]
    · exact M.zero j
    · intro k _ hk
      rw [coeff_single_of_ne hk, map_zero]
  · intro i x hx
    refine (hf x).ge (.of_forall fun n => M.sum fun j _ => ?_)
    rcases lt_or_ge j i with h | h
    · rw [hx j h, map_zero]
      exact M.zero _
    · exact M.down (hL ..) (by gcongr)

theorem evaluate (hc : M.Complete) (hm : 0 < m) (c : R →+* A) (gc : ∀ r, M.ge 0 (c r))
    {t : A} (ht : M.Strong m t) (comm : ∀ r, Commute (c r) t) :
    ∃ f : R⸨X⸩ →+* A, (∀ r, f (single 0 r) = c r) ∧ f (T R) = t ∧ laur.Scales M m f := by
  obtain ⟨u, rfl⟩ := ht.unit
  let L (i : ℤ) : R →+ A := {
    toFun := fun r => c r * ↑(u ^ i)
    map_zero' := by simp
    map_add' := by simp [add_mul] }
  obtain ⟨f, hf, scale⟩ := column hc hm L fun i r => by
    simpa [L] using M.mul (gc r) (ht.zpow i).1
  have mul (x y : R⸨X⸩) : f (x * y) = f x * f y := by
    induction x using series_induction with
    | single i r =>
      induction y using series_induction with
      | single j s =>
        rw [single_mul_single, hf, hf, hf]
        simp only [L, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_mul, zpow_add, Units.val_mul]
        rw [mul_assoc, ((comm s).units_zpow_right i).left_comm, ← mul_assoc]
      | add _ _ h k => rw [mul_add, map_add, h, k, ← mul_add, ← map_add]
      | lim v b h ih =>
        exact (scale.lim hm ((laur.const _).mul h)).eq ((M.const _).mul (scale.lim hm h)) ih
    | add _ _ h k => rw [add_mul, map_add, h, k, ← add_mul, ← map_add]
    | lim _ _ h ih =>
      exact (scale.lim hm (h.mul (laur.const y))).eq ((scale.lim hm h).mul (M.const _)) ih
  have h₀ r : f (single 0 r) = c r := by simpa [L] using hf 0 r
  have h₁ : f (T R) = u := by simpa [T, L] using hf 1 1
  exact ⟨{ f with map_one' := by simpa using h₀ 1, map_mul' := mul }, h₀, h₁, scale⟩

/-! ### Reflection -/

theorem Scales.reflect {f : R⸨X⸩ →+* A} (h : laur.Scales M m f) (hm : 0 < m)
    (res : ∀ r, M.ge 1 (f (single 0 r)) → r = 0)
    (k : M.ge (m * i) (f x)) : Lv i x := by
  by_cases hx : x = 0
  · exact hx ▸ .zero _
  rw [lv_iff hx]
  by_contra! lt
  let j := x.order
  have lead : M.ge (m * (j + 1)) (f (single j (x.coeff j))) := by
    have kh := h (lv_order x).split
    rw [map_sub] at kh
    exact M.restore (M.symm kh) (M.down k (by dsimp [j]; gcongr; omega))
  refine coeff_order_eq_zero.not.mpr hx (res _ ?_)
  apply (h.strong (exact_single j (isUnit_one (M := R))).strong).left
  rw [← map_mul, single_mul_single, one_mul, add_zero]
  exact M.down lead (by rw [mul_add, mul_one]; omega)

theorem Scales.injective {f : R⸨X⸩ →+* A} (h : laur.Scales M m f) (hm : 0 < m)
    (res : ∀ r, M.ge 1 (f (single 0 r)) → r = 0) : Injective f := by
  intro x y e
  apply laur.eq
  intro i
  apply h.reflect hm res
  rw [map_sub, e, sub_self]
  exact M.zero _

/-- Spanning by elements of the possible shift classes mod `m`. -/
theorem Scales.span {f : R⸨X⸩ →+* A} (h : laur.Scales M m f) (hm : 0 < m)
    (res : ∀ a, M.ge 0 a → ∃ r, M.ge 1 (a - f (single 0 r)))
    (col : Fin m → A) (hc : ∀ i, M.Strong i.val (col i)) (y : A) :
    ∃ x : Fin m → R⸨X⸩, ∑ i, f (x i) * col i = y := by
  have pos : 0 < (m : ℤ) := by omega
  let g : (Fin m → R⸨X⸩) →+ A := {
    toFun := fun x => ∑ i, f (x i) * col i
    map_zero' := by simp
    map_add' := by simp [add_mul, Finset.sum_add_distrib] }
  have hg : (laur.pi (Fin m)).Scales M m g := fun _ _ hx =>
    M.sum (s := Finset.univ)
      fun i _ => M.down (M.mul (h (hx i)) (hc i).1) (le_add_of_nonneg_right (by omega))
  obtain ⟨n, hn⟩ := M.exhaustive y
  refine Exists.imp (fun _ e => e.2)
    ((laur_complete.pi _).solve g (hg.tail hm) (· / (m : ℤ)) ?_ ?_ ?_ hn)
  · exact fun _ _ => Int.ediv_le_ediv pos
  · exact fun j => ⟨j * m, (Int.mul_ediv_cancel _ pos.ne').ge⟩
  · intro k b hb
    let j := k / m
    have h₀ := Int.emod_nonneg k pos.ne'
    have h₁ := Int.emod_lt_of_pos k pos
    let i : Fin m := ⟨(k % m).toNat, by omega⟩
    have e : (m : ℤ) * j + i.val = k := by
      dsimp [j, i]
      rw [Int.toNat_of_nonneg h₀, Int.mul_ediv_add_emod]
    have lead := (h.strong (exact_single j isUnit_one).strong).mul (hc i)
    rw [e] at lead
    obtain ⟨lead, v, hv, _, ve⟩ := lead
    obtain ⟨r, hr⟩ := res (b * v) (by simpa using M.mul hb hv)
    let x : Fin m → R⸨X⸩ := Pi.single i (single j r)
    have gx : g x = f (single j r) * col i := by
      change ∑ l, f (x l) * col l = _
      rw [Finset.sum_eq_single i]
      · simp [x]
      · intro l _ ne
        simp [x, ne]
      · simp
    refine ⟨x, fun l => ?_, ?_⟩
    · rcases eq_or_ne l i with rfl | ne
      · simpa [x] using (show laur.ge j (single j r) from lv_single j r)
      · simpa [x, ne] using (laur (R := R)).zero j
    · have g' := M.mul hr lead
      rw [sub_mul, mul_assoc, ve, mul_one, ← mul_assoc, ← map_mul, single_mul_single,
        zero_add, mul_one] at g'
      rw [gx, add_comm k]
      exact g'

theorem Scales.surjective {f : R⸨X⸩ →+* A} (h : laur.Scales M 1 f)
    (res : ∀ a, M.ge 0 a → ∃ r, M.ge 1 (a - f (single 0 r))) : Surjective f := by
  intro y
  have one (i : Fin 1) : M.Strong i.val 1 := by
    have : i = 0 := Subsingleton.elim ..
    simpa [this] using M.strong_one
  obtain ⟨x, hx⟩ := h.span Nat.zero_lt_one res _ one y
  exact ⟨x 0, by simpa using hx⟩

/-- Present a complete filtered ring as a Laurent series ring, given:
* a coefficient ring identifying with the residue layer,
* a commuting uniformizer of strong shift one. -/
theorem chart (hc : M.Complete) (c : R →+* A) (gc : ∀ r, M.ge 0 (c r))
    (res : ∀ a, M.ge 0 a → ∃! r, M.ge 1 (a - c r))
    {t : A} (ht : M.Strong 1 t) (comm : ∀ r, Commute (c r) t) :
    ∃ e : R⸨X⸩ ≃+* A, (∀ r, e (single 0 r) = c r) ∧ e (T R) = t ∧
      (∀ i x, Lv i x ↔ M.ge i (e x)) ∧ (∀ i x, Exact i x ↔ M.Strong i (e x)) := by
  obtain ⟨f, coeff, param, h⟩ := evaluate hc Nat.zero_lt_one c gc ht comm
  have lift a ha := (res a ha).exists
  have surj := h.surjective (by simpa [coeff])
  have ker r (hr : M.ge 1 (f (single 0 r))) : r = 0 := by
    rw [coeff] at hr
    apply (res 0 (M.zero _)).unique
    · simpa using M.neg hr
    · simpa using M.zero 1
  have inj := h.injective Nat.zero_lt_one ker
  have lv i x : Lv i x ↔ M.ge i (f x) := by
    constructor
    · intro hx; simpa using h hx
    · intro hx; exact h.reflect Nat.zero_lt_one ker (by simpa)
  refine ⟨.ofBijective f ⟨inj, surj⟩, coeff, param, lv, fun i x => ?_⟩
  change Exact i x ↔ M.Strong i (f x)
  rw [exact_iff]
  constructor
  · intro hx; simpa using h.strong hx
  · rintro ⟨hx, b, hb, e, e'⟩
    obtain ⟨y, rfl⟩ := surj b
    exact ⟨(lv _ _).mpr hx, y, (lv _ _).mpr hb, inj (by simpa), inj (by simpa)⟩

end Mesh

end BSDSpec.Timepiece.Recognition

end OAI.NumberTheory.BirchSwinnertonDyer
