module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Geo.Paths
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Geo.Ledger


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Finset
open scoped Classical BigOperators

namespace BSD.H.Restrict.Geo

variable {ι : Type} {r : Round ι}

open P2 SharedCat Primary

/-! ## Averaging helpers -/

lemma e_error {α : Type} [Fintype α] [Nonempty α] {f g : α → ℝ} {e : ℝ}
    (h : ∀ a, f a ≤ g a + e) :
    𝔼 a, f a ≤ (𝔼 a, g a) + e := by
  have x := expect_le_expect (s:=univ) (fun a _ ↦ h a)
  rwa [expect_add_distrib,Fintype.expect_const] at x

lemma e_bound {α : Type} [Fintype α] [Nonempty α] {f : α → ℝ} {e : ℝ}
    (h : ∀ a, f a ≤ e) : 𝔼 a, f a ≤ e :=
  expect_le univ_nonempty (fun a _ ↦ h a)

lemma e_bin (g : r.Bin → ℝ) : 𝔼 j, g j = r.ε * ∑ j, g j := by
  rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin,Round.ε]; ring

lemma e_past (g : Finset r.Bin → ℝ) (h : ∀ F, g F ∈ Set.Icc 0 1) :
    𝔼 j, g (Iic j) ≤ (𝔼 j, g (past j)) + r.ε := by
  have eq (j : r.Bin) : Iic j = insert j (past j) := by
    ext; simp [le_iff_eq_or_lt]
  simp_rw [eq]
  rw [← sub_le_iff_le_add',← expect_sub_distrib,e_bin,telescope]
  exact mul_le_of_le_one_right r.ε_pos.le (by linarith [(h ∅).1,(h univ).2])

variable [LinearOrder ι] [Fintype ι]
variable {I : Ink ι} {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  [CompleteSpace X]

/-- A desk has one station per index; `on` decides which ones count towards costs. -/
@[ext]
structure Desk (_M : Mesh r) (V : Venue r I X) (i : WithBot ι) (f : Score X) (α : Type) where
  station : α → Station V i f
  active : α → Prop

namespace Desk
variable {M : Mesh r} {V : Venue r I X} {i : WithBot ι} {f : Score X}
variable {α : Type} [Fintype α] [Nonempty α]
variable (D : Desk M V i f α)

def value := 𝔼 u, ind (D.active u) * (D.station u).value

def cost (A : ListPad r) (F) :=
  𝔼 u, 𝔼 e : Shuffle r i,
    ind (D.active u) * (D.station u).cost (M.vault (D.station u).S V e A F)

def diff (A) (j : r.Bin) := D.cost A (insert j (past j)) - D.cost A (past j)

def weight (j : r.Bin) : ℝ := r.ε ^ j.val

def goal (A) := ∑ j, weight j * D.diff A j

lemma value_bounds : D.value ∈ Set.Icc 0 1 :=
  e_icc fun u ↦
    ⟨mul_nonneg (ind_nonneg _) (D.station u).bounds.1,
     (mul_le_of_le_one_left (D.station u).bounds.1 (ind_le _)).trans (D.station u).bounds.2⟩

variable {s : Stage r} {A B : ListPad r}

omit [Nonempty α] in
lemma sub_cost (h : ByTime A (s.turn i)) (F G) :
    D.cost A G - D.cost A F =
      𝔼 u, 𝔼 e : Shuffle r i,
        ind (D.active u) * ((D.station u).book s ((M.ref s h e).pads G)
          - (D.station u).book s ((M.ref s h e).pads F)) := by
  simp_rw [cost,mul_sub,Station.book,Station.cut]
  simp only [expect_sub_distrib,M.endpoint _ _ (Station.start _)]

lemma diff_bounds (h : ByTime A (s.turn i)) (j) : D.diff A j ∈ Set.Icc 0 r.ε := by
  rw [diff,D.sub_cost h]
  refine e_icc (fun u ↦ e_icc fun e ↦ ?_)
  let R := M.ref s h e
  have le := R.pads_mono (subset_insert j (past j))
  have lo := sub_nonneg.mpr ((D.station u).book_mono s le)
  have hi := (D.station u).book_sub (R.pads_ok _) (R.pads_ok _) le
  rw [R.mass,R.mass,sum_insert (by simp),add_sub_cancel_right] at hi
  exact ⟨mul_nonneg (ind_nonneg _) lo, (mul_le_of_le_one_left lo (ind_le _)).trans
    (hi.trans (((R.pick j).p_budget M.ok i).2.trans
      (mul_le_of_le_one_right r.ε_pos.le r.one_sub_le)))⟩

omit [Nonempty α] in
lemma sum_diff (h : ByTime A (s.turn i)) : ∑ j, D.diff A j ≤ D.value := by
  unfold value diff
  rw [telescope,D.sub_cost h]
  refine expect_le_expect fun u _ ↦ e_bound fun e ↦ ?_
  exact mul_le_mul_of_nonneg_left ((D.station u).book_bound ..) (ind_nonneg _)

lemma goal_bounds (A) : D.goal A ∈ Set.Icc 0 1 := by
  have ht : 0 < r.turns := NeZero.pos _
  let t : Stage r := ⟨fun _ ↦ ⟨r.turns - 1, by omega⟩⟩
  have hA : ByTime A (t.turn i) :=
    fun j ↦ (A j).time_le.trans (Nat.sub_add_cancel ht).symm.le
  have lo j := (D.diff_bounds hA j).1
  refine ⟨sum_nonneg (fun j _ ↦ mul_nonneg (pow_pos r.ε_pos _).le (lo j)),
    le_trans ?_ ((D.sum_diff hA).trans D.value_bounds.2)⟩
  exact sum_le_sum (fun j _ ↦ mul_le_of_le_one_left (lo j)
    (pow_le_one₀ r.ε_pos.le r.ε_lt.le))

omit [Nonempty α] in
lemma exists_max (n) :
    ∃ A, ByTime A n ∧ ∀ B, ByTime B n → D.goal B ≤ D.goal A := by
  have ne : (univ.filter fun A : ListPad r ↦ ByTime A n).Nonempty :=
    ⟨(fun _ ↦ (0,0,0)), mem_filter.mpr ⟨mem_univ _, fun _ ↦ Nat.zero_le _⟩⟩
  simpa only [mem_filter,mem_univ,true_and] using exists_max_image _ D.goal ne

def best (n) := (D.exists_max n).choose
def high (n) := D.goal (D.best n)

omit [Nonempty α] in
lemma best_ok (n) : ByTime (D.best n) n := (D.exists_max n).choose_spec.1
omit [Nonempty α] in
lemma best_le {n} (h : ByTime A n) : D.goal A ≤ D.high n :=
  (D.exists_max n).choose_spec.2 A h

def loss (l : r.Face) := D.high (l.val+1) - D.high l

omit [Nonempty α] in
lemma loss_nonneg (l) : 0 ≤ D.loss l :=
  sub_nonneg.mpr (D.best_le (fun j ↦ (D.best_ok _ j).trans (Nat.le_succ _)))

lemma sum_loss : ∑ l, D.loss l ≤ 1 := by
  unfold loss
  rw [Fin.sum_univ_eq_sum_range (fun l ↦ D.high (l+1) - D.high l),sum_range_sub]
  exact sub_le_iff_le_add.mpr (le_add_of_le_of_nonneg (D.goal_bounds _).2 (D.goal_bounds _).1)

omit [Nonempty α] in
lemma diff_congr (ha : ByTime A (s.turn i)) (hb : ByTime B (s.turn i)) {j}
    (eq : ∀ l ≤ j, A l = B l) : D.diff A j = D.diff B j := by
  rw [diff,diff,D.sub_cost ha,D.sub_cost hb]
  refine expect_congr rfl fun _ _ ↦ expect_congr rfl fun e _ ↦ ?_
  rw [M.pads_congr ha hb e rfl (F := insert j (past j))
      (fun l hl ↦ eq l ((mem_insert.mp hl).elim (·.le) (fun h ↦ (mem_past.mp h).le))),
      M.pads_congr ha hb e rfl (F := past j) (fun l hl ↦ eq l (mem_past.mp hl).le)]

lemma diff_change (ha : ByTime A (s.turn i)) (hb : ByTime B (s.turn i)) {j}
    (eq : ∀ l < j, A l = B l) :
    weight j * (D.diff B j - D.diff A j) ≤
      D.goal B - D.goal A + weight j * r.ε^2 * 2 := by
  let v := weight j * r.ε^2
  have vn : 0 ≤ v := mul_nonneg (pow_pos r.ε_pos _).le (sq_nonneg _)
  let extra (l : r.Bin) := if l.val = j.val+1 then v else 0
  have small : ∑ l, extra l ≤ v := by
    rw [Fin.sum_univ_eq_sum_range (fun t ↦ if t = j.val+1 then v else 0),sum_ite_eq']
    split <;> [exact le_rfl; exact vn]
  let f (l) := weight l * D.diff B l - weight l * D.diff A l + extra l + v * D.diff A l
  have g (l) : 0 ≤ extra l + v * D.diff A l :=
    add_nonneg (by unfold extra; split; exact vn; exact le_rfl)
      (mul_nonneg vn (D.diff_bounds ha l).1)
  calc
    _ ≤ f j := by unfold f; linarith [g j]
    _ ≤ ∑ l, f l := by
      rw [← add_sum_erase _ f (mem_univ j)]
      refine le_add_of_nonneg_right (sum_nonneg (fun l hl ↦ ?_))
      rcases lt_or_gt_of_ne (mem_erase.mp hl).1 with lt|gt
      · unfold f
        rw [← D.diff_congr ha hb (j:=l) (fun k hk ↦ eq k (hk.trans_lt lt))]
        linarith [g l]
      unfold f
      have := mul_nonneg (show 0 ≤ weight l from (pow_pos r.ε_pos _).le) (D.diff_bounds hb l).1
      unfold extra
      split
      · rename_i h
        have le : weight l * D.diff A l ≤ v := by
          unfold v weight
          rw [h,pow_succ,sq,← mul_assoc]
          exact mul_le_mul_of_nonneg_left (D.diff_bounds ha l).2
            (mul_pos (pow_pos r.ε_pos _) r.ε_pos).le
        linarith [mul_nonneg vn (D.diff_bounds ha l).1]
      · have le : weight l ≤ v := by
          unfold v weight
          rw [← pow_add]
          change j.val < l.val at gt
          exact pow_le_pow_of_le_one r.ε_pos.le r.ε_lt.le (by omega)
        linarith [mul_le_mul_of_nonneg_right le (D.diff_bounds ha l).1]
    _ ≤ _ := by
      unfold f goal
      rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib, ← mul_sum]
      linarith [mul_le_of_le_one_right vn ((D.sum_diff ha).trans D.value_bounds.2)]

def choice (s : Stage r) := D.best (s.face i).val

omit [Nonempty α] in
lemma strict (s : Stage r) (j) : (D.choice s j).time < s.turn i :=
  Nat.lt_succ_of_le (D.best_ok (s.face i).val j)

omit [Nonempty α] in
lemma small (s : Stage r) : ByTime (D.choice s) (s.turn i) :=
  fun j ↦ (D.strict s j).le

lemma switch (hb : ByTime B (s.turn i)) {j}
    (eq : ∀ l < j, D.choice s l = B l) :
    D.diff B j ≤ D.diff (D.choice s) j + (2*r.ε^2 + (r.k:ℝ)^r.k * D.loss (s.face i)) := by
  have big : 1 ≤ weight j * (r.k:ℝ)^r.k := by
    calc
      _ = (r.ε * r.k)^r.k := by rw [r.ε_mul,one_pow]
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one r.ε_pos.le r.ε_lt.le j.isLt.le) (by positivity)
  have q : D.goal B - D.goal (D.choice s) ≤ D.loss (s.face i) :=
    sub_le_sub (D.best_le hb) le_rfl
  apply le_of_mul_le_mul_left _ (show 0 < weight j from pow_pos r.ε_pos _)
  linear_combination D.diff_change (D.small s) hb eq + q +
    mul_le_mul_of_nonneg_right big (D.loss_nonneg (s.face i))

variable (s : Stage r)

def fresh (b : α → r.Bin) (y : ℝ) (F) :=
  𝔼 u, 𝔼 e, ind (D.active u) *
    (D.station u).fresh (M.ref s (D.small s) e) F (b u) y

lemma fresh_bounds (b y F) : D.fresh s b y F ∈ Set.Icc 0 1 :=
  e_icc fun u ↦ e_icc fun _ ↦
    ⟨mul_nonneg (ind_nonneg _) ((D.station u).quote_bounds ..).1,
     (mul_le_of_le_one_left ((D.station u).quote_bounds ..).1 (ind_le _)).trans
       ((D.station u).quote_bounds ..).2⟩

def seat (hb : ByTime B (s.turn i)) (j) (t : Fin (seats r)) :=
  𝔼 u, 𝔼 e, let L := M.ref s hb e
    ind (D.active u) * (D.station u).quote L (past j) (L.pad ⟨j,t⟩) (L.probe ⟨j,t⟩)

omit [Nonempty α] in
lemma seat_nonneg (hb : ByTime B (s.turn i)) (j t) : 0 ≤ D.seat s hb j t :=
  expect_nonneg fun u _ ↦ expect_nonneg fun _ _ ↦
    mul_nonneg (ind_nonneg _) ((D.station u).quote_bounds ..).1

omit [Nonempty α] in
lemma seat_sum (hb : ByTime B (s.turn i)) (j) :
    (∑ t, D.seat s hb j t * (B j).p i t.val) ≤ D.diff B j := by
  rw [diff,D.sub_cost hb]
  simp only [seat,expect_mul,← expect_sum_comm,mul_assoc,← mul_sum]
  exact expect_le_expect fun u _ ↦ expect_le_expect fun e _ ↦
    mul_le_mul_of_nonneg_left
      ((D.station u).block_rate (M.ref s hb e) (past j) j (by simp)) (ind_nonneg _)

omit [Nonempty α] in
lemma seat_eq (hb : ByTime B (s.turn i)) (j t b y)
    (eq : ∀ l < j, D.choice s l = B l)
    (rep : ∀ u, M.probe s i (B j) t = M.fresh i (b u) y) :
    D.seat s hb j t = D.fresh s b y (past j) := by
  obtain ⟨σ,hσ⟩ := M.exchange s hb ⟨j,t⟩
  refine expect_congr rfl fun u _ ↦ Fintype.expect_equiv σ _ _ (fun e ↦ ?_)
  dsimp only [Station.fresh,Station.quote,Mesh.Roster.probe]
  rw [M.pads_congr (D.small s) hb (σ e) rfl
    (F := past j) (fun l hl ↦ eq l (mem_past.mp hl)), ← rep u]
  obtain ⟨p,w⟩ := hσ e
  change (M.ref s hb (σ e)).pads (past j) = _ at p
  rw [p,←w]
  rfl

omit [Fintype α] in
/-- A fresh prefix as a full-menu probe, at every main-copy chair. -/
lemma replica (b : α → r.Bin) (const : i = ⊥ → ∀ x y, b x = b y)
    (m : ℕ) (p : 0 < m) (k : m ≤ r.k) :
    ∃ a : Entry r, a.time ≤ s.turn i ∧ ∀ t : Fin (seats r), t.val < a.copies i → ∀ u,
      M.probe s i a t = M.fresh i (b u) (m / r.k) := by
  let a : Entry r := (⟨s.turn i,Nat.lt_succ_of_le (s.turn_le i)⟩,
    ⟨m-1,by omega⟩, b Classical.ofNonempty)
  refine ⟨a,le_rfl,fun t ht u ↦ ?_⟩
  have hd : probeDepth s i a t = m / r.k := by
    have fr : a.fraction = m / r.k := by simp [Entry.fraction,a,Nat.cast_sub p]
    rw [probeDepth,Entry.depth,fr,Entry.boost,_root_.ite_eq_left ht,one_mul]
    exact mul_div_cancel_right₀ _ (s.depth_pos i).ne'
  rw [Mesh.probe,hd,Mesh.fresh]
  cases i with
  | coe _ => rfl
  | bot =>
    rw [mini, show a.width = s.ℓ from rfl,div_self s.ℓ_pos.ne',mul_one,mul_one,
      show a.bin = b u from const rfl _ _]

lemma fresh_diff (b : α → r.Bin) (const : i = ⊥ → ∀ x y, b x = b y)
    (m : ℕ) (p : 0 < m) (k : m ≤ r.k) (j : r.Bin) :
    r.ε * D.fresh s b (m / r.k) (past j) ≤
      D.diff (D.choice s) j + (5*r.ε^2 + (r.k:ℝ)^r.k * D.loss (s.face i)) := by
  obtain ⟨a,ha,rep⟩ := replica (M:=M) (i:=i) s b const m p k
  let B := Function.update (D.choice s) j a
  have eq l (h : l < j) : D.choice s l = B l := (Function.update_of_ne h.ne ..).symm
  have bj : B j = a := Function.update_self ..
  have hb : ByTime B (s.turn i) := fun l ↦ by
    obtain rfl|ne := eq_or_ne j l
    · rwa [bj]
    unfold B
    rw [Function.update_of_ne ne.symm]
    exact D.small s l
  set v := D.fresh s b (m / r.k) (past j)
  have hv := D.fresh_bounds s b (m / r.k) (past j)
  have le : r.ε * (1-3*r.ε) * v ≤ D.diff B j := by
    apply le_trans (mul_le_mul_of_nonneg_right (a.copies_mass M.ok i).1 hv.1)
    rw [mul_assoc,← a.copies_sum M.ok i]
    refine le_trans (sum_le_sum (fun t _ ↦ ?_)) (D.seat_sum s hb j)
    split
    · rename_i ht
      rw [D.seat_eq s hb j t b (m / r.k) eq (by rw [bj]; exact rep t ht),
        bj, Entry.p, Entry.boost, _root_.ite_eq_left ht, one_mul, mul_comm]
    exact mul_nonneg (D.seat_nonneg ..) ((B j).p_pos M.ok _ _).le
  linear_combination le + D.switch hb eq + (3*r.ε^2)*hv.2

def err :=
  6*r.ε + (r.k:ℝ)^(r.k+1) * D.loss (s.face i)

omit [Nonempty α] in
lemma err_nonneg : 0 ≤ D.err s :=
  add_nonneg (mul_nonneg (by norm_num) r.ε_pos.le) (mul_nonneg (by positivity) (D.loss_nonneg _))

lemma fresh_le (b : α → r.Bin) (const : i = ⊥ → ∀ x y, b x = b y)
    (m : ℕ) (p : 0 < m) (k : m ≤ r.k) :
    (𝔼 j, D.fresh s b (m / r.k) (Iic j)) ≤ D.value + D.err s := by
  apply le_trans (e_past _ (D.fresh_bounds s b _))
  rw [e_bin,mul_sum]
  apply le_trans (add_le_add_left (sum_le_sum (fun j _ ↦ D.fresh_diff s b const m p k j)) _)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,err,pow_succ _ r.k]
  linear_combination D.sum_diff (D.small s) + (5*r.ε)*r.ε_mul

variable (b : α → r.Bin)

def gain (u j e z) :=
  ind (D.active u) * (ind (z ∈ M.central i (b u)) *
    (D.station u).change (M.ref s (D.small s) e) (Iic j) (b u) z)

omit [Nonempty α] in
lemma gain_abs (u j e z) : |D.gain s b u j e z| ≤ 1 := by
  rw [gain,abs_mul,abs_mul,abs_of_nonneg (ind_nonneg _), abs_of_nonneg (ind_nonneg _)]
  apply _root_.le_trans (_root_.mul_le_of_le_one_left (mul_nonneg (ind_nonneg _) (abs_nonneg _)) (ind_le _))
  exact _root_.le_trans (_root_.mul_le_of_le_one_left (abs_nonneg _) (ind_le _)) ((D.station u).change_abs ..)

lemma prefix_bound (const : i = ⊥ → ∀ x y, b x = b y)
    (m : ℕ) (p : 0 < m) (k : m ≤ r.k) :
    𝔼 j, 𝔼 u, 𝔼 e, 𝔼 z,
      ind (M.upper z.2 ≤ m / r.k) * D.gain s b u j e z ≤ D.err s + r.ε := by
  let y : ℝ := m / r.k
  have hy := M.coarse_point m k
  calc
    _ ≤ (𝔼 j, Mesh.portion r i y * (D.fresh s b y (Iic j) - D.value)) + r.ε := by
      apply e_error; intro j
      rw [fresh,value,← expect_sub_distrib, mul_expect]
      apply e_error; intro u
      rw [← Fintype.expect_const (ι:=Shuffle r i) (ind (D.active u) * (D.station u).value),
        ← expect_sub_distrib,mul_expect]
      apply e_error; intro e
      by_cases hu : D.active u
      · rw [ind_yes hu,one_mul,one_mul]
        apply le_trans _ ((D.station u).visits_mean (M.ref s (D.small s) e) (Iic j) (b u) hy)
        apply expect_le_expect; intro z _
        rw [gain,ind_yes hu, one_mul, ← mul_assoc,← ind_and,and_comm,M.mem_visits]
      · simp only [gain, ind_no hu, zero_mul,mul_zero, sub_self,zero_add,Fintype.expect_const]
        exact r.ε_pos.le
    _ ≤ _ := by
      rw [← mul_expect,expect_sub_distrib,Fintype.expect_const]
      gcongr 1
      have le := sub_le_iff_le_add'.mpr (D.fresh_le s b const m p k)
      exact (mul_le_mul_of_nonneg_left le (M.portion_bounds hy i).1).trans
        (mul_le_of_le_one_left (D.err_nonneg s) (M.portion_bounds hy i).2)

end Desk

end BSD.H.Restrict.Geo

/-!
# Superposing prefix estimates
-/

namespace BSD.H.Restrict.Geo

variable {ι : Type} {r : Round ι}

/-!
Desk tests only at positive kths; we now apply these to
weights (c − age)₊. This is elementary summation by parts
with error at most ε pointwise.
-/

private lemma lip (c) {x y} (h : x ≤ y) : cap c x - cap c y ≤ y - x := by
  linarith [cap_add c h]

namespace Cap
variable (c : ℝ) {x y : ℝ}

/-- Remaining cap weight after raising the argument to x.
Potentiated for the (at most one) edge on which t lies. -/
private def rest (ε t g x : ℝ) :=
  cap c (max t x) * g + ε * ind (t ≤ x)

private lemma edge {t g ε : ℝ} (hg : -1 ≤ g) (h : x ≤ y) (d : y - x ≤ ε) :
    rest c ε t g x - rest c ε t g y ≤
      (cap c x - cap c y) * (ind (t ≤ y) * g) := by
  unfold rest
  rcases le_or_gt t x with tx|xt
  · have ty := tx.trans h
    rw [ind_yes tx,ind_yes ty,max_eq_right tx,max_eq_right ty]; exact le_of_eq (by ring)
  rcases le_or_gt t y with ty|yt
  · rw [ind_yes ty,ind_no xt.not_ge,max_eq_left xt.le,max_eq_right ty]
    have a := cap_anti c xt.le
    nlinarith [lip c xt.le]
  · rw [ind_no xt.not_ge,ind_no yt.not_ge,max_eq_left xt.le,max_eq_left yt.le]
    exact le_of_eq (by ring)

lemma bound (r : Round ι) {α : Type} [Fintype α] [Nonempty α]
    (hc : c ≤ 1) (t g : α → ℝ)
    (ht : ∀ a, 0 < t a) (hg : ∀ a, -1 ≤ g a)
    {B : ℝ} (hb : 0 ≤ B)
    (H : ∀ m : ℕ, 0 < m → m ≤ r.k →
      𝔼 a, ind (t a ≤ m / r.k) * g a ≤ B) :
    𝔼 a, cap c (t a) * g a ≤ B + r.ε := by
  let x (m : ℕ) := (m : ℝ) / r.k
  let P (m) := 𝔼 a, rest c r.ε (t a) (g a) (x m)
  have x0 : x 0 = 0 := by simp [x]
  have x1 : x r.k = 1 := div_self (by exact_mod_cast r.k_pos.ne')
  have step (m : ℕ) (hm : m ≤ r.k) :
      P 0 - P m ≤ (cap c 0 - cap c (x m)) * (B) := by
    induction m with
    | zero => rw [x0]; simp
    | succ m ih =>
      have d : x (m+1) - x m = r.ε := by simp [x,Round.ε,add_div]
      have l : x m ≤ x (m+1) := by linarith [r.ε_pos]
      have h : P m - P (m+1) ≤
          (cap c (x m) - cap c (x (m+1))) * (B) := by
        apply le_trans _ (mul_le_mul_of_nonneg_left (H (m+1) (by omega) hm)
          (sub_nonneg.mpr (cap_anti c l)))
        dsimp only [P]
        rw [← expect_sub_distrib,mul_expect]
        exact expect_le_expect (fun a _ ↦ edge c (hg a) l d.le)
      linear_combination ih (by omega) + h
  have first : P 0 = 𝔼 a, cap c (t a) * g a :=
    expect_congr rfl (fun a _ ↦ by
      rw [rest,x0,max_eq_left (ht a).le,ind_no (ht a).not_ge,mul_zero,add_zero])
  have last : P r.k ≤ r.ε := by
    apply e_bound; intro a
    rw [rest,x1,cap,max_eq_right (sub_nonpos.mpr (hc.trans (le_max_right ..))),
      zero_mul,zero_add]
    exact mul_le_of_le_one_right r.ε_pos.le (ind_le _)
  rw [← first]
  have le := step r.k le_rfl
  rw [x1] at le
  nlinarith [r.ε_pos,lip c (show (0:ℝ) ≤ 1 from zero_le_one)]

end Cap

open P2 SharedCat Primary


lemma Desk.estimate [LinearOrder ι] [Fintype ι]
    {I : Ink ι} {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
    [CompleteSpace X] {M : Mesh r} {V : Venue r I X} {f : Score X} {i : WithBot ι}
    {α : Type} [Fintype α] [Nonempty α]
    (D : Desk M V i f α) (s : Stage r) (b : α → r.Bin)
    (const : i = ⊥ → ∀ x y, b x = b y) {c : ℝ} (hc : c ≤ 1) :
    𝔼 u, 𝔼 j, 𝔼 e, 𝔼 z,
      cap c (M.upper z.2) * D.gain s b u j e z ≤ (D.err s + r.ε) + r.ε := by
  have x := Cap.bound c r (α := r.Bin × α × Shuffle r i × M.Site i) hc
    (fun w ↦ M.upper w.2.2.2.2)
    (fun w ↦ D.gain s b w.2.1 w.1 w.2.2.1 w.2.2.2)
    (fun _ ↦ M.upper_pos _)
    (fun _ ↦ (abs_le.mp (D.gain_abs ..)).1)
    (add_nonneg (D.err_nonneg s) r.ε_pos.le)
  simp only [e_prod (α:=r.Bin),e_prod (α:=α),e_prod (α:=Shuffle r i)] at x
  rw [expect_comm]
  exact x (D.prefix_bound s b const)

end BSD.H.Restrict.Geo

end OAI.NumberTheory.BirchSwinnertonDyer
