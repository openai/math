module

public import OAI.NumberTheory.BSD.C11.D.Random.Spec
import OAI.NumberTheory.EllipticRank.Inv.Quote.Expect
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Concentration on a mesh

For the random evaluation lemma. This is a discrete variant of the
pairing method there. Compare a window to a later window using sums
of gaps. Resampling one coordinate costs O(1), *not* O(window size),
in expectation by a mixed difference estimate.

We find windows where the mean row height changes little. Thus the
one-sided comparison yields full concentration.
-/

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.C11.D
open HeckeWeil.AR ShaFiniteness Filter
open scoped Topology

namespace Concentration

open Finset
open EllipticRank.Inv.Palette
open scoped BigOperators

variable {ι Ω : Type*}

section Decouple
variable [Fintype ι] [DecidableEq ι] [Fintype Ω] [Nonempty Ω]

/-- Difference between independent-sample and same-sample means,
controlled by mixed increments on changing one coordinate. -/
theorem decouple (F : (ι → Ω) → (ι → Ω) → ℝ) (c : ℝ)
    (h : ∀ (i : ι) x x' y y',
      (∀ j, j ≠ i → x j = x' j) →
      (∀ j, j ≠ i → y j = y' j) →
      (F x y' - F x y) - (F x' y' - F x' y) ≤ 2*c) :
    (𝔼 x, 𝔼 y, F x y) - (𝔼 x, F x x) ≤ Fintype.card ι * c := by
  let R (s : Finset ι) (p : (ι → Ω) × (ι → Ω)) := s.piecewise p.2 p.1
  let E (s : Finset ι) := 𝔼 p, F p.1 (R s p)
  suffices ∀ s, E s - E ∅ ≤ s.card * c by
    simpa [E, R, expect_prod] using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      ← sub_add_sub_cancel (E _) (E s) (E ∅), add_comm]
    refine add_le_add ih ?_
    let sw (p : (ι → Ω) × (ι → Ω)) :=
      (Function.update p.1 i (p.2 i), Function.update p.2 i (p.1 i))
    have inv : Function.Involutive sw := by intro p; simp [sw]
    have e (p) : R s (sw p) = R (insert i s) p := by
      funext j
      by_cases hji : j = i
      · simp [R, sw, hji, hi]
      · simp [R, sw, piecewise, hji]
    let D (p) := F p.1 (R (insert i s) p) - F p.1 (R s p)
    have hd (p) : D p + D (sw p) ≤ 2*c := by
      unfold D
      rw [e p, ← e (sw p), inv,
        ← neg_sub (F (sw p).1 _) _, ← sub_eq_add_neg]
      refine h i _ _ _ _ (fun j hj => ?_) (fun j hj => ?_)
      · simp [sw, hj]
      · simp [R, piecewise, hj]
    have g := expect_le univ_nonempty (fun p _ => hd p)
    rw [expect_add_distrib,
      Fintype.expect_equiv inv.toPerm (fun p => D (sw p)) D (fun _ => rfl)] at g
    unfold D at g
    rw [expect_sub_distrib, ← two_mul, mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)] at g
    exact g

end Decouple

variable {L : Type*} [RankLat L]

private theorem column (r : ℕ) {f g : ℕ → L}
    (h : ∀ i, f i ≤ g (i+1)) {a b : L} (hab : a ≤ b) :
    (∑ i ∈ range r, (gap (f i) a - gap (f i) b)) -
      (∑ i ∈ range r, (gap (g i) a - gap (g i) b)) ≤ len b - len a := by
  have e (x : L) : gap x a - gap x b = gap (x ⊓ b) a := by
    rw [gap_eq, gap_eq, gap_eq, inf_assoc, inf_eq_right.mpr hab]
    ring
  simp only [e]
  rw [← sum_sub_distrib]
  let F (i) := gap (g i ⊓ b) a
  calc
    _ ≤ ∑ i ∈ range r, (F (i+1) - F i) := sum_le_sum fun i _ =>
      sub_le_sub (gap_mono_left (inf_le_inf (h i) le_rfl) a) le_rfl
    _ ≤ _ := by
      rw [sum_range_sub]
      exact (sub_le_self _ (gap_nonneg ..)).trans
        ((gap_mono_left inf_le_right a).trans_eq (gap_of_ge hab))

private def pair (r : ℕ) (f g : ℕ → L) : ℝ :=
  ∑ j ∈ range r, ∑ i ∈ range r, gap (f i) (g j)

private theorem mixed (r : ℕ) {f f' g g' : ℕ → L}
    (hf : ∀ i, f i ≤ f' (i+1)) (hf' : ∀ i, f' i ≤ f (i+1))
    (hg : ∀ i, g i ≤ g' (i+1)) (hg' : ∀ i, g' i ≤ g (i+1))
    (mg : Monotone g) (mg' : Monotone g') :
    (pair r f g' - pair r f g) - (pair r f' g' - pair r f' g) ≤ 2 * total L := by
  let G (j) := len (g j) + len (g' j)
  have tele : ∑ j ∈ range r, (G (j+1) - G j) ≤ 2 * total L := by
    rw [sum_range_sub, two_mul]
    exact (sub_le_self _ (add_nonneg (len_nonneg _) (len_nonneg _))).trans
      (add_le_add (len_le_total _) (len_le_total _))
  unfold pair
  rw [← sum_sub_distrib, ← sum_sub_distrib (s := range r)
      (f := fun j => ∑ i ∈ range r, gap (f' i) (g' j)), ← sum_sub_distrib]
  refine le_trans (sum_le_sum fun j _ => ?_) tele
  have h1 := column r hf (le_sup_right (a := g j) (b := g' j))
  have h2 := column r hf' (le_sup_left (a := g j) (b := g' j))
  simp only [sum_sub_distrib] at h1 h2
  cash only [h1,h2, len_mono (sup_le (mg j.le_succ) (hg' j)),
    len_mono (sup_le (hg j) (mg' j.le_succ))]

variable [Fintype ι] [DecidableEq ι] [Fintype Ω] [Nonempty Ω]

variable (F : (ι → Ω) → ℕ → L)
variable (mono : ∀ s, Monotone (F s))
variable (shift : ∀ (i : ι) s s', (∀ j, j ≠ i → s j = s' j) →
  ∀ n, F s n ≤ F s' (n+1))

include mono shift

/-- Compare a value to that of an independent copy at a later point.
The inverse-square decay is what permits a sublinear mesh. -/
theorem cross (n r : ℕ) :
    (r : ℝ)^2 * (𝔼 s, 𝔼 t, gap (F s n) (F t (n + 2*r))) ≤
      Fintype.card ι * total L := by
  let f (s) (i) := F s (n + i)
  let g (s) (j) := F s (n + r + j)
  have self (s) : pair r (f s) (g s) = 0 := by
    refine sum_eq_zero fun j _ => sum_eq_zero fun i hi => gap_of_le (mono s ?_)
    have := mem_range.mp hi; omega
  have hmix := decouple (fun s t => pair r (f s) (g t)) (total L)
    (fun i s s' t t' hs ht => mixed r
      (fun a => shift i s s' hs (n+a)) (fun a => shift i s' s (fun j h => (hs j h).symm) (n+a))
      (fun a => shift i t t' ht (n+r+a)) (fun a => shift i t' t (fun j h => (ht j h).symm) (n+r+a))
      (fun _ _ h => mono t (Nat.add_le_add_left h _)) (fun _ _ h => mono t' (Nat.add_le_add_left h _)))
  simp only [self, expect_const_zero, sub_zero] at hmix
  rw [mul_expect]
  refine le_trans (expect_le_expect (fun s _ => ?_)) hmix
  rw [mul_expect]
  refine expect_le_expect fun t _ => ?_
  calc
    _ = ∑ _j ∈ range r, ∑ _i ∈ range r, gap (F s n) (F t (n + 2*r)) := by
      simp [sq, mul_assoc]
    _ ≤ _ := by
      refine sum_le_sum fun j hj => sum_le_sum fun i _ =>
        gap_mono (mono s (Nat.le_add_right n i)) (mono t ?_)
      have := mem_range.mp hj; omega

/-- A stable block and a deterministic cut approximating it. -/
theorem stable {k r : ℕ} (hk : 0 < k) (hr : 0 < r) :
    ∃ n, n < k * (2*r) ∧ ∃ y : L,
      (𝔼 s, gap y (F s n)) + (𝔼 s, gap (F s (n+1)) y) ≤
        2 * (Fintype.card ι * total L / r^2 + total L / k) := by
  let v (i) := 𝔼 s, len (F s i)
  have hav : (𝔼 i : Fin k, (v ((i.val+1)*(2*r)) - v (i.val*(2*r)))) ≤ total L / k := by
    rw [le_div_iff₀' (by positivity), expect_delta k (fun i => v (i*(2*r)))]
    exact (sub_le_self _ (expect_nonneg (fun _ _ => len_nonneg _))).trans
      (expect_le univ_nonempty (fun _ _ => len_le_total _))
  let : NeZero k := ⟨hk.ne'⟩
  obtain ⟨i,_,hi⟩ := exists_le_of_expect_le univ_nonempty hav
  rw [Nat.succ_mul] at hi
  let n := i.val * (2*r)
  refine ⟨n, Nat.mul_lt_mul_of_pos_right i.isLt (by positivity), ?_⟩
  have rev : (𝔼 t, 𝔼 s, gap (F s (n + 2*r)) (F t n)) ≤
      Fintype.card ι * total L / r^2 + total L / k := by
    have hc := (le_div_iff₀' (by positivity : (0:ℝ) < (r : ℝ)^2)).mpr
      (cross F mono shift n r)
    refine le_trans ?_ (add_le_add hc hi)
    have he := expect_congr (s := univ) rfl fun t _ => expect_congr (s := univ) rfl
      fun s _ => gap_sub_rev (F s (n + 2*r)) (F t n)
    simp only [expect_sub_distrib, expect_const univ_nonempty] at he
    rw [← sub_le_iff_le_add', he]
  have ex : (𝔼 t, ((𝔼 s, gap (F t n) (F s n)) + (𝔼 s, gap (F s (n+1)) (F t n)))) ≤
      2 * (Fintype.card ι * total L / r^2 + total L / k) := by
    rw [expect_add_distrib, expect_comm, two_mul]
    refine le_trans (add_le_add ?_ ?_) (add_le_add rev rev)
    all_goals
      exact expect_le_expect fun _ _ => expect_le_expect fun s _ =>
        gap_mono_left (mono s (by omega)) _
  obtain ⟨t,_,ht⟩ := exists_le_of_expect_le univ_nonempty ex
  exact ⟨_, ht⟩

end Concentration

open Finset
open scoped BigOperators

variable {ι T : Type} [AddCommGroup T] {w : ι → ℝ} {m : ℕ+}
  {C : Stage} [C.Full] {V : C.Obj}

@[expose] section
namespace Samples

open Classical in
/-- Omit any tests sampled at the given site. -/
def aside {L : Type*} [CompleteLattice L] (F : ι → L)
    (s : Samples w T m) (b : T) (t : T) : L :=
  if t = b then ⊤ else s.tests F t

end Samples

namespace Wing

variable (W : Wing T V) (F : ι → V.Cut)

def vent (H : ℤ × T) (s : Samples w T m) (b : T) : V.Cut :=
  (W.row H).image (s.aside F b) b

variable [Sites T]

/-- Even changing one sample, aside-at-b image controls evaluation. -/
theorem vent_change (b : T) {H K : ℤ × T} (h : H.1 + 3 ≤ K.1)
    (s : Samples w T m) {U : T → V.Cut} (j : Labels w m)
    (hu : ∀ i, i ≠ j → (s i : T) ≠ b → U (s i) ≤ F i.1) :
    (W.row H).image U b ≤ W.vent F K s b := by
  classical
  let I := ({(s j : T)} : Finset T).erase b
  have hc : (I.card : ℤ) ≤ 1 := by
    exact_mod_cast (card_le_card (erase_subset _ _)).trans_eq (card_singleton _)
  unfold vent
  refine W.image_le_except I (by omega) ?_ b (notMem_erase _ _)
  intro x hx
  unfold Samples.aside
  split
  · exact le_top
  · next hb =>
      rw [Samples.le_tests]
      rintro i rfl
      refine hu i ?_ hb
      rintro rfl
      exact hx (mem_erase.mpr ⟨hb, mem_singleton_self _⟩)

/-- Translation sandwich. -/
private theorem vent_shift {H K : ℤ × T} (h : H.1 + 2 ≤ K.1)
    (a b : T) (s t : Samples w T m)
    (he : ∀ i, (s i : T) = (t i : T) + (a-b)) :
    W.vent F H s a ≤ W.vent F K t b := by
  classical
  have comp : ∀ x, s.aside F a (x + (a-b)) ≤ t.aside F b x := by
    intro x
    have iff' : x + (a-b) = a ↔ x = b := by rw [← eq_sub_iff_add_eq, sub_sub_cancel]
    unfold Samples.aside
    rw [iff']
    split
    · exact le_rfl
    · rw [Samples.le_tests]
      rintro i rfl
      rw [← he]
      exact s.tests_le F i
  simpa only [vent, add_sub_cancel] using (W.image_le_shift (a-b) h comp b)

variable [Fintype ι] [DecidableEq ι]
open EllipticRank.Inv.Palette

private theorem vent_loss (b : grid T m) (H : ℤ × T) (Y : V.Cut) :
    (𝔼 s : Samples w T m, gap Y ((W.row H).image (s.tests F) b)) ≤
      (𝔼 s : Samples w T m, gap Y (W.vent F H s b)) +
      Fintype.card (Labels w m) * (total V.Cut / (m : ℕ)^8) := by
  classical
  let loss (x : grid T m) := if x = b then total V.Cut else 0
  have loss0 (x) : 0 ≤ loss x := by unfold loss; split; exact total_nonneg _; exact le_rfl
  have cost : (𝔼 s : Samples w T m, ∑ j, loss (s j)) =
      Fintype.card (Labels w m) * (total V.Cut / (m : ℕ)^8) := by
    rw [expect_sum_comm]
    simp only [expect_coord (X := fun _ : Labels w m => grid T m) _ loss]
    rw [sum_const, card_univ, nsmul_eq_mul, Fintype.expect_eq_sum_div_card]
    simp [loss, card_grid]
  rw [← cost, ← expect_add_distrib]
  refine expect_le_expect fun s _ => ?_
  by_cases e : ∃ j, s j = b
  · obtain ⟨j,hj⟩ := e
    rw [gap_eq]
    refine (sub_le_self _ (len_nonneg _)).trans (LE.le.trans (len_le_total Y) ?_)
    refine le_add_of_nonneg_of_le (gap_nonneg ..) ?_
    refine le_trans ?_ (single_le_sum (f := fun i => loss (s i))
      (fun i _ => loss0 _) (mem_univ j))
    simp [loss,hj]
  · have he : s.aside F b = s.tests F := by
      funext x
      unfold Samples.aside
      split
      · next h =>
          rw [h]
          exact top_unique ((s.le_tests _ _ _).mpr fun i hi =>
            (e ⟨i,Subtype.ext hi⟩).elim) |>.symm
      · rfl
    rw [vent,he]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => loss0 _)

/-- Envelope: one extra mesh margin, omitting any tests at b. -/
def env (H : ℤ × T) (s : Samples w T m) (b : T) : V.Cut :=
  W.vent F (H + (3,0)) s b

omit [Fintype ι] [DecidableEq ι] in
theorem image_le_env (H : ℤ × T) (s : Samples w T m) (b : T) :
    (W.row H).image (s.tests F) b ≤ W.env F H s b := by
  unfold env vent
  refine (W.image_le (K := H + (3,0)) (by simp) _ _).trans ?_
  refine (W.row _).image_mono (fun x => ?_) b
  unfold Samples.aside
  split <;> simp

structure Stable (w : ι → ℝ) (m : ℕ+) (H : ℤ × T) (Y : V.Cut) (err : ℝ) : Prop where
  below (b : grid T m) :
    (𝔼 s : Samples w T m, gap Y ((W.row H).image (s.tests F) b)) ≤ err
  above (b : grid T m) :
    (𝔼 s : Samples w T m, gap (W.env F H s b) Y) ≤ err

theorem stable_window (d : ℤ) {k r : ℕ} (hk : 0 < k) (hr : 0 < r) :
    ∃ (H : ℤ × T) (Y : V.Cut),
      d ≤ H.1 ∧ H.1 ≤ d + 16*k*r ∧ W.Stable F w m H Y
        (2 * (Fintype.card (Labels w m) * total V.Cut / r^2 + total V.Cut / k) +
          Fintype.card (Labels w m) * (total V.Cut / (m : ℕ)^8)) := by
  let K (n : ℕ) : ℤ × T := (d + 8*n, 0)
  let f (s : Samples w T m) (n : ℕ) := W.vent F (K n) s 0
  have mono s : Monotone (f s) := monotone_nat_of_le_succ fun n =>
    W.image_le (H := K n) (K := K (n+1)) (by simp [K]; omega) _ _
  have shift (j) (s t) (h : ∀ i, i ≠ j → s i = t i) (n) : f s n ≤ f t (n+1) := by
    refine W.vent_change F (H := K n) (U := s.aside F 0) _ (by simp [K]; omega) t j ?_
    intro i hi h0
    unfold Samples.aside
    rw [ite_eq_right h0, ← h i hi]
    exact s.tests_le F i
  obtain ⟨n,hn,Y,hY⟩ := Concentration.stable f mono shift hk hr
  let H := K n + ((2,0) : ℤ × T)
  let e (b : grid T m) : Equiv.Perm (Samples w T m) :=
    Equiv.subRight (fun _ => b)
  have eq (b : grid T m) (s : Samples w T m) i :
      (e b s i : T) = (s i : T) - (b : T) := rfl
  refine ⟨H, Y, by simp [H,K]; omega, ?_, ?_, ?_⟩
  · simp [H,K]
    have hn' : (n : ℤ) + 1 ≤ (k : ℤ) * (2*r) := by exact_mod_cast hn
    linarith only [hn']
  · intro b
    refine (W.vent_loss F b H Y).trans (add_le_add (le_trans ?_ hY) le_rfl)
    refine le_add_of_le_of_nonneg ?_ (expect_nonneg (fun _ _ => gap_nonneg ..))
    calc
      _ ≤ 𝔼 s, gap Y (f (e b s) n) :=
        expect_le_expect fun s _ => gap_anti_right Y
          (W.vent_shift F (H := K n) (K := H) le_rfl _ _ _ _ (fun i => by simp [eq, sub_eq_add_neg]))
      _ = _ := Fintype.expect_equiv (e b) _ _ (fun _ => rfl)
  · intro b
    have h0 := total_nonneg V.Cut
    refine le_add_of_le_of_nonneg (le_trans ?_ hY) (by positivity)
    refine le_add_of_nonneg_of_le (expect_nonneg (fun _ _ => gap_nonneg ..)) ?_
    calc
      _ ≤ 𝔼 s, gap (f (e b s) (n+1)) Y :=
        expect_le_expect fun s _ => gap_mono_left
          (W.vent_shift F (H := H+(3,0)) (K := K (n+1)) (by simp [H,K]; omega)
            _ _ _ _ (fun i => by simp [eq])) _
      _ = _ := Fintype.expect_equiv (e b) _ _ (fun _ => rfl)

theorem stable_sequence (W : ℕ+ → Wing T V) (F : ι → V.Cut) (w : ι → ℝ)
    (d : ℕ+ → ℤ) (t : ℝ) (high : Bool)
    (hd : Tendsto (fun m => (d m : ℝ) / (m : ℕ)^2) deep (𝓝 (-t))) :
    ∃ (H : ℕ+ → ℤ × T) (Y : ℕ+ → V.Cut) (err : ℕ+ → ℝ),
      (∀ m, (W m).Stable F w m (H m) (Y m) (err m)) ∧
      Tendsto err deep (𝓝 0) ∧
      Tendsto (fun m => ((H m).1 : ℝ) / (m : ℕ)^2) deep (𝓝 (-t)) ∧
      ∀ m, if high then d m + 2 ≤ (H m).1 else (H m).1 + 2 ≤ d m := by
  let k (m : ℕ+) := (m : ℕ).sqrt.sqrt
  let r (m : ℕ+) := (m : ℕ) * k m
  have kp m : 0 < k m := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr m.prop)
  have rp m : 0 < r m := Nat.mul_pos m.prop (kp m)
  let width (m) : ℤ := 16 * (k m : ℤ) * r m + 2
  let d' (m) := if high then d m + 2 else d m - width m
  choose H Y hlo hhi hs using
    fun m => (W m).stable_window (w := w) (m := m) F (d' m) (kp m) (rp m)
  have kt : Tendsto (fun m => (k m : ℝ)) deep atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 fun n => by
      simp only [k, Nat.le_sqrt']
      exact deep.tendsto_nat.eventually (eventually_ge_atTop _))
  have kt' : Tendsto (fun m => (k m : ℝ)^2) deep atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp kt
  refine ⟨H, Y, _, hs, ?_, ?_, ?_⟩
  · have mt : Tendsto (fun m : ℕ+ => ((m : ℕ) : ℝ)^6) deep atTop :=
      (tendsto_pow_atTop (by decide : 6 ≠ 0)).comp deep.tendsto_real
    have c := (tendsto_card_labels w).mul_const (total V.Cut)
    have g := (((c.div_atTop kt').add
      ((tendsto_const_nhds (x := total V.Cut)).div_atTop kt)).const_mul 2).add (c.div_atTop mt)
    simp only [add_zero, mul_zero] at g
    refine g.congr fun m => ?_
    simp only [r, Nat.cast_mul, div_eq_mul_inv, ← inv_pow, mul_inv_rev]
    ring
  · apply hd.congr_dist
    refine squeeze_zero_norm' (a := fun m => (18 : ℝ) / (k m : ℝ)^2) ?_
      (tendsto_const_nhds.div_atTop kt')
    filter_upwards with m
    have hm : (k m ^ 2)^2 ≤ (m : ℕ) := Nat.le_sqrt'.mp (Nat.sqrt_le' _)
    have g : |(H m).1 - d m| ≤ width m := by
      specialize hlo m
      specialize hhi m
      have g : 0 ≤ 16 * (k m : ℤ) * r m := by positivity
      unfold d' at hlo hhi
      unfold width at hlo hhi ⊢
      rw [abs_le]
      cases high <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlo hhi <;> omega
    rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg, dist_comm,
      Real.dist_eq, ← sub_div, abs_div, abs_sq]
    have g' : |((H m).1 : ℝ) - d m| ≤ width m := by exact_mod_cast g
    refine le_trans (div_le_div_of_nonneg_right g' (sq_nonneg _)) ?_
    rw [div_le_div_iff₀ (by positivity) (by have := kp m; positivity)]
    simp [width, r]
    have hm' : k m ^ 2 ≤ (m : ℕ)^2 :=
      ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hm).trans
        (Nat.le_self_pow (by decide : 2 ≠ 0) _)
    cash only [hm, hm']
  · intro m
    split
    · next h => simpa [d',h] using hlo m
    · next h =>
        specialize hhi m
        rw [show d' m = d m - width m from ite_eq_right h] at hhi
        unfold width at hhi
        omega

end Wing
end
end OAI.NumberTheory.BSD.C11.D
