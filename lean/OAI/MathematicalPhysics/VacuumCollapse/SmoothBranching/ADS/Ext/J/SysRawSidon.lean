module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysZed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysCombinatorics

/-!
# Separating short sums in a tabular type

To retain multiset labels through nonlinear operations one can use one spectral
variable, tagging each input atom with its own frequency. We need moderate
frequencies and no collisions at any bounded standard order. Thus choose a
Sidon system already on representatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

open ZoomCalc Ultra

variable {R : Type}

private theorem palette (t : Finset R) (d : ℕ) :
    ∃ p : Finset (Multiset R), p.card ≤ (t.card + 1) ^ d ∧
      ∀ m : Multiset R, m.card ≤ d → (∀ a ∈ m, a ∈ t) → m ∈ p := by
  classical
  induction d with
  | zero => exact ⟨{0}, by simp, by simp⟩
  | succ d ih =>
    obtain ⟨p, hp, h⟩ := ih
    refine ⟨insert 0 ((t ×ˢ p).image fun z => z.1 ::ₘ z.2), ?_, ?_⟩
    · refine (Finset.card_insert_le ..).trans ((Nat.add_le_add_right Finset.card_image_le _).trans ?_)
      rw [pow_succ', add_mul, one_mul, Finset.card_product]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hp) (Nat.one_le_pow _ _ (by omega))
    · intro m
      induction m using Multiset.induction_on with
      | empty => exact fun _ _ => Finset.mem_insert_self ..
      | cons a m _ =>
        intro hc ht
        refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(a, m), ?_, rfl⟩)
        simp only [Multiset.card_cons, Nat.add_le_add_iff_right] at hc
        exact Finset.mem_product.mpr
          ⟨ht a (by simp), h m hc fun b hb => ht b (Multiset.mem_cons_of_mem hb)⟩

private theorem adjust [DecidableEq R] (f : R → ℤ) (a : R) (i : ℤ) (m : Multiset R) :
    (m.map (Function.update f a i)).sum = (m.map f).sum + m.count a * (i - f a) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons b m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    by_cases e : b = a
    · rw [e, Function.update_self, ite_eq_left rfl, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      omega
    · rw [Function.update_of_ne e, ite_eq_right (Ne.symm e), add_zero, add_assoc]

private theorem sidonCore [DecidableEq R] (p : Finset (Multiset R)) (t : Finset R) :
    ∃ f : R → ℤ, (∀ a, 1 ≤ f a ∧ f a ≤ p.card * p.card + 1) ∧
      ∀ m ∈ p, ∀ n ∈ p, (m.map f).sum = (n.map f).sum → ∀ b ∈ t, m.count b = n.count b := by
  induction t using Finset.induction_on with
  | empty =>
    have : (0 : ℤ) ≤ p.card * p.card := by positivity
    exact ⟨fun _ => 1, fun _ => ⟨le_rfl, le_add_of_nonneg_left this⟩, by simp⟩
  | @insert a t _ ih =>
    obtain ⟨f, hf, h⟩ := ih
    let fee (q : Multiset R × Multiset R) : ℤ :=
      ((q.2.map f).sum - (q.1.map f).sum) / ((q.1.count a : ℤ) - (q.2.count a : ℤ)) + f a
    have small : ¬ Finset.Icc 1 ((p.card : ℤ) * p.card + 1) ⊆ (p ×ˢ p).image fee := by
      intro e
      have l := (Finset.card_le_card e).trans Finset.card_image_le
      rw [Int.card_Icc, Finset.card_product, ← Nat.cast_mul] at l
      omega
    obtain ⟨i, hi, hi'⟩ := Finset.not_subset.mp small
    refine ⟨Function.update f a i, ?_, ?_⟩
    · intro b
      by_cases e : b = a
      · simpa [e] using Finset.mem_Icc.mp hi
      · rw [Function.update_of_ne e]
        exact hf _
    · intro m hm n hn eq b hb
      rw [adjust, adjust] at eq
      have e : m.count a = n.count a := by
        by_contra ne
        apply hi'
        refine Finset.mem_image.mpr ⟨(m, n), Finset.mem_product.mpr ⟨hm, hn⟩, ?_⟩
        dsimp only [fee]
        have : (n.map f).sum - (m.map f).sum =
            ((m.count a : ℤ) - n.count a) * (i - f a) := by rw [sub_mul]; omega
        rw [this, Int.mul_ediv_cancel_left _ (by omega), sub_add_cancel]
      rw [e] at eq
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact e
      · exact h m hm n hn (add_right_cancel eq) b hb

private theorem sidonFin (t : Finset R) (d : ℕ) :
    ∃ f : R → ℤ, (∀ a, 1 ≤ f a ∧ f a ≤ (t.card + 1 : ℤ) ^ (d + d) + 1) ∧
      ∀ m n : Multiset R, m.card ≤ d → (∀ a ∈ m, a ∈ t) → n.card ≤ d → (∀ a ∈ n, a ∈ t) →
        (m.map f).sum = (n.map f).sum → m = n := by
  classical
  obtain ⟨p, hp, h⟩ := palette t d
  obtain ⟨f, hf, sep⟩ := sidonCore p t
  refine ⟨f, fun a => ⟨(hf a).1, (hf a).2.trans ?_⟩, ?_⟩
  · rw [pow_add]
    exact add_le_add_left (by exact_mod_cast Nat.mul_le_mul hp hp) _
  · intro m n hm mt hn nt e
    ext b
    by_cases hb : b ∈ t
    · exact sep _ (h m hm mt) _ (h n hn nt) e b hb
    rw [Multiset.count_eq_zero.mpr (mt b |>.mt hb), Multiset.count_eq_zero.mpr (nt b |>.mt hb)]

/-- Choose all frequency tags simultaneously; no collisions in short sums.
The bound matters e.g. to lift a frequency expansion uniformly. -/
public theorem exists_sidon [Zoom] (A : Type) {R : Type} [Reps A R] [Tabular A] (d : ℕ) :
    ∃ f : A → Zed, Lifts f ∧
      (∀ a, 1 ≤ (f a : K) ∧ (f a : K) ≤ (tabCard A + 1) ^ (d + d) + 1) ∧
      ∀ m n : Multiset A, m.card ≤ d → n.card ≤ d →
        (m.map f).sum = (n.map f).sum → m = n := by
  choose tag small sep using fun t : Finset R => sidonFin t d
  let t : Hy (Finset R) := tableZ A
  let u : Hy (R → ℤ) := tag t
  have top : Reads ((tabCard A + 1) ^ (d + d) + 1)
      (((t.card : ℝ) + 1) ^ (d + d) + 1) :=
    (((reads_tabCard A).add .one).pow _).add .one
  have lo (x : Hy R) : Ev (1 ≤ (u x : ℝ)) :=
    .of_forall (by intro; exact_mod_cast (small t x).1)
  have hi (x : Hy R) : Ev ((u x : ℝ) ≤ ((t.card : ℝ) + 1) ^ (d + d) + 1) :=
    .of_forall (by intro; exact_mod_cast (small t x).2)
  have ex (a : A) : ∃ y : Zed, ∀ {x : Hy R}, Reads a x → Reads y (u x) := by
    obtain ⟨x, h⟩ := exists_reads a
    have b : Moderate ↑(u x) :=
      top.moderate.of_bound (.of_abs_le (((lo x).and (hi x)).mono fun hx => by
        rw [abs_of_pos (zero_lt_one.trans_le hx.1)]
        exact hx.2.trans (le_abs_self _)))
    let y : Zed := ⟨K.of ↑(u x), ⟨u x, b.reads⟩⟩
    have s : Reads y (u x) := b.reads
    exact ⟨y, fun hx => s.congr ((h.ev_eq hx).mono (congrArg _))⟩
  choose f h using ex
  refine ⟨f, ⟨u, fun a _ _ => h a⟩, ?_, ?_⟩
  · intro a
    obtain ⟨x, hx⟩ := exists_reads a
    have ha := Zed.reads.mp (h a hx)
    exact ⟨Reads.one.le ha (lo x), ha.le top (hi x)⟩
  · intro m n hm hn e
    obtain ⟨x, hx⟩ := exists_reads m
    obtain ⟨y, hy⟩ := exists_reads n
    have ok (s : Multiset A) (hs : s.card ≤ d) (v : Hy (Multiset R)) (hv : Reads s v) :
        Ev (v.card ≤ d ∧ ∀ a ∈ v, a ∈ t) :=
      (hv.ms_card.ev_standard.mono (fun he => by rwa [he])).and
        (ev_forall.mpr fun _ => ev_imp.mpr fun z =>
         let ⟨_, _, ha⟩ := hv.of_mem_ms z
         ha.mem_tableZ)
    have X := hx.ms_sum (f := f) (g := u) (fun a _ _ => h a)
    have Y := hy.ms_sum (f := f) (g := u) (fun a _ _ => h a)
    have q := (X.eq_iff Y).mp e
    exact hx.eq hy ((((ok m hm x hx).and (ok n hn y hy)).and q).mono
      fun ⟨⟨⟨c, g⟩, ⟨l, k⟩⟩, p⟩ => sep t x y c g l k p)

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
