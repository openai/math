module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Regular
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TimeCell.Cell


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile

open Set
open scoped Classical

variable {F : Level} {p q : Profile} {δ : ℝ}

private lemma advance (hp : p.Regular F) (hq : q.Regular F) (pq : p ≤ q)
    (g : F.G) {a b : ℝ} (hab : a < b) :
    ∃ r : Profile, r.Regular F ∧ p ≤ r ∧ r ≤ q ∧
      ∀ x, r x = if x.t ∈ Ioo a b ∧ F.res x.g = g then q x else p x := by
  obtain ⟨M,hM⟩ := q.bounded
  let c : TimeCell := ⟨F,g,a,b,hab⟩
  have hc : (c.cutProfile .open).Regular F := by
    refine ⟨⟨⟨c.cutProfile_nonneg _, c.compact_cutProfile _⟩, ?_⟩, c.bv_cutProfile _, c.atLevel_cutProfile _⟩
    change LowerSemicontinuous ((c.window .open).indicator 1)
    rw [c.window_open]
    exact isOpen_interior.lowerSemicontinuous_indicator zero_le_one
  refine ⟨_, hp.sup (hq.inf (hc.smul ((abs_nonneg _).trans (hM 1)))),
    le_sup_left, sup_le pq inf_le_left,fun x => ?_⟩
  rw [sup_apply, inf_apply, smul_apply, c.cutProfile_apply]
  split
  next h =>
    rw [indicator_of_mem (show x ∈ c.window .open from h), Pi.one_apply, mul_one]
    rw [min_eq_left ((le_abs_self _).trans (hM x)), max_eq_right (pq x)]
  next h =>
    rw [indicator_of_notMem (show x ∉ c.window .open from h), mul_zero]
    exact sup_eq_left.mpr (le_trans inf_le_right (hp.nonneg x))

/-- Induction principle: to prove a transitive relation on regular profiles,
it suffices to prove it for successive pairs whose increment is thin
about a single label at a given precision. -/
public theorem bisect (hδ : 0 < δ) (P : Profile → Profile → Prop)
    (trans : ∀ {p r q}, Regular F p → Regular F r → Regular F q →
      p ≤ r → r ≤ q → P p r → P r q → P p q)
    (leaf : ∀ {p q}, Regular F p → Regular F q → p ≤ q →
      ∀ y, (q-p).Within F y δ → P p q)
    (hp : p.Regular F) (hq : q.Regular F) (pq : p ≤ q) : P p q := by
  have single (n : ℕ) {c : ℝ} (hc : 0 < c) (hn : c ≤ δ * 2^n)
      {p q} (hp : Regular F p) (hq : Regular F q) (pq : p ≤ q)
      (y : TimeAxis) (ht : ∀ x, q x - p x ≤ c)
      (band : ∀ x, p x ≠ q x → |x.t - y.t| ≤ c ∧ F.res x.g = F.res y.g) : P p q := by
    induction n generalizing c p q y with
    | zero =>
      simp only [pow_zero, mul_one] at hn
      exact leaf hp hq pq y ⟨fun x => (ht x).trans hn,
        fun x h => (band x (Ne.symm (sub_ne_zero.mp h))).1.trans hn,
        fun x h => (band x (Ne.symm (sub_ne_zero.mp h))).2⟩
    | succ n ih =>
      -- Halve depth on each time half
      have depth {p q} (hp : Regular F p) (hq : Regular F q) (pq : p ≤ q)
          (y : TimeAxis) (ht : ∀ x, q x - p x ≤ c)
          (band : ∀ x, p x ≠ q x → |x.t - y.t| ≤ c/2 ∧ F.res x.g = F.res y.g) : P p q := by
        let r := (1/2:ℝ) • (p+q)
        have rv (x) : r x = 1/2 * (p x + q x) := rfl
        have hr : Regular F r := (hp.add hq).smul (by norm_num)
        have l : p ≤ r := fun x => by rw [rv]; linarith only [pq x]
        have h : r ≤ q := fun x => by rw [rv]; linarith only [pq x]
        rw [pow_succ] at hn
        have t : c/2 ≤ δ * 2^n := by linarith only [hn]
        refine trans hp hr hq l h
          (ih (half_pos hc) t hp hr l y (fun x => by rw [rv]; linarith only [ht x])
            (fun x hx => band x ((lt_of_le_of_ne (l x) hx).trans_le (h x)).ne))
          (ih (half_pos hc) t hr hq h y (fun x => by rw [rv]; linarith only [ht x])
            (fun x hx => band x ((l x).trans_lt (lt_of_le_of_ne (h x) hx)).ne))
      obtain ⟨r,hr,l,h,v⟩ := advance hp hq pq (F.res y.g)
        (show y.t - (c + 1) < y.t by linarith only [hc])
      refine trans hp hr hq l h ?_ ?_
      · refine depth hp hr l ⟨y.t - c/2,y.g⟩
          (fun x => (sub_le_sub (h x) le_rfl).trans (ht x)) ?_
        intro x hx
        rw [v] at hx
        split at hx
        next m =>
          obtain ⟨rad,col⟩ := band x hx
          exact ⟨show |x.t - (y.t-c/2)| ≤ c/2 by
            rw [abs_le] at rad ⊢; constructor <;> linarith only [rad,m.1.2], col⟩
        exact (hx rfl).elim
      · refine depth hr hq h ⟨y.t + c/2,y.g⟩
          (fun x => (sub_le_sub le_rfl (l x)).trans (ht x)) ?_
        intro x hx
        rw [v] at hx
        split at hx
        · exact (hx rfl).elim
        next m =>
          obtain ⟨rad,col⟩ := band x hx
          rw [abs_le] at rad
          have ge : y.t ≤ x.t :=
            le_of_not_gt fun lt => m ⟨⟨by linarith only [rad],lt⟩,col⟩
          exact ⟨show |x.t - (y.t+c/2)| ≤ c/2 by
            rw [abs_le]; constructor <;> linarith only [rad,ge], col⟩
  -- Separate the increment by colour
  obtain ⟨M,hM⟩ := q.bounded
  obtain ⟨B,hB⟩ := hq.compact
  obtain ⟨c,ch⟩ := exists_gt (max (max M B) 0)
  rw [max_lt_iff, max_lt_iff] at ch
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (c / δ) (one_lt_two (α := ℝ))
  rw [div_lt_iff₀' hδ] at hn
  have gap {p} (hp : Regular F p) (x) : q x - p x ≤ c :=
    (sub_le_self _ (hp.nonneg x)).trans (((le_abs_self _).trans (hM x)).trans ch.1.1.le)
  suffices ∀ (s : Finset F.G) {p}, Regular F p → p ≤ q →
      (∀ x, p x ≠ q x → F.res x.g ∈ s) → P p q from
    this Finset.univ hp pq fun _ _ => Finset.mem_univ _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro p hp pq m
    exact single n ch.2 hn.le hp hq pq 1 (gap hp) fun x hx =>
      (Finset.notMem_empty _ (m x hx)).elim
  | @insert g s _ ih =>
    intro p hp pq m
    obtain ⟨r,hr,l,h,v⟩ := advance hp hq pq g (show -c < c by linarith only [ch.2])
    obtain ⟨u,hu⟩ := F.surjective_res g
    refine trans hp hr hq l h (single n ch.2 hn.le hp hr l ⟨0,u⟩
      (fun x => (sub_le_sub (h x) le_rfl).trans (gap hp x)) ?_) (ih hr h ?_)
    · intro x hx
      rw [v] at hx
      split at hx
      next m' =>
        exact ⟨by change |x.t - 0| ≤ c; rw [sub_zero]; exact (abs_lt.mpr m'.1).le,
          m'.2.trans hu.symm⟩
      exact (hx rfl).elim
    · intro x hx
      rw [v] at hx
      split at hx
      · exact (hx rfl).elim
      next m' =>
        have lt : (0:ℝ) < q x := (hp.nonneg x).trans_lt (lt_of_le_of_ne (pq x) hx)
        have rad := abs_lt.mp ((hB x lt.ne').trans_lt ch.1.2)
        exact (Finset.mem_insert.mp (m x hx)).resolve_left fun e => m' ⟨rad,e⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile
