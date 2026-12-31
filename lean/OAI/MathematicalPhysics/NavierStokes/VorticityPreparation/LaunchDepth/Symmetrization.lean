module

public import OAI.Analysis.AsymptoticField.Hyperfinite.ScheduleSignatures
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Action.Filtered
import Mathlib.Algebra.Group.ForwardDiff


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.LaunchDepth

open Analysis.AsymptoticField

public structure SchemeReady [Scale] (s : Excursion.HScheme) : Prop where
  pos : 0 < s.n
  big : s.q.Big
  count : s.count.Small

public theorem SchemeReady.n_small [Scale]
    {s : Excursion.HScheme} (r : SchemeReady s) : s.n.Small := by
  have p := r.big.pos
  exact r.count.mono (by transfer j [p]; exact Scheme.n_le_count p)

end VorticityPreparation.LaunchDepth

namespace VorticityPreparation.LaunchDepth.Symmetrization

open Analysis.AsymptoticField Asymptotic.Hyper Action Lens

variable {α X I : Type}

/-!
## Syntax

Decompose a scheme word into

* `row`: the opening recursion on a single pair of words;
* `cycle`: combines rows in the `around` order, using closed rows.
-/

namespace Raw

def row (x y : Excursion.Word α) (k p : ℕ) (o : Bool) : Excursion.Word α :=
  (Excursion.Scheme.downs k p o).flatMap fun (t : ℕ) => x.signed t ++ y

def rowFn (s : Excursion.Scheme) (f g : ℕ → Excursion.Word α) (o : Bool) (a : ℕ) : Excursion.Word α :=
  row (f a) (g a) s.q 0 o

def cycle (s : Excursion.Scheme) (f g : ℕ → Excursion.Word α) (k r : ℕ) : Excursion.Word α :=
  (Excursion.Scheme.around s.n k r).flatMap (rowFn s f g false)

variable (s : Excursion.Scheme) (f g : ℕ → Excursion.Word α)

theorem block (o a) :
    (s.block o a).flatMap (fun t => t.word f g) = rowFn s f g o a := by
  simp [Excursion.Scheme.block, List.flatMap_map, rowFn, row, Excursion.Trip.word]

theorem closed_word :
    s.word false f g = cycle s f g s.q 0 := by
  unfold Excursion.Scheme.word
  simp [Scheme.trips_false s, List.flatMap_assoc, block, cycle]

theorem opening_word (pos : 0 < s.n) :
    ∃ v, ∀ o, s.word o f g = rowFn s f g o 0 ++ v := by
  obtain ⟨L, h⟩ := Scheme.head_around pos s.q 0
  rw [Nat.zero_mod] at h
  unfold Excursion.Scheme.word Excursion.Scheme.trips
  rw [h]
  simp only [List.flatMap_append]
  exact ⟨_, fun o => congrArg₂ _ (block s f g o 0) rfl⟩

theorem around_shift (n r k a : ℕ) :
    Excursion.Scheme.around n k (r + a) =
      (Excursion.Scheme.around n k a).map (fun i => (r + i) % n) := by
  induction k generalizing a with
  | zero => simp [Excursion.Scheme.around]
  | succ k ih => simp only [Excursion.Scheme.around, add_assoc, ih, List.map_flatMap]

theorem rotate (n k r : ℕ) :
    Excursion.Scheme.around n k r = (Excursion.Scheme.around n k 0).map (fun i => (r + i) % n) :=
  around_shift n r k 0

theorem cycle_shift (pos : 0 < s.n) (k r) (f' g' : ℕ → Excursion.Word α)
    (hf : ∀ i < s.n, f' i = f ((r + i) % s.n))
    (hg : ∀ i < s.n, g' i = g ((r + i) % s.n)) :
    cycle s f' g' k 0 = cycle s f g k r := by
  unfold cycle
  rw [rotate _ _ r, List.flatMap_map]
  refine List.flatMap_congr fun i hi => ?_
  have h := Scheme.around_lt pos hi
  rw [rowFn, hf _ h, hg _ h]
  rfl

theorem cycle_mod (k a b : ℕ) (h : a % s.n = b % s.n) :
    cycle s f g k a = cycle s f g k b := by
  rw [cycle, cycle, rotate _ _ a, rotate _ _ b]
  simp only [Nat.add_mod a, Nat.add_mod b, h]

end Raw

def row (x y : Excursion.Schedule α) (k p : Hyper ℕ) (o : Bool) : Excursion.Schedule α :=
  ⌜Raw.row ↧x ↧y ↧k ↧p o⌝

def cycle (s : Excursion.HScheme) (f g : Hyper (ℕ → Excursion.Word α))
    (k r : Hyper ℕ) : Excursion.Schedule α :=
  ⌜Raw.cycle ↧s ↧f ↧g ↧k ↧r⌝

theorem row_step (x y : Excursion.Schedule α) (k p o) :
    row x y (k + 1) p o = row x y k p o ++ row x y k (p + 1) (!o) := by
  transfer j; simp [Raw.row, Scheme.downs_step]

/-!
## Cyclic averaging

Compare cycles starting at r and r+1. In each round we lift
through the next degree, since the discrepancy is a sum of
consecutive discrepancies in the previous round, telescoping to
zero.
-/

section

variable {s : Excursion.HScheme} {f g : Hyper (ℕ → Excursion.Word α)}

def bundle (s : Excursion.HScheme) (f g : Hyper (ℕ → Excursion.Word α)) (k r : Hyper ℕ) :=
  ⌜fun i => Raw.cycle ↧s ↧f ↧g ↧k (↧r + i)⌝

theorem bundle_at (k r i) : bundle s f g k r i = cycle s f g k (r + i) := by
  transfer j; rfl

theorem step (k r) :
    cycle s f g (k + 1) r = s.n.irange.bind (bundle s f g k r) := by
  transfer j
  rw [Raw.cycle, Excursion.Scheme.around, List.flatMap_assoc]
  rfl

theorem periodic (k r) :
    cycle s f g k (r + s.n) = cycle s f g k r := by
  transfer j; exact Raw.cycle_mod _ _ _ _ _ _ (by simp)

theorem cycle_top :
    s.word false f g = cycle s f g s.q 0 := by transfer j; exact Raw.closed_word ..

variable [Scale] {a : Excursion.Action α X I}

theorem fit_cycle (ready : SchemeReady s) (fits : a.Fits (s.word false f g))
    {k} (hk : k ≤ s.q) (r) :
    a.Fits (cycle s f g k r) := by
  -- Every index occurs in the final cycle.
  let L (k r : Hyper ℕ) := ⌜Excursion.Scheme.around ↧(s.n) ↧k ↧r⌝
  let F := ⌜Raw.rowFn ↧s ↧f ↧g false⌝
  have eq (k r) : cycle s f g k r = (L k r).bind F := by transfer j; rfl
  rw [cycle_top, eq] at fits
  rw [eq]
  have pos := ready.pos
  apply ScheduleFits.bind
  · refine ready.count.mono ?_
    transfer j [hk, pos]
    rw [Scheme.length_around]
    exact (Nat.pow_le_pow_right pos hk).trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _))
  · intro i hi
    apply ScheduleFits.of_bind fits
    have p := ready.big.pos
    transfer j [p, pos, hi]
    exact Scheme.mem_around_zero p (Scheme.around_lt pos hi)

theorem rotation (l : a.Laws) (ready : SchemeReady s)
    (fits : a.Fits (s.word false f g))
    (n : ℕ) {k} (lo : Hyper.std n ≤ k) (hi : k ≤ s.q) (r) :
    (Laws.full l).Cut n (cycle s f g k (r + 1)) (cycle s f g k r) := by
  induction n generalizing k r with
  | zero =>
    exact (Laws.pair l (fit_cycle ready fits hi _)
      (fit_cycle ready fits hi _)).cut_one.mono (by omega)
  | succ n ih =>
    obtain ⟨k, rfl, hk⟩ : ∃ k', k = k' + 1 ∧ Hyper.std n ≤ k' := by
      transfer j [lo]; exact ⟨(k.seq j) - 1, by omega, by omega⟩
    have hs : k ≤ s.q := (Hyper.le_hsucc k).trans hi
    have fit (u) := step (s := s) (f := f) (g := g) k u ▸ fit_cycle ready fits hi u
    have c (i) (_ : i < s.n) :
        (Laws.full l).Cut n (bundle s f g k (r + 1) i) (bundle s f g k r i) := by
      rw [bundle_at, bundle_at, show r + 1 + i = r + i + 1 by ac_rfl]
      exact ih hk hs _
    have poly := ready.n_small.poly
    rw [step, step]
    refine (cut_range (fit _) (fit _) poly c).succ (fun t => ?_)
    have ni : NearlyInternalOn (fun i => t.val n (cycle s f g k (r + i))) {i | i ≤ s.n} :=
      (t.ni n).comp (by ni_hyper) fun _ _ => fit_cycle ready fits hs _
    have e := Hyper.sum_range_sub poly ni
    rw [add_zero, periodic, sub_self] at e
    rw [diff_range (fit _) (fit _) poly c, ← e]
    exact Hyper.sum_congr poly.card_range fun i _ => by
      rw [bundle_at, bundle_at, show r + 1 + i = r + (i + 1) by ac_rfl]
      rfl

end

variable [Scale] {a : Excursion.Action α X I}

/-- Rotating both trip inputs preserves signature. -/
public theorem cyclic (l : a.Laws)
    {s : Excursion.HScheme} (ready : SchemeReady s) {f g f' g' : Hyper (ℕ → Excursion.Word α)}
    (fits : a.Fits (s.word false f g)) (r : Hyper ℕ)
    (hf : ∀ i < s.n, f' i = f (⌜(↧r + ↧i) % (↧s).n⌝))
    (hg : ∀ i < s.n, g' i = g (⌜(↧r + ↧i) % (↧s).n⌝)) :
    a.Same (s.word false f' g') (s.word false f g) := by
  have pos := ready.pos
  let u := ⌜↧r % ↧(s.n)⌝
  rw [cycle_top (f := f) (g := g),
      show s.word false f' g' = cycle s f g s.q u by
        transfer j [pos, hf, hg]
        rw [Raw.closed_word]
        exact (Raw.cycle_shift _ _ _ pos _ _ _ _ hf hg).trans
          (Raw.cycle_mod _ _ _ _ _ _ (by simp))]
  have p : u.Poly := ready.n_small.poly.mono (by transfer j [pos]; exact (Nat.mod_lt _ pos).le)
  exact Same.symm (Laws.same_chain l p (f := cycle s f g s.q) (by ni_hyper)
    (fun _ _ => fit_cycle ready fits le_rfl _)
    (fun r _ => Same.symm (Laws.same l fun n => rotation l ready fits n (ready.big n) le_rfl r)))

/-! ## Rows: budget -/

section

variable {A : Hyper α → Prop}
variable {x y : Excursion.Schedule α} {k p : Hyper ℕ}

def RowBudget (k : Hyper ℕ) : Prop := ((2 : Hyper ℕ).ipow k).Small

theorem RowBudget.mono (h : RowBudget k) {l} (le : l ≤ k) : RowBudget l :=
  Hyper.Small.mono h (by transfer j [le]; exact Nat.pow_le_pow_right (by decide) le)

theorem RowBudget.small (h : RowBudget k) : k.Small :=
  Hyper.Small.mono h (by transfer j; exact Nat.lt_two_pow_self.le)

theorem fit_row (hx : Excursion.ScheduleFits A x) (hy : Excursion.ScheduleFits A y)
    (b : RowBudget k) (hp : p.Small) (o) :
    Excursion.ScheduleFits A (row x y k p o) := by
  let L := ⌜Excursion.Scheme.downs ↧k ↧p o⌝
  let f := ⌜fun (t : ℕ) => (↧x).signed t ++ ↧y⌝
  rw [show row x y k p o = L.bind f by transfer j; rfl]
  apply ScheduleFits.bind
  · rwa [show L.length = (2 : Hyper ℕ).ipow k by transfer j; simp]
  · intro t ht
    have small : t.Small :=
      ((hp.add b.small).add Hyper.small_one).mono (by transfer j [ht]; exact Scheme.downs_bound ht)
    rw [show f t = x.signed t.up ++ y by transfer j; rfl]
    exact ScheduleFits.append (ScheduleFits.signed hx small.slow) hy

theorem budget {s : Excursion.HScheme} (r : SchemeReady s) : RowBudget s.q := by
  have p := r.pos
  exact r.count.mono (by transfer j [p]; exact Nat.le_mul_of_pos_left _ (pow_pos p _))

end

/-!
## Polynomial dependence in a finite row

For finitely many rounds we can interpolate the row as a
two-parameter action, using the plots condition. Consequently
the degree n coefficient in the signature varies polynomially
with the row parameter p (degree at most n).
-/

variable {x y : Excursion.Schedule α}

section

/-- Interpolate signatures at (u, p u) by two-variable actions. -/
structure Runner (A : Excursion.Action.Atlas a) (w : Hyper ℕ → Excursion.Schedule α) where
  fit {p : Hyper ℕ} : p.Small → a.Fits (w p)
  run : 𝓡 → 𝓡 → X → X
  plot {u v f} : Excursion.Action.Param u → Excursion.Action.Param v → A.plot f →
    A.plot (fun t => run (u t) (v t) (f t))
  agrees {p : Hyper ℕ} {u x} : p.Small → ‖u‖ < 1 → a.dom x →
    a.Agrees (run u (p.colNat * u) x) (a.sig (w p) u x)

variable {A : Excursion.Action.Atlas a} {w v : Hyper ℕ → Excursion.Schedule α}

theorem diag {p : Hyper ℕ} (hp : p.Small) {u : 𝓡} (hu : ‖u‖ < 1) :
    ‖p.colNat * u‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hp.norm_le).trans_lt hu

def Runner.append (l : a.Laws) (r : Runner A w) (s : Runner A v) :
    Runner A (fun p => w p ++ v p) where
  fit hp := ScheduleFits.append (r.fit hp) (s.fit hp)
  run u b x := s.run u b (r.run u b x)
  plot hu hv hf := s.plot hu hv (r.plot hu hv hf)
  agrees {p u x} hp hu hx := by
    have hy : a.dom (r.run u (p.colNat * u) x) :=
      A.maps (r.plot (Param.const hu) (Param.const (diag hp hu)) (A.const hx)) hu
    exact Agrees.trans (s.agrees hp hu hy) <|
      (Agrees.trans (Laws.agrees l (s.fit hp) hu hy
        (Laws.maps l (r.fit hp) hu hx) (r.agrees hp hu hx)))
      (Agrees.symm (l.append (r.fit hp) (s.fit hp) hu hx))

def Runner.next (r : Runner A w) : Runner A (fun p => w (p + 1)) where
  fit hp := r.fit (hp.add Hyper.small_one)
  run u b := r.run u (b + u)
  plot hu hv hf := r.plot hu (Param.add hv hu) hf
  agrees hp hu hx := by
    simpa only [hp.poly.colNat_succ, add_mul, one_mul] using r.agrees (hp.add Hyper.small_one) hu hx

def strider (A : Excursion.Action.Atlas a) (l : a.Laws) (hx : a.Fits x) :
    Runner A (fun p => x.signed p.up) where
  fit hp := ScheduleFits.signed hx hp.slow
  run _ b := a.sig x b
  plot _ hv hf := A.act hx hv hf
  agrees {p u z} hp hu hz := by
    rcases p.zero_le_nat.eq_or_lt with h | h
    · rw [← h, Hyper.up_zero, signed_zero, Hyper.colNat_zero, zero_mul]
      exact Agrees.trans (l.zero hx hz) (Agrees.symm (l.nil hu hz))
    have pos : 0 < p.up := by transfer j [h]; exact_mod_cast h
    rw [signed_of_pos x pos]
    exact Agrees.symm (l.dil hx hu hz pos hp.slow)

def fixedRunner (A : Excursion.Action.Atlas a) (hy : a.Fits y) :
    Runner A (fun _ => y) where
  fit _ := hy
  run u _ := a.sig y u
  plot hu _ hf := A.act hy hu hf
  agrees _ _ _ := Action.agrees_refl a _

theorem runner (A : Excursion.Action.Atlas a) (l : a.Laws)
    (hx : a.Fits x) (hy : a.Fits y) (k : ℕ) (o : Bool) :
    Nonempty (Runner A (fun p => row x y (Hyper.std k) p o)) := by
  induction k generalizing o with
  | zero =>
    let base := Runner.append l (strider A l hx) (fixedRunner A hy)
    have t (p) : row x y (Hyper.std 0) p true = x.signed p.up ++ y := by
      transfer j; simp [Raw.row, Excursion.Scheme.downs, Excursion.Scheme.nodes]
    have f (p) : row x y (Hyper.std 0) p false = x.signed (p + 1).up ++ y := by
      transfer j; simp [Raw.row, Excursion.Scheme.downs, Excursion.Scheme.nodes]
    cases o
    · simp only [f]; exact ⟨base.next⟩
    · simp only [t]; exact ⟨base⟩
  | succ k ih =>
    obtain ⟨r⟩ := ih o
    obtain ⟨s⟩ := ih (!o)
    simp only [Hyper.std_succ_nat, row_step]
    exact ⟨Runner.append l r s.next⟩

theorem polynomial (l : a.Laws)
    (hx : a.Fits x) (hy : a.Fits y) (k : ℕ) (o : Bool)
    (t : (Laws.full l).Test) (n : ℕ) :
    ∃ q : Polynomial 𝓡, q.natDegree ≤ n ∧
      ∀ p : Hyper ℕ, p.Small → t.val n (row x y (Hyper.std k) p o) = q.eval p.colNat := by
  obtain ⟨b⟩ := l.atlas
  obtain ⟨r⟩ := runner b l hx hy k o
  obtain ⟨q, d, e⟩ := BDisc.dcoeff_diag_poly
    (p := fun u v => a.obs t.i (r.run u v t.x))
    (fun _ hv => b.disc (r.plot Param.id (Param.const hv) (b.const t.dom)) _)
    (fun _ hu => b.disc (r.plot (Param.const hu) Param.id (b.const t.dom)) _) n
  refine ⟨q, d, fun p hp => ?_⟩
  rw [← e p.colNat hp.norm_le]
  exact dcoeff_congr (fun _ hu => (r.agrees hp hu t.dom t.i).symm) n

end

/-!
## Opening at finite levels

At each degree some finite row admits opening through that degree.
From a row with opening below degree n, discrepancy in degree n
is polynomial, so killed by further differencing.
-/

section

open Polynomial
open scoped fwdDiff

variable {l : a.Laws} {k n : ℕ}

def Open (l : a.Laws) (x y : Excursion.Schedule α) (n k : ℕ) : Prop :=
  ∀ p : Hyper ℕ, p.Small → (Laws.full l).Cut n
    (row x y (Hyper.std k) p true) (row x y (Hyper.std k) p false)

theorem more (h : Open l x y n k) (m : ℕ) :
    Open l x y n (k + m) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    intro p hp
    rw [← add_assoc, Hyper.std_succ_nat, row_step, row_step]
    exact (ih p hp).append (ih _ (hp.add Hyper.small_one)).symm

def discrepancy (t : (Laws.full l).Test) (x y : Excursion.Schedule α)
    (n k : ℕ) (p : Hyper ℕ) :=
  t.diff n (row x y (Hyper.std k) p true) (row x y (Hyper.std k) p false)

theorem step_diff (h : Open l x y n k)
    (t : (Laws.full l).Test) (p : Hyper ℕ) (hp : p.Small) :
    discrepancy t x y n (k + 1) p =
      discrepancy t x y n k p - discrepancy t x y n k (p + 1) := by
  rw [discrepancy, Hyper.std_succ_nat, row_step, row_step]
  simp only [Bool.not_true, Bool.not_false]
  rw [(h p hp).diff_append (h _ (hp.add Hyper.small_one)).symm]
  simp [discrepancy, Test.diff, sub_eq_add_neg]

theorem differences (h : Open l x y n k)
    (t : (Laws.full l).Test) (q : Polynomial 𝓡)
    (hq : ∀ p : Hyper ℕ, p.Small → discrepancy t x y n k p = q.eval p.colNat)
    (m : ℕ) :
    ∀ p : Hyper ℕ, p.Small →
      discrepancy t x y n (k + m) p = (-1) ^ m * (Δ_[1]^[m] q.eval) p.colNat := by
  induction m with
  | zero => simpa using hq
  | succ m ih =>
    intro p hp
    rw [← add_assoc, step_diff (more h m) t p hp,
        ih p hp, ih _ (hp.add Hyper.small_one),
        hp.poly.colNat_succ, Function.iterate_succ_apply', fwdDiff, pow_succ]
    ring

theorem finite_opening (l : a.Laws)
    (hx : a.Fits x) (hy : a.Fits y) (n : ℕ) :
    ∃ k, Open l x y n k := by
  induction n with
  | zero =>
    refine ⟨0, fun p hp => ?_⟩
    have f := fit_row hx hy (show RowBudget (Hyper.std 0) from Hyper.small_one) hp
    exact (Laws.pair l (f true) (f false)).cut_one.mono (by omega)
  | succ n ih =>
    obtain ⟨k, h⟩ := ih
    refine ⟨k + (n + 1), fun p hp => (more h (n + 1) p hp).succ (fun t => ?_)⟩
    obtain ⟨q, d, e⟩ := polynomial l hx hy k true t n
    obtain ⟨q', d', e'⟩ := polynomial l hx hy k false t n
    have lt : (q - q').natDegree < n + 1 :=
      Nat.lt_succ_of_le ((natDegree_sub_le ..).trans (max_le d d'))
    have step := differences h t (q - q') (fun u hu => by
      rw [eval_sub, ← e u hu, ← e' u hu]; rfl) (n + 1) p hp
    rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt lt, Pi.zero_apply, mul_zero] at step
    exact step

end

/-!
## Infinite opening

Split longer rows into finite rows; the cut relation is
compatible with hyper-lists.
-/

namespace Raw

omit [Scale]

open Scheme

def blockAt (x y : Excursion.Word α) (k : ℕ) (b : Bool) (i : ℕ × Bool) :=
  row x y k i.1 (Bool.xor i.2 b)

theorem split (x y : Excursion.Word α) (k m p o b) :
    row x y (k + m) p (Bool.xor o b) =
      (Excursion.Scheme.nodes m p o).flatMap (blockAt x y k b) := by
  induction m generalizing p o with
  | zero => simp [Excursion.Scheme.nodes, blockAt]
  | succ m ih =>
    rw [Excursion.Scheme.nodes, List.flatMap_append, ← ih, ← ih]
    rw [show Bool.xor (!o) b = !(Bool.xor o b) by cases o <;> cases b <;> rfl]
    rw [← add_assoc]
    simp [row, Scheme.downs_step]

end Raw

theorem fits_of_row {q} (fit : a.Fits (row x y q 0 false)) : a.Fits x ∧ a.Fits y := by
  obtain ⟨v, e⟩ : ∃ v, row x y q 0 false = x ++ y ++ v := by
    transfer j
    obtain ⟨_, h, _⟩ := Scheme.head_downs (q.seq j) 0 false
    simp at h
    simp [Raw.row, h]
  rw [e] at fit
  exact ⟨ScheduleFits.left (ScheduleFits.left fit), ScheduleFits.right (ScheduleFits.left fit)⟩

theorem opening (l : a.Laws)
    (hx : a.Fits x) (hy : a.Fits y) {q} (b : RowBudget q) (big : q.Big) :
    a.Same (row x y q 0 true) (row x y q 0 false) := by
  refine Laws.same l (fun n => ?_)
  obtain ⟨k, h⟩ := finite_opening l hx hy n
  obtain ⟨m, rfl⟩ := exists_add_of_le (big k)
  have bm : RowBudget m := b.mono le_add_self
  let N := ⌜Excursion.Scheme.nodes ↧m 0 false⌝
  let F (o : Bool) := ⌜Raw.blockAt ↧x ↧y k o⌝
  have split (o) : row x y (Hyper.std k + m) 0 o = N.bind (F o) := by
    transfer j
    rw [← Raw.split]; simp
  have fit (o) : a.Fits (N.bind (F o)) := by
    rw [← split]; exact fit_row hx hy b Hyper.small_zero _
  rw [split, split]
  refine cut_bind (fit _) (fit _) ?_ ?_
  · rw [show N.length = (2 : Hyper ℕ).ipow m by transfer j; exact Scheme.nodes_length ..]
    exact Hyper.Small.poly bm
  · intro i hi
    let p := ⌜(↧i).1⌝
    have sm : p.Small :=
      bm.small.mono (by transfer j [hi]; simpa using Scheme.nodes_bound hi)
    let r := row x y (Hyper.std k) p
    have cases' :
        (F true i = r true ∧ F false i = r false) ∨
        (F true i = r false ∧ F false i = r true) := by
      transfer j
      unfold Raw.blockAt
      cases (i.seq j).2 <;> simp
    rcases cases' with e | e <;> rw [e.1, e.2]
    · exact h p sm
    · exact (h p sm).symm

/-- Opening the first row preserves signature. -/
public theorem opened (l : a.Laws)
    {s : Excursion.HScheme} (ready : SchemeReady s)
    {f g : Hyper (ℕ → Excursion.Word α)} (fits : a.Fits (s.word false f g)) :
    a.Same (s.word true f g) (s.word false f g) := by
  have pos := ready.pos
  obtain ⟨v, et, ef⟩ : ∃ v,
      s.word true f g = row (f 0) (g 0) s.q 0 true ++ v ∧
      s.word false f g = row (f 0) (g 0) s.q 0 false ++ v := by
    transfer j [pos]
    obtain ⟨v, h⟩ := Raw.opening_word _ (f.seq j) (g.seq j) pos
    exact ⟨v, h true, h false⟩
  rw [et, ef]
  rw [ef] at fits
  obtain ⟨hx, hy⟩ := fits_of_row (ScheduleFits.left fits)
  have b := budget ready
  exact Laws.same_append l (fit_row hx hy b Hyper.small_zero true)
    (ScheduleFits.right fits) (ScheduleFits.left fits) (ScheduleFits.right fits)
    (opening l hx hy b ready.big) (Action.same_refl a _)

end VorticityPreparation.LaunchDepth.Symmetrization

end

end OAI.MathematicalPhysics.NavierStokes
