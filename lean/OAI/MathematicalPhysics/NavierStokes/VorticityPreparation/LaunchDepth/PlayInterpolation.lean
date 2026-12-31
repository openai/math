module

public import OAI.Analysis.AsymptoticField.Hyperfinite.TraversalWords
public import Mathlib.LinearAlgebra.Lagrange
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Action.Filtered
import Mathlib.Algebra.Group.ForwardDiff


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.LaunchDepth.PlayInterpolation

open Analysis.AsymptoticField Asymptotic.Hyper Action
open scoped fwdDiff

/-! ## Forward differences and interpolation -/

section

variable [Scale]

def diff (n : ℕ) (f : Hyper ℕ → 𝓡) := Δ_[1]^[n] f

theorem diff_succ (n f k) : diff (n + 1) f k = diff n f (k + 1) - diff n f k := by
  rw [diff, Function.iterate_succ_apply']
  rfl

variable {f g : Hyper ℕ → 𝓡}
variable {k : Hyper ℕ}

theorem diff_congr (h : ∀ k : Hyper ℕ, k.Small → f k = g k) (n) (hk : k.Small) :
    diff n f k = diff n g k := by
  induction n generalizing k with
  | zero => exact h k hk
  | succ n ih => rw [diff_succ, diff_succ, ih hk, ih (hk.add Hyper.small_one)]

theorem diff_sub (f g : Hyper ℕ → 𝓡) (n k) :
    diff n (fun k => f k - g k) k = diff n f k - diff n g k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [diff_succ, diff_succ, diff_succ, ih, ih]; abel

theorem diff_const (c : 𝓡) (n k) : diff (n + 1) (fun _ => c) k = 0 := by
  induction n generalizing k with
  | zero => exact sub_self _
  | succ n ih => rw [diff_succ, ih, ih, sub_self]

theorem vanish (ni : NearlyInternalOn f {k | k.Small}) (n)
    (h : ∀ k : Hyper ℕ, k.Small → diff n f k = 0)
    (init : ∀ j < n, f (Hyper.std j) = 0) :
    ∀ k : Hyper ℕ, k.Small → f k = 0 := by
  induction n generalizing f with
  | zero => exact h
  | succ n ih =>
    have step : ∀ k : Hyper ℕ, k.Small → f (k + 1) - f k = 0 := by
      refine ih ?_ h ?_
      · exact (ni.comp (by ni_hyper)
          (fun _ hk => Hyper.Small.add hk Hyper.small_one)).sub ni
      · intro j hj
        rw [← Hyper.std_succ_nat, init _ (by omega), init _ (by omega), sub_self]
    intro k hk
    rw [← Hyper.chain_eq hk.poly (ni.mono (fun _ => hk.mono))
      (fun j hj => (sub_eq_zero.mp (step j (hk.mono hj.le))).symm)]
    exact init 0 (by omega)

theorem diff_ni {F : Hyper ℕ → Hyper ℕ → 𝓡} {S : Set (Hyper ℕ)}
    (h : ∀ k : Hyper ℕ, k.Small → NearlyInternalOn (fun j => F j k) S)
    (n) (hk : k.Small) :
    NearlyInternalOn (fun j => diff n (F j) k) S := by
  induction n generalizing k with
  | zero => exact h k hk
  | succ n ih => simp only [diff_succ]; exact (ih (hk.add Hyper.small_one)).sub (ih hk)

theorem diff_analytic {F : 𝓡 → Hyper ℕ → 𝓡}
    (h : ∀ k : Hyper ℕ, k.Small → BDisc (fun u => F u k) 1)
    (n) (hk : k.Small) (j) :
    BDisc (fun u => diff n (F u) k) 1 ∧
    dcoeff (fun u => diff n (F u) k) j =
      diff n (fun k => dcoeff (fun u => F u k) j) k := by
  induction n generalizing k with
  | zero => exact ⟨h k hk, rfl⟩
  | succ n ih =>
    obtain ⟨a, e⟩ := ih (hk.add Hyper.small_one)
    obtain ⟨b, f⟩ := ih hk
    simp only [diff_succ]
    exact ⟨by simpa only [max_self] using! a.sub b, by rw [a.dcoeff_sub b, e, f]⟩

theorem diff_kill {F : 𝓡 → Hyper ℕ → 𝓡}
    (h : ∀ k : Hyper ℕ, k.Small → BDisc (fun u => F u k) 1)
    (n) (hk : k.Small) (gain : ∀ u, ‖u‖ < 1 → ‖diff (n + 1) (F u) k‖ ≤ ‖u‖ ^ (n + 1)) :
    diff (n + 1) (fun k => dcoeff (fun u => F u k) n) k = 0 := by
  obtain ⟨d, e⟩ := diff_analytic h (n + 1) hk n
  rw [← e]
  exact d.dcoeff_eq_zero_of_le (C := 1) (by simpa only [mul_one]) n (Nat.lt_succ_self n)

open Polynomial

theorem diff_eval (p : Polynomial 𝓡) (hk : k.Small) (m : ℕ) :
    diff m (fun j => p.eval j.colNat) k = (Δ_[1]^[m] p.eval) k.colNat := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    rw [diff_succ, ih (hk.add Hyper.small_one), ih hk, hk.poly.colNat_succ,
      Function.iterate_succ_apply']
    rfl

theorem ni_eval (p : Polynomial 𝓡) :
    NearlyInternalOn (fun k : Hyper ℕ => p.eval k.colNat) {k | k.Small} := by
  simp only [eval_eq_sum_range]
  exact NearlyInternalOn.sum fun n _ =>
    (NearlyInternalOn.const _).mul
      ((NearlyInternalOn.colNat NearlyInternalOn.id (fun _ h => Hyper.Small.poly h)).pow n)

theorem interpolate (ni : NearlyInternalOn f {k | k.Small})
    (n : ℕ) (zero : ∀ k : Hyper ℕ, k.Small → diff (n + 1) f k = 0)
    (hk : k.Small) :
    f k =
      ∑ j ∈ Finset.range (n + 1),
        ((Lagrange.basis (Finset.range (n + 1)) Nat.cast j).eval k.colNat) * f (Hyper.std j) := by
  let s := Finset.range (n + 1)
  let p := Lagrange.interpolate s Nat.cast (fun j => f (Hyper.std j))
  have inj : Set.InjOn (Nat.cast : ℕ → 𝓡) s := Nat.cast_injective.injOn
  have deg : p.natDegree < n + 1 := by
    rw [Nat.lt_succ_iff, natDegree_le_iff_degree_le]
    simpa only [s, Finset.card_range, Nat.add_sub_cancel] using
      Lagrange.degree_interpolate_le (fun j => f (Hyper.std j)) inj
  have eq : f k = p.eval k.colNat := by
    refine sub_eq_zero.mp (vanish (ni.sub (ni_eval p)) (n + 1) ?_ ?_ k hk)
    · intro l hl
      rw [diff_sub, zero l hl, diff_eval p hl,
          Polynomial.fwdDiff_iter_eq_zero_of_degree_lt deg, Pi.zero_apply, sub_zero]
    · intro j hj
      rw [Hyper.colNat_std]
      exact sub_eq_zero.mpr (Lagrange.eval_interpolate_at_node (fun j => f (Hyper.std j)) inj
        (Finset.mem_range.mpr hj)).symm
  rw [eq]
  simp only [p, s, Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end

/-!
## Twisting the difference operator

For tests depending on a state and count, let T be the twisted
difference: advance the state by w (at parameter u) while advancing
the count. It commutes with ordinary count difference D, and T−D
gains a factor ‖u‖ by analyticity. We compare Tⁿ with Dⁿ.
-/

section

variable [Scale] {α X I : Type} {a : Excursion.Action α X I} {A : Excursion.Action.Atlas a}

structure Test (A : Excursion.Action.Atlas a) (f : X → Hyper ℕ → 𝓡) : Prop where
  disc {k : Hyper ℕ} {g} :
    k.Small → A.plot g → BDisc (fun v => f (g v) k) 1
  agrees {k : Hyper ℕ} {x y} :
    k.Small → a.dom x → a.dom y → a.Agrees x y → f x k = f y k

def twist (s : X → X) (f : X → Hyper ℕ → 𝓡) (x : X) (k : Hyper ℕ) :=
  f (s x) (k + 1) - f x k

variable {w : Excursion.Schedule α} {u : 𝓡} {f : X → Hyper ℕ → 𝓡}
variable (l : a.Laws) (hw : a.Fits w) (hu : ‖u‖ < 1)
include l hw hu

theorem Test.twisted (h : Test A f) : Test A (twist (a.sig w u) f) where
  disc hk hg := by
    have p := A.act hw (Param.const hu) hg
    simpa only [max_self] using! (h.disc (hk.add Hyper.small_one) p).sub (h.disc hk hg)
  agrees hk hx hy e :=
    congrArg₂ (· - ·)
      (h.agrees (hk.add Hyper.small_one) (Laws.maps l hw hu hx) (Laws.maps l hw hu hy)
        (Laws.agrees l hw hu hx hy e)) (h.agrees hk hx hy e)

theorem Test.gain (h : Test A f) {j p : ℕ}
    (hf : ∀ (k : Hyper ℕ), k.Small → ∀ x, a.dom x → ‖diff j (f x) k‖ ≤ ‖u‖ ^ (j + p))
    {k : Hyper ℕ} (hk : k.Small) {x} (hx : a.dom x) :
    ‖diff j (twist (a.sig w u) f x) k - diff (j + 1) (f x) k‖ ≤ ‖u‖ ^ (j + 1 + p) := by
  -- The difference Dʲ(Tf)−Dʲ⁺¹f is (T−D) applied to Dʲf.
  have comm : diff j (fun t => f (a.sig w u x) (t + 1)) k = diff j (f (a.sig w u x)) (k + 1) :=
    fwdDiff_iter_comp_add ..
  unfold twist
  rw [diff_sub, comm, diff_succ, sub_sub_sub_cancel_right, Nat.succ_add, pow_succ']
  have hk' := hk.add Hyper.small_one
  have disc : BDisc (fun v => diff j (f (a.sig w v x)) (k + 1)) (‖u‖ ^ (j + p)) :=
    ⟨(diff_analytic (fun _ ht => h.disc ht (A.act hw Param.id (A.const hx))) j hk' 0).1.tate,
      fun hv => hf _ hk' _ (Laws.maps l hw hv hx)⟩
  have hz : ‖(0 : 𝓡)‖ < 1 := by simp
  have e := diff_congr (fun _ ht => h.agrees ht (Laws.maps l hw hz hx) hx (l.zero hw hx)) j hk'
  simpa only [e, sub_zero] using disc.norm_sub_le hu hz

/-- Difference the observations along a path advanced by w
(equivalently use Tⁿ), versus freezing the state (using Dⁿ).
The difference is small if all lower differences have the right bounds. -/
theorem freeze (h : Test A f) (n p : ℕ)
    (hf : ∀ j < n, ∀ (k : Hyper ℕ), k.Small → ∀ x, a.dom x →
      ‖diff j (f x) k‖ ≤ ‖u‖ ^ (j + p))
    (y : Hyper ℕ → X) (dom : ∀ k : Hyper ℕ, k.Small → a.dom (y k))
    (path : ∀ k : Hyper ℕ, k.Small → a.Agrees (y (k + 1)) (a.sig w u (y k)))
    {k : Hyper ℕ} (hk : k.Small) :
    ‖diff n (fun t => f (y t) t) k - diff n (f (y k)) k‖ ≤ ‖u‖ ^ (n + p) := by
  induction n generalizing p f with
  | zero => simp [diff]
  | succ n ih =>
    let g := twist (a.sig w u) f
    -- Apply induction to g=T f; it inherits bounds with one extra power
    -- because Dʲg = Dʲ⁺¹f plus small error.
    have est := ih (h.twisted l hw hu) (p + 1) (by
      intro j hj k hk x hx
      rw [show j + (p + 1) = j + 1 + p by omega]
      simpa using (IsUltrametricDist.norm_add_le_max ..).trans (max_le
        (h.gain l hw hu (hf j (by omega)) hk hx)
        (hf (j + 1) (by omega) k hk x hx)))
    have eq : diff (n + 1) (fun t => f (y t) t) k = diff n (fun t => g (y t) t) k := by
      change diff n (fun t => f (y (t + 1)) (t + 1) - f (y t) t) k = _
      refine diff_congr (fun t ht => ?_) n hk
      have ht' := ht.add Hyper.small_one
      rw [h.agrees ht' (dom _ ht') (Laws.maps l hw hu (dom _ ht)) (path t ht)]
      rfl
    rw [eq]
    rw [show n + (p + 1) = n + 1 + p by omega] at est
    simpa [g] using (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le est (h.gain l hw hu (hf n (by omega)) hk (dom _ hk)))

end

/-! ## Rows: can assume subpower length by dropping empty rows -/

section

abbrev Row (α : Type) := Excursion.Word α × Bool
abbrev Rows (α : Type) := Hyper (List (Row α))

variable {α : Type}

theorem compress_list (L : List (Row α)) :
    ∃ M : List (Row α), (∀ k, Excursion.Gap.play L k = Excursion.Gap.play M k) ∧
      M.length ≤ (Excursion.Gap.play L 1).length := by
  induction L with
  | nil => exact ⟨[], fun _ => rfl, le_rfl⟩
  | cons p L ih =>
    obtain ⟨M, e, h⟩ := ih
    unfold Excursion.Gap.play at *
    obtain ⟨w, b⟩ := p
    cases w with
    | nil =>
      have z (k) : Excursion.Word.repeatN ([] : Excursion.Word α) k = [] :=
        List.length_eq_zero_iff.mp (by simp)
      simp only [List.flatMap_cons, z, ite_self, List.nil_append]
      exact ⟨M, e, h⟩
    | cons x w =>
      refine ⟨(x :: w, b) :: M, fun k => by rw [List.flatMap_cons, List.flatMap_cons, e], ?_⟩
      simp at h ⊢; omega

def added (p : Hyper (Row α)) : Excursion.Schedule α :=
  ⌜if (↧p).2 then (↧p).1 else []⌝

def row (k : Hyper ℕ) : Hyper (Row α → Excursion.Word α) :=
  ⌜fun p => if p.2 then p.1.repeatN ↧k else p.1⌝

theorem row_step (p : Hyper (Row α)) (k) :
    row (k + 1) p = row k p ++ added p := by
  transfer i
  split <;> simp [Word.repeatN_add]

theorem plays (L : Rows α) (k) : L.play k = L.bind (row k) := by transfer i; rfl

theorem plays_nil (k) : (Hyper.nil : Rows α).play k = Hyper.nil := by transfer i; rfl

variable {L : Rows α} {j : Hyper ℕ}

theorem take_step (hj : j < L.length) (k) :
    (L.take (j + 1)).play k = (L.take j).play k ++ row k (L.get j) := by
  rw [Hyper.take_succ hj]
  transfer i; simp [Excursion.Gap.play]

theorem drop_step (hj : j < L.length) (k) :
    (L.drop j).play k = row k (L.get j) ++ (L.drop (j + 1)).play k := by
  rw [Hyper.drop_eq hj]
  transfer i; rfl

variable [Scale]

structure Ready (A : Hyper α → Prop) (L : Rows α) : Prop where
  len : L.length.Small
  fit : ∀ p ∈ L, Excursion.ScheduleFits A (row 1 p)

variable {A : Hyper α → Prop} {p : Hyper (Row α)}

theorem compress (fit : Excursion.ScheduleFits A (L.play 1)) :
    ∃ M : Rows α, Ready A M ∧ ∀ k, L.play k = M.play k := by
  obtain ⟨M, e, h⟩ : ∃ M : Rows α, (∀ k, L.play k = M.play k) ∧
      M.length ≤ (L.play 1).length := by
    transfer i; exact compress_list _
  refine ⟨M, ⟨fit.length.mono h, ?_⟩, e⟩
  rw [e, plays] at fit
  intro p hp
  exact ScheduleFits.of_bind fit hp

theorem fit_row (hp : Excursion.ScheduleFits A (row 1 p)) {k : Hyper ℕ} (hk : k.Small) :
    Excursion.ScheduleFits A (row k p) := by
  have : row k p = (row 1 p).repeatN k ∨ row k p = row 1 p := by
    transfer i; split <;> simp
  rcases this with e | e <;> rw [e]
  · exact ScheduleFits.repeatN hp hk
  exact hp

theorem fit_added (hp : Excursion.ScheduleFits A (row 1 p)) : Excursion.ScheduleFits A (added p) := by
  have : added p = row 1 p ∨ added p = Hyper.nil := by transfer i; split <;> simp
  rcases this with e | e <;> rw [e]
  · exact hp
  exact ScheduleFits.nil

theorem Ready.play (r : Ready A L) {k : Hyper ℕ} (hk : k.Small) :
    Excursion.ScheduleFits A (L.play k) := by
  rw [plays]
  exact ScheduleFits.bind r.len fun p hp => fit_row (r.fit p hp) hk

theorem Ready.take (r : Ready A L) (j) : Ready A (L.take j) :=
  ⟨r.len.mono (by transfer i; simp),
    fun p hp => r.fit p (by transfer i [hp]; exact List.mem_of_mem_take hp)⟩

theorem Ready.drop (r : Ready A L) (j) : Ready A (L.drop j) :=
  ⟨r.len.mono (by transfer i; simp),
    fun p hp => r.fit p (by transfer i [hp]; exact List.mem_of_mem_drop hp)⟩

end

/-!
## Each difference gains

Induct on difference order n. As a function of repetition
count, freeze more and more of the prefix at the initial count.
In freezing the next row, the suffix is a test family satisfying
the difference bounds up to order n−1 by induction. Apply
`freeze` to see the order n difference changes by at most
‖u‖^n. Now telescope by NI; at the end we are differencing
a constant.
-/

section

variable [Scale] {α X I : Type}

def obs (a : Excursion.Action α X I) (u : 𝓡) (i : I)
    (L : Rows α) (x : X) (k : Hyper ℕ) :=
  a.obs i (a.sig (L.play k) u x)

def mix (a : Excursion.Action α X I) (u : 𝓡) (i : I)
    (L : Rows α) (x : X) (k j t : Hyper ℕ) :=
  a.obs i (a.sig ((L.take j).play k ++ (L.drop j).play t) u x)

def Bound (a : Excursion.Action α X I) (u : 𝓡) (i : I) (n : ℕ) : Prop :=
  ∀ L : Rows α, Ready a.allowed L →
    ∀ k : Hyper ℕ, k.Small → ∀ x, a.dom x →
      ‖diff n (obs a u i L x) k‖ ≤ ‖u‖ ^ n

variable {a : Excursion.Action α X I} {u : 𝓡} {i : I} {n : ℕ}
variable {L : Rows α} {x : X} {k : Hyper ℕ}
variable (l : a.Laws) (hu : ‖u‖ < 1)
include l hu

theorem test (A : Excursion.Action.Atlas a) (r : Ready a.allowed L) : Test A (obs a u i L) where
  disc hk hg := A.disc (A.act (r.play hk) (Param.const hu) hg) i
  agrees hk hx hy h := Laws.agrees l (r.play hk) hu hx hy h i

theorem step (ih : ∀ m < n, Bound a u i m)
    (r : Ready a.allowed L) (hk : k.Small) (hx : a.dom x)
    (j) (hj : j < L.length) :
    ‖diff n (mix a u i L x k j) k - diff n (mix a u i L x k (j + 1)) k‖ ≤ ‖u‖ ^ n := by
  obtain ⟨A⟩ := l.atlas
  let L' := L.drop (j + 1)
  let f := obs a u i L'
  let w t := (L.take j).play k ++ row t (L.get j)
  let y t := a.sig (w t) u x
  have r' : Ready a.allowed L' := r.drop _
  have hp := r.fit _ (Hyper.get_mem hj)
  have fw (t) (ht : t.Small) : a.Fits (w t) :=
    ScheduleFits.append ((r.take j).play hk) (fit_row hp ht)
  have first (t) (ht : t.Small) : mix a u i L x k j t = f (y t) t := by
    rw [mix, drop_step hj, ← Hyper.append_assoc]
    exact l.append (fw t ht) (r'.play ht) hu hx i
  have next (t) (ht : t.Small) : mix a u i L x k (j + 1) t = f (y k) t := by
    rw [mix, take_step hj]
    exact l.append (fw k hk) (r'.play ht) hu hx i
  rw [diff_congr first n hk, diff_congr next n hk]
  refine freeze l (fit_added hp) hu (test l hu A r') n 0
    (fun m hm => ih m hm _ r') y (fun t ht => Laws.maps l (fw t ht) hu hx) ?_ hk
  intro t ht
  have e : w (t + 1) = w t ++ added (L.get j) := by
    unfold w; rw [row_step, Hyper.append_assoc]
  unfold y
  rw [e]
  exact l.append (fw t ht) (fit_added hp) hu hx

theorem gain : Bound a u i n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L r k hk x hx
    cases n with
    | zero =>
      rw [pow_zero, diff]
      exact Laws.bound l (Laws.maps l (r.play hk) hu hx) i
    | succ n =>
      have ni : NearlyInternalOn (fun j => diff (n + 1) (mix a u i L x k j) k) (Set.Icc 0 L.length) :=
        diff_ni (fun t ht =>
          (l.ni hu hx i).comp (by ni_hyper)
            (fun j _ => ScheduleFits.append ((r.take j).play hk) ((r.drop j).play ht))) _ hk
      have est := Hyper.telescope_norm L.length.zero_le_nat r.len
        (r := ‖u‖ ^ (n + 1)) (by positivity) ni fun j _ hj => by
          rw [norm_sub_rev]
          exact step l hu ih r hk hx j hj
      unfold mix at est
      simpa only [Hyper.take_zero, Hyper.drop_zero, Hyper.take_length,
        Hyper.drop_length, plays_nil, Hyper.append_nil,
        Hyper.nil_append, diff_const, zero_sub, norm_neg] using! est

end

/-! ## The interpolation formula -/

public theorem formula [Scale] {α X I : Type} {a : Excursion.Action α X I} (h : a.Laws)
    {L : Hyper (List (Excursion.Word α × Bool))} (fits : a.Fits (L.play 1)) (n : ℕ)
    {x} (hx : a.dom x) (i) {k : Hyper ℕ} (hk : k.Small) :
    a.coeff (L.play k) x i n =
      ∑ j ∈ Finset.range (n + 1),
        ((Lagrange.basis (Finset.range (n + 1)) Nat.cast j).eval k.colNat) *
          a.coeff (L.play (Hyper.std j)) x i n := by
  obtain ⟨M, r, e⟩ := compress fits
  simp only [e]
  refine interpolate (f := fun j => a.coeff (M.play j) x i n) ?_ n ?_ hk
  · exact (Laws.ni_coeff h hx i n).comp (by ni_hyper) fun _ h => r.play h
  · exact fun t ht => diff_kill (fun _ hs => Laws.disc h (r.play hs) hx i) n ht
      (fun _ hu => gain h hu _ r t ht x hx)

end VorticityPreparation.LaunchDepth.PlayInterpolation

end

end OAI.MathematicalPhysics.NavierStokes
