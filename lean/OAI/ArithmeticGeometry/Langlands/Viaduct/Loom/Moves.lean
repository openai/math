module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Loom.Beam
import Mathlib.Tactic.Linarith

/-! # P5 Bridge: anchoring makes term ranks independent of stages -/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Loom

open NumberTheory.Langlands

open Grid Filter Topology

variable {ι L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

abbrev route : Filter ℕ := (hyperfilter ℕ).toFilter

theorem rate_route : Tendsto rate route (𝓝 0) :=
  rate_tendsto.mono_left Nat.hyperfilter_le_atTop

def horizon (x : ℕ → L) : ℝ :=
  limUnder route (fun n => rk (x n))

theorem horizon_tendsto (x : ℕ → L) :
    Tendsto (fun n => rk (x n)) route (𝓝 (horizon x)) := by
  let f := (hyperfilter ℕ).map (fun n => rk (x n))
  have h : f.toFilter ≤ 𝓟 (Set.Icc 0 (rk (⊤ : L))) :=
    le_principal_iff.mpr (show ∀ᶠ n in route, rk (x n) ∈ Set.Icc 0 (rk (⊤ : L)) from
      .of_forall fun _ => ⟨rk_nonneg _, rk_mono le_top⟩)
  obtain ⟨r, _, hr⟩ := isCompact_Icc.ultrafilter_le_nhds f h
  exact tendsto_nhds_limUnder ⟨r, hr⟩

theorem horizon_eq_of_bound (x : ℕ → L) {f : ℕ → ℝ} {r}
    (hf : Tendsto f route (𝓝 r)) (C : ℝ)
    (h : ∀ n, |rk (x n) - f n| ≤ C * rate n) :
    horizon x = r := by
  have hh := le_of_tendsto_of_tendsto' ((horizon_tendsto x).sub hf).abs
    (rate_route.const_mul C) h
  rwa [mul_zero, abs_nonpos_iff, sub_eq_zero] at hh

/-- Array positions over the whole sequence, late and distinct.
Use ordinary (false) copies; the proof moves via spare (true) copies. -/
structure Casts (x : ℕ → ℕ → Seat) : Prop where
  late (n i) : n ≤ (x n i).1
  inj (n) : Function.Injective (x n)
  ordinary (n i) : ∃ j, (x n i).2 = some (false, j)

def seat (n i : ℕ) : Seat := (n, some (false, i))

theorem seat_inj (s : ℕ → ℕ) : Function.Injective (fun i => seat (s i) i) :=
  fun _ _ h => congrArg Prod.snd (Option.some.inj (congrArg Prod.snd h))

theorem Casts.of_schedule {s : ℕ → ℕ → ℕ} (hs : ∀ n i, n ≤ s n i) :
    Casts (fun n i => seat (s n i) i) :=
  ⟨hs, fun n => seat_inj (s n), fun _ i => ⟨i, rfl⟩⟩

theorem Casts.seat : Casts seat :=
  Casts.of_schedule (s := fun n _ => n) (fun _ _ => le_rfl)

theorem Casts.comp {x} (hx : Casts x) {f : ℕ → ℕ} (hf : Function.Injective f) :
    Casts (fun n i => x n (f i)) :=
  ⟨fun _ _ => hx.late .., fun n => (hx.inj n).comp hf, fun _ _ => hx.ordinary ..⟩

def reserve (m : ℕ) (x : ℕ → Seat) : Option ℕ → Seat
  | none => (m, none)
  | some i => x i

namespace Beam.Good

variable {B : Beam L} {e : ℝ}

theorem fixrow (h : B.Good e) (a : ℕ → Seat) (r c : ℕ → ι → Seat)
    (ha : ∀ n, n ≤ (a n).1) (hc : ∀ n i, n ≤ (c n i).1) (p : Expr ι) :
    horizon (fun n => B.thread (r n) (c n) p) =
      horizon (fun n => p.eval (fun i => B.drop (a n) (r n i) (c n i))) :=
  horizon_eq_of_bound _ (horizon_tendsto _) (leaves p * 2)
    (fun n => h.anchor _ _ _ (ha n) (hc n) p)

private def spare (n i : ℕ) : Seat := (n, some (true, i))

private theorem spare_ne {x} (hx : Casts x) (n i k) : spare n i ≠ x n k := by
  obtain ⟨j, hj⟩ := hx.ordinary n k
  exact fun he => by cases Option.some.inj ((congrArg Prod.snd he).trans hj)

private theorem to_spare (h : B.Good e) (c : ℕ → ι → Seat)
    (hc : ∀ n i, n ≤ (c n i).1) (f : ι → Option ℕ) (p : Expr ι)
    (m : ℕ) {x} (hx : Casts x) :
    horizon (fun n => B.thread (reserve m (x n) ∘ f) (c n) p) =
      horizon (fun n => B.thread (reserve m (spare n) ∘ f) (c n) p) := by
  let y (k n i : ℕ) := if i < k then spare n i else x n i
  have done (t : Expr ι) : ∀ᶠ k in atTop, ∀ n,
      B.thread (reserve m (y k n) ∘ f) (c n) t =
        B.thread (reserve m (spare n) ∘ f) (c n) t := by
    induction t with
    | top | bot => exact Eventually.of_forall fun _ _ => rfl
    | var i =>
      simp only [thread, Expr.eval, Function.comp_apply]
      cases f i with
      | none => exact Eventually.of_forall fun _ _ => rfl
      | some j =>
        filter_upwards [eventually_gt_atTop j] with k hk n
        simp only [reserve, y, ite_eq_left hk]
    | inf p q hp hq =>
      filter_upwards [hp, hq] with k hp hq n
      exact congrArg₂ (· ⊓ ·) (hp n) (hq n)
    | sup p q hp hq =>
      filter_upwards [hp, hq] with k hp hq n
      exact congrArg₂ (· ⊔ ·) (hp n) (hq n)
  obtain ⟨k, hk⟩ := (done p).exists
  refine Eq.trans ?_ (congrArg horizon (funext hk))
  clear hk done
  induction k with
  | zero =>
    have : y 0 = x := funext fun _ => funext fun i => ite_eq_right (Nat.not_lt_zero i)
    rw [this]
  | succ k ih =>
    apply ih.trans
    rw [h.fixrow (fun n => x n k) _ _ (fun n => hx.late n k) hc,
      h.fixrow (fun n => spare n k) _ _ (fun _ => le_rfl) hc]
    refine congrArg horizon (funext fun n => congrArg p.eval (funext fun i => ?_))
    simp only [Function.comp_apply]
    cases f i with
    | none =>
      have h1 : (m, none) ≠ x n k := fun he => by
        obtain ⟨_, ht⟩ := hx.ordinary n k
        cases (congrArg Prod.snd he).trans ht
      have h2 : (m, none) ≠ spare n k := by simp [spare]
      rw [reserve, reserve, B.drop_ne h1, B.drop_ne h2]
    | some j =>
      simp only [reserve, y]
      rcases lt_trichotomy j k with hlt|rfl|hgt
      · have hne : spare n j ≠ spare n k := by simp [spare, ne_of_lt hlt]
        rw [ite_eq_left hlt, ite_eq_left (Nat.lt_succ_of_lt hlt),
          B.drop_ne (spare_ne hx n _ _), B.drop_ne hne]
      · rw [ite_eq_right (lt_irrefl _), ite_eq_left (Nat.lt_succ_self _), drop_eq, drop_eq]
      · rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_right (not_lt.mpr hgt),
          B.drop_ne ((hx.inj n).ne (ne_of_gt hgt)), B.drop_ne (spare_ne hx n _ _).symm]

/-- Move ordinary rows, keeping one reserved row at a fixed stage.
The ultralimiting rank of any expression does not change. -/
theorem move (h : B.Good e) (p : Expr ι) (f : ι → Option ℕ)
    (c : ℕ → ι → Seat) (hc : ∀ n i, n ≤ (c n i).1)
    (m : ℕ) {x y} (hx : Casts x) (hy : Casts y) :
    horizon (fun n => B.thread (reserve m (x n) ∘ f) (c n) p) =
      horizon (fun n => B.thread (reserve m (y n) ∘ f) (c n) p) :=
  (h.to_spare _ hc f p m hx).trans (h.to_spare _ hc f p m hy).symm

theorem move_all (h : B.Good e) (p : Expr ι) (f : ι → ℕ)
    (c : ℕ → ι → Seat) (hc : ∀ n i, n ≤ (c n i).1)
    {x y} (hx : Casts x) (hy : Casts y) :
    horizon (fun n => B.thread (x n ∘ f) (c n) p) =
      horizon (fun n => B.thread (y n ∘ f) (c n) p) :=
  h.move p (some ∘ f) c hc 0 hx hy

end Beam.Good

/-! ### Crossing beams, convergence -/

namespace Beam

variable {H : Type} [CompleteLattice H] [Ranked H] [CutOK H]

structure Cross (B : Beam L) (C : Beam H) (e : ℝ) : Prop where
  row : B.Good e
  col : C.Good e
  agree {ι : Type} (r c : ι → Seat) (p : Expr ι) :
    rk (B.thread r c p) = rk (C.thread c r p)

/-- Array rank by ultralimit at the same stage for each vertex. -/
def arrayRank (B : Beam L) (p : Expr (ℕ × ℕ)) : ℝ :=
  horizon (fun n => B.thread (seat n ∘ Prod.fst) (seat n ∘ Prod.snd) p)

variable {e : ℝ} {B : Beam L} {C : Beam H}

/-- Not only same-stage: same ultralimit for every ordinary-copy assignment at every n,
as long as the stages are at least n. -/
theorem Cross.stable (h : Cross B C e) (p) {x y} (hx : Casts x) (hy : Casts y) :
    horizon (fun n => B.thread (x n ∘ Prod.fst) (y n ∘ Prod.snd) p) =
      B.arrayRank p := by
  have he (u : ℕ → ℕ × ℕ → Seat) :
      horizon (fun n => B.thread (seat n ∘ Prod.fst) (u n) p) =
      horizon (fun n => C.thread (u n) (seat n ∘ Prod.fst) p) :=
    congrArg (limUnder route) (funext fun _ => h.agree ..)
  refine (h.row.move_all p Prod.fst _ (fun _ _ => hy.late ..) hx .seat).trans ?_
  unfold arrayRank
  rw [he, he]
  exact h.col.move_all p Prod.snd _ (fun _ _ => le_rfl) hy .seat

theorem Cross.limit (h : Cross B C e) (p) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ s t : ℕ → ℕ, (∀ i, n ≤ s i) → (∀ i, n ≤ t i) →
      |rk (B.thread ((fun i => seat (s i) i) ∘ Prod.fst)
                     ((fun j => seat (t j) j) ∘ Prod.snd) p) - B.arrayRank p| < ε := by
  by_contra! bad
  choose s t hs ht hf using bad
  have h1 := horizon_tendsto (fun n => B.thread ((fun i => seat (s n i) i) ∘ Prod.fst)
                                                ((fun j => seat (t n j) j) ∘ Prod.snd) p)
  rw [h.stable p (.of_schedule hs) (.of_schedule ht)] at h1
  obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.mp h1) ε hε).exists
  exact not_lt_of_ge (hf n) (Real.dist_eq _ _ ▸ hn)

theorem Good.vertex (h : B.Good e) (i j) :
    horizon (fun n => B.edge (seat n i) (seat n j)) = e :=
  horizon_eq_of_bound _ tendsto_const_nhds 3 fun _ =>
    (h.edge_rank ..).trans (by unfold seat; dsimp only; linarith)

theorem Good.pair_cols (h : B.Good e) (i i') {j j'} (hne : j ≠ j') :
    horizon (fun n => B.edge (seat n i) (seat n j) ⊓ B.edge (seat n i') (seat n j')) = e * e := by
  let x n := B.drop (seat n i) (seat n i) (seat n j)
  let y n := B.drop (seat n i) (seat n i') (seat n j')
  have ht :=
    h.fixrow (fun n => seat n i)
      (fun n => seat n ∘ (Prod.fst : ℕ × ℕ → ℕ))
      (fun n => seat n ∘ Prod.snd)
      (fun _ => le_rfl) (fun _ _ => le_rfl)
  have hx : horizon x = e := (ht (.var (i, j))).symm.trans (h.vertex i j)
  have hy : horizon y = e := (ht (.var (i', j'))).symm.trans (h.vertex i' j')
  refine (ht (.inf (.var (i, j)) (.var (i', j')))).trans ?_
  rw [show e * e = horizon x * horizon y by rw [hx, hy]]
  refine tendsto_nhds_unique (horizon_tendsto _) <|
    ((horizon_tendsto x).mul (horizon_tendsto y)).congr (fun n => ?_)
  change rk (x n) * rk (y n) = rk (x n ⊓ y n)
  rw [show x n = _ from B.drop_eq _ _]
  exact (h.bead_ind _ ((Casts.seat.inj n).ne hne)).symm

theorem Cross.pair (h : Cross B C e) {u v} (hne : u ≠ v) :
    B.arrayRank (.inf (.var u) (.var v)) = e * e := by
  by_cases hc : u.2 = v.2
  · have hr : u.1 ≠ v.1 := fun he => hne (Prod.ext he hc)
    refine Eq.trans ?_ (h.col.pair_cols u.2 v.2 hr)
    exact congrArg (limUnder route)
      (funext fun n => h.agree (seat n ∘ Prod.fst) (seat n ∘ Prod.snd)
        (.inf (.var u) (.var v)))
  · exact h.row.pair_cols u.1 v.1 hc

end Beam
end OAI.ArithmeticGeometry.Langlands.Viaduct.Loom
