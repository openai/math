module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.GaugeRestrict
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Capacity


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

namespace Impl

section Slice

variable {X : P.RAb} {U V W : P.C}

private def swap (U V : P.C) : P.k.prod U V ≅ P.k.prod V U where
  hom := P.k.pair P.k.snd P.k.fst
  inv := P.k.pair P.k.snd P.k.fst
  hom_inv_id := P.k.prod_ext (by simp) (by simp)
  inv_hom_id := P.k.prod_ext (by simp) (by simp)

/-- Imposing A on an independent sum x+y costs the projected loss on the first
test plus (at least) the cost of imposing A on y. -/
theorem loss_add (A : X.Part) (x : X U) (y : X V) (e : W ≅ P.k.prod U V)
    {Z} (a : Z ⟶ W)
    (ha : A (X.res a (X.res (e.hom ≫ P.k.fst) x + X.res (e.hom ≫ P.k.snd) y))) :
    P.loss (a ≫ e.hom ≫ P.k.fst) + A.cost y ≤ P.loss a := by
  let f := a ≫ e.hom ≫ P.k.fst
  let g := a ≫ e.hom ≫ P.k.snd
  have efg : a ≫ e.hom = P.k.pair f g := P.k.prod_ext (by simp [f]) (by simp [g])
  rw [← P.loss_comp_iso a e, efg, P.loss_pair]
  refine add_le_add le_rfl (cost_le _ ?_)
  have : A (X.res f x + X.res g y) := by simpa [f, g] using ha
  have hb := A.res (P.k.ι f) this
  rwa [X.res_add, ← X.res_comp, X.res_silent _ (P.k.silent_fiber f), zero_add,
    ← X.res_comp] at hb

theorem loss_add' (A : X.Part) (x : X U) (y : X V) (e : W ≅ P.k.prod U V)
    {Z} (a : Z ⟶ W)
    (ha : A (X.res a (X.res (e.hom ≫ P.k.fst) x + X.res (e.hom ≫ P.k.snd) y))) :
    P.loss (a ≫ e.hom ≫ P.k.snd) + A.cost x ≤ P.loss a := by
  rw [add_comm] at ha
  simpa [swap] using loss_add A y x (e ≪≫ swap U V) a (by simpa [swap] using ha)

theorem cost_add_right (A : X.Part) (x : X U) (y : X V) (e : W ≅ P.k.prod U V) :
    A.cost y ≤ A.cost (X.res (e.hom ≫ P.k.fst) x + X.res (e.hom ≫ P.k.snd) y) := by
  exact le_cost fun a ha => le_trans le_add_self (loss_add A x y e a ha)

private theorem cost_add_left (A : X.Part) (x : X U) (y : X V) (e : W ≅ P.k.prod U V) :
    A.cost x ≤ A.cost (X.res (e.hom ≫ P.k.fst) x + X.res (e.hom ≫ P.k.snd) y) := by
  rw [add_comm]
  simpa [swap] using cost_add_right A y x (e ≪≫ swap U V)

end Slice

section Combine

variable {X : P.RAb} {U T : ℕ → P.C}

private def partialSum (e : ∀ n, T n ≅ P.k.prod (T (n+1)) (U n))
    (x : ∀ n, X (U n)) : ℕ → ∀ n, X (T n)
  | 0, _ => 0
  | k+1, n => X.res ((e n).hom ≫ P.k.fst) (partialSum e x k (n+1)) +
      X.res ((e n).hom ≫ P.k.snd) (x n)

private theorem partialSum_ball (B : Gauge X)
    (e : ∀ n, T n ≅ P.k.prod (T (n+1)) (U n)) (x : ∀ n, X (U n))
    {r : ℕ → ℝ} (hx : ∀ n, B.ball (r n) (x n))
    (k n : ℕ) :
    B.ball (r (k+n)) (partialSum e x (k+1) n - partialSum e x k n) := by
  induction k generalizing n with
  | zero =>
    simp only [partialSum, X.res_zero, zero_add, sub_zero]
    exact (B.ball (r n)).res _ (hx n)
  | succ k ih =>
    rw [partialSum, partialSum.eq_2 _ _ n k, add_sub_add_right_eq_sub,
      ← X.res_sub, add_assoc, add_comm 1 n]
    exact (B.ball _).res _ (ih (n+1))

theorem combine_tails [P.Saturated] (B : Gauge X) (x : ∀ n, X (U n))
    {r : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n) (hs : Summable r) (hx : ∀ n, B.ball (r n) (x n)) :
    ∃ (T : ℕ → P.C) (e : ∀ n, T n ≅ P.k.prod (T (n+1)) (U n)) (y : ∀ n, X (T n)),
      (∀ n, y n = X.res ((e n).hom ≫ P.k.fst) (y (n+1)) +
        X.res ((e n).hom ≫ P.k.snd) (x n)) ∧
      ∀ n t, (∑' k, r (k+n)) < t → B.ball t (y n) := by
  obtain ⟨T, h⟩ := Saturated.tails U
  let e n := (h n).some
  choose y hy using fun n => B.complete.exists_hasLim (partialSum e x · n) (r <| · + n)
    (fun _ => hr _) ((summable_nat_add_iff _).mpr hs) (fun _ => partialSum_ball B e x hx _ _)
  have recurs (n) : y n = X.res ((e n).hom ≫ P.k.fst) (y (n+1)) +
      X.res ((e n).hom ≫ P.k.snd) (x n) := by
    refine Balls.HasLim.unique (x := fun k => partialSum e x (k+1) n) (B := B.toBalls)
      (fun t ht => (tendsto_add_atTop_nat 1).eventually (hy n t ht)) ?_
    simp only [partialSum]
    exact ((hy _).res _).add (B.hasLim_const _)
  refine ⟨_, e, y, recurs, fun n t ht => ?_⟩
  simpa [partialSum] using (hy n).bounds (r := fun k => r (k+n)) (fun _ => hr _)
    ((summable_nat_add_iff _).mpr hs) (fun _ => partialSum_ball B e x hx _ _) 0 t (by simpa using ht)

theorem combine [P.Saturated] (B : Gauge X) (x : ∀ n, X (U n))
    {r : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n) (hs : Summable r) (hx : ∀ n, B.ball (r n) (x n)) :
    ∃ V, ∃ y : X V, ∀ (A : X.Part) n, A.cost (x n) ≤ A.cost y := by
  obtain ⟨_, _, y, recurs, -⟩ := combine_tails B x hr hs hx
  refine ⟨_, y 0, fun A n => ?_⟩
  have anti : Antitone fun i => A.cost (y i) := antitone_nat_of_succ_le fun i => by
    change A.cost _ ≤ A.cost _
    rw [recurs i]; apply cost_add_left
  refine le_trans ?_ (anti (Nat.zero_le n))
  change _ ≤ A.cost _
  rw [recurs n]; apply cost_add_right

end Combine

theorem uniform_cost [P.Saturated] {X : P.RAb} (B : Gauge X)
    (A : ℕ → X.Part) (c : ℕ → ℝ≥0∞)
    (hA : ∀ ⦃U⦄ (x : X U), ∃ n, (A n).cost x ≤ c n) :
    ∃ r > 0, ∃ n, h (B.ball r) (A n) ≤ c n := by
  let r (n : ℕ) := (1 / 2 : ℝ) ^ n
  have hr (n) : 0 < r n := by unfold r; positivity
  have hs : Summable r := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  contrapose! hA
  have h (n) : ¬ h (B.ball (r n)) (A n) ≤ c n := (hA _ (hr n) n).not_ge
  simp only [h_le_iff] at h
  push Not at h
  choose U x hx hx' using h
  obtain ⟨V, y, hy⟩ := combine B x (fun n => (hr n).le) hs hx
  exact ⟨V, y, fun n => (hx' n).trans_le (hy _ n)⟩

section Auto

variable {X Y : P.RAb} (B : Banach ℝ X) (C : Banach ℝ Y) (f : X ⟶ Y)

@[reassoc]
private theorem comm_nat (n : ℕ) : B.scalar n ≫ f = f ≫ C.scalar n := by
  simp [Scalars.natCast]

private theorem h_nat (n : ℕ) (hn : 0 < (n : ℝ)) (s t : ℝ) :
    h ((B.ball s).image f) (C.ball t) ≤
      h (B.ball (n*s)) ((C.ball (n*t)).preimage f) := by
  have := C.scalar.isIso (isUnit_iff_ne_zero.mpr hn.ne')
  have e : (C.ball t).image (C.scalar n) = C.ball (n*t) := by
    simp [C.image_ball_scalar]
  rw [← e]
  refine le_trans ?_ (h_preimage_le _ _ (B.scalar n))
  rw [← Part.preimage_comp, comm_nat B C f, Part.preimage_comp, Part.preimage_image_of_mono,
    h_image]
  exact h_mono_left (by simpa using B.scalar_ball (n : ℝ) s) _

private theorem auto [P.Saturated] : B.Cont C.toBalls f := by
  intro t ht
  refine tendsto_order.mpr ⟨fun _ h => (not_lt_bot h).elim, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  let A (n : ℕ) := (C.ball (↑(n+1 : ℕ) * t)).preimage f
  have hA : ∀ ⦃U⦄ (x : X U), ∃ n, (A n).cost x ≤ δ := by
    intro U x
    obtain ⟨V, a, ⟨s, hs, hs'⟩, ha⟩ := get_of_cost_lt ((C.loc (f x)).cost_zero.trans_lt hδ)
    obtain ⟨n, hn⟩ := exists_nat_gt (s/t)
    refine ⟨n, ?_⟩
    unfold A
    rw [Part.cost_preimage]
    refine (cost_le a ?_).trans ha.le
    exact C.mono_mem ((div_le_iff₀ ht).mp (by push_cast; linarith)) hs'
  obtain ⟨r, hr, n, hn⟩ := uniform_cost B.toGauge A (fun _ => δ) hA
  have hn' : 0 < (↑(n+1 : ℕ) : ℝ) := by positivity
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (div_pos hr hn'))] with s hs
  refine (h_nat B C f _ hn' s t).trans_lt ?_
  exact ((h_mono_left (B.ball_mono ((le_div_iff₀' hn').mp hs)) _).trans hn).trans_lt hδε

private theorem comm_rat (q : ℚ) : B.scalar q ≫ f = f ≫ C.scalar q := by
  have hd : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have := B.scalar.isIso (isUnit_iff_ne_zero.mpr hd.ne')
  have e : (q : ℝ) * q.den = q.num := by exact_mod_cast q.mul_den_eq_num
  rw [← cancel_epi (B.scalar q.den), comm_nat_assoc B C f, ← Category.assoc,
    ← B.scalar.mul, ← C.scalar.mul, e]
  simp [Scalars.intCast]

private theorem scalar_limit {a : ℝ} {s : ℕ → ℝ} (ha : Tendsto s atTop (𝓝 a))
    {U : P.C} {x : X U} {r : ℝ} (hx : B.ball r x) :
    B.HasLim (fun i => B.scalar (s i) x) (B.scalar a x) := by
  have h : Tendsto (fun i => ‖a - s i‖ * r) atTop (𝓝 0) := by
    simpa using (ha.const_sub a).norm.mul_const r
  intro t ht
  filter_upwards [h.eventually (ge_mem_nhds ht)] with i hi
  simpa [B.scalar.sub] using B.mono_mem hi (B.scalar_mem (a - s i) hx)

private theorem auto_linear [P.Saturated] : B.scalar.Inter C.scalar f := by
  intro a
  obtain ⟨s, _, _, hs⟩ := Rat.denseRange_cast.exists_seq_strictMono_tendsto
    (fun _ _ h => by exact_mod_cast h) a
  ext U x
  refine Y.sheaf.sep (((B.loc x).and (C.loc (f x))).mono ?_)
  rintro V g ⟨⟨r, _, hx⟩, ⟨t, _, hy⟩⟩
  rw [f.natural] at hy
  simp only [PreAb.Hom.natural, RAb.comp_apply]
  apply (auto B C f).hasLim (scalar_limit B hs hx)
  have e (n : ℕ) : f (B.scalar (s n) (X.res g x)) = C.scalar (s n) (f (X.res g x)) := by
    rw [← RAb.comp_apply, comm_rat B C f, RAb.comp_apply]
  simp only [Function.comp_apply, e]
  exact scalar_limit C hs hy

end Auto

theorem fReal_linear [P.Saturated] {X Y : Ban ℝ P} (f : X.obj ⟶ Y.obj) :
    X.scalar.Inter Y.scalar f := auto_linear _ _ _

theorem ban_continuous [P.Saturated] {X Y : Ban 𝕜 P} (f : X.obj ⟶ Y.obj) :
    X.gauge.Cont Y.gauge.toBalls f := auto X.gauge.real Y.gauge.real f

end Impl
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
