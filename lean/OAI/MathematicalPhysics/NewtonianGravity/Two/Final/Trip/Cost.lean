module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.ArrReg
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticInverse
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic

/-!
# API for trip costs

Basic manipulations of bounds; and a method of estimating via the
additive costs and atom stock. Then the full safety bounds via the
inverse estimate, and applications to longitude and clock.

## Cost bounds

The two bounds (`Safe` and `Slim`) and their pointwise versions (`Cost` and `Fee`)
can be weakened and restricted in the obvious ways. `Safe` doesn't care about
direction. `Slim` does; it composes without loss. (See below for Safe
composition, where the exponent pays for composition.)
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Trip

open Filter

variable {d : ℕ}

section
variable {T S : Trip d} {b : Bool} {x y : Loc d} {r r' M M' B B' : ℝ}

theorem Fee.mono (h : T.Fee b x r M B)
    (hr : r' ≤ r) (hm : M ≤ M') (hb : B ≤ B') : T.Fee b x r' M' B' where
  length := h.length.trans hb
  eval i := ((h.eval i).shrink hr).mono hm
  K i := ((h.K i).shrink hr).mono hb
  scale i := ((h.scale i).shrink hr).mono hb
  invScale i := ((h.invScale i).shrink hr).mono hb
  wt i := (h.wt i).trans hb

theorem Cost.mono (h : T.Cost x r M)
    (hr : r' ≤ r) (hm : M ≤ M') : T.Cost x r' M' where
  length := h.length.trans hm
  eval i j := ((h.eval i j).shrink hr).mono hm
  K i j := ((h.K i j).shrink hr).mono hm
  scale i := ((h.scale i).shrink hr).mono hm
  invScale i := ((h.invScale i).shrink hr).mono hm
  wt i := (h.wt i).trans hm

theorem Hit.eval_origin (h : T.Hit b x y) :
    (T.node (origin b)).eval (if b then y else x) = x := by
  cases b
  · rfl
  · exact Forward.eval h

theorem Cost.fee (h : T.Cost (if b then y else x) r M) (hh : T.Hit b x y) :
    T.Fee b x r M M := by
  have hc : (if b then y else x).1 = x.1 :=
    by simpa only [Arr.fst_eval] using congrArg Prod.fst hh.eval_origin
  refine ⟨h.length, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, h.wt⟩
  · exact hh.eval_origin ▸ h.eval (origin b) i
  · exact hh.eval_origin ▸ h.K (origin b) i
  · rw [← hc]; exact h.scale i
  · rw [← hc]; exact h.invScale i

/-- Evaluate the second prefix after the first trip. We need a motion
bound at the working radius only for the *completed* first trip. Thus in a
chain of links the loss of radius needn't accumulate according to worst
costs of all their prefixes. -/
theorem Fee.concat
    (ht : T.Fee b x r M B)
    (hs : S.Fee b ((T.map b).eval x) r' M B')
    (h : T.finish b = S.start b)
    (hr : 0 < r') (hr' : r ≤ r')
    (hm : ABound r (fun w => (T.map b).eval w - (T.map b).eval x) x r') :
    (T.concat b S).Fee b x r M (B+B') := by
  have hb : B ≤ B+B' := le_add_of_nonneg_right ((Nat.cast_nonneg _).trans hs.length)
  have hb' : B' ≤ B+B' := le_add_of_nonneg_left ((Nat.cast_nonneg _).trans ht.length)
  refine ⟨?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [length_concat, Nat.cast_add]
    exact add_le_add ht.length hs.length
  · rcases toStop_concat h i with ⟨j, hj, -⟩ | ⟨j, hj, -⟩
    · rw [hj]
      exact ht.eval j
    · rw [hj]
      exact (hs.eval j).comp hm hr
  · rcases toStop_concat h i with ⟨j, hj, -⟩ | ⟨j, hj, -⟩
    · rw [hj]
      exact (ht.K j).mono hb
    · rw [hj]
      have hk : ABound r (T.map b).K x B := by rw [← toStop_end]; exact ht.K _
      exact hk.add ((hs.K j).comp hm hr)
  · rcases toStop_concat h i with ⟨j, -, hj⟩ | ⟨j, -, hj⟩
    · rw [hj]
      exact (ht.scale j).mono hb
    · rw [hj]
      exact ((hs.scale j).shrink hr').mono hb'
  · rcases toStop_concat h i with ⟨j, -, hj⟩ | ⟨j, -, hj⟩
    · rw [hj]
      exact (ht.invScale j).mono hb
    · rw [hj]
      exact ((hs.invScale j).shrink hr').mono hb'
  · rcases toStop_concat h i with ⟨j, -, hj⟩ | ⟨j, -, hj⟩
    · rw [hj]; exact (ht.wt j).trans hb
    · rw [hj]; exact (hs.wt j).trans hb'

end

variable {ι κ : Type*} {pool : Atom d → Prop} {τ σ : ι → ℝ} {k j : ℕ}
  {l : Filter ι} {t u : ι → Trip d} {b : Bool} {x y z x' y' : ι → Loc d}

namespace Safe

theorem comp (h : Safe pool τ k l t b x y) {m : Filter κ} {f : κ → ι} (hf : Tendsto f m l) :
    Safe pool (fun i => τ (f i)) k m (fun i => t (f i)) b (fun i => x (f i)) (fun i => y (f i)) := by
  obtain ⟨s, hfin, hp, hs⟩ := h.stock
  obtain ⟨r, hr, C, hc, hb⟩ := h.cost
  exact ⟨hf.eventually h.unit, hf.eventually h.hit, ⟨s, hfin, hp, hf.eventually hs⟩,
    ⟨r, hr, C, hc, hf.eventually hb⟩⟩

theorem congr (h : Safe pool τ k l t b x y)
    (ht : t =ᶠ[l] u) (hx : x =ᶠ[l] x') (hy : y =ᶠ[l] y') :
    Safe pool τ k l u b x' y' := by
  obtain ⟨s, hfin, hp, hs⟩ := h.stock
  obtain ⟨r, hr, C, hc, hb⟩ := h.cost
  refine ⟨h.unit, ?_, ⟨s, hfin, hp, ?_⟩, ⟨r, hr, C, hc, ?_⟩⟩
  · filter_upwards [ht, hx, hy, h.hit] with i hi ei fi gi
    rwa [← hi, ← ei, ← fi]
  · filter_upwards [ht, hs] with i hi gi
    rwa [← hi]
  · filter_upwards [ht, hx, hy, hb] with i hi ei fi gi
    rwa [← hi, ← ei, ← fi]

theorem of_le (h : Safe pool τ k l t b x y)
    (hs : ∀ᶠ i in l, σ i ∈ Set.Ioc 0 1)
    (hle : ∀ᶠ i in l, σ i ^ j ≤ τ i ^ k) :
    Safe pool σ j l t b x y := by
  obtain ⟨r, hr, C, hc, hb⟩ := h.cost
  refine ⟨hs, h.hit, h.stock, ⟨r, hr, C, hc, ?_⟩⟩
  filter_upwards [hs, hle, hb] with i hi ei gi
  exact gi.mono (mul_le_mul_of_nonneg_left ei hr.le)
    (mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hi.1 _) ei) hc.le)

theorem mono (h : Safe pool τ k l t b x y) (hle : k ≤ j) :
    Safe pool τ j l t b x y :=
  h.of_le h.unit (h.unit.mono fun _ hi => pow_le_pow_of_le_one hi.1.le hi.2 hle)

end Safe

namespace Slim

theorem comp (h : Slim pool τ k l t b x y) {m : Filter κ} {f : κ → ι} (hf : Tendsto f m l) :
    Slim pool (fun i => τ (f i)) k m (fun i => t (f i)) b (fun i => x (f i)) (fun i => y (f i)) := by
  obtain ⟨s, hfin, hp, hs⟩ := h.stock
  obtain ⟨r, hr, C, hc, hb⟩ := h.cost
  exact ⟨hf.eventually h.unit, hf.eventually h.hit, ⟨s, hfin, hp, hf.eventually hs⟩,
    ⟨r, hr, C, hc, hf.eventually hb⟩⟩

theorem congr (h : Slim pool τ k l t b x y)
    (ht : t =ᶠ[l] u) (hx : x =ᶠ[l] x') (hy : y =ᶠ[l] y') :
    Slim pool τ k l u b x' y' := by
  obtain ⟨s, hfin, hp, hs⟩ := h.stock
  obtain ⟨r, hr, C, hc, hb⟩ := h.cost
  refine ⟨h.unit, ?_, ⟨s, hfin, hp, ?_⟩, ⟨r, hr, C, hc, ?_⟩⟩
  · filter_upwards [ht, hx, hy, h.hit] with i hi ei fi gi
    rwa [← hi, ← ei, ← fi]
  · filter_upwards [ht, hs] with i hi gi
    rwa [← hi]
  · filter_upwards [ht, hx, hy, hb] with i hi ei fi gi
    rwa [← hi, ← ei]

theorem of_le (h : Slim pool τ k l t b x y)
    (hs : ∀ᶠ i in l, σ i ∈ Set.Ioc 0 1)
    (hle : ∀ᶠ i in l, σ i ^ j ≤ τ i ^ k) :
    Slim pool σ j l t b x y := by
  obtain ⟨r, hr, C, hc, hb⟩ := h.cost
  refine ⟨hs, h.hit, h.stock, ⟨r, hr, C, hc, ?_⟩⟩
  filter_upwards [hs, hle, hb] with i hi ei gi
  exact gi.mono le_rfl le_rfl
    (mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hi.1 _) ei) hc.le)

theorem mono (h : Slim pool τ k l t b x y) (hle : k ≤ j) :
    Slim pool τ j l t b x y :=
  h.of_le h.unit (h.unit.mono fun _ hi => pow_le_pow_of_le_one hi.1.le hi.2 hle)

end Slim

theorem Safe.reverse (h : Safe pool τ k l t b x y) :
    Safe pool τ k l t (!b) y x := by
  refine ⟨h.unit, h.hit.mono (fun _ hi => hi.reverse), h.stock, ?_⟩
  cases b <;> exact h.cost

/-- A finite stock of allowed atoms capturing this family. -/
@[expose] def Stock (pool : Atom d → Prop) (l : Filter ι) (t : ι → Trip d) : Prop :=
  ∃ s : Set (Atom d), s.Finite ∧ (∀ a ∈ s, pool a) ∧ ∀ᶠ i in l, ∀ a ∈ (t i).word, a ∈ s

theorem Stock.concat (ht : Stock pool l t) (hu : Stock pool l u) (b : Bool) :
    Stock pool l (fun i => (t i).concat b (u i)) := by
  obtain ⟨s, hs, hp, ht⟩ := ht
  obtain ⟨v, hv, hq, hu⟩ := hu
  refine ⟨s ∪ v, hs.union hv, fun a h => h.elim (hp _) (hq _), ?_⟩
  filter_upwards [ht, hu] with i hi hj
  exact fun a ha => (mem_concat.mp ha).imp (hi _) (hj _)

theorem Slim.concat (ht : Slim pool τ k l t b x y) (hu : Slim pool τ k l u b y z)
    (h : ∀ᶠ i in l, (t i).finish b = (u i).start b) :
    Slim pool τ k l (fun i => (t i).concat b (u i)) b x z := by
  refine ⟨ht.unit, ?_, Stock.concat ht.stock hu.stock _, ?_⟩
  · filter_upwards [ht.hit, hu.hit, h] with i hi hj hk
    exact hi.concat hj hk
  obtain ⟨r, hr, C, hc, hC⟩ := ht.cost
  obtain ⟨s, hs, D, hd, hD⟩ := hu.cost
  have he : 0 < 2 * C := mul_pos zero_lt_two hc
  let δ := min (min r s) (s*r/(2*C))
  have hδ : 0 < δ := lt_min (lt_min hr hs) (div_pos (mul_pos hs hr) he)
  have hdr : δ ≤ r := min_le_of_left_le (min_le_left ..)
  have hds : δ ≤ s := min_le_of_left_le (min_le_right ..)
  refine ⟨δ, hδ, C+D, add_pos hc hd, ?_⟩
  filter_upwards [ht.hit, hC, hD, h] with i hit hi hj hk
  rw [add_mul]
  rw [← hit.eval] at hj
  refine Fee.concat (hi.mono hdr (le_add_of_nonneg_right hd.le) le_rfl)
    (hj.mono le_rfl (le_add_of_nonneg_left hc.le) le_rfl) hk hs hds ?_
  rw [← toStop_end]
  refine ((hi.eval _).variation hdr).mono ((div_le_iff₀ hr).mpr ?_)
  exact (le_div_iff₀' he).mp (min_le_right ..)

theorem Safe.fee (h : Safe pool τ k l t b x y) :
    ∃ r > 0, ∃ C > 0, ∀ᶠ i in l,
      (t i).Fee b (x i) (r * τ i ^ k) (C * (τ i ^ k)⁻¹) (C * (τ i ^ k)⁻¹) := by
  obtain ⟨r, hr, C, hc, hb⟩ := h.cost
  exact ⟨r, hr, C, hc, (hb.and h.hit).mono fun _ hh => hh.1.fee hh.2⟩

/-! Convenient prefix estimates -/

namespace Slim

variable (h : Slim pool τ k l t b x y) (s : ι → Stop)
include h

theorem eval :
    AEst l x (fun _ => 1) (fun i => ((t i).toStop b (s i)).eval) 1 := by
  obtain ⟨r, hr, C, hc, hb⟩ := h.cost
  refine ⟨Eventually.of_forall fun _ => one_pos, r, hr, C, hc, hb.mono fun i hh => ?_⟩
  simp only [Pi.one_apply, abs_one, mul_one]
  exact hh.eval _

theorem K :
    AEst l x (fun _ => 1) (fun i => ((t i).toStop b (s i)).K) (fun i => (τ i ^ k)⁻¹) := by
  obtain ⟨r, hr, C, hc, hb⟩ := h.cost
  refine ⟨Eventually.of_forall fun _ => one_pos, r, hr, C, hc, ?_⟩
  filter_upwards [hb, h.unit] with i hi hp
  rw [mul_one, abs_of_pos (inv_pos.mpr (pow_pos hp.1 k))]
  exact hi.K _

theorem map_eval :
    AEst l x (fun _ => 1) (fun i => ((t i).map b).eval) 1 := by
  simpa only [toStop_end] using h.eval (fun _ => origin (!b))

theorem map_K :
    AEst l x (fun _ => 1) (fun i => ((t i).map b).K) (fun i => (τ i ^ k)⁻¹) := by
  simpa only [toStop_end] using h.K (fun _ => origin (!b))

end Slim

namespace Safe

variable (h : Safe pool τ k l t b x y) (s : ι → Stop)
include h

theorem eval :
    AEst l x (fun i => τ i ^ k) (fun i => ((t i).toStop b (s i)).eval)
      (fun i => (τ i ^ k)⁻¹) := by
  obtain ⟨r, hr, C, hc, hb⟩ := h.fee
  refine ⟨h.unit.mono (fun _ hp => pow_pos hp.1 k), r, hr, C, hc, ?_⟩
  filter_upwards [hb, h.unit] with i hi hp
  rw [abs_of_pos (inv_pos.mpr (pow_pos hp.1 k))]
  exact hi.eval _

theorem K :
    AEst l x (fun i => τ i ^ k) (fun i => ((t i).toStop b (s i)).K)
      (fun i => (τ i ^ k)⁻¹) := by
  obtain ⟨r, hr, C, hc, hb⟩ := h.fee
  refine ⟨h.unit.mono (fun _ hp => pow_pos hp.1 k), r, hr, C, hc, ?_⟩
  filter_upwards [hb, h.unit] with i hi hp
  rw [abs_of_pos (inv_pos.mpr (pow_pos hp.1 k))]
  exact hi.K _

theorem map_eval :
    AEst l x (fun i => τ i ^ k) (fun i => ((t i).map b).eval)
      (fun i => (τ i ^ k)⁻¹) := by
  simpa only [toStop_end] using h.eval (fun _ => origin (!b))

theorem map_K :
    AEst l x (fun i => τ i ^ k) (fun i => ((t i).map b).K)
      (fun i => (τ i ^ k)⁻¹) := by
  simpa only [toStop_end] using h.K (fun _ => origin (!b))

end Safe
end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Trip

/-!
## Bookkeeping of the additive cost

A fixed-tube bound on K for a trip (including arbitrary marks) follows
by adding the cost of each atom, provided:

* fixed-tube bounds on the reduced maps (including arbitrary marks),
* fixed-tube K bounds for the endpoint anchors,
* finite valid atom stock.

Thus the cost of all prefixes can be obtained without composing a long
chain of K estimates or tracking constants of integration. This section
packages this simple argument into a criterion for `Trip.Slim`.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Trip
open Filter

variable {d : ℕ} {T : Trip d} {b : Bool}

/-! ### K across marks -/

theorem toStop_succ {n : ℕ} {a} (h : T.word[n]? = some a) :
    T.toStop b (.mark (n+1)) = a.map * T.toStop b (.mark n) := by
  rw [← between_succ h, toStop, toStop, between_mul]

theorem Hit.at_core {x y : Loc d} (hh : T.Hit b x y) {n : ℕ} {a}
    (h : T.word[n]? = some a) :
    (T.toStop b (.mark n)).eval x ∈ a.core := by
  rw [← hh.eval_origin, toStop, between, Arr.eval_mul, Arr.eval_inv_eval]
  exact hh.forward.core h

theorem toStop_last (T : Trip d) (b) :
    T.toStop b (T.first (!b)) = (T.finish b).push * T.map b := by
  rw [← start_not, ← toStop_first, toStop_not, inv_mul_cancel_right]

private theorem variation {x : Loc d} {r C : ℝ} (hc : 0 ≤ C)
    (ha : ∀ {n a}, T.word[n]? = some a →
      ABound r (a.map.K ∘ (T.toStop b (.mark n)).eval) x C)
    (n) :
    ABound r (fun z => (T.toStop b (.mark n)).K z - (T.toStop b (.mark 0)).K z) x
      (T.word.length * C) := by
  suffices h : ∀ n ≤ T.word.length, ABound r
      (fun z => (T.toStop b (.mark n)).K z - (T.toStop b (.mark 0)).K z) x (n*C) by
    rcases le_total n T.word.length with hn | hn
    · exact (h n hn).mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hc)
    · change ABound _ (fun z => (T.pref n * _).K z - _) _ _
      rw [pref_of_ge hn]
      exact h _ le_rfl
  intro k hk
  induction k with
  | zero =>
    simp only [sub_self, Nat.cast_zero, zero_mul]
    exact ABound.zero
  | succ k ih =>
    have e := List.getElem?_eq_getElem (show k < T.word.length from hk)
    rw [Nat.cast_succ, add_mul, one_mul, toStop_succ e]
    refine ((ih (Nat.le_of_succ_le hk)).add (ha e)).congr fun z _ => ?_
    exact add_sub_right_comm _ _ _

/-! ### Constructing a Fee -/

private structure Gauge (g : Prim d) (p : Param) (r B : ℝ) : Prop where
  scale : ABound r g.scale p B
  invScale : ABound r g.scale⁻¹ p B
  wt : ‖g.wt‖ ≤ B

private theorem Gauge.mono {g : Prim d} {p r B s C} (h : Gauge g p r B)
    (hs : s ≤ r) (hc : B ≤ C) :
    Gauge g p s C :=
  ⟨(h.scale.shrink hs).mono hc, (h.invScale.shrink hs).mono hc, h.wt.trans hc⟩

private theorem gauge_epoch {p r B} (ho : 1 ≤ B) (hw : ‖(epochPrim d).wt‖ ≤ B) :
    Gauge (epochPrim d) p r B :=
  ⟨(ABound.const (1 : ℝ)).mono (by rw [norm_one]; exact ho),
    (ABound.const (1 : ℝ)⁻¹).mono (by rw [inv_one, norm_one]; exact ho), hw⟩

private theorem cases_stop (b : Bool) (i : Stop) :
    i = origin b ∨ i = origin (!b) ∨ ∃ n, i = .mark n := by
  cases i with
  | source => cases b; exact .inl rfl; exact .inr (.inl rfl)
  | target => cases b; exact .inr (.inl rfl); exact .inl rfl
  | mark n => exact .inr (.inr ⟨n, rfl⟩)

private theorem build_fee {x y : Loc d} {R M : ℝ}
    (hr : 1 ≤ R) (hw : ‖(epochPrim d).wt‖ ≤ R) (hm : 1 ≤ M)
    (hh : T.Hit b x y)
    (hl : T.word.length ≤ R * M)
    (hx : ABound R⁻¹ id x R)
    (he : ABound R⁻¹ (T.map b).eval x R)
    (hp : ∀ n, ABound R⁻¹ (T.toStop b (.mark n)).eval x R)
    (ha : ∀ a ∈ T.word, ∀ w ∈ a.core, ABound R⁻¹ a.map.K w R)
    (gs : Gauge (T.start b).prim x.1 R⁻¹ (R*M))
    (gt : Gauge (T.finish b).prim y.1 R⁻¹ (R*M))
    (ks : ABound R⁻¹ (T.start b).push.K x R)
    (kt : ABound R⁻¹ (T.finish b).push.K y R) :
    T.Fee b x ((2*R^3)⁻¹) (4*R^2) (4*R^2 * M) := by
  obtain rfl := hh.eval.symm
  have hR : 0 < R := one_pos.trans_le hr
  let r := (2*R^3)⁻¹
  have hs : r ≤ R⁻¹ := by est +zeta [hr]
  have hmotion (f : Loc d → Loc d) (hf : ABound R⁻¹ f x R) :
      ABound r (fun z => f z - f x) x R⁻¹ :=
    (hf.variation hs).mono (by est +zeta [hr])
  have hvar := variation hR.le fun {n a} h =>
    (ha a (List.mem_of_getElem? h) _ (hh.at_core h)).comp (hmotion _ (hp n))
      (inv_pos.mpr hR)

  have hk (n) : ABound r (T.toStop b (.mark n)).K x (3*R^2 * M) := by
    -- start + (mark n - mark 0) - (start - mark 0)
    refine (((ks.shrink hs).add (hvar n)).sub
      (hvar (if b then T.word.length else 0))).mono ?_ |>.congr ?_
    · est [hr, hm, hl]
    intro z _
    rw [← toStop_first, first]
    exact (show ∀ a b c : ℝ, a = b + (a - c) - (b - c) from fun _ _ _ => by abel) _ _ _
  have hg (i) : Gauge (T.prim i) x.1 r (4*R^2*M) := by
    suffices h : Gauge (T.prim i) x.1 R⁻¹ (R*M) from h.mono hs (by est [hr, hm])
    rcases cases_stop b i with rfl | rfl | ⟨_, rfl⟩
    · rwa [prim_origin]
    · rw [prim_end]; exact gt
    · exact gauge_epoch (by est [hr, hm]) (hw.trans (by est [hr, hm]))
  refine ⟨hl.trans (by est [hr, hm]), fun i => ?_, fun i => ?_, fun i => (hg i).scale,
    fun i => (hg i).invScale, fun i => (hg i).wt⟩
  · suffices h : ABound R⁻¹ (T.toStop b i).eval x R from (h.shrink hs).mono (by est [hr])
    rcases cases_stop b i with rfl | rfl | ⟨_, rfl⟩
    · rw [toStop_self]; exact hx
    · rwa [toStop_end]
    · exact hp _
  · rcases cases_stop b i with rfl | rfl | ⟨_, rfl⟩
    · rw [toStop_self]
      exact ABound.zero.mono (by est [hr, hm])
    · rw [toStop_end]
      have hlast : ABound r (T.toStop b (T.first (!b))).K x _ := hk _
      rw [toStop_last] at hlast
      refine ((hlast.sub (kt.comp (hmotion _ he) (inv_pos.mpr hR))).mono
        (by est [hr, hm])).congr fun z _ => ?_
      exact (add_sub_cancel_right ..).symm
    · exact (hk _).mono (by est [hr, hm])

/-! ### Uniform estimates -/

private theorem grow {r C : ℝ} (hr : 0 < r) :
    ∀ᶠ R in atTop, R⁻¹ ≤ r ∧ C ≤ R := by
  filter_upwards [eventually_ge_atTop r⁻¹, eventually_ge_atTop C] with R hs hc
  exact ⟨(inv_anti₀ (inv_pos.mpr hr) hs).trans_eq (inv_inv _), hc⟩

variable {ι : Type*} {τ : ι → ℝ} {k : ℕ} {l : Filter ι}

/-- Endpoint bookkeeping for the mark criterion. -/
structure Book (τ : ι → ℝ) (k : ℕ) (l : Filter ι) (a : ι → Anchor d)
    (x : ι → Loc d) : Prop where
  level : ∀ᶠ i in l, (a i).prim.wt = 0
  scale : AEst l (fun i => (x i).1) 1 (fun i => (a i).prim.scale) (fun i => (τ i ^ k)⁻¹)
  invScale : AEst l (fun i => (x i).1) 1 (fun i => (a i).prim.scale⁻¹) (fun i => (τ i ^ k)⁻¹)
  K : AEst l x 1 (fun i => (a i).push.K) 1

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {x : ι → E} {f : ι → E → F}

private theorem tail {s} (h : AEst l x 1 f s) :
    ∀ᶠ R in atTop, ∀ᶠ i in l, ABound R⁻¹ (f i) (x i) (R * |s i|) := by
  obtain ⟨-, r, hr, C, -, h⟩ := h
  filter_upwards [grow (C := C) hr] with R hR
  filter_upwards [h] with i hi
  rw [Pi.one_apply, mul_one] at hi
  exact (hi.shrink hR.1).mono (mul_le_mul_of_nonneg_right hR.2 (abs_nonneg _))

private theorem tail_one (h : AEst l x 1 f 1) :
    ∀ᶠ R in atTop, ∀ᶠ i in l, ABound R⁻¹ (f i) (x i) R := by
  simpa only [Pi.one_apply, abs_one, mul_one] using tail h

end

variable {x y : ι → Loc d} {pool : Atom d → Prop} {t : ι → Trip d}

private theorem book_tail {a} (h : Book τ k l a x) (hu : ∀ᶠ i in l, τ i ∈ Set.Ioc 0 1) :
    ∀ᶠ R in atTop, ∀ᶠ i in l, Gauge (a i).prim (x i).1 R⁻¹ (R * (τ i ^ k)⁻¹) ∧
      ABound R⁻¹ (a i).push.K (x i) R := by
  filter_upwards [tail h.scale, tail h.invScale, tail_one h.K, eventually_ge_atTop 0]
    with R hs hi hk hr
  filter_upwards [hu, hs, hi, hk, h.level] with i hu hs hi hk hw
  have hp := inv_pos.mpr (pow_pos hu.1 k)
  rw [abs_of_pos hp] at hs hi
  refine ⟨⟨hs, hi, ?_⟩, hk⟩
  rw [hw, norm_zero]
  exact mul_nonneg hr hp.le

private theorem stock_tail (hs : Stock pool l t)
    (hh : ∀ᶠ i in l, (t i).Hit b (x i) (y i)) :
    ∀ᶠ R in atTop, ∀ᶠ i in l, ∀ a ∈ (t i).word, ∀ w ∈ a.core, ABound R⁻¹ a.map.K w R := by
  obtain ⟨s, hs, -, hw⟩ := hs
  have : ∀ᶠ R in atTop, ∀ a ∈ s, a.Valid → ∀ w ∈ a.core, ABound R⁻¹ a.map.K w R := by
    refine (eventually_all_finite hs).mpr fun a _ => ?_
    by_cases ha : a.Valid
    · obtain ⟨r, hr, C, -, h⟩ := exists_aBound_compact (fun w hw => (ha.2 w hw).analytic_K) ha.1
      filter_upwards [grow (C := C) hr] with R hR _ w hw
      exact ((h w hw).shrink hR.1).mono hR.2
    · exact Eventually.of_forall fun _ hx => (ha hx).elim
  filter_upwards [this] with R hR
  filter_upwards [hw, hh] with i hw hh a ha
  exact hR a (hw a ha) (hh.valid a ha)

/-- Build slimness by tracking only reduced prefixes and endpoint lifts.
`hp` is a version of `AEst` uniform also over all physical marks. -/
theorem slim_of_marks (hu : ∀ᶠ i in l, τ i ∈ Set.Ioc 0 1)
    (hh : ∀ᶠ i in l, (t i).Hit b (x i) (y i))
    (hs : Stock pool l t)
    (hl : ∃ C : ℝ, ∀ᶠ i in l, (t i).word.length ≤ C * (τ i ^ k)⁻¹)
    (hx : AEst l x 1 (fun _ => id) 1)
    (he : AEst l x 1 (fun i => ((t i).map b).eval) 1)
    (hp : ∃ r > 0, ∃ C, ∀ᶠ i in l, ∀ n,
      ABound r ((t i).toStop b (.mark n)).eval (x i) C)
    (hb : Book τ k l (fun i => (t i).start b) x)
    (hd : Book τ k l (fun i => (t i).finish b) y) :
    Slim pool τ k l t b x y := by
  obtain ⟨C, hC⟩ := hl
  obtain ⟨r, hr, D, hp⟩ := hp
  suffices h : ∀ᶠ R in atTop, ∀ᶠ i in l,
      (t i).Fee b (x i) ((2*R^3)⁻¹) (4*R^2) (4*R^2 * (τ i ^ k)⁻¹) by
    obtain ⟨R, hr, hR⟩ := ((eventually_gt_atTop (0 : ℝ)).and h).exists
    exact ⟨hu, hh, hs, _, by est [hr], _, by est [hr], hR⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop C, grow (C := D) hr,
    eventually_ge_atTop ‖(epochPrim d).wt‖, tail_one hx, tail_one he,
    book_tail hb hu, book_tail hd hu, stock_tail hs hh]
    with R hr hc hg hw hx he hb hd ha
  filter_upwards [hu, hh, hC, hx, he, hp, hb, hd, ha] with i hu hh hl hx he hp hb hd ha
  have hm := inv_anti₀ (pow_pos hu.1 k) (pow_le_one₀ hu.1.le hu.2)
  rw [inv_one] at hm
  exact build_fee hr hw hm hh
    (hl.trans (mul_le_mul_of_nonneg_right hc (zero_le_one.trans hm))) hx he
    (fun n => ((hp n).shrink hg.1).mono hg.2) ha hb.1 hd.1 hb.2 hd.2

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Trip

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Trip
open Filter

variable {d : ℕ}

/-! ### The inverse estimate

Work with one number `R` sufficiently large depending on dimension, with
`R` also bounding the reciprocal tube width, gauges, and eval/primitive
estimates. We don't optimize powers; e.g. the derivative-inverse bound takes
two factors of the derivative size (one from the symplectic transpose, one
from the parameter columns), the ratio of scales, and fixed constants,
all paid out of `R^9`.
-/

section

open scoped FastNormed
open Symp

private theorem norm_scalar {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (a : ℝ) (x : G) : ‖a • x‖ = ‖a‖ * ‖x‖ := norm_smul ..

private theorem norm_adjoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {Ω : Bil E} (h : IsSymp Ω) {A : E →L[ℝ] E} {s t R : ℝ} (hA : A.IsInvertible)
    (hp : Preserves (s • Ω) (t • Ω) A)
    (hs : 0 < s) (hs' : ‖s⁻¹‖ ≤ R) (ht : ‖t‖ ≤ R) (ha : ‖A‖ ≤ R^2)
    (ho : ‖Ω‖ ≤ R) (hi : ‖Ω.inverse‖ ≤ R) :
    ‖A.inverse‖ ≤ R^6 := by
  let σ := (s⁻¹*t) • Ω
  have he : Preserves Ω σ A := by
    have := hp.smul s⁻¹
    rwa [smul_smul, smul_smul, inv_mul_cancel₀ hs.ne', one_smul] at this
  have hσ : ‖σ‖ ≤ R^3 := by
    refine (norm_scalar (s⁻¹*t) Ω).le.trans ?_
    rw [norm_mul]
    est [hs', ht, ho]
  rw [← he.spAdj_eq h hA, spAdj]
  refine (Ω.inverse.opNorm_comp_le _).trans ?_
  rw [ContinuousLinearMap.opNorm_flip]
  have hm := σ.flip.opNorm_comp_le A
  rw [ContinuousLinearMap.opNorm_flip] at hm
  est [hm, hi, ha, hσ]

private theorem norm_block
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F]
    {L : E × F →L[ℝ] E × F} {A : F →L[ℝ] F} {R : ℝ}
    (hr : 64 ≤ R) (hl : L.IsInvertible) (ha : A.IsInvertible)
    (hf : ∀ v, (L v).1 = v.1) (hs : ∀ z, A z = (L (0, z)).2)
    (hL : ‖L‖ ≤ R^2) (hA : ‖A‖ ≤ R^2 → ‖A.inverse‖ ≤ R^6) :
    ‖L.inverse‖ ≤ R^9 := by
  have ha' : ‖A‖ ≤ R^2 := A.opNorm_le_bound (sq_nonneg _) fun z => by
    rw [hs]
    refine (norm_snd_le _).trans ((L.le_opNorm _).trans ?_)
    rw [Prod.norm_def]
    simp only [norm_zero, max_eq_right (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right hL (norm_nonneg _)
  apply L.inverse.opNorm_le_bound (pow_nonneg (by est [hr]) _)
  intro w
  obtain ⟨v, rfl⟩ := hl.surjective w
  rw [hl.inverse_apply_self, Prod.norm_def]
  have he : ‖v.1‖ ≤ ‖L v‖ := by rw [← hf v]; exact norm_fst_le _
  refine max_le (he.trans (le_mul_of_one_le_left (norm_nonneg _)
    (one_le_pow₀ (by est [hr])))) ?_
  rw [← ha.inverse_apply_self v.2]
  refine (A.inverse.le_opNorm _).trans ?_
  have hz : ‖A v.2‖ ≤ R^3 * ‖L v‖ := by
    rw [hs]
    apply (norm_snd_le _).trans
    rw [show (0, v.2) = v - (v.1, 0) from Prod.ext (sub_self _).symm (sub_zero _).symm,
      map_sub]
    have hm := L.le_opNorm (v.1, 0)
    have h0 : ‖(v.1, (0 : F))‖ = ‖v.1‖ := by simp [Prod.norm_def]
    rw [h0] at hm
    est [hm, he, hL, hr]
  est [hz, hA ha']

private def floorR (d : ℕ) : ℝ := max 64 (max ‖std d‖ ‖(std d).inverse‖)

variable {s t : Prim d} {A : Arr d} {x : Loc d} {R : ℝ}

private theorem norm_inverse (h : A.Reg s t x) (hr : floorR d ≤ R)
    (hs : ‖(s.scale x.1)⁻¹‖ ≤ R) (ht : ‖t.scale x.1‖ ≤ R)
    (he : ABound R⁻¹ A.eval x R) :
    ‖(fderiv ℝ A.eval x).inverse‖ ≤ R^9 := by
  rw [floorR, max_le_iff, max_le_iff] at hr
  have hp : IsSymp (std d) := (isSymp_canon _).pull (pcIso d).bijective
  refine norm_block hr.1 h.invertible_eval h.invertible_red
    (fun v => by rw [h.fderiv_eval]) (fun z => by rw [h.fderiv_eval, h.fderiv_red])
    ?_ (fun ha => norm_adjoint hp h.invertible_red h.symp h.source.1 hs ht ha hr.2.1 hr.2.2)
  have : 0 < R := by est [hr.1]
  exact (he.norm_fderiv_le (inv_pos.mpr this)).trans (by rw [div_inv_eq_mul, sq])

private theorem tiny {a : ℝ} {m n : ℕ} (hr : 64 ≤ R) (ha : a ≤ R^m)
    (hm : m+n ≤ 100) :
    a * (R^100)⁻¹ ≤ (R⁻¹)^n := by
  have ho : 1 ≤ R := by est [hr]
  have hp := one_pos.trans_le ho
  rw [inv_pow, ← div_eq_mul_inv, ← one_div (R^n), div_le_div_iff₀
    (pow_pos hp _) (pow_pos hp _), one_mul]
  refine (mul_le_mul_of_nonneg_right ha (pow_pos hp _).le).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ ho hm

private theorem reverse_estimate (h : A.Reg s t x) (hr : floorR d ≤ R)
    (hs : ‖(s.scale x.1)⁻¹‖ ≤ R) (ht : ‖t.scale x.1‖ ≤ R)
    (he : ABound R⁻¹ A.eval x R) :
    ABound (R^100)⁻¹ (fun y => A⁻¹.eval y - A⁻¹.eval (A.eval x)) (A.eval x) R⁻¹ := by
  have hn := norm_inverse h hr hs ht he
  have hl : 64 ≤ R := (le_max_left _ _).trans hr
  have hp : 0 < R := by est [hl]
  have hs (a : ℝ) (ha : a ≤ R) : a*R^9*(R^100)⁻¹ ≤ R⁻¹ := by
    rw [← pow_one R⁻¹]
    apply tiny (m := 10) hl _ (by decide)
    rw [pow_succ' R 9]
    exact mul_le_mul_of_nonneg_right ha (pow_pos hp _).le
  have he' : 64 * R * (R^9)^2 ≤ R^20 := by
    rw [← pow_mul, mul_assoc, ← pow_succ']
    rw [pow_succ' R 19]
    exact mul_le_mul_of_nonneg_right hl (pow_pos hp _).le
  obtain ⟨ha, hb⟩ := he.inverse (inv_pos.mpr hp) (pow_pos hp _) h.invertible_eval hn
    (inv_pos.mpr (pow_pos hp _)) (hs _ (by est [hl])) (tiny hl he' (by decide))
  rw [Arr.eval_inv_eval]
  refine (ha.mono (hs _ (by est [hl]))).congr fun y hy => ?_
  exact congrArg (· - x) ((congrArg _ (hb y hy).1.symm).trans (A.eval_inv_eval _))

variable {T : Trip d} {y : Loc d} {b : Bool}

private theorem upgrade (hr : floorR d ≤ R) (hh : T.Hit b x y) (h : T.Fee b x R⁻¹ R R) :
    T.Cost (if b then y else x) (R^100)⁻¹ (R^100) := by
  have hl : 64 ≤ R := (le_max_left _ _).trans hr
  have ho : 1 ≤ R := by est [hl]
  have hp := inv_pos.mpr (one_pos.trans_le ho)
  have hRR : R ≤ R^100 := le_self_pow₀ ho (by decide)
  have h' := h.mono (inv_anti₀ (one_pos.trans_le ho) hRR) hRR hRR
  have hf : (if b then y else x).1 = x.1 := by
    simpa only [Arr.fst_eval] using congrArg Prod.fst hh.eval_origin
  have he (i) : (T.node i).eval (if b then y else x) = (T.toStop b i).eval x := by
    conv_rhs => rw [← hh.eval_origin]
    rw [toStop, between, Arr.eval_mul, Arr.eval_inv_eval]
  have hi (i) := reverse_estimate (hh.reg_toStop i) hr
    (by rw [← prim_origin]; exact (h.invScale _).norm_le hp)
    ((h.scale i).norm_le hp) (h.eval i)
  refine ⟨h'.length, fun i j => ?_, fun i j => ?_, fun i => ?_, fun i => ?_, h'.wt⟩
  · have hj := h.eval j
    rw [← (T.toStop b i).eval_inv_eval x] at hj
    rw [he i, T.between_eq b]
    exact (hj.comp (hi i) hp).mono hRR
  · have hj := (h.K i).neg.add (h.K j)
    rw [← (T.toStop b i).eval_inv_eval x] at hj
    have h2 : R + R ≤ R^100 := (show R + R ≤ R^2 by est [hl]).trans
      (pow_le_pow_right₀ ho (by decide))
    rw [he i, T.between_eq b]
    exact (hj.comp (hi i) hp).mono h2
  · rw [hf]
    exact h'.scale i
  · rw [hf]
    exact h'.invScale i

end

/-! ### Apply to trip families -/

private theorem choose_cost {r : ℝ} (hr : 0 < r) (C floor : ℝ) (k : ℕ) :
    ∃ D > 0, ∀ t : ℝ, t ∈ Set.Ioc 0 1 →
      let R := D * (t^k)⁻¹
      floor ≤ R ∧ R⁻¹ ≤ r * t^k ∧ C * (t^k)⁻¹ ≤ R := by
  let D := max (max floor C) r⁻¹
  have hdr : r⁻¹ ≤ D := le_max_right ..
  have hd := (inv_pos.mpr hr).trans_le hdr
  refine ⟨D, hd, fun t ht => ?_⟩
  have hp := pow_pos ht.1 k
  have hl := pow_le_one₀ ht.1.le ht.2 (n := k)
  have hi := inv_anti₀ hp hl
  rw [inv_one] at hi
  refine ⟨(le_max_of_le_left (le_max_left ..)).trans (le_mul_of_one_le_right hd.le hi),
    ?_, mul_le_mul_of_nonneg_right (le_max_of_le_left (le_max_right ..)) (inv_nonneg.mpr hp.le)⟩
  rw [mul_inv, inv_inv]
  have := inv_anti₀ (inv_pos.mpr hr) hdr
  rw [inv_inv] at this
  exact mul_le_mul_of_nonneg_right this hp.le

variable {ι : Type*} {pool : Atom d → Prop} {τ : ι → ℝ} {k : ℕ}
  {l : Filter ι} {t u : ι → Trip d} {b : Bool} {x y z : ι → Loc d}

theorem safe_of_fee (hu : ∀ᶠ i in l, τ i ∈ Set.Ioc 0 1)
    (hh : ∀ᶠ i in l, (t i).Hit b (x i) (y i))
    (hs : Stock pool l t)
    (hf : ∃ r > 0, ∃ C > 0, ∀ᶠ i in l,
      (t i).Fee b (x i) (r * τ i ^ k) (C * (τ i ^ k)⁻¹) (C * (τ i ^ k)⁻¹)) :
    Safe pool τ (100*k) l t b x y := by
  obtain ⟨r, hr, C, _, hf⟩ := hf
  obtain ⟨D, hd, hD⟩ := choose_cost hr C (floorR d) k
  refine ⟨hu, hh, hs, (D^100)⁻¹, inv_pos.mpr (pow_pos hd _), D^100, pow_pos hd _, ?_⟩
  filter_upwards [hu, hh, hf] with i hi hh hf
  obtain ⟨hl, hs, hm⟩ := hD (τ i) hi
  simpa only [pow_mul', mul_pow, inv_pow, mul_inv, inv_inv] using
    upgrade hl hh (hf.mono hs hm hm)

theorem Slim.safe (h : Slim pool τ k l t b x y) :
    Safe pool τ (100*k) l t b x y := by
  apply safe_of_fee h.unit h.hit h.stock
  obtain ⟨r, hr, C, hc, hf⟩ := h.cost
  refine ⟨r, hr, C, hc, ?_⟩
  filter_upwards [h.unit, hf] with i hi hf
  have hp := pow_pos hi.1 k
  have hl := pow_le_one₀ hi.1.le hi.2 (n := k)
  exact hf.mono (by est [hl, hr]) (by est [hp, hl, hc]) le_rfl

theorem Safe.concat (ht : Safe pool τ k l t b x y) (hu : Safe pool τ k l u b y z)
    (h : ∀ᶠ i in l, (t i).finish b = (u i).start b) :
    Safe pool τ (300*k) l (fun i => (t i).concat b (u i)) b x z := by
  rw [show 300*k = 100*(3*k) from Nat.mul_assoc 100 3 k]
  refine safe_of_fee ht.unit ?_ (Stock.concat ht.stock hu.stock b) ?_
  · filter_upwards [ht.hit, hu.hit, h] with i hi hj hk
    exact hi.concat hj hk
  obtain ⟨r, hr, C, hc, hf⟩ := ht.fee
  obtain ⟨s, hs, D, hd, hg⟩ := hu.fee
  obtain ⟨δ, hp, h₁, h₂, h₃⟩ : ∃ δ > 0, δ ≤ r ∧ δ ≤ s ∧ 2*C*δ ≤ r*s := by
    exact ⟨min (min r s) (r*s/(2*C)), lt_min (lt_min hr hs) (by est [hr, hs, hc]),
      min_le_of_left_le (min_le_left ..), min_le_of_left_le (min_le_right ..),
      (le_div_iff₀' (mul_pos zero_lt_two hc)).mp (min_le_right ..)⟩
  refine ⟨δ, hp, C+D, add_pos hc hd, ?_⟩
  filter_upwards [ht.unit, ht.hit, h, hf, hg] with i hi hh he hf hg
  have p := pow_pos hi.1 k
  have q := pow_le_one₀ hi.1.le hi.2 (n := k)
  rw [pow_mul']
  generalize τ i ^ k = w at *
  have a : δ * w^3 ≤ r * w := by est [p, q, h₁, hr]
  have z := inv_anti₀ (pow_pos p 3) (show w^3 ≤ w by est [p, q])
  rw [← hh.eval] at hg
  have ac := mul_le_mul_of_nonneg_right (show C ≤ C+D by est [hd]) (inv_pos.mpr p).le
  have ad := mul_le_mul_of_nonneg_right (show D ≤ C+D by est [hc]) (inv_pos.mpr p).le
  have az := mul_le_mul_of_nonneg_left z (add_pos hc hd).le
  refine ((hf.mono a ac le_rfl).concat (hg.mono le_rfl ad le_rfl) he (mul_pos hs p)
    (by est [p, q, h₂, hs]) ?_).mono le_rfl az (by rw [← add_mul]; exact az)
  rw [← toStop_end]
  refine ((hf.eval _).variation a).mono ((div_le_iff₀ (mul_pos hr p)).mpr ?_)
  est [p, h₃]

private theorem all_stops {T : Trip d} {P : Arr d → Prim d → ℝ → Prop}
    (h : ∀ i, ∀ᶠ r in atTop, P (T.toStop b i) (T.prim i) r) :
    ∀ᶠ r in atTop, ∀ i, P (T.toStop b i) (T.prim i) r := by
  have hs : ∀ᶠ r in atTop, ∀ i ∈ Set.Iic T.word.length,
      P (T.toStop b (.mark i)) (epochPrim d) r :=
    (eventually_all_finite (Set.finite_Iic _)).mpr fun i _ => h (.mark i)
  filter_upwards [h .source, h .target, hs] with r hr ht hm i
  cases i with
  | source => exact hr
  | target => exact ht
  | mark n =>
    rcases le_total n T.word.length with hn | hn
    · exact hm n hn
    · change P (T.pref n * _) _ _
      rw [pref_of_ge hn]
      exact hm _ Set.self_mem_Iic

private theorem uniform {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {s : Set E} (hs : IsCompact s) {f : E → F} (hf : AnalyticOnNhd ℝ f s) :
    ∀ᶠ R : ℝ in atTop, ∀ w ∈ s, ABound R⁻¹ f w R := by
  obtain ⟨r, hr, M, _, h⟩ := exists_aBound_compact hf hs
  filter_upwards [eventually_ge_atTop r⁻¹, eventually_ge_atTop M] with R hr' hm w hw
  exact ((h w hw).shrink ((inv_anti₀ (inv_pos.mpr hr) hr').trans_eq (inv_inv _))).mono hm

/-- Fixed trip on a compact patch. -/
theorem Safe.compact {T : Trip d} {s : Set (Loc d)} (hs : IsCompact s)
    (hh : ∀ w ∈ s, T.Hit b w ((T.map b).eval w))
    (hp : ∀ a ∈ T.word, pool a)
    (hu : ∀ᶠ i in l, τ i ∈ Set.Ioc 0 1)
    (hx : ∀ᶠ i in l, x i ∈ s) :
    Safe pool τ k l (fun _ => T) b x (fun i => (T.map b).eval (x i)) := by
  let P (A : Arr d) (g : Prim d) R := ∀ w ∈ s,
    ABound R⁻¹ A.eval w R ∧ ABound R⁻¹ A.K w R ∧
    ABound R⁻¹ g.scale w.1 R ∧ ABound R⁻¹ g.scale⁻¹ w.1 R ∧ ‖g.wt‖ ≤ R
  have h (i) : ∀ᶠ R in atTop, P (T.toStop b i) (T.prim i) R := by
    have hr w hw := (hh w hw).reg_toStop i
    have hg p (hp : p ∈ Prod.fst '' s) : (T.prim i).Good p := by
      obtain ⟨w, hw, rfl⟩ := hp
      exact (hr w hw).target
    have hc := hs.image continuous_fst
    filter_upwards [uniform hs fun w hw => (hr w hw).analytic_eval,
      uniform hs fun w hw => (hr w hw).analytic_K,
      uniform hc fun p hp => (hg p hp).2,
      uniform hc fun p hp => (hg p hp).2.inv (hg p hp).1.ne',
      eventually_ge_atTop ‖(T.prim i).wt‖] with R a b c d e w hw
    exact ⟨a w hw, b w hw, c _ ⟨w, hw, rfl⟩, d _ ⟨w, hw, rfl⟩, e⟩
  obtain ⟨R, hr, hl, hR⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((eventually_ge_atTop (T.word.length : ℝ)).and (all_stops (P := P) h))).exists
  refine Safe.mono (safe_of_fee (k := 0) hu (hx.mono fun _ hi => hh _ hi)
    ⟨_, T.word.finite_toSet, hp, Eventually.of_forall fun _ _ h => h⟩ ?_) (Nat.zero_le _)
  refine ⟨R⁻¹, inv_pos.mpr hr, R, hr, ?_⟩
  filter_upwards [hx] with i hi
  rw [pow_zero, inv_one, mul_one, mul_one]
  have ha j := hR j _ hi
  exact ⟨hl, fun j => (ha j).1, fun j => (ha j).2.1, fun j => (ha j).2.2.1,
    fun j => (ha j).2.2.2.1, fun j => (ha j).2.2.2.2⟩

/-! ### Clock and longitude -/

section
open scoped FastNormed
variable {X : Loc d} {R : ℝ}

private theorem bound_spin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : Loc d → F} (hr : 8 ≤ R) (hf : ABound R⁻¹ f X R) :
    ABound (R⁻¹/2) (fun x => fderiv ℝ f x (ej, 0)) X (R^3) := by
  have h1 : ‖((ej, 0) : Loc d)‖ = 1 := by simp [ej, Prod.norm_def]
  refine ((hf.fderiv (by est [hr])).clm_apply (.const _)).mono ?_
  rw [h1]
  est [hr]

private theorem bound_bil {w : Rn d} {f g : Loc d → PC d} {r : ℝ}
    (hr : 8 ≤ R) (hd : d ≤ R) (hw : ‖w‖ ≤ R)
    (hf : ABound r f X R) (hg : ABound r g X (R^3)) :
    ABound r (fun x => Prim.bil w (f x) (g x)) X (R^7) := by
  simp only [Prim.bil_apply]
  refine (ABound.sum (M := fun _ => R^6) ?_).mono ?_
  · intro i _
    refine (((ABound.const (1 - w i)).mul ((hf.snd.apply i).mul (hg.fst.apply i))).sub
      ((ABound.const (w i)).mul ((hf.fst.apply i).mul (hg.snd.apply i)))).mono ?_
    est [hr, (norm_le_pi_norm w i).trans hw]
  · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    est [hr, hd]

private def turns (A : Arr d) (g : Prim d) (x) := (A.yaw g x, A.clock g x)

private theorem bound_turns {A : Arr d} {g : Prim d}
    (hr : 8 ≤ R) (hd : d ≤ R) (hw : ‖g.wt‖ ≤ R)
    (he : ABound R⁻¹ A.eval X R) (hk : ABound R⁻¹ A.K X R)
    (hs : ABound R⁻¹ g.scale X.1 R) :
    ABound (R⁻¹/2) (turns A g) X (R^10) := by
  have hu : R⁻¹/2 ≤ R⁻¹ := by est [hr]
  have hs' : ABound (R⁻¹/2) (fun x => g.scale x.1) X R :=
    hs.comp (f := Prod.fst) ((ABound.sub_center.fst).mono hu) (by est [hr])
  have hy : ABound (R⁻¹/2) (A.yaw g) X (R * R^7 + R^3) := by
    have hb := bound_bil hr hd hw (he.shrink hu).snd (bound_spin hr he.snd)
    exact (hs'.mul hb).sub (bound_spin hr hk)
  exact (hy.prodMk ((hk.shrink hu).add ((he.shrink hu).fst.fst.mul hy))).mono (by est [hr])
end

private theorem Safe.both_turns (h : Safe pool τ k l t b x y) :
    ∃ δ > 0, ∃ C > 0, ∀ᶠ i in l, ∀ j g,
      ABound (δ * τ i ^ k) (turns ((t i).between j g) ((t i).prim g))
        (((t i).node j).eval (if b then y i else x i)) (C * (τ i ^ (10*k))⁻¹) := by
  obtain ⟨r, hr, C, _, hf⟩ := h.cost
  obtain ⟨D, hd, hD⟩ := choose_cost hr C (max 8 d) k
  refine ⟨D⁻¹ / 2, half_pos (inv_pos.mpr hd), D^10, pow_pos hd _, ?_⟩
  filter_upwards [h.unit, hf] with i hi hf j g
  obtain ⟨hl, hs, hm⟩ := hD (τ i) hi
  have hc := hf.mono hs hm
  obtain ⟨hp, hq⟩ := max_le_iff.mp hl
  rw [pow_mul', ← inv_pow, ← mul_pow, div_mul_eq_mul_div, show D⁻¹ * _ =
    (D * (τ i ^ k)⁻¹)⁻¹ by rw [mul_inv, inv_inv]]
  exact bound_turns hp hq (hc.wt g) (hc.eval j g) (hc.K j g) (hc.scale g)

private theorem map_from (h : Safe pool τ k l t b x y) {f : Arr d → Prim d → Loc d → ℝ}
    (hb : ∃ δ > 0, ∃ C > 0, ∀ᶠ i in l, ∀ j g,
      ABound (δ * τ i ^ k) (f ((t i).between j g) ((t i).prim g))
        (((t i).node j).eval (if b then y i else x i)) (C * (τ i ^ (10*k))⁻¹)) :
    AEst l x (fun i => τ i ^ k)
      (fun i => f ((t i).map b) ((t i).finish b).prim)
      (fun i => (τ i ^ (10*k))⁻¹) := by
  obtain ⟨r, hr, C, hc, hf⟩ := hb
  refine ⟨h.unit.mono (fun _ hi => pow_pos hi.1 k), r, hr, C, hc, ?_⟩
  filter_upwards [h.unit, h.hit, hf] with i hi hh hf
  rw [abs_of_pos (inv_pos.mpr (pow_pos hi.1 _)),
    ← toStop_end, ← prim_end, ← hh.eval_origin]
  exact hf _ _

/-- Bounds on yaw between all pairs of stops. -/
theorem Safe.yaw (h : Safe pool τ k l t b x y) :
    ∃ δ > 0, ∃ C > 0, ∀ᶠ i in l, ∀ j g,
      ABound (δ * τ i ^ k) (((t i).between j g).yaw ((t i).prim g))
        (((t i).node j).eval (if b then y i else x i)) (C * (τ i ^ (10*k))⁻¹) := by
  obtain ⟨r, hr, C, hc, hf⟩ := h.both_turns
  exact ⟨r, hr, C, hc, hf.mono fun _ h j g => (h j g).fst⟩

theorem Safe.map_yaw (h : Safe pool τ k l t b x y) :
    AEst l x (fun i => τ i ^ k)
      (fun i => ((t i).map b).yaw ((t i).finish b).prim)
      (fun i => (τ i ^ (10*k))⁻¹) :=
  map_from h h.yaw

/-- Bounds on clock between all pairs of stops. -/
theorem Safe.clock (h : Safe pool τ k l t b x y) :
    ∃ δ > 0, ∃ C > 0, ∀ᶠ i in l, ∀ j g,
      ABound (δ * τ i ^ k) (((t i).between j g).clock ((t i).prim g))
        (((t i).node j).eval (if b then y i else x i)) (C * (τ i ^ (10*k))⁻¹) := by
  obtain ⟨r, hr, C, hc, hf⟩ := h.both_turns
  exact ⟨r, hr, C, hc, hf.mono fun _ h j g => (h j g).snd⟩

theorem Safe.map_clock (h : Safe pool τ k l t b x y) :
    AEst l x (fun i => τ i ^ k)
      (fun i => ((t i).map b).clock ((t i).finish b).prim)
      (fun i => (τ i ^ (10*k))⁻¹) :=
  map_from h h.clock

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Trip
