module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.LinOrbit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Linear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Step -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.MessageAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PulseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.IsStable -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.SecondEAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.LinearAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugSpectral -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralQuasi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures

-- internal

/-!
# Station spectral tests and their behaviour under tiling [V F5]

`tile_stable`, `tile_controlled_prime`: stability and (for large prime
multiples) controllability persist when the period is multiplied. Compare
blocks by following the solution for the long period, restricting one
short period at a time (no need to glue). On each period, copied profiles
give the same cusp as on the first one.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology
open Source (Config)

variable {c : Config} [c.Ready] {s : Station c} (h : s.Good)
include h

open Aug
open Aug renaming workHi_working → highW -- internal

/-- Linearized cycle driven by any profile variation, in stable case. -/
theorem stable_cycle (hs : s.Stable) {φ : Source.Profile} (hφ : Source.Valid φ) :
    ∃ x, s.orbit.LinOrbit (.ofProfile φ) x := /-impl-/
  hs.linOrbit h.host (.ofProfile hφ) (fun _ => rfl)

/-- Linearized cycle at any rate variation, in controlled case. -/
theorem controlled_cycle (hc : s.Controlled) (v : Speed ℝ) :
    ∃ (φ : Source.Profile) (x : Run c ℝ),
      Source.Valid φ ∧ s.orbit.LinOrbit (v, φ, 0) x := /-impl-/ by
  have hz : s.orbit.Admits (work c) 0 := .zero
  have hv : s.orbit.Admits (work c) (v, 0, 0) := ⟨⟨hz.profile, hz.force⟩, .inr h.tune⟩
  obtain ⟨φ, x, hφ, hx⟩ := hc.linOrbit h.host hv (fun _ => rfl)
  change s.orbit.LinOrbit (v+0, 0+φ, 0+0) x at hx
  rw [add_zero, zero_add, add_zero] at hx
  exact ⟨φ, x, hφ, hx⟩

section

variable {n : ℕ} (hn : 0 < n)
include hn

set_option linter.unusedSectionVars false in -- uniform API assumption [c.Ready]
theorem tile_lin_iff {I u x} :
    (s.tile n).orbit.Lin I u x ↔ s.orbit.Lin I u x := /-impl-/ by
  have hL : (s.tile n).orbit.law = s.orbit.law := congrFun (h.bg.tile_law hn) _
  constructor
  all_goals
    rintro ⟨⟨hr, hg⟩, hw, hs⟩
    refine ⟨⟨hr, hg⟩, ?_, hs⟩
    simp only [Bool.false_eq_true, ↓reduceIte, hL] at hw ⊢
    exact hw

-- begin internal

private theorem snap {φ : Source.Profile} (hφ : Source.Valid φ) (f : Tensor ℝ) (x : Run c ℝ) :
    (s.tile n).orbit.linSnap (0, Source.copies c s.v s.L n φ, f) x =
      s.orbit.linSnap (0, φ, f) x := by
  have hc : (s.tile n).orbit.linCusp (0, Source.copies c s.v s.L n φ, f) x =
      s.orbit.linCusp (0, φ, f) x := by
    funext y
    unfold Play.linCusp Play.lin Play.cusp Source.cusp
    apply congrArg (fun g => deriv g (0 : ℝ))
    funext t
    have he (w : Source.Word) := Source.message_copies (w := w) (t := y 0) (x := X.tail y)
      h.source h.pos hn (h.profile.add (hφ.smul t))
    refine congrArg (Source.cut _ • ·) ?_
    refine congrArg (Source.singular _ _) ?_
    funext w
    change Source.message c (s.v + t • 0) _ (fun _ =>
      Source.copies c s.v s.L n s.profile + t • Source.copies c s.v s.L n φ) _ _ _ =
      Source.message c (s.v + t • 0) _ _ _ _ _
    rw [smul_zero, add_zero, ← Source.copies_smul, ← Source.copies_add]
    exact he w
  unfold Play.linSnap Play.linTail
  rw [hc]
  rfl

omit h hn [c.Ready] in
private theorem copies_zero : Source.copies c s.v s.L n 0 = 0 := by
  simpa using Source.copies_smul (c := c) (v := s.v) (φ := 0) s.L n 0

-- end internal

theorem tile_linSnap (f : Tensor ℝ) (x : Run c ℝ) :
    (s.tile n).orbit.linSnap (.ofForce f) x = s.orbit.linSnap (.ofForce f) x := /-impl-/ by
  have he := snap h hn Source.Valid.zero f x
  rw [copies_zero] at he
  exact he

theorem tile_linState (f : Tensor ℝ) (x : Run c ℝ) :
    (s.tile n).orbit.linState (.ofForce f) x = s.orbit.linState (.ofForce f) x := /-impl-/ by
  unfold Play.linState
  rw [h.tile_linSnap hn]
  rfl

-- begin internal

omit h hn in
private theorem iterate {p : Play c} (hp : p.Host) {k : ℕ} (hk : Working c k)
    {φ : Source.Profile} (hφ : Source.Valid φ) {x : Run c ℝ} {v : State c} (hv : v.Has k)
    (hx : p.Lin (Icc 0 (n*p.L)) (.ofProfile φ) x)
    (h₀ : Snap.Agree (p.slice 0) (p.linSnap (.ofProfile φ) x 0).ofReal v.decode)
    (i : ℕ) (hi : i ≤ n) :
    let u : Feed ℝ := .ofProfile φ
    let w := (p.stepR u)^[i] v
    let σ := (p.linSnap u x (i*p.L)).ofReal
    w.Has k ∧ Snap.Agree (p.slice 0) σ w.decode ∧ (0 < i → p.Holds k (i*p.L) σ w) := by
  induction i with
  | zero =>
    dsimp only
    rw [Nat.cast_zero, zero_mul]
    exact ⟨hv, h₀, by omega⟩
  | succ i ih =>
    obtain ⟨hw, ha, -⟩ := ih (by omega)
    let u : Feed ℝ := .ofProfile φ
    have ht (t) (h : t ∈ p.block) : t + ((i : ℤ) : ℝ)*p.L ∈ Icc 0 (n*p.L) := by
      rw [Int.cast_natCast]
      refine ⟨add_nonneg h.1 (mul_nonneg (by positivity) hp.stage.pos.le),
        le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hp.stage.pos.le)⟩
      rw [Nat.cast_succ, add_mul, one_mul, add_comm _ p.L]
      exact add_le_add h.2 le_rfl
    have he (t) : p.linSnap u (x.shift _) t = _ := hp.linSnap_shift i u x t
    have hs : p.Lin p.block u _ := hx.shift hp i ht
    have hu : p.Admits k u := .ofProfile hφ
    have hh := hp.holds hk .step hp.stage.pos hu hw hs (by
      rw [he, zero_add, Int.cast_natCast]; exact ha)
      (right_mem_Icc.mpr hp.stage.pos.le)
    rw [he] at hh
    dsimp only
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, add_comm _ p.L,
      ← Int.cast_natCast]
    have hsl := hp.stage.echo 0
    rw [zero_add] at hsl
    exact ⟨hh.has, by rw [← hsl]; exact hh.agree, fun _ => hh.shift hp.stage i⟩

private theorem step {k : ℕ} (hk : Working c k) {φ : Source.Profile} (hφ : Source.Valid φ)
    {v : State c} (hv : v.Has k) (hr : v.Real) :
    (s.tile n).orbit.stepR (.ofProfile (Source.copies c s.v s.L n φ)) v =
      (s.orbit.stepR (.ofProfile φ))^[n] v := by
  let q := (s.tile n).orbit
  let u : Feed ℝ := .ofProfile (Source.copies c s.v s.L n φ)
  have hq : q.Host := (h.tile hn).host
  have hu : q.Admits k u := .ofProfile (hφ.copies ..)
  let x := q.responseR false 0 q.L u v
  obtain ⟨hx, h₀, -⟩ := hq.responseR hk .step hq.stage.pos hu hv hr
  have hh := hq.holds hk .step hq.stage.pos hu hv hx h₀ (right_mem_Icc.mpr hq.stage.pos.le)
  have he : q.linSnap u x = _ := snap h hn hφ 0 x
  rw [he] at hh h₀
  have hb : s.orbit.Lin (Icc 0 (n*s.orbit.L)) (.ofProfile φ) x := by
    have hy := (h.tile_lin_iff hn).mp hx
    exact ⟨hy.reg, hy.wave, hy.slots⟩
  have hj := (iterate h.host hk hφ hv hb h₀ n le_rfl).2.2 hn
  exact hh.unique hq.stage hk.five ⟨hj.has, hj.fixed, hj.agree⟩

-- end internal

theorem tile_mono {k : ℕ} (hk : Working c k) :
    (s.tile n).orbit.mono k = s.orbit.mono k ^ n := /-impl-/ by
  refine ((level c).reality k).clm_ext fun x => HScale.Space.ext ?_
  rw [(h.tile hn).host.mono_val hk, h.host.mono_pow_val hk]
  have he := step h hn hk Source.Valid.zero (RealSpace.has x) (RealSpace.real x)
  rw [copies_zero] at he
  exact he

theorem tile_stable (hs : s.Stable) : (s.tile n).Stable := /-impl-/ by
  apply ((h.tile hn).host.stable_iff highW).mpr
  rw [h.tile_mono hn highW]
  exact ((h.host.stable_iff highW).mp hs).pow hn

end

-- begin internal

omit h in
private theorem jump {p : Play c} (hp : p.Host) {k : ℕ} (hk : Working c k)
    {u : Feed ℝ} (hu : p.Admits k u) {v : State c} (hv : v.Has k) {x : Space c k}
    (he : v - p.stepR u v = x.val) (n : ℕ) :
    (p.stepR u)^[n] v = v - ((∑ i ∈ Finset.range n, p.mono k ^ i) x).val := by
  induction n with
  | zero => simp
  | succ n ih =>
    let y := (∑ i ∈ Finset.range n, p.mono k ^ i) x
    have ha := hp.stepR_add hk hu (hv.sub y.property) .zero y.property
    rw [sub_add_cancel, add_zero] at ha
    rw [Function.iterate_succ_apply', ih, geom_sum_succ, add_apply,
      mul_apply_eq_comp, one_apply_eq_self, HScale.Space.val_add, hp.mono_val hk]
    change p.stepR u (v - y.val) = v - (p.stepR 0 y.val + x.val)
    rw [← he, ha]; abel

omit h [c.Ready] in
private theorem geo_surj {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (R : Reality E) {T : E →L[ℂ] E} (hc : ∀ x, T (R.conj x) = R.conj (T x))
    {n : ℕ} (hun : IsUnit (∑ i ∈ Finset.range n, T ^ i)) (y : R.real) :
    ∃ x : R.real, (∑ i ∈ Finset.range n, T ^ i) x = y := by
  obtain ⟨hi, hs⟩ := ContinuousLinearMap.isUnit_iff_bijective.mp hun
  obtain ⟨x, hx⟩ := hs y
  let S m := ∑ i ∈ Finset.range m, T ^ i
  have he (m) : S m (R.conj x) = R.conj (S m x) := by
    induction m with
    | zero => simp [S]
    | succ m ih =>
      rw [show S (m+1) = T * S m + 1 from geom_sum_succ]
      rw [add_apply, add_apply, one_apply_eq_self, one_apply_eq_self,
        mul_apply_eq_comp, mul_apply_eq_comp, ih, hc, map_add]
  refine ⟨⟨x, R.mem_real.mpr (hi ?_)⟩, hx⟩
  rw [he n, hx, R.mem_real.mp y.property]

-- end internal

theorem tile_controlled_prime (hc : s.Controlled) :
    ∀ᶠ n : ℕ in atTop, n.Prime → (s.tile n).Controlled := /-impl-/ by
  filter_upwards [(h.host.mono_quasi highW).prime_sum_isUnit] with n hun hn
  apply ((h.tile hn.pos).host.controlled_iff highW).mpr
  intro v hv hr
  let y : RealSpace c (workHi c) := ⟨⟨v, hv⟩, HScale.Space.ext hr⟩
  obtain ⟨x, he⟩ := geo_surj _ (h.host.mono_conj highW) (hun hn) y
  obtain ⟨φ, w, hφ, hw, hr, hj⟩ :=
    (h.host.controlled_iff highW).mp hc _ (RealSpace.has x) (RealSpace.real x)
  refine ⟨Source.copies c s.v s.L n φ, w, hφ.copies .., hw, hr, ?_⟩
  rw [step h hn.pos highW hφ hw hr, jump h.host highW (x := x.val) (.ofProfile hφ) hw hj, he,
    sub_sub_cancel]

theorem tile_controlled (hc : s.Controlled) : ∃ᶠ n in atTop, (s.tile n).Controlled := /-impl-/
  (frequently_atTop.mpr Nat.exists_infinite_primes).mp (h.tile_controlled_prime hc)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good
