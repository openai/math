module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Bridge
public import OAI.NumberTheory.Langlands.UltraTits
public import OAI.NumberTheory.Langlands.EN.TensPi
import OAI.NumberTheory.Langlands.TitsMap
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.LinearCombination

/-! Availability and specialization cost of heat along any fixed direction. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open _root_.Filter Topology

variable {I J : Type*} {U : Ultrafilter I} {V : Ultrafilter J}

section Cloud

variable {X : Type*} [MetricSpace X] [Zero X] {x : I → X}

def wind (U : Ultrafilter I) (ξ : Tits X) : Tits (Cloud U X) :=
  (XUL.ultra U 1 (0:I → X)).titsLim (fun _ => ξ)

private lemma wind_rep (U : Ultrafilter I) (ξ : Tits X) :
    (XUL.ultra U 1 (0:I → X)).TitsRep (fun _ => ξ) (wind U ξ) :=
  (XUL.ultra ..).titsRep_lim (light_iff.mp (light_const ξ))

lemma wind_speed (U : Ultrafilter I) (ξ : Tits X) : dist (wind U ξ) 0 = dist ξ 0 := by
  apply tendsto_nhds_unique (wind_rep U ξ).speed
  simp

lemma Light.ray (hx : Light U x) (ξ : Tits X) (t : ℝ) : Light U (fun i => ξ.ray (x i) t) :=
  hx.map (K:=1) (.of_dist_le_mul (fun _ _ => by simpa using ξ.ray_dist_le _ _ t))

lemma puff_ray (hx : Light U x) (ξ : Tits X) (t : ℝ) :
    puff U (fun i => ξ.ray (x i) t) = (wind U ξ).ray (puff U x) t :=
  (hx.ray _ _).represents.unique ((wind_rep U ξ).ray hx.represents tendsto_const_nhds)

lemma ray_origin (U : Ultrafilter I) (ξ : Tits X) (t : ℝ) :
    (wind U ξ).ray 0 t = puff U (fun _ => ξ.ray 0 t) := by
  simpa using (puff_ray (light_zero (U:=U)) ξ t).symm

lemma Span.origin (S : Span U V X) : S.left 0 = S.right 0 := by
  rw [← puff_zero (U:=U), ← puff_zero (U:=V)]
  exact S.diag _

def breeze (U : Ultrafilter I) (ξ : Tits X) (x : I → X) :=
  (wind U ξ).busemann 0 (puff U x)

variable [CAT0 X]

lemma Light.breeze (hx : Light U x) (ξ : Tits X) :
    Tendsto (fun i => ξ.busemann 0 (x i)) U (𝓝 (breeze U ξ x)) := by
  simpa [Gauss.breeze] using (wind_rep U ξ).busemann UltraLimit.represents_zero hx.represents

lemma Shaded.ray {H : (I → X) → Prop} (h : Shaded U H)
    (ξ : Tits X) (hξ : ∀ t, H (fun _ => ξ.ray 0 t)) (hx : H x) (t : ℝ) :
    H (fun i => ξ.ray (x i) t) := by
  rcases le_total t 0 with ht|ht
  · simpa only [ξ.ray_nonpos _ ht]
  obtain ⟨C,hC⟩ := h.light hx
  apply h.shade
  intro ε hε
  obtain ⟨s, hs⟩ := exists_gt (max t (t*C/ε))
  obtain ⟨hts,hsε⟩ := max_lt_iff.mp hs
  have hs := ht.trans_lt hts
  refine ⟨_,h.interp hx (hξ s) (t/s),?_⟩
  filter_upwards [hC] with i hi
  rw [← ξ.interp_ray_div _ ht hts.le]
  apply (dist_interp_interp_le _ _ _ _ (by positivity) ((div_le_one hs).mpr hts.le)).trans
  rw [dist_self, mul_zero, zero_add]
  apply (mul_le_mul_of_nonneg_left ((ξ.ray_dist_le _ _ _).trans hi) (by positivity)).trans
  rw [div_mul_eq_mul_div, div_le_iff₀ hs, mul_comm ε]
  exact ((div_lt_iff₀ hε).mp hsε).le

lemma Span.heat (S : Span U V X) (ξ : Tits X) {t : ℝ} (ht : 0 ≤ t)
    (hx : Light U x) {y : J → X} (hy : Light V y) (hxy : S.gap x y = 0) :
    S.gap (fun i => ξ.ray (x i) t) (fun j => ξ.ray (y j) t) ^ 2 ≤
      2 * t * (breeze U ξ x - breeze V ξ y) := by
  have h : S.left (puff U x) = S.right (puff V y) := dist_eq_zero.mp hxy
  have opt : Tits.Optimal S.left 1 0 (wind U ξ) (titsMap S.right (wind V ξ)) := by
    constructor
    · simpa using S.le
    · rw [titsMap_speed S.iso, wind_speed, wind_speed, one_mul]
    · intro s _
      rw [S.origin, titsMap_ray S.iso, ray_origin, ray_origin]
      exact S.diag _
  rw [Span.gap, dist_comm, puff_ray hx, puff_ray hy]
  have e := opt.commute_sq (puff U x) ht
  rw [one_pow, one_mul, h, S.origin, titsMap_ray S.iso, titsMap_busemann S.iso] at e
  exact e

end Cloud

open EN

variable {K : LabelKit} {G : Geo K} {P : Pool G U} {S : Bridge P V}
    {A : Lab K} {x : I → State G A} {y : J → State G A}

lemma Pool.has.ray (hx : P.has x) (ξ : Tits (State G A)) (t : ℝ) :
    P.has (fun i => ξ.ray (x i) t) :=
  (P.shaded _).ray ξ (fun _ => P.steady _) hx t

lemma Bridge.Sends.heat (h : S.Sends x y) (ξ : Tits (State G A)) {t : ℝ} (ht : 0 ≤ t) :
    S.gap (fun i => ξ.ray (x i) t) (fun j => ξ.ray (y j) t) ^ 2 ≤
      2 * t * (breeze U ξ x - breeze V ξ y) :=
  (S.span _).heat _ ht h.has.light h.light h.zero

lemma Bridge.Sends.ray (h : S.Sends x y) (ξ : Tits (State G A))
    (hb : breeze U ξ x ≤ breeze V ξ y) (t : ℝ) :
    S.Sends (fun i => ξ.ray (x i) t) (fun j => ξ.ray (y j) t) := by
  rcases le_total t 0 with ht|ht
  · simpa only [ξ.ray_nonpos _ ht]
  refine ⟨h.has.ray .., h.light.ray .., ?_⟩
  simpa using (h.heat ξ ht).trans
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hb))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

end

/-!
# Readout cost inequality

For activation: approximate a desired available output (at Gauss and
the actual realization) by the second factor of the heat from
**transmitting** input. Use total activation cost.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open _root_.Filter EN

variable {I J : Type*} {U : Ultrafilter I} {V : Ultrafilter J}
    {K : LabelKit} {G : Geo K} {P : Pool G U} {A M : Lab K}

lemma Light.near_sq {x y : I → State G M} (hx : Light U x) (C : ℝ)
    (h : ∀ᶠ i in U, Dist.dist (y i) (x i) ^ 2 ≤ C) : Light U y :=
  hx.near (C+1) (h.mono fun i hi => by nlinarith)

namespace Bridge

variable (S : Bridge P V)

lemma gap_triangle_sq {x x' : I → State G M} {y y' : J → State G M}
    {E B : ℝ}
    (hx' : Light U x') (hy' : Light V y')
    (hx : ∀ᶠ i in U, dist (x i) (x' i) ^ 2 ≤ E)
    (hy : ∀ᶠ j in V, dist (y j) (y' j) ^ 2 ≤ E)
    (h : S.gap x' y' ^ 2 ≤ B) :
    S.gap x y ^ 2 ≤ 3 * (2 * E + B) := by
  let a := dist (puff U x) (puff U x')
  let b := S.gap x' y'
  let c := dist (puff V y) (puff V y')
  have ht : S.gap x y ≤ a + b + c := S.gap_triangle ..
  have ha : a^2 ≤ E := le_of_tendsto (((hx'.near_sq _ hx).dist hx').pow 2) hx
  have hc : c^2 ≤ E := le_of_tendsto (((hy'.near_sq _ hy).dist hy').pow 2) hy
  apply (pow_le_pow_left₀ (S.gap_nonneg ..) ht 2).trans
  change b^2 ≤ B at h
  linear_combination 3*ha + 3*h + 3*hc + sq_nonneg (a-b) + sq_nonneg (b-c) + sq_nonneg (a-c)

variable {x : I → State G M} {y : J → State G M}

lemma pad_sq (a : State G A) (hx : P.has x) (hy : Light V y) :
    S.gap (fun i => a ⊗ₑ x i) (fun j => a ⊗ₑ y j) ^ 2 = S.gap x y ^ 2 := by
  have h := S.steady a
  rw [S.gap_tens h.has h.light hx hy, h.zero]
  ring

/-- A heat read trial (twice the duration). -/
structure ReadTrial (x : I → State G M) (y : J → State G M)
    (T C δ ε : ℝ) where
  aux : Lab K
  anchor : State G aux
  ξ : Tits (State G (aux.prod M))
  gx : I → State G (aux.prod M)
  gy : J → State G (aux.prod M)
  K0 : ℝ
  sends : S.Sends gx gy
  upper : ∀ᶠ i in U, ξ.busemann 0 (gx i) ≤ K0
  lower : ∀ᶠ j in V, K0 - ξ.busemann 0 (gy j) ≤ δ + ε
  left : ∀ᶠ i in U, dist (anchor ⊗ₑ x i) (ξ.ray (gx i) (2*T)) ^ 2 ≤
    2 * (C*T*(δ+ε) + ε^2)
  right : ∀ᶠ j in V, dist (anchor ⊗ₑ y j) (ξ.ray (gy j) (2*T)) ^ 2 ≤
    2 * (C*T*(δ+ε) + ε^2)

variable {S} {C T δ ε : ℝ}

lemma ReadTrial.gap (r : S.ReadTrial x y T C δ ε) (hT : 0 ≤ T) (hx : P.has x) :
    Light V y ∧ S.gap x y ^ 2 ≤
      3 * (2 * (2 * (C*T*(δ+ε) + ε^2)) + 4*T*(δ+ε)) := by
  have hl := r.sends.has.light
  have hr := r.sends.light
  have hy : Light V y := (light_tens.mp ((hr.ray ..).near_sq _ r.right)).2
  refine ⟨hy, ?_⟩
  rw [← S.pad_sq r.anchor hx hy]
  apply S.gap_triangle_sq (hl.ray ..) (hr.ray ..) r.left r.right
  apply (r.sends.heat _ (by positivity)).trans
  have h1 := le_of_tendsto (hl.breeze _) r.upper
  have h2 := le_of_tendsto (tendsto_const_nhds.sub (hr.breeze _)) r.lower
  linear_combination 4*T*h1 + 4*T*h2

open Topology in
lemma gap_read (hT : 0 ≤ T) (hx : P.has x)
    (h : ∀ ε : ℝ, 0 < ε → Nonempty (S.ReadTrial x y T C δ ε)) :
    Light V y ∧ S.gap x y ^ 2 ≤ 12 * (C+1) * T * δ := by
  refine ⟨((h 1 one_pos).some.gap hT hx).1, ?_⟩
  let f ε := 3 * (2 * (2 * (C*T*(δ+ε) + ε^2)) + 4*T*(δ+ε))
  have t : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
    have : Continuous f := by unfold f; fun_prop
    exact this.continuousAt.mono_left nhdsWithin_le_nhds
  rw [show 12 * (C+1) * T * δ = f 0 by unfold f; ring]
  exact ge_of_tendsto t (eventually_mem_nhdsWithin.mono fun ε hε => ((h ε hε).some.gap hT hx).2)

end Bridge

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

/-! Accounting squared specialization error. -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Bridge

open EN Lab

variable {I J : Type*} {K : LabelKit} {G : Geo K} {A B : Lab K}
    {U : Ultrafilter I} {V : Ultrafilter J} {P : Pool G U} (S : Bridge P V)

structure Reach (x : I → State G A) (y : J → State G A) (c : ℝ) : Prop where
  has : P.has x
  light : Light V y
  sq : S.gap x y ^ 2 ≤ c

lemma pull_reach {L} (F : KitFun L K) {a} (x : I → State (G.pull F) a)
    (y : J → State (G.pull F) a) (c : ℝ) :
    (S.pull F).Reach x y c ↔ S.Reach (fun i => repeated (x i)) (fun j => repeated (y j)) c :=
  ⟨fun h => ⟨h.has,h.light,h.sq⟩, fun h => ⟨h.has,h.light,h.sq⟩⟩

variable {S}
    {x : I → State G A} {y : J → State G A} {z : I → State G B} {w : J → State G B}
    {c d : ℝ}

lemma Sends.reach (h : S.Sends x y) : S.Reach x y 0 :=
  ⟨h.has, h.light, by rw [h.zero]; simp⟩

lemma reach_zero : S.Reach x y 0 ↔ S.Sends x y :=
  ⟨fun h => ⟨h.has,h.light,by simpa using h.sq⟩, Sends.reach⟩

lemma Reach.mono (h : S.Reach x y c) (le : c ≤ d) : S.Reach x y d :=
  ⟨h.has,h.light,h.sq.trans le⟩

lemma Reach.push (h : S.Reach x y c) (e : Gate A B) :
    S.Reach (fun i => push e (x i)) (fun j => push e (y j)) c :=
  ⟨h.has.push e, h.light.push e, by rw [S.gap_gate _ h.has h.light]; exact h.sq⟩

lemma Reach.tens (h : S.Reach x y c) (k : S.Reach z w d) :
    S.Reach (fun i => x i ⊗ₑ z i) (fun j => y j ⊗ₑ w j) (c+d) := by
  refine ⟨h.has.tens k.has, h.light.tens k.light, ?_⟩
  rw [S.gap_tens h.has h.light k.has k.light]
  exact add_le_add h.sq k.sq

lemma Reach.factors (h : S.Reach (fun i => x i ⊗ₑ z i) (fun j => y j ⊗ₑ w j) c) :
    S.Reach x y c ∧ S.Reach z w c := by
  obtain ⟨hx,hz⟩ := (P.both ..).mp h.has
  obtain ⟨hy,hw⟩ := light_tens.mp h.light
  have a := h.sq
  rw [S.gap_tens hx hy hz hw] at a
  exact ⟨⟨hx,hy,(le_add_of_nonneg_right (sq_nonneg _)).trans a⟩,
    ⟨hz,hw,(le_add_of_nonneg_left (sq_nonneg _)).trans a⟩⟩

variable {ι : Type*} [Fintype ι] {L : ι → Lab K}
    {xx : I → (i : ι) → State G (L i)} {yy : J → (i : ι) → State G (L i)}

lemma reachPi (p : Parts A L) {cost : ι → ℝ}
    (h : ∀ k, S.Reach (fun i => xx i k) (fun j => yy j k) (cost k)) :
    S.Reach (fun i => tensPi p (xx i)) (fun j => tensPi p (yy j)) (∑ k, cost k) := by
  classical
  refine tensPi_induct p
    (fun s _ g => S.Reach (fun i => g G (xx i)) (fun j => g G (yy j)) (∑ k ∈ s, cost k))
    ?_ ?_ ?_
  · rw [Finset.sum_empty]; exact (S.steady _).reach
  · intro k s ks _ _ ih; rw [Finset.sum_insert ks]; exact (h k).tens ih
  · intro _ e _ ih; exact ih.push e

lemma sendsPi (p : Parts A L)
    (h : ∀ k, S.Sends (fun i => xx i k) (fun j => yy j k)) :
    S.Sends (fun i => tensPi p (xx i)) (fun j => tensPi p (yy j)) := by
  simpa [reach_zero] using reachPi p (cost:=fun _ => 0) (fun k => (h k).reach)

lemma reach_read {T δ C : ℝ} (hT : 0 ≤ T) (hx : P.has x)
    (h : ∀ ε : ℝ, 0 < ε → Nonempty (S.ReadTrial x y T C δ ε)) :
    S.Reach x y (12 * (C+1) * T * δ) :=
  let g := gap_read hT hx h
  ⟨hx,g.1,g.2⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Bridge
