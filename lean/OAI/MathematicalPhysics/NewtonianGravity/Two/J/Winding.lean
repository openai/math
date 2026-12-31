module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.PlanarSpec
public import OAI.MathematicalPhysics.NewtonianGravity.TripleDefs

/-!
# Topology and interface for the winding argument (§J.3)

This file has two parts: general topology below; compact-dynamics interface
(`GlobalSpec`) in the last section.

We flow a departure loop by iterations of a continuous map on a compact set.
An angle lift detects winding past a gate. Near gate points in the core (intersection
of all forward images), we have another continuous scalar test crossing zero the
same way in that core. `winding` says already for all sufficiently late finite
iterations of our loop we get through that test.

We also give an invariance lemma for analyzing the core: a second local Lyapunov
function near the no-increase set of a first.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.J

open Set Filter Topology

variable {X : Type*} [TopologicalSpace X] {K : Set X}

section
variable {ι : Type*}

/-- To prove an eventual statement, rule out an ultrafilter counterexample. -/
theorem ultra_contra {l : Filter ι} {P : ι → Prop}
    (h : ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l → (∀ᶠ i in (u : Filter ι), ¬ P i) → False) :
    ∀ᶠ i in l, P i := by
  by_contra hn
  have : (l ⊓ 𝓟 {i | ¬ P i}).NeBot := frequently_iff_neBot.mp (not_eventually.mp hn)
  obtain ⟨ha, hb⟩ := le_inf_iff.mp (Ultrafilter.of_le (l ⊓ 𝓟 {i | ¬ P i}))
  exact h _ ha (le_principal_iff.mp hb)

/-- Compactness in the ultrafilter formulation. -/
theorem ultra_lim (hK : IsCompact K) {l : Ultrafilter ι} {x : ι → X}
    (hx : ∀ᶠ i in (l : Filter ι), x i ∈ K) :
    ∃ a ∈ K, Tendsto x (l : Filter ι) (𝓝 a) :=
  isCompact_iff_ultrafilter_le_nhds'.mp hK (l.map x) hx

end

/-- A discrete evolution on a compact set. -/
structure Evolves (K : Set X) (f : X → X) : Prop where
  compact : IsCompact K
  cont : ContinuousOn f K
  maps : MapsTo f K K

/-- The states admitting predecessors arbitrarily far back. -/
def tailCore (K : Set X) (f : X → X) : Set X := ⋂ n : ℕ, f^[n] '' K

variable {f : X → X}

omit [TopologicalSpace X] in
lemma tailCore_subset : tailCore K f ⊆ K := by
  simpa only [tailCore, Function.iterate_zero, image_id] using
    iInter_subset (fun n => f^[n] '' K) 0

namespace Evolves

variable (E : Evolves K f)
include E

lemma compact_iter (n : ℕ) : IsCompact (f^[n] '' K) :=
  E.compact.image_of_continuousOn (E.cont.iterate E.maps _)

lemma anti_iter : Antitone fun n => f^[n] '' K :=
  antitone_nat_of_succ_le fun _ _ ⟨x, hx, he⟩ => ⟨f x, E.maps hx, he⟩

variable [T2Space X]

lemma compact_core : IsCompact (tailCore K f) :=
  E.compact.of_isClosed_subset
    (isClosed_iInter fun n => (E.compact_iter n).isClosed) tailCore_subset

lemma limit_mem {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) {x : ℕ → X} {a : X}
    (hx : Tendsto x l (𝓝 a)) (hK : ∀ᶠ n in l, x n ∈ f^[n] '' K) :
    a ∈ tailCore K f :=
  mem_iInter.mpr fun n => (E.compact_iter n).isClosed.mem_of_tendsto hx <|
    (hK.and ((eventually_ge_atTop n).filter_mono hl)).mono fun _ h => E.anti_iter h.2 h.1

lemma pred {x : X} (hx : x ∈ tailCore K f) : ∃ y ∈ tailCore K f, f y = x := by
  have (n : ℕ) : ∃ y ∈ f^[n] '' K, f y = x := by
    have hn := mem_iInter.mp hx (n + 1)
    rw [Function.iterate_succ', image_comp] at hn
    exact hn
  choose y hy hyx using this
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hK : ∀ᶠ n in (l : Filter ℕ), y n ∈ K :=
    .of_forall fun n => (E.maps.iterate n).image_subset (hy n)
  obtain ⟨z, hz, hz'⟩ := ultra_lim E.compact hK
  refine ⟨z, E.limit_mem (Ultrafilter.of_le _) hz' (.of_forall hy), ?_⟩
  exact tendsto_nhds_unique_of_eventuallyEq
    ((E.cont _ hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hz', hK⟩))
    tendsto_const_nhds (.of_forall hyx)

end Evolves

/-- In the core, a local Lyapunov function `d` suffices to constrain states (here to a
predicate `P`) if we can apply it around the no-increase set for a global monotone
`v`. Indeed, follow any orbit backwards: all its cluster points are in the no-increase
set. We allow a cutoff `v ≤ c`.

Used to force collinearity of backward limit orbits in §J.3.
-/
theorem Evolves.core_constraint [T2Space X] (E : Evolves K f)
    {v d : X → ℝ} {P : X → Prop} {c : ℝ}
    (vc : ContinuousOn v K)
    (vm : ∀ x ∈ K, v x ≤ v (f x))
    (inv : ∀ x ∈ K, P x → P (f x))
    (loc : ∀ x ∈ K, v x ≤ c → v x = v (f x) →
      d x = 0 ∧ ContinuousWithinAt d K x ∧
      (∀ᶠ y in 𝓝[K] x, d (f y) ≤ d y ∧ (d y ≤ 0 → P y))) :
    ∀ x ∈ tailCore K f, v x ≤ c → P x := by
  intro x hx hxc
  -- follow a backward orbit u in the core
  obtain ⟨u, ux, uk, uf⟩ :
      ∃ u : ℕ → X, u 0 = x ∧ (∀ n, u n ∈ K) ∧ (∀ n, f (u (n + 1)) = u n) := by
    let T := tailCore K f
    have (y : T) : ∃ z : T, f z = y := by
      obtain ⟨z, hz, e⟩ := E.pred y.property
      exact ⟨⟨z, hz⟩, e⟩
    choose g hg using this
    let a : ℕ → T := Nat.rec ⟨x, hx⟩ (fun _ => g)
    exact ⟨fun n => (a n).val, rfl, fun n => tailCore_subset (a n).property, fun n => hg (a n)⟩
  have ua : Antitone (fun n => v (u n)) := antitone_nat_of_succ_le fun n =>
    (vm _ (uk (n + 1))).trans_eq (congrArg v (uf n))
  have vu := tendsto_atTop_ciInf ua ((E.compact.bddBelow_image vc).mono <|
    range_subset_iff.mpr fun n => mem_image_of_mem v (uk n))
  -- backwards, d goes to zero, yet eventually is nondecreasing
  have main (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
      d (u (n + 1)) < ε ∧ d (u n) ≤ d (u (n + 1)) ∧ (d (u (n + 1)) ≤ 0 → P (u (n + 1))) := by
    refine ultra_contra fun l hl bad => ?_
    have k : ∀ᶠ n in (l : Filter ℕ), u (n + 1) ∈ K := .of_forall fun _ => uk _
    obtain ⟨z, hz, huz⟩ := ultra_lim E.compact k
    have ul := tendsto_nhdsWithin_iff.mpr ⟨huz, k⟩
    have uz := (vc _ hz).tendsto.comp ul
    have hzc : v z ≤ c := le_of_tendsto uz <| .of_forall fun n =>
      (ua (Nat.zero_le _)).trans ((congrArg v ux).le.trans hxc)
    have hzv := tendsto_nhds_unique uz ((vu.comp (tendsto_add_atTop_nat 1)).mono_left hl)
    have hzvf := tendsto_nhds_unique_of_eventuallyEq
      (((vc.comp E.cont E.maps) _ hz).tendsto.comp ul)
      (vu.mono_left hl) (.of_forall fun n => congrArg v (uf n))
    obtain ⟨dz, dc, dp⟩ := loc z hz hzc (hzv.trans hzvf.symm)
    have de := dc.tendsto.eventually (gt_mem_nhds (dz.trans_lt hε))
    obtain ⟨n, nb, nd, nd', np⟩ := (bad.and (ul.eventually (de.and dp))).exists
    exact nb ⟨nd, uf n ▸ nd', np⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (main 1 one_pos)
  have dd : d (u (N + 1)) ≤ 0 := by
    by_contra! h
    obtain ⟨n, hn, hlt, -⟩ := ((eventually_ge_atTop N).and (main _ h)).exists
    apply hlt.not_ge
    clear hlt
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact ih.trans (hN _ (Nat.le_succ_of_le hk)).2.1
  have descend (n : ℕ) : P (u n) → P x := by
    induction n with
    | zero => exact ux.symm ▸ id
    | succ k ih => exact fun h => ih (uf k ▸ inv _ (uk _) h)
  exact descend _ ((hN N le_rfl).2.2 dd)

/-! ## Angle lift -/

private def Ray (z : ℂ) (t : ℝ) : Prop :=
  (‖z‖ : ℂ) * Complex.exp (t * Complex.I) = z

private lemma ray_mul {z w : ℂ} {t u : ℝ} (h : Ray z t) (k : Ray w u) :
    Ray (z * w) (t + u) := by
  rw [Ray, norm_mul, Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add,
    mul_mul_mul_comm]
  exact congrArg₂ (· * ·) h k

private lemma ray_lim {ι : Type*} {l : Filter ι} [l.NeBot]
    {z : ℂ} {t : ℝ} {w : ι → ℂ} {u : ι → ℝ}
    (hz : Tendsto w l (𝓝 z)) (ht : Tendsto u l (𝓝 t))
    (h : ∀ᶠ i in l, Ray (w i) (u i)) : Ray z t :=
  tendsto_nhds_unique_of_eventuallyEq
    (hz.norm.ofReal.mul (ht.ofReal.mul tendsto_const_nhds).cexp) hz h

private lemma ray_sign {z : ℂ} {t d : ℝ} (h : Ray z t) (hz : z ≠ 0)
    (ht : |t| < Real.pi) (ht' : t ≠ 0)
    (hd : (0 < z.im → 0 < d) ∧ (z.im < 0 → d < 0)) :
    0 < t * d := by
  have him : ‖z‖ * Real.sin t = z.im := by
    simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.exp_ofReal_mul_I_im] using congrArg Complex.im h
  have hp := norm_pos_iff.mpr hz
  obtain ⟨hm, hp'⟩ := abs_lt.mp ht
  rcases lt_or_gt_of_ne ht' with hn | hn
  · have := mul_neg_of_pos_of_neg hp (Real.sin_neg_of_neg_of_neg_pi_lt hn hm)
    exact mul_pos_of_neg_of_neg hn (hd.2 (him ▸ this))
  · have := mul_pos hp (Real.sin_pos_of_pos_of_lt_pi hn hp')
    exact mul_pos hn (hd.1 (him ▸ this))

/-- A nonvanishing complex coordinate along the dynamics, with the angle change at
each step small enough to give a continuous lift. -/
structure Spins (K : Set X) (f : X → X) (g : X → ℂ) : Prop where
  cont : ContinuousOn g K
  nz : ∀ x ∈ K, g x ≠ 0
  short : ∀ x ∈ K, g (f x) / g x ∈ Complex.slitPlane

variable {g : X → ℂ}

private lemma angle_lift (E : Evolves K f) (G : Spins K f g)
    {x : ℝ → X} (xK : ∀ t, x t ∈ K) (xc : Continuous x)
    (xg : ∀ t, Ray (g (x t)) t) (n : ℕ) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ Tendsto θ atTop atTop ∧ Tendsto θ atBot atBot ∧
      ∀ t, Ray (g (f^[n] (x t))) (θ t) := by
  induction n with
  | zero => exact ⟨id, continuous_id, tendsto_id, tendsto_id, xg⟩
  | succ n ih =>
    let y := f^[n] ∘ x
    have yK (t) : y t ∈ K := E.maps.iterate n (xK t)
    have yc : Continuous y := (E.cont.iterate E.maps n).comp_continuous xc xK
    have yn (t) : g (y t) ≠ 0 := G.nz _ (yK t)
    let r t := g (f (y t)) / g (y t)
    have rc : Continuous r :=
      ((G.cont.comp E.cont E.maps).comp_continuous yc yK).div (G.cont.comp_continuous yc yK) yn
    have rac : Continuous fun t => (r t).arg :=
      continuous_iff_continuousAt.mpr fun t =>
        (Complex.continuousAt_arg (x := r t) (G.short _ (yK t))).comp rc.continuousAt
    obtain ⟨θ, c, p, m, a⟩ := ih
    refine ⟨fun t => θ t + (r t).arg, c.add rac, ?_, ?_, ?_⟩
    · refine tendsto_atTop_mono (fun t => add_le_add (le_refl (θ t))
        (Complex.neg_pi_lt_arg _).le) (tendsto_atTop_add_const_right _ _ p)
    · exact tendsto_atBot_mono (fun t => add_le_add (le_refl (θ t))
        (Complex.arg_le_pi _)) (tendsto_atBot_add_const_right _ _ m)
    · intro t
      have h : Ray (g (y t) * r t) (θ t + (r t).arg) :=
        ray_mul (a t) (Complex.norm_mul_exp_arg_mul_I _)
      have h' : g (y t) * r t = g (f (y t)) := mul_div_cancel₀ _ (yn t)
      rw [Function.iterate_succ']
      exact h' ▸ h

/-! ## Gate band -/

/-- Test near gate points. Gate means the positive-real ray. `P` encodes admissibility
for the test (e.g., we are near enough to an Euler state to take a definite passage). -/
def GateTest (K : Set X) (f : X → X) (g : X → ℂ) (P : X → Prop) (d : X → ℝ) : Prop :=
  ∀ x ∈ tailCore K f, g x = ‖g x‖ →
    (∀ᶠ y in 𝓝[K] x, P y ∧ ContinuousWithinAt d K y) ∧
    (∀ᶠ y in 𝓝[tailCore K f] x,
      (0 < (g y).im → 0 < d y) ∧ ((g y).im < 0 → d y < 0))

variable {P : X → Prop} {d : X → ℝ}

-- A narrow band in the core is uniformly successful.
private lemma core_band [T2Space X] (E : Evolves K f) (G : Spins K f g)
    (D : GateTest K f g P d) :
    ∃ b > (0 : ℝ), ∀ t, |t| ≤ b → ∀ x ∈ tailCore K f, Ray (g x) t →
      (∀ᶠ y in 𝓝[K] x, P y ∧ ContinuousWithinAt d K y) ∧
      (t ≠ 0 → 0 < t * d x) := by
  simp_rw [← Real.dist_0_eq_abs]
  refine (Metric.nhds_basis_closedBall (x := (0 : ℝ))).eventually_iff.mp ?_
  refine ultra_contra fun l hl bad => ?_
  simp only [not_forall, exists_prop] at bad
  obtain ⟨x, hx⟩ := bad.choice
  obtain ⟨a, ha, xa⟩ := ultra_lim E.compact_core (hx.mono fun _ h => h.1)
  have xc := tendsto_nhdsWithin_iff.mpr ⟨xa, hx.mono fun _ h => h.1⟩
  have xK := xc.mono_right (nhdsWithin_mono _ tailCore_subset)
  have ga := ray_lim ((G.cont _ (tailCore_subset ha)).tendsto.comp xK)
    (tendsto_id'.mpr hl) (hx.mono fun _ h => h.2.1)
  rw [Ray, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at ga
  obtain ⟨safe, sign⟩ := D a ha ga.symm
  have hs := xK.eventually (eventually_eventually_nhdsWithin.mpr safe)
  have hp : ∀ᶠ i in (l : Filter ℝ), |i| < Real.pi :=
    (tendsto_id'.mpr hl).abs.eventually (gt_mem_nhds ((abs_zero).trans_lt Real.pi_pos))
  obtain ⟨i, ⟨hi, r, n⟩, pi', s, sn⟩ :=
    (hx.and (hp.and (hs.and (xc.eventually sign)))).exists
  exact n ⟨s, fun h => ray_sign r (G.nz _ (tailCore_subset hi)) pi' h sn⟩

-- In late images, keep admissibility in the band and signs at its edges.
private lemma late_band [T2Space X] (E : Evolves K f) (G : Spins K f g)
    (D : GateTest K f g P d) :
    ∃ b > (0 : ℝ), ∀ᶠ n in atTop, ∀ t x, t ∈ Icc (-b) b → x ∈ f^[n] '' K → Ray (g x) t →
      (P x ∧ ContinuousWithinAt d K x) ∧
      (|t| < b ∨ 0 < t * d x) := by
  obtain ⟨b, bpos, band⟩ := core_band E G D
  refine ⟨b, bpos, ultra_contra fun l hl bad => ?_⟩
  simp only [not_forall, exists_prop] at bad
  obtain ⟨t, ht⟩ := bad.choice
  obtain ⟨x, hx⟩ := ht.choice
  obtain ⟨s, hs, ts⟩ := ultra_lim isCompact_Icc (hx.mono fun _ h => h.1)
  have it := hx.mono fun _ h => h.2.1
  have k := it.mono fun n h => (E.maps.iterate n).image_subset h
  obtain ⟨a, ha, xa⟩ := ultra_lim E.compact k
  have ac := E.limit_mem hl xa it
  have xK := tendsto_nhdsWithin_iff.mpr ⟨xa, k⟩
  have ga := ray_lim ((G.cont _ ha).tendsto.comp xK) ts (hx.mono fun _ h => h.2.2.1)
  obtain ⟨safe, sign⟩ := band s (abs_le.mpr hs) a ac ga
  have dc := (safe.self_of_nhdsWithin ha).2.tendsto.comp xK
  have hn : ∀ᶠ n in (l : Filter ℕ), |t n| < b ∨ 0 < t n * d (x n) := by
    rcases eq_or_ne s 0 with rfl | hs'
    · exact (ts.abs.eventually (gt_mem_nhds (abs_zero.trans_lt bpos))).mono fun _ => Or.inl
    · exact ((ts.mul dc).eventually (lt_mem_nhds (sign hs'))).mono fun _ => Or.inr
  obtain ⟨n, p, q⟩ := (hx.and ((xK.eventually safe).and hn)).exists
  exact p.2.2.2 q

/-! ## Crossing -/

/-- Negative values come up to a zero; on the right they stop.
For an analytic germ, this in particular implies finite odd order. -/
def Crosses (h : ℝ → ℝ) (s : ℝ) : Prop :=
  h s = 0 ∧ (∃ᶠ t in 𝓝 s, h t < 0) ∧ (∀ᶠ t in 𝓝[>] s, 0 ≤ h t)

private lemma band_crossing {θ h : ℝ → ℝ} {b : ℝ} (hb : 0 < b) (c : Continuous θ)
    (p : Tendsto θ atTop atTop) (m : Tendsto θ atBot atBot)
    (band : ∀ t, θ t ∈ Icc (-b) b → ContinuousAt h t ∧ (|θ t| < b ∨ 0 < θ t * h t)) :
    ∃ s, θ s ∈ Icc (-b) b ∧ Crosses h s := by
  -- "left of the crossing": test by h if within the band, by θ outside
  let S := {t | θ t < b ∧ (θ t < -b ∨ h t < 0)}
  have b' := (neg_neg_of_pos hb).trans hb
  have enough' (t) (ht : θ t < -b) : t ∈ S := ⟨ht.trans b', Or.inl ht⟩
  have sne : S.Nonempty := (m.eventually (eventually_lt_atBot (-b))).exists.imp enough'
  have sb : BddAbove S := by
    obtain ⟨a, ha⟩ := eventually_atTop.mp (p.eventually (eventually_ge_atTop b))
    exact ⟨a, fun t ht => le_of_not_gt fun lt => ht.1.not_ge (ha t lt.le)⟩
  let s := sSup S
  have f : ∃ᶠ t in 𝓝 s, t ∈ S := mem_closure_iff_frequently.mp (csSup_mem_closure sne sb)
  have r : ∀ᶠ t in 𝓝[>] s, t ∉ S :=
    eventually_mem_nhdsWithin.mono fun _ ht hS => (le_csSup sb hS).not_gt ht
  have u := c.tendsto s
  have u' := u.mono_left (nhdsWithin_le_nhds (s := Ioi s))
  have lo : -b ≤ θ s :=
    ge_of_tendsto u' (r.mono fun t ht => le_of_not_gt fun l => ht (enough' t l))
  have hi : θ s ≤ b := le_of_tendsto_of_frequently u (f.mono fun _ ht => ht.1.le)
  obtain ⟨hc, sg⟩ := band s ⟨lo, hi⟩
  have neg (hs : -b < θ s) : ∃ᶠ t in 𝓝 s, h t < 0 :=
    (f.and_eventually (u.eventually (lt_mem_nhds hs))).mono fun _ t =>
      t.1.2.resolve_left t.2.not_gt
  have pos (hs : θ s < b) : ∀ᶠ t in 𝓝[>] s, 0 ≤ h t :=
    (r.and (u'.eventually (gt_mem_nhds hs))).mono fun _ t =>
      le_of_not_gt fun lt => t.1 ⟨t.2, Or.inr lt⟩
  have hn (hs : -b < θ s) := le_of_tendsto_of_frequently hc ((neg hs).mono fun _ => le_of_lt)
  have hp (hs : θ s < b) := ge_of_tendsto hc.continuousWithinAt (pos hs)
  have hmul : θ s * h s ≤ 0 := by
    rcases le_total (θ s) 0 with l | g
    · exact mul_nonpos_of_nonpos_of_nonneg l (hp (l.trans_lt hb))
    · exact mul_nonpos_of_nonneg_of_nonpos g (hn ((neg_neg_of_pos hb).trans_le g))
  obtain ⟨l, g⟩ := abs_lt.mp (sg.resolve_right hmul.not_gt)
  exact ⟨s, ⟨lo, hi⟩, le_antisymm (hn l) (hp g), neg l, pos g⟩

/-- Crossing by winding (§J.3).

The initial path winds (in the application a small departure circle, winding about
the equilateral shape). All sufficiently late iterates cross a test `d` at a good
point. The key hypothesis `GateTest` ties `d` near the positive real gate to the
direction of the complex coordinate `g` *just on the core*.
-/
theorem winding [T2Space X] (E : Evolves K f) (G : Spins K f g)
    (D : GateTest K f g P d)
    {x : ℝ → X} (xK : ∀ t, x t ∈ K) (xc : Continuous x)
    {r : ℝ} (hr : 0 < r) (xg : ∀ t, g (x t) = r * Complex.exp (t * Complex.I)) :
    ∀ᶠ n in atTop,
      ∃ t, P (f^[n] (x t)) ∧ Crosses (fun s => d (f^[n] (x s))) t := by
  have xr (t : ℝ) : Ray (g (x t)) t := by
    rw [xg, Ray, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  obtain ⟨b, bp, bn⟩ := late_band E G D
  refine bn.mono fun n band => ?_
  obtain ⟨θ, c, p, m, rθ⟩ := angle_lift E G xK xc xr n
  have safe t (ht : θ t ∈ Icc (-b) b) :=
    band _ _ ht (mem_image_of_mem _ (xK t)) (rθ t)
  have cy := (E.cont.iterate E.maps n).comp_continuous xc xK
  obtain ⟨t, ht, cross⟩ := band_crossing (h := fun s => d (f^[n] (x s))) bp c p m fun s hs =>
    ⟨(safe s hs).1.2.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨cy.tendsto s, .of_forall fun u => E.maps.iterate n (xK u)⟩), (safe s hs).2⟩
  exact ⟨t, (safe t ht).1.1, cross⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.J

/-!
## Compact dynamics interface for §J.3

Energy and spin zero.

We give an interface in terms of two observables on regularized states:

* the rescaled radial velocity (`v`), which is monotone nondecreasing along
  the flow and strictly increases except along homothetic motion;
* a winding test (`g`) on the shape space. If v exceeds its value at
  Lagrange, this test is nonvanishing.

We use a departure loop near Lagrange along which g winds once about zero.
We require a compact dynamics in this region (flow for short time then apply a
scaling), so the winding number is preserved. In the invariant core, crossing
the test ray requires going through the outgoing Euler state. And in that core
near this ray, states are collinear with v at least its Euler value. These
facts will allow switching the test near the ray to detect the local Euler
stable manifold. Thus we follow the paper in using winding to find an
odd-order connection, but going through the invariant core means we need
not analyze forward exits from the Euler saddle.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.J

open Euler Triple Set Filter Topology
open scoped ComplexConjugate

namespace Global

/-- Ratio of (square root of mass radius) to cut radius. -/
def factor (z : W) := √√(1 + ‖z.w‖ ^ 2)

lemma factor_pos (z) : 0 < factor z := by unfold factor; positivity

lemma factor_zero : factor 0 = 1 := by simp [factor]

lemma continuous_factor : Continuous factor := by
  have hw : Continuous W.w := W.wL.continuous
  exact (continuous_const.add (hw.norm.pow _)).sqrt.sqrt

lemma vel_zero (o : PFrame) : o.vel .future 0 0 0 = (o.b : ℂ) := by
  rw [PFrame.vel_zero, add_zero, sq, zero_mul, sub_zero]
  rfl

/-- Rescaled radial velocity on outgoing cuts, energy and spin zero. -/
def vr (o : PFrame) (z : W) : ℝ :=
  ((o.vel .future 0 0 z).re + (conj z.w * z.p).re) / factor z

lemma vr_zero (o : PFrame) : vr o 0 = o.b := by
  rw [vr, vel_zero, factor_zero, Complex.ofReal_re, W.p_zero, mul_zero,
    Complex.zero_re, add_zero, div_one]

lemma cont_vr {o : PFrame} (ho : o.Good) {z} (hz : o.On 1 0 0 z) : ContinuousAt (vr o) z := by
  have c : ContinuousAt (o.cut .future 1 0 0) z :=
    (ho.analytic_cut .future hz).continuousAt.comp
      (f := fun w => (1, 0, 0, w)) (continuousAt_const.prodMk
        (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)))
  have v : ContinuousAt (o.vel .future 0 0) z := by
    have h := (o.pull.continuous.continuousAt.comp c.snd).fst
    simp only [Function.comp_def, o.cut_one, ho.central.unitary.pull_push] at h
    exact h
  have w : ContinuousAt W.w z := W.wL.continuous.continuousAt
  have p : ContinuousAt W.p z := W.pL.continuous.continuousAt
  exact ((Complex.continuous_re.continuousAt.comp v).add
    (Complex.continuous_re.continuousAt.comp (w.star.mul p))).div
    continuous_factor.continuousAt (factor_pos z).ne'

lemma vr_tendsto {o : PFrame} (ho : o.Good) : Tendsto (vr o) (𝓝 0) (𝓝 o.b) :=
  vr_zero o ▸ (cont_vr ho (ho.on_zero zero_lt_one)).tendsto

/-- Rotated outgoing cut. -/
def obs (o : PFrame) (ρ : ℝ) (z : W) (θ : ℝ) : RPt 2 :=
  mapR (azimuth 2 θ) (o.slice .future ρ 0 (0, z))

/-- Data for using the compact dynamics. Threshold chosen last, strictly
above the Lagrange value. `D` is a neighborhood for departure. -/
structure System (L E : PFrame) (v : RPt 2 → ℝ) (g : RPt 2 → ℂ)
    (D : Set W) (ρE c : ℝ) (K : Set (RPt 2)) (f : RPt 2 → RPt 2) : Prop where
  evolves : Evolves K f
  spins : Spins K f g
  start {z : W} (hz : z ∈ D) (hc : c ≤ vr L z) :
    L.slice .future 1 0 (0, z) ∈ K
  good {x} : x ∈ K → (sys E.m 2).Good 0 x
  regJ {x} : x ∈ K → Triple.regJ x = 0
  continuous_v : ContinuousOn v K
  gate {x} : x ∈ tailCore K f → g x = ‖g x‖ →
    ∃ θ, x = obs E ρE 0 θ
  near_gate : ∀ᶠ z in 𝓝 (0 : W), ∀ {ρ}, E.On ρ 0 0 z →
    ∀ θ, obs E ρ z θ ∈ tailCore K f → E.b ≤ vr E z ∧ z.1 = 0
  /-- Away from cutoff, iterating takes a fixed physical time after a fixed scaling. -/
  passage (n : ℕ) (hn : n ≠ 0) : ∃ t > (0 : ℝ), ∃ a > (0 : ℝ), ∀ x ∈ K,
    v (f^[n] x) < E.b + 1 →
    Pass E.m 0 ((dilation a).rpt E.m x) (f^[n] x) t

/-- Observables and how they read on cuts, monotonicity, and availability of
the compact systems for any threshold c (lower bound on v) above Lagrange value. -/
structure Witness (L E : PFrame) where
  v : RPt 2 → ℝ
  g : RPt 2 → ℂ
  gL : ℂ → ℂ
  gE : ℂ → ℂ
  hop {x y δ} : Hop E.m 0 x y δ → 0 < δ.1 →
    v x ≤ v y ∧ (v x = v y → g x = g y)
  atL {ρ z} : L.On ρ 0 0 z → ∀ θ,
    v (obs L ρ z θ) = vr L z ∧ g (obs L ρ z θ) = gL z.w
  atE {ρ z} : E.On ρ 0 0 z → ∀ θ,
    v (obs E ρ z θ) = vr E z ∧ g (obs E ρ z θ) = gE z.w
  gL_zero : gL 0 = 0
  analytic_gL : AnalyticAt ℝ gL 0
  iso_gL : Function.Bijective (fderiv ℝ gL 0)
  analytic_gE : AnalyticAt ℝ gE 0
  sign_gE : ∀ᶠ x : ℝ in 𝓝 0, ∃ a : ℝ, 0 < a ∧ (gE x).im = a * x
  dynamics : ∃ D ∈ 𝓝 (0 : W), ∃ ρE > 0, ∀ c > L.b,
    ∃ K f, System L E v g D ρE c K f

end Global

/-- Compact dynamics for winding between Lagrange and Euler. -/
def GlobalSpec : Prop :=
  ∀ {L E : PFrame}, L.Good → E.Good → L.m = E.m →
    (conj L.e.1 * L.e.2).im ≠ 0 → E.IsReal →
    Nonempty (Global.Witness L E)

end OAI.MathematicalPhysics.NewtonianGravity.Two.J
