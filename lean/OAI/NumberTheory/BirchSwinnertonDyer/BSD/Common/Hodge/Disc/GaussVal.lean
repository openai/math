module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Disc.Gauss

/-!
# The rank-two Gauss valuation

Every nonzero x in the radius-one ring has some initial monomial M:
x ≡ M up to strictly higher weight. Thus the Gauss filtration actually
yields a valuation refining the Banach norm. As a first application
we show that principal ideals are closed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Disc

open InvertP

variable {p : Nat.Primes} {x y : Disc p} {g h : G}

def higher (p : Nat.Primes) (g : G) : AddSubgroup (Disc p) where
  carrier := {x | ∃ h, g < h ∧ x ∈ band p h}
  zero_mem' := let ⟨_,h⟩ := exists_nat_scale_gt g; ⟨_,h,(band p _).zero_mem⟩
  neg_mem' := by rintro x ⟨h,hh,hx⟩; exact ⟨_,hh,(band p h).neg_mem hx⟩
  add_mem' := by
    rintro x y ⟨h,hh,hx⟩ ⟨k,hk,hy⟩
    exact ⟨_,lt_min hh hk,(band p _).add_mem (band_anti p (min_le_left ..) hx)
      (band_anti p (min_le_right ..) hy)⟩

lemma higher_le (p : Nat.Primes) (g : G) : higher p g ≤ band p g :=
  fun _ ⟨_,hh,hx⟩ => band_anti p hh.le hx

lemma mul_mem_higher (hx : x ∈ higher p g) (hy : y ∈ band p h) :
    x*y ∈ higher p (g+h) :=
  let ⟨_,hh,hx⟩ := hx
  ⟨_,add_lt_add_left hh _,mul_mem_band hx hy⟩

lemma Mon.eval_mem (M : Mon p) : M.eval ∈ band p M.wt := (Raw.eval M).mem
lemma Mon.eval_notMem (M : Mon p) : M.eval ∉ higher p M.wt :=
  fun ⟨_,hh,h⟩ => hh.not_ge ((monomial_exact ..).mp h)

def Initial (x : Disc p) (M : Mon p) : Prop := x - M.eval ∈ higher p M.wt

namespace Initial
variable {M N : Mon p}

lemma eval (M : Mon p) : Initial M.eval M := by simp [Initial]

lemma mem (hx : Initial x M) : x ∈ band p M.wt :=
  sub_add_cancel x M.eval ▸ (band p _).add_mem (higher_le p _ hx) M.eval_mem

lemma notMem (hx : Initial x M) : x ∉ higher p M.wt :=
  fun h => M.eval_notMem (sub_sub_self x M.eval ▸ (higher p _).sub_mem h hx)

lemma ne (hx : Initial x M) : x ≠ 0 :=
  fun h => hx.notMem (by rw [h]; exact (higher p _).zero_mem)

lemma mem_iff (hx : Initial x M) : x ∈ band p g ↔ g ≤ M.wt :=
  ⟨fun h => le_of_not_gt (fun hh => hx.notMem ⟨_,hh,h⟩), fun h => band_anti p h hx.mem⟩

lemma unique (hx : Initial x M) (hx' : Initial x N) : M.wt = N.wt :=
  (hx'.mem_iff.mp hx.mem).antisymm (hx.mem_iff.mp hx'.mem)

lemma mul (hx : Initial x M) (hy : Initial y N) : Initial (x*y) (M*N) := by
  rw [Initial, Mon.eval_mul, Mon.wt_mul, ← sub_add_sub_cancel _ (M.eval*y), ← sub_mul, ← mul_sub]
  refine (higher p _).add_mem (mul_mem_higher hx hy.mem) ?_
  rw [mul_comm, add_comm]
  exact mul_mem_higher hy M.eval_mem

end Initial

/-- An approximate expansion using monomials of distinct exponents. -/
lemma initial_of_expansion {ι : Type*} {s : Finset ι} {f : ι → Mon p}
    (h : x - ∑ i ∈ s, (f i).eval ∈ band p g) (hs : Set.InjOn (fun i => (f i).n) s)
    {i : ι} (hi : i ∈ s) (hi' : ∀ j ∈ s, (f i).wt ≤ (f j).wt)
    (hi'' : (f i).wt < g) :
    Initial x (f i) := by
  classical
  rw [Initial, ← sub_add_sub_cancel _ (∑ j ∈ s, (f j).eval), ← Finset.sum_erase_eq_sub hi]
  refine (higher p _).add_mem ⟨_,hi'',h⟩ (sum_mem ?_)
  intro j hj
  obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
  exact ⟨_, (hi' j hj).lt_of_ne (fun he => hne (hs hj hi ((f j).n_eq_of_wt _ he.symm))),
    (f j).eval_mem⟩

lemma expansion_criterion {ι : Type*} {s : Finset ι} {f : ι → Mon p}
    (h : x - ∑ i ∈ s, (f i).eval ∈ band p g) (hs : Set.InjOn (fun i => (f i).n) s) :
    x ∈ band p g ↔ ∀ i ∈ s, g ≤ (f i).wt := by
  constructor
  · intro hx i hi
    obtain ⟨j,hj,hj'⟩ := s.exists_min_image (fun j => (f j).wt) ⟨i,hi⟩
    by_contra! hh
    have hj'' := lt_of_le_of_lt (hj' i hi) hh
    exact hj''.not_ge ((initial_of_expansion h hs hj hj' hj'').mem_iff.mp hx)
  · intro hw
    exact sub_add_cancel x _ ▸ (band p _).add_mem h (sum_mem fun i hi =>
      (monomial_exact ..).mpr (hw i hi))

lemma initial_some {ι : Type*} {s : Finset ι} {f : ι → Mon p}
    (h : x - ∑ i ∈ s, (f i).eval ∈ band p g) (hs : Set.InjOn (fun i => (f i).n) s)
    (hx : x ∉ band p g) :
    ∃ i ∈ s, Initial x (f i) := by
  rw [expansion_criterion h hs] at hx
  push Not at hx
  obtain ⟨i,hi,hi'⟩ := hx
  obtain ⟨j,hj,hj'⟩ := s.exists_min_image (fun j => (f j).wt) ⟨i,hi⟩
  exact ⟨j,hj,initial_of_expansion h hs hj hj' ((hj' i hi).trans_lt hi')⟩

private lemma expand_ainf (a : AInf p) {i j : ℤ} (h : i ≤ j) :
    ∃ s : Finset (Mon p), Set.InjOn Mon.n (s : Set (Mon p)) ∧ (∀ M ∈ s, i ≤ M.n) ∧
      pp p i * algebraMap _ _ a - ∑ M ∈ s, M.eval ∈ band p (scale j) := by
  classical
  induction i, h using Int.leInductionDown generalizing a with
  | base =>
    refine ⟨∅, by simp, by simp, ?_⟩
    simpa using ((Raw.ainf a).pp_mul j).mem
  | pred i hi ih =>
    obtain ⟨b,hb⟩ := (AInf.red_eq_zero (a - AInf.teich (AInf.red a))).mp (by simp)
    obtain ⟨s,hs,hi',h⟩ := ih b
    rw [sub_eq_iff_eq_add] at hb
    rw [hb, map_add, mul_add, map_mul, map_natCast, ← mul_assoc, ← pp_one, ← pp_add, sub_add_cancel]
    by_cases ha : AInf.red a = 0
    · exact ⟨s,hs, fun M hM => le_trans (by omega) (hi' M hM), by simpa [ha] using h⟩
    let M : Mon p := ⟨i-1, AInf.red a, ha⟩
    have hn : M.n = i-1 := rfl
    have hm : M ∉ s := fun hm => by have := hi' M hm; omega
    refine ⟨insert M s, ?_, ?_, ?_⟩
    · rw [Finset.coe_insert, Set.injOn_insert hm]
      refine ⟨hs,?_⟩
      rintro ⟨N,hN,he⟩
      have := hi' N hN
      omega
    · intro N hN
      rcases Finset.mem_insert.mp hN with (rfl|hN)
      · exact le_of_eq hn.symm
      · exact le_trans (by omega) (hi' N hN)
    · have he : M.eval = pp p (i-1) * algebraMap _ _ (AInf.teich (AInf.red a)) := rfl
      rw [Finset.sum_insert hm, add_comm M.eval, he, add_sub_add_right_eq_sub]
      exact h

lemma expand (x : Disc p) (g : G) :
    ∃ s : Finset (Mon p), Set.InjOn Mon.n (s : Set (Mon p)) ∧
      x - ∑ M ∈ s, M.eval ∈ band p g := by
  obtain ⟨j,hj⟩ := exists_nat_scale_gt g
  obtain ⟨y,hy,h⟩ := approx x j
  obtain ⟨n,a,ha⟩ := hy.clear
  obtain ⟨s,hs,-,he⟩ := expand_ainf a (show -(n : ℤ) ≤ j by omega)
  rw [← ha, ← pp_natCast, pp_neg_mul_cancel] at he
  exact ⟨s,hs,sub_add_sub_cancel x y _ ▸ band_anti p (by simpa using hj.le)
    ((band p _).add_mem ((scale_iff _ _).mpr h) he)⟩

lemma exists_initial (hx : x ≠ 0) : ∃ M, Initial x M := by
  obtain ⟨j,hj⟩ := ((tendsto_rad_natCast p).eventually
    (gt_mem_nhds (norm_pos_iff.mpr hx))).exists
  obtain ⟨s,hs,h⟩ := expand x (scale ((j : ℤ) : ℝ))
  obtain ⟨M,_,h⟩ := initial_some (f := id) h hs (by rw [scale_iff]; exact not_le.mpr hj)
  exact ⟨M,h⟩

private lemma exists_gauss (p : Nat.Primes) :
    ∃ v : AddValuation (Disc p) (WithTop G), ∀ x M, Initial x M → v x = M.wt := by
  classical
  let v (x : Disc p) : WithTop G :=
    if h : x = 0 then ⊤ else (exists_initial h).choose.wt
  have he x M (h : Initial x M) : v x = M.wt := by
    unfold v
    rw [_root_.dite_eq_right h.ne, h.unique (exists_initial h.ne).choose_spec]
  have h0 : v 0 = ⊤ := _root_.dite_eq_left rfl
  have hv {g : G} {x} : g ≤ v x ↔ x ∈ band p g := by
    by_cases h : x = 0
    · simp [h,h0]
    obtain ⟨M,hM⟩ := exists_initial h
    rw [he x M hM, WithTop.coe_le_coe, hM.mem_iff]
  refine ⟨.of v h0 ?_ ?_ ?_, he⟩
  · simpa [Mon.eval_P, pp_zero, Mon.wt_P] using he _ _ (Initial.eval (Mon.P p 0))
  · intro x y
    by_cases h : x = 0
    · simp [h,h0]
    obtain ⟨M,hM⟩ := exists_initial h
    obtain ⟨g,hg⟩ : ∃ g : G, min (v x) (v y) = g :=
      let hv' : min (v x) (v y) < ⊤ :=
        lt_of_le_of_lt (min_le_left ..) (by rw [he x M hM]; exact WithTop.coe_lt_top ..)
      ⟨_,(WithTop.coe_untop _ hv'.ne).symm⟩
    rw [hg, hv]
    exact (band p _).add_mem (hv.mp (hg ▸ min_le_left ..)) (hv.mp (hg ▸ min_le_right ..))
  · intro x y
    by_cases hx : x = 0
    · simp [hx,h0]
    by_cases hy : y = 0
    · simp [hy,h0]
    obtain ⟨M,hM⟩ := exists_initial hx
    obtain ⟨N,hN⟩ := exists_initial hy
    rw [he x M hM, he y N hN, he _ _ (hM.mul hN), Mon.wt_mul, WithTop.coe_add]

@[no_expose] def gauss : AddValuation (Disc p) (WithTop G) := (exists_gauss p).choose

lemma Initial.gauss_eq {M : Mon p} (hx : Initial x M) : gauss x = M.wt :=
  (exists_gauss p).choose_spec _ _ hx

lemma gauss_eval (M : Mon p) : gauss M.eval = M.wt := (Initial.eval M).gauss_eq

lemma gauss_lt_top (hx : x ≠ 0) : gauss x < ⊤ :=
  let ⟨_,h⟩ := exists_initial hx
  h.gauss_eq ▸ WithTop.coe_lt_top _

lemma mem_band : x ∈ band p g ↔ g ≤ gauss x := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨_,h⟩ := exists_initial hx
  rw [h.gauss_eq, WithTop.coe_le_coe, h.mem_iff]

lemma gauss_pp (p : Nat.Primes) (j : ℤ) :
    gauss (pp p j : Disc p) = scale j := by
  simpa only [Mon.eval_P, Mon.wt_P] using gauss_eval (Mon.P p j)

lemma gauss_p (p : Nat.Primes) : gauss (p : Disc p) = scale 1 := by
  simpa [pp_one] using gauss_pp p 1

lemma scale_nat (x : Disc p) (n : ℕ) : x ∈ band p (scale n) ↔ ‖x‖ ≤ rad p n := by
  simpa only [Int.cast_natCast] using scale_iff x n

lemma isUniformInducing_mul (hx : x ≠ 0) : IsUniformInducing (x * ·) := by
  refine Metric.isUniformInducing_iff.mpr
    ⟨(ContinuousLinearMap.mul ℚ_[p] _ x).uniformContinuous, fun δ hδ => ?_⟩
  obtain ⟨n,hn⟩ := ((tendsto_rad_natCast p).eventually (gt_mem_nhds hδ)).exists
  obtain ⟨M,hM⟩ := exists_initial hx
  obtain ⟨m,hm⟩ := exists_nat_scale_gt (M.wt + scale n)
  refine ⟨_,rad_pos p m, fun {a b} h => lt_of_le_of_lt ?_ hn⟩
  rw [dist_eq_norm, ← scale_nat, mem_band, ← WithTop.add_le_add_iff_left (gauss_lt_top hx).ne,
      ← AddValuation.map_mul, hM.gauss_eq, ← WithTop.coe_add]
  apply le_trans (WithTop.coe_le_coe.mpr hm.le)
  rw [← mem_band, scale_nat, mul_sub, ← dist_eq_norm]
  exact h.le

lemma isClosed_dvd (x : Disc p) : IsClosed {y | x ∣ y} := by
  by_cases hx : x = 0
  · simp [hx]
  rw [show {y | x ∣ y} = Set.range (x * ·) from Set.ext fun _ => exists_congr fun _ => eq_comm]
  exact (isUniformInducing_mul hx).isComplete_range.isClosed

lemma Initial.tail_le_of_dvd {M N : Mon p}
    (hx : Initial x M) (hy : Initial y N) (h : x ∣ y) : M.v ≤ N.v := by
  obtain ⟨z,rfl⟩ := h
  obtain ⟨K,hz⟩ := exists_initial (right_ne_zero_of_mul hy.ne)
  have he := congrArg tail (hy.unique (hx.mul hz))
  rw [Mon.tail_wt, Mon.tail_wt, Mon.v_mul] at he
  exact he.symm ▸ le_add_of_nonneg_right K.v_nonneg

lemma Mon.exists_mul {M N : Mon p} (h : M.v ≤ N.v) : ∃ K, N = M*K := by
  rw [← WithTop.coe_le_coe, ← M.valp, ← N.valp, valp_le_iff_dvd] at h
  obtain ⟨c,hc⟩ := h
  rcases M with ⟨m,a,ha⟩
  rcases N with ⟨n,b,hb⟩
  change b = _ at hc
  subst b
  refine ⟨⟨n-m, c, right_ne_zero_of_mul hb⟩, ?_⟩
  simp [show ((⟨m,a,ha⟩ : Mon p) * ⟨n-m,c,right_ne_zero_of_mul hb⟩) =
    ⟨m+(n-m),a*c,hb⟩ from rfl]

/-!
## A division lemma

If d has a strict initial monomial (gap in the real weight) and does not
divide x, then one can find a remainder y ≡ x mod d such that the initial
monomial of y is not divisible by that of d (i.e., has smaller tail).

Indeed, given that divisibility between initial monomials, the obvious
correction subtracting d times a monomial just removes the initial term
of y (up to a strip of width equal to the gap). So if we could always do
this, we'd increase the weight at least by the width of the strip after
finitely many steps (using an expansion of y). Thus we'd approach zero;
but the ideal generated by d is closed.
-/

section Division

variable {d : Disc p} {D : Mon p} {gap : G} (hgap : 0 < w gap)
    (hd : d - D.eval ∈ band p (D.wt + gap))

include hgap hd

private lemma raise (hx : x ∈ band p g)
    (h : ∀ (c : Disc p) (M : Mon p), Initial (x - d*c) M → D.v ≤ M.v) :
    ∃ c, x - d*c ∈ band p (g+gap) := by
  classical
  obtain ⟨s,hs,he⟩ := expand x (g+gap)
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    by_cases hx' : x ∈ band p (g+gap)
    · exact ⟨0, by simpa⟩
    obtain ⟨M,hM,hi⟩ := initial_some (f := id) he hs hx'
    change Initial _ M at hi
    have hl := hi.mem_iff.mp hx
    obtain ⟨K,hK⟩ := Mon.exists_mul (h 0 M (by simpa using hi))
    have he' : d*K.eval - M.eval ∈ band p (g+gap) := by
      refine band_anti p (add_le_add_left hl gap) ?_
      rw [hK, Mon.eval_mul, Mon.wt_mul, ← sub_mul, add_right_comm]
      exact mul_mem_band hd K.eval_mem
    have hx'' : x - d*K.eval ∈ band p g := by
      have hg : 0 ≤ gap := wt_le.mpr (.inl (by rwa [map_zero]))
      apply (band p _).sub_mem hx
      exact sub_add_cancel (d*K.eval) M.eval ▸ (band p _).add_mem
        (band_anti p (le_add_of_nonneg_right hg) he') (band_anti p hl M.eval_mem)
    obtain ⟨c,hc⟩ := ih _ (Finset.erase_ssubset hM) hx''
      (fun c N => by rw [sub_sub, ← mul_add]; exact h _ _)
      (hs.mono (Finset.erase_subset ..)) (by
        rw [Finset.sum_erase_eq_sub hM, sub_sub_sub_comm]
        exact (band p _).sub_mem he he')
    rw [sub_sub, ← mul_add] at hc
    exact ⟨_,hc⟩

omit hgap hd in
lemma mem_of_closed {S : Set (Disc p)} (hs : IsClosed S)
    (h : ∀ g : G, ∃ y ∈ S, x-y ∈ band p g) : x ∈ S := by
  rw [← hs.closure_eq]
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨n,hn⟩ := ((tendsto_rad_natCast p).eventually (gt_mem_nhds hε)).exists
  obtain ⟨y,hy,h⟩ := h (scale n)
  exact ⟨y,hy,by rw [dist_eq_norm]; exact ((scale_nat ..).mp h).trans_lt hn⟩

theorem dvd_of_initial
    (h : ∀ (c : Disc p) (M : Mon p), Initial (x - d*c) M → D.v ≤ M.v) : d ∣ x := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨N,hN⟩ := exists_initial hx
  have hm (m : ℕ) : ∃ c, x - d*c ∈ band p (N.wt + m • gap) := by
    induction m with
    | zero => exact ⟨0, by simpa using hN.mem⟩
    | succ m ih =>
      obtain ⟨c,hc⟩ := ih
      obtain ⟨e,he⟩ := raise hgap hd hc (fun a M => by rw [sub_sub, ← mul_add]; exact h _ _)
      rw [sub_sub, ← mul_add, add_assoc, ← succ_nsmul] at he
      exact ⟨_,he⟩
  apply mem_of_closed (isClosed_dvd d)
  intro g
  obtain ⟨m,h⟩ := exists_lt_nsmul hgap (w g - w N.wt)
  have hg : g ≤ N.wt + m • gap := by
    rw [wt_le, map_add, map_nsmul]
    exact .inl (by rwa [add_comm, ← sub_lt_iff_lt_add])
  obtain ⟨c,hc⟩ := hm m
  exact ⟨_,dvd_mul_right d c,band_anti p hg hc⟩

end Division

lemma initial_of_red {a : AInf p} {r : ℝ}
    (ha : Tilt.v (AInf.red a).val = r) (hr : r < 1) :
    ∃ M : Mon p, Initial (algebraMap _ _ a) M ∧ M.v = r ∧ M.n = 0 ∧ M.a = AInf.red a ∧
      algebraMap _ _ a - M.eval ∈ band p (scale 1) := by
  let M : Mon p := ⟨0, AInf.red a, AInf.red_ne_zero_of_v ha⟩
  have hv : M.v = r := WithTop.coe_eq_coe.mp (M.valp.symm.trans ha)
  have he : M.wt < scale 1 := by
    rw [wt_lt, Mon.w_wt, hv, w_scale, show M.n = 0 by rfl, Int.cast_zero, zero_add]
    exact .inl hr
  have hm : algebraMap _ _ a - M.eval ∈ band p (scale 1) := by
    obtain ⟨b,hb⟩ := (AInf.red_eq_zero (a - AInf.teich (AInf.red a))).mp (by simp)
    rw [Mon.eval, show M.n = 0 by rfl, pp_zero, one_mul, show M.a = AInf.red a by rfl,
      ← map_sub, hb, map_mul, map_natCast]
    simpa only [Int.cast_one, pp_one, add_zero] using ((Raw.ainf b).pp_mul 1).mem
  exact ⟨M,⟨_,he,hm⟩,hv,rfl,rfl,hm⟩

/-- If d ∈ A_inf reduces to an element of valuation < 1,
then "almost divisibility" by d implies actual divisibility
in the radius-one ring. -/
theorem dvd_of_almost {d : AInf p} {r : ℝ}
    (hd : Tilt.v (AInf.red d).val = r) (hr : r < 1)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (a : AInf p) (b : ℝ), Tilt.v (AInf.red a).val = b ∧ b < ε ∧
      algebraMap _ _ d ∣ x * algebraMap _ _ a) :
    algebraMap _ _ d ∣ x := by
  obtain ⟨D,hD,hv,hn,-,he⟩ := initial_of_red hd hr
  let gap := scale 1 - D.wt
  have hg : 0 < w gap := by simpa [gap,hv,hn] using hr
  refine dvd_of_initial (D := D) hg (by simpa only [gap, add_sub_cancel] using he) ?_
  intro c M hM
  by_contra! hc
  obtain ⟨a,b,ha,hb,h⟩ := h _ (lt_min (sub_pos.mpr hc) one_pos)
  obtain ⟨N,hN,hv',-⟩ := initial_of_red ha (lt_of_lt_of_le hb (min_le_right ..))
  have hv'' := hD.tail_le_of_dvd (hM.mul hN) (by
    rw [sub_mul, mul_assoc]
    exact dvd_sub h (dvd_mul_right ..))
  rw [Mon.v_mul, hv'] at hv''
  exact absurd (lt_of_lt_of_le hb (min_le_left ..)) (by linarith)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Disc
