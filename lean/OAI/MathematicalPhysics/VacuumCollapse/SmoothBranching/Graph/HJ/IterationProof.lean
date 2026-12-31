module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Iteration
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli

/-! # Infinite iteration for HJ

Assuming a one-slab step preserving the required bounds, we first iterate it
finitely many times, stitching solutions using uniqueness on overlaps. Then
we take an ultrafilter limit as the initial seam goes to the infinite past.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ

set_option autoImplicit false

open Set Filter Topology
open scoped ContDiff
open Extensions

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {τ : ℝ} {H : ℝ × X × Fiber X → ℝ} {J : ℕ} {T : ℝ} {R : ℝ}

private theorem Strong.localize {u : ℝ × X → Fiber X} {I : Set ℝ}
    (h : ∀ t ∈ I, ∀ x, ‖x‖ < 10 → ∃ v I', Strong τ H J R v I' ∧ t ∈ I' ∧
      u =ᶠ[𝓝 (t, x)] v) : Strong τ H J R u I where
  sol ht x hx := by
    obtain ⟨_, _, hv, htv, heq⟩ := h _ ht _ hx
    exact (hv.sol htv hx).congr heq
  cd ht x hx := by
    obtain ⟨_, _, hv, htv, heq⟩ := h _ ht _ hx
    exact (hv.cd htv hx).congr_of_eventuallyEq heq
  jet ht x hx j hj := by
    obtain ⟨_, _, hv, htv, heq⟩ := h _ ht _ hx
    rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds]
    exact hv.jet htv hx j hj
  height ht x hx := by
    obtain ⟨_, _, hv, htv, heq⟩ := h _ ht _ hx
    rw [heq.eq_of_nhds]
    exact hv.height htv hx

omit [NormedSpace ℝ X] in
private theorem near_x (t : ℝ) {x : X} (hx : ‖x‖ < 10) :
    ∀ᶠ p in 𝓝 (t, x), ‖p.2‖ < 10 :=
  continuous_snd.norm.continuousAt.eventually (gt_mem_nhds hx)

-- We set harmless values outside the ball explicitly so that the slices
-- can be treated as *equal* to the sections satisfying P, not just equal
-- on the ball.

private theorem Strong.overwrite {u : ℝ × X → Fiber X} {I : Set ℝ}
    (h : Strong τ H J R u I) {a : ℝ} {s : X → Fiber X}
    (ha : ∀ x, ‖x‖ < 10 → u (a, x) = s x) :
    Strong τ H J R (fun p => if p.1 = a then s p.2 else u p) I := by
  apply Strong.localize
  intro t ht x hx
  refine ⟨_, _, h, ht, ?_⟩
  filter_upwards [near_x t hx] with p hp
  split
  · subst a
    exact (ha p.2 hp).symm
  · rfl

section
variable [Comparison] [FiniteDimensional ℝ X]

private theorem Strong.patch {a b c d : ℝ} {u v : ℝ × X → Fiber X}
    (hu : Strong τ H J R u (Icc a c)) (hv : Strong τ H J R v (Icc b d))
    (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) (reg : Reg τ H)
    (heq : ∀ x, u (b, x) = v (b, x)) :
    Strong τ H J R (fun p => if p.1 < b then u p else v p) (Icc a d) := by
  have hu' := (hu.mono (Icc_subset_Icc hab le_rfl)).toSol
  have hv' := (hv.mono (Icc_subset_Icc le_rfl hcd)).toSol
  have match_eq := hu'.uniq hv' reg (fun x _ => congrArg Prod.fst (heq x))
  apply Strong.localize
  intro t ht x hx
  rcases le_or_gt t b with htb | htb
  · have htc := htb.trans_lt hbc
    refine ⟨_, _, hu, ⟨ht.1, htc.le⟩, ?_⟩
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds htc), near_x t hx] with p hpc hp
    split
    · rfl
    · next hpb => exact (match_eq p.1 ⟨not_lt.mp hpb, hpc.le⟩ p.2 hp).symm
  · refine ⟨_, _, hv, ⟨htb.le, ht.2⟩, ?_⟩
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds htb)] with p hp
    exact ite_eq_right hp.not_gt

private theorem finite_run (reg : Reg τ H) (hT : 0 < T)
    {P : ℕ → (X → Fiber X) → Prop}
    (step : ∀ k s, P (k + 1) s → ∃ u,
      Strong τ H J R u (Icc (seam T (k + 1)) (seam T (k + 1) + 2 * T)) ∧
      (∀ x, ‖x‖ < 10 → u (seam T (k + 1), x) = s x) ∧ P k (fun x => u (seam T k, x)))
    (n : ℕ) (s : X → Fiber X) (hs : P (n + 1) s) :
    ∃ u, Strong τ H J R u (Icc (seam T (n + 1)) T) ∧
      (fun x => u (seam T (n + 1), x)) = s ∧
      ∀ k ≤ n, P k (fun x => u (seam T k, x)) := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    obtain ⟨u₀, hu₀, hs₀, hn₀⟩ := step n s hs
    let u : ℝ × X → Fiber X :=
      fun p => if p.1 = seam T (n + 1) then s p.2 else u₀ p
    rw [two_mul, ← add_assoc, seam_succ] at hu₀
    have hu : Strong τ H J R u _ := hu₀.overwrite hs₀
    have hu_s : (fun x => u (seam T (n + 1), x)) = s :=
      funext fun _ => ite_eq_left rfl
    have earlier : seam T (n + 1) < seam T n := by
      nth_rw 1 [← seam_succ T n]
      exact lt_add_of_pos_right _ hT
    have hu_n : P n (fun x => u (seam T n, x)) := by
      simp only [u, ite_eq_right earlier.ne']
      exact hn₀
    cases n with
    | zero =>
      rw [seam_zero, zero_add T] at hu
      refine ⟨u, hu, hu_s, ?_⟩
      intro k hk
      rw [Nat.eq_zero_of_le_zero hk]
      exact hu_n
    | succ m =>
      obtain ⟨v, hv, hv_eq, hv_p⟩ := ih m (Nat.lt_succ_self m) _ hu_n
      let w := fun p => if p.1 < seam T (m + 1) then u p else v p
      have hw_s : (fun x => w (seam T (m.succ + 1), x)) = s := by
        simpa only [w, ite_eq_left earlier] using hu_s
      refine ⟨w, ?_, hw_s, ?_⟩
      · exact hu.patch hv earlier.le (lt_add_of_pos_right _ hT)
          (add_le_of_nonpos_left (seam_nonpos hT.le _)) reg (congrFun hv_eq.symm)
      · intro k hk
        simp only [w, ite_eq_right (seam_antitone hT.le hk).not_gt]
        rcases hk.eq_or_lt with rfl | hk
        · rw [hv_eq]
          exact hu_n
        · exact hv_p k (Nat.le_of_lt_succ hk)

end

open ContinuousLinearMap in
private theorem SolAt.of_limit {l : Filter ℕ} [l.NeBot]
    {u : ℕ → ℝ × X → Fiber X} {v : ℝ × X → Fiber X} {q : ℝ × X}
    (reg : Reg τ H) (hc : TendsCAt 1 l u v q)
    (hu : ∀ᶠ i in l, SolAt τ H (u i) q) : SolAt τ H v q := by
  have hj := hc.andThen contDiffAt_fst.tendsCAt
  have hd := (hj.fderiv_right (m := 0) (by simp)).tendsto_apply tendsto_const_nhds
  let rhs (y : Fiber X) := H (q.1, q.2, y) • fst ℝ ℝ X +
      τ⁻¹ • y.2.comp (snd ℝ ℝ X)
  have cr : Continuous rhs :=
    ((reg.cd.continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))).fun_smul
        continuous_const).add
      (continuous_const.fun_smul (continuous_snd.clm_comp continuous_const))
  refine ((hj.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt).congr_fderiv ?_
  refine tendsto_nhds_unique_of_eventuallyEq hd
    (cr.continuousAt.tendsto.comp (hc.tendsto_apply tendsto_const_nhds)) ?_
  filter_upwards [hu] with i hi
  exact HasFDerivAt.fderiv hi

public theorem makeIteration [Comparison] : Iteration where
  iterate {X} _ _ _ {τ} {H} {J} {T} {cap} {R} reg hJ hT P start step high := by
    choose u hu init seam_ok using
      fun n => finite_run reg hT step n _ (start (n + 1))
    let p : Ultrafilter ℕ := .of atTop
    have hp : (p : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
    let v := fun q => limUnder p (fun n => u n q)
    have hs : Tendsto (fun n => seam T (n + 1)) p atBot :=
      ((seam_tendsto hT).comp (tendsto_add_atTop_nat 1)).mono_left hp
    have ev {t} (ht : t < T) :
        ∀ᶠ n in (p : Filter ℕ), t ∈ Icc (seam T (n + 1)) T := by
      filter_upwards [hs.eventually (eventually_le_atBot t)] with n hn
      exact ⟨hn, ht.le⟩
    -- Compactness with one derivative to spare, locally at every point.
    have hc {t} (ht : t < T) {x : X} (hx : ‖x‖ < 10) :
        TendsCAt J p u v (t, x) := by
      apply TendsCAt.ascoli (B := R)
      obtain ⟨b, hb⟩ := exists_lt t
      have he : ∀ᶠ q in 𝓝 (t, x), q.1 ∈ Icc b T :=
        continuousAt_fst.eventually (Icc_mem_nhds hb ht)
      filter_upwards [(hs.eventually (eventually_le_atBot b)).prod_mk (he.and (near_x t hx))]
        with ⟨n, t', x'⟩ ⟨hn, ht', hx'⟩
      have htn : t' ∈ Icc (seam T (n + 1)) T := ⟨hn.trans ht'.1, ht'.2⟩
      exact ⟨by simpa only [Nat.cast_add, Nat.cast_one] using (hu n).cd htn hx',
        jnorm_le_iff.mpr ((hu n).jet htn hx')⟩
    have hval {t} (ht : t < T) {x : X} (hx : ‖x‖ < 10) :
        Tendsto (fun n => (u n (t, x)).1) p (𝓝 (v (t, x)).1) :=
      continuousAt_fst.tendsto.comp ((hc ht hx).tendsto_apply tendsto_const_nhds)
    refine ⟨v, { sol := ?_, cd := ?_, jet := ?_, height := ?_, smooth := ?_, approx := ?_ }⟩
    · intro t ht x hx
      refine SolAt.of_limit reg ((hc ht hx).of_le (by exact_mod_cast hJ)) ?_
      filter_upwards [ev ht] with n hn
      exact (hu n).sol hn hx
    · exact fun ht _ hx => (hc ht hx).contDiffAt
    · intro t ht x hx j hj
      have htend := (hc ht hx).tendsto_jet j (Nat.cast_le.mpr hj)
      refine le_of_tendsto (htend.comp (tendsto_id.prodMk tendsto_const_nhds)).norm ?_
      filter_upwards [ev ht] with n hn
      exact (hu n).jet hn hx j (Nat.le_succ_of_le hj)
    · intro t ht x hx
      refine le_of_tendsto (hval ht hx).abs ?_
      filter_upwards [ev ht] with n hn
      exact (hu n).height hn hx
    · filter_upwards [high] with k hk
      intro x hx
      refine contDiffAt_infty.mpr ?_
      intro j
      obtain ⟨C, hC⟩ := hk (j + 1)
      refine (TendsCAt.ascoli (f := fun n x => u n (seam T k, x)) (p := p) (B := C) ?_).contDiffAt
      have hek : ∀ᶠ n in (p : Filter ℕ), k ≤ n := hp (eventually_ge_atTop k)
      filter_upwards [hek.prod_mk (mem_interior_iff_mem_nhds.mp hx)] with ⟨n, y⟩ ⟨hn, hy⟩
      simpa only [Nat.cast_add, Nat.cast_one, jnorm_le_iff] using hC _ (seam_ok n k hn) y hy
    · intro t ht x hx z hz a
      have lt (r : ℝ) := hs.eventually (eventually_lt_atBot r)
      obtain ⟨n, hna, hnt, hn⟩ :=
        ((lt a).and ((lt t).and ((hval ht hx).eventually (gt_mem_nhds hz)))).exists
      exact ⟨_, hna, hnt, u n,
        ((hu n).of_le (Nat.le_succ J)).mono Ico_subset_Icc_self,
        fun y _ => congrArg Prod.fst (congrFun (init n) y), hn⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Graph.HJ.makeIteration

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ
