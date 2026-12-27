module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Site
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardControl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plateau
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sep.Band


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Real
namespace BSD.P4.Sep
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound P2 SharedCat

variable {α : Type} {u : α → ℝ}


open Rx

private lemma cost_bound
    (F : Level)
    (p q : α → Profile)
    (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i)
    (ha : ∀ i, p i ⊓ q i = 0)
    (L : α → ℝ) (hL : Lin u L)
    (hs : ∀ i x, (p i+q i) x ≠ 0 → |x.t| ≤ L i)
    (Y : ℝ) (hY : 0 ≤ Y)
    (hy : ∀ i (x : TimeAxis), x.R * (p i+q i) x ≤ Y)
    (d : α → ℝ) (hd : ∀ i, 0 < d i) (hi : ExpLin u (fun i => (d i)⁻¹))
    (hg : ∀ i x y, 0 < p i x → 0 < q i y → d i ≤ |x.t-y.t|) :
    ∃ k : α → ℝ, Lin u k ∧ (∀ i, 0 ≤ k i) ∧
      ∀ i w, cost F w (ofSeam (p i)) (ofSeam (q i)) ≤ ENNReal.ofReal (k i) := by
  let s i := |L i| - -|L i|
  have hs0 i : 0 ≤ s i := by unfold s; linarith [abs_nonneg (L i)]
  have hsl : Lin u s := hL.abs.sub hL.abs.neg
  obtain ⟨D,hD,hf⟩ := cost_fin_uniform F
  refine ⟨_, ((hsl.add ((hsl.const_mul 2).expLin.mul hi).ell).const_mul Y).max
    (((hsl.const_mul 2).add (.const _ D)).const_mul Y), ?_, ?_⟩
  · intro i; exact le_trans (mul_nonneg hY (add_nonneg (hs0 i) (ell_nonneg _)))
      (le_max_left ..)
  intro i w
  have loc x (h : 0 < (p i + q i) x) : x.t ∈ Set.Icc (-|L i|) |L i| :=
    abs_le.mp ((hs i x h.ne').trans (le_abs_self _))
  cases w with
  | finite w =>
    apply le_trans _ (ENNReal.ofReal_le_ofReal (le_max_right ..))
    exact (hf w _ _ _ _ (ha i) (hs0 i) hY (hy i)
      (fun x y hx hy => sub_le_sub (loc y hy).2 (loc x hx).1)).1
  | infinite w =>
    apply le_trans _ (ENNReal.ofReal_le_ofReal (le_max_left ..))
    have hp' : 0 ≤ 2 * s i * (d i)⁻¹ := by
      have := hd i; have := hs0 i; positivity
    rw [ell, abs_of_nonneg hp', ← div_eq_mul_inv]
    exact cost_arch_gap (by linarith [abs_nonneg (L i)]) (hd i) (hp i) (hq i) hY
      loc (hy i) (fun x y hx hy _ => hg i x y hx hy)


/-- Logarithmic gap and bounded second-end thickness give a guard on the second
end with linearly controlled durations. -/
theorem gap_guard
    (p q : Ctrl u Seam) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (sp : edge p) (sq : edge q)
    (Y : ℝ) (hY : 0 ≤ Y)
    (hy : ∀ i (x : TimeAxis), x.R * (p i x + q i x) ≤ Y)
    (d : α → ℝ) (hd : ∀ i, 0 < d i) (hi : ExpLin u (fun i => (d i)⁻¹))
    (hg : ∀ i x y, 0 < p i x → 0 < q i y → d i ≤ |x.t-y.t|) :
    apart p q ∧ ∃ m : Cut (Ctrl u Pole),
      costEdges p q m.val ∧ (∀ i, (m.val i).IsPin) ∧
      ∃ k, Lin u k ∧ (∀ i, 0 ≤ k i) ∧ ∀ i g, m.val i g ≤ k i := by
  have ha : apart p q := by
    intro i x
    rcases (show 0 ≤ p i x from hp i x).eq_or_lt with h|h
    · left; exact h.symm
    rcases (show 0 ≤ q i x from hq i x).eq_or_lt with h'|h'
    · right; exact h'.symm
    specialize hg i x x h h'
    simp at hg
    exact ((hd i).not_ge hg).elim
  obtain ⟨E, he⟩ := p.controlled.seam_level
  obtain ⟨F, hf⟩ := q.controlled.seam_level
  let m : Cut (Ctrl u Pole) := ⟨⟨_, controlled_leastGuard (F := E ⊔ F) p.controlled
    q.controlled sp sq hp hq ha⟩, fun i => leastGuard_nonneg _ _ _⟩

  have pin (i) : (m.val i).IsPin := leastGuard_pin _ _ _
  refine ⟨ha, m, ?_, pin, ?_⟩
  · intro i
    apply (Seam.costEdges_pole ..).mpr
    exact (finiteCosts_apart (hp i) (hq i) (ha i)
      (Seam.Short.compact sp i) (Seam.Short.compact sq i)).guards
      ⟨(he i).mono le_sup_left, by simp, by simp⟩
      ⟨(hf i).mono le_sup_right, by simp, by simp⟩
  · have hap (i) : (p i).toProfile ⊓ (q i).toProfile = 0 := by
      ext x
      change min (p i x) (q i x) = 0
      rcases ha i x with h|h <;> rw [h]
      · exact min_eq_left (hq i x)
      · exact min_eq_right (hp i x)
    obtain ⟨L, hL, hs⟩ := Seam.Short.add sp sq
    obtain ⟨k, kl, kn, kb⟩ := cost_bound (E ⊔ F) _ _ hp hq hap L hL hs Y hY hy d hd hi hg
    refine ⟨k, kl, kn, ?_⟩
    intro i g
    have hm : (m.val i).AtLevel (E ⊔ F) := leastGuard_level _ _ _
    cases g with
    | inr x => rw [pin i x]; exact kn _
    | inl x =>
      rw [← hm.down_res]
      exact leastGuard_le (kn _) (kb _ _)


open Log
variable {b : Budget α}

private theorem gap_seam
    (A Z : Band b)
    (r : ℝ) (hu : ∀ i, Z.hi i ≤ r)
    (d : α → ℝ) (hd : ∀ i, 0 < d i)
    (hl : Lin b.u d) (hi : ExpLin b.u (fun i => (d i)⁻¹)) :
    ∃ p : Cut (Ctrl b.u Seam), edge p.val ∧
      (∀ i, ∀ s ∈ Set.Ico (A.lo i) (A.hi i), ∀ x : TimeAxis,
        s + x.t ∈ Set.Ico (Z.lo i) (Z.hi i) → exp s ≤ p.val i x) ∧
      (∀ i (x : TimeAxis), x.R * p.val i x ≤ exp r) ∧
      (∀ i x, 0 < p.val i x → A.lo i < A.hi i ∧
        Z.lo i - A.hi i - d i ≤ x.t ∧ x.t ≤ Z.hi i - A.lo i + d i) := by
  let s i := A.lo i - Z.hi i
  let t i := A.hi i - Z.lo i
  let e i := if A.lo i < A.hi i then exp r else 0
  let w i := Seam.plateau (s i - d i) (s i) (t i) (t i + d i)
  have low : Lin b.u (fun i => s i - d i) := (A.lin_lo.sub Z.lin_hi).sub hl
  have high : Lin b.u (fun i => t i + d i) := (A.lin_hi.sub Z.lin_lo).add hl

  have hw : Controlled b.u w :=
    Seam.controlled_plateau low high (by simpa using hi) (by simpa using hi)
  have he : ExpLin b.u e :=
    ExpLin.ite _ (ExpLin.const _ _) (ExpLin.const _ _)
  have hen (i) : 0 ≤ e i := by unfold e; split; exact (exp_pos _).le; exact le_rfl
  let pp : Ctrl b.u Seam := ⟨_, hw.seam_smul he⟩
  have hp : 0 ≤ pp := fun i => smul_nonneg (hen i) (Seam.plateau_nonneg _ _ _ _)
  let p : Cut (Ctrl b.u Seam) := ⟨rev pp, map_nonneg _ hp⟩
  have eqn (i) (x : TimeAxis) : x.R * p.val i x = e i * w i x⁻¹ := by
    change x.R * (pp i).transpose x = _
    rw [Seam.toProfile_transpose, Profile.transpose_apply,
      mul_inv_cancel_left₀ (TimeType.R_ne_zero _)]
    rfl
  refine ⟨p, (((Seam.Short.plateau low high s t).smul e).rev), ?_, ?_, ?_⟩

  · rintro i a ⟨ha,ha'⟩ x ⟨hz,hz'⟩
    have hw1 : w i x⁻¹ = 1 := Seam.plateau_one (sub_lt_self _ (hd i))
      (lt_add_of_pos_right _ (hd i)) (by
        rw [TimeType.inv_t]
        unfold s t
        constructor <;> linarith)
    apply le_of_mul_le_mul_right _ (TimeType.R_pos x)
    rw [mul_comm (p.val i x), eqn, hw1, mul_one, show e i = _ from _root_.ite_eq_left (ha.trans_lt ha')]
    rw [TimeType.R, ← exp_add, exp_le_exp]
    exact hz'.le.trans (hu _)
  · intro i x
    rw [eqn]
    refine (mul_le_of_le_one_right (hen _) (Seam.plateau_le_one ..)).trans ?_
    unfold e; split; exact le_rfl; exact (exp_pos _).le
  · intro i x hx
    have hn : x.R * p.val i x ≠ 0 := mul_ne_zero (TimeType.R_ne_zero _) hx.ne'
    rw [eqn, mul_ne_zero_iff] at hn
    have hw := Seam.plateau_support hn.2
    rw [TimeType.inv_t] at hw
    unfold s t at hw
    exact ⟨by_contradiction (fun h => hn.1 (_root_.ite_eq_right h)), by linarith [hw.2], by linarith [hw.1]⟩


/-- Gap separation geometry.

`A` is the main-axis slot, `B` multiplies there, `Z` the auxiliary slot.
We obtain two short edges `p,q` and guard `m`, to enable the factorization
`B | q | m` on the double slot of `A,Z`. -/
theorem gap_geometry
    (A B Z : Band b) (h : A.Gap B (mesh b))
    (l r : ℝ) (hl : ∀ i, l ≤ Z.lo i) (hu : ∀ i, Z.hi i ≤ r)
    (hz : ∀ i, Z.hi i - Z.lo i ≤ mesh b i / 4) :
    ∃ p q : Cut (Ctrl b.u Seam), ∃ m : Cut (Ctrl b.u Pole),
      edge p.val ∧ edge q.val ∧ apart p.val q.val ∧ costEdges p.val q.val m.val ∧
      (∀ i, ∀ s ∈ Set.Ico (A.lo i) (A.hi i), ∀ x : TimeAxis,
        s + x.t ∈ Set.Ico (Z.lo i) (Z.hi i) → exp s ≤ p.val i x) ∧
      (∀ i, ∀ s ∈ Set.Ico (B.lo i) (B.hi i), ∀ x : TimeAxis,
        s + x.t ∈ Set.Ico (Z.lo i) (Z.hi i) → exp s ≤ q.val i x) ∧
      (∀ i, (m.val i).IsPin) ∧
      ∃ k, Poly b.u k ∧ ∀ i t, 0 < Z.cut.val i t → ∀ g, m.val i g ≤ k i * exp t := by
  let d i := mesh b i / 4
  have hd i : 0 < d i := div_pos (mesh_pos _) (by norm_num)
  have dl : Lin b.u d := (Lin.const _ 1).of_le' fun i => by
    rw [abs_of_pos (hd _)]
    unfold d; linarith [mesh_le_one (b := b) i]
  have di : ExpLin b.u (fun i => (d i)⁻¹) :=
    ((ExpLin.const _ 4).mul ((Lin.refl b.u).add (.const _ 8)).exp).congr fun _ => by
      unfold d
      rw [mesh, div_eq_mul_inv, exp_neg, mul_inv_rev, inv_inv, inv_inv]
  obtain ⟨p, pe, pc, pw, ps⟩ := gap_seam A Z r hu d hd dl di
  obtain ⟨q, qe, qc, qw, qs⟩ := gap_seam B Z r hu d hd dl di
  have hg i x y (hx : 0 < p.val i x) (hy : 0 < q.val i y) : d i ≤ |x.t - y.t| := by
    obtain ⟨ha, hx1, hx2⟩ := ps i x hx
    obtain ⟨hb, hy1, hy2⟩ := qs i y hy
    have := hz i
    rcases h i ha hb with g|g
    · refine le_trans ?_ (le_abs_self _)
      dsimp [d] at *
      linarith
    · refine le_trans ?_ (neg_le_abs _)
      dsimp [d] at *
      linarith
  obtain ⟨ha,m,guard,pin,k,kl,kn,kb⟩ :=
    gap_guard p.val q.val p.property q.property pe qe (exp r + exp r)
      (by positivity) (fun i x => by rw [mul_add]; exact add_le_add (pw ..) (qw ..)) d hd di hg
  refine ⟨p,q,m,pe,qe,ha,guard,pc,qc,pin,_,(kl.const_mul (exp (-l))).poly,?_⟩
  intro i t ht g
  rw [Band.cut_apply, Leg.band_apply_of_le (Z.le _)] at ht
  have lt : l ≤ t := by split at ht <;> grind
  rw [mul_comm _ (k i), mul_assoc, ← exp_add]
  exact (kb i g).trans (le_mul_of_one_le_right (kn i) (one_le_exp_iff.mpr (by linarith)))

end BSD.P4.Sep
open Real MeasureTheory Set
namespace BSD.P4.Sep
open P2 SharedCat

variable {a b c d : ℝ}


private theorem integral_box (h : a ≤ b) :
    ∫ x in Icc a b, exp x = exp b - exp a := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_exp x)
    (continuous_exp.intervalIntegrable _ _)

private theorem integrable_plateau (a b c d : ℝ) :
    Integrable (fun t => exp t * trPlateau a b c d t) :=
  (continuous_exp.mul (trPlateau.continuous ..)).integrable_of_hasCompactSupport
    trPlateau.hasCompactSupport.mul_left

theorem plateau_nu (a b c d : ℝ) :
    mass (rev (Seam.plateau a b c d)) =
      ∫ t, exp t * trPlateau a b c d t := by
  rw [Seam.mass_rev, Profile.nu]
  simp_rw [Seam.plateau_apply]
  exact Profile.integral_comp_of_mp TimeType.measurePreserving_t
    (integrable_plateau ..).aestronglyMeasurable

theorem le_nu (h : a < b) (h' : c < d) :
    exp c - exp b ≤ mass (rev (Seam.plateau a b c d)) := by
  rw [plateau_nu]
  rcases le_total b c with e|e
  · rw [← integral_box e]
    refine le_trans ?_ (setIntegral_le_integral (s := Icc b c) (integrable_plateau ..)
      (.of_forall fun x => mul_nonneg (exp_pos _).le (trPlateau.nonneg ..)))
    exact (setIntegral_congr_fun measurableSet_Icc (fun x hx => by
      rw [trPlateau.one h h' hx, mul_one])).le
  · exact le_trans (sub_nonpos.mpr (exp_le_exp.mpr e)) (integral_nonneg
      (fun x => mul_nonneg (exp_pos _).le (trPlateau.nonneg ..)))


theorem nu_le (h : a ≤ d) (b c : ℝ) :
    mass (rev (Seam.plateau a b c d)) ≤ exp d - exp a := by
  rw [plateau_nu, ← integral_box h,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc a d)]
  · exact setIntegral_mono_on (integrable_plateau ..).integrableOn
      continuous_exp.integrableOn_Icc measurableSet_Icc
      (fun _ _ => mul_le_of_le_one_right (exp_pos _).le (trPlateau.le_one ..))
  · intro x hx
    by_contra hn
    exact hx (Ioo_subset_Icc_self (trPlateau.support_subset (right_ne_zero_of_mul hn)))

open Filter Topology

private theorem skinny {f : ℝ → ℝ} (hf : Continuous f) (h : 0 < f 0) :
    ∃ e, 0 < e ∧ e ≤ log 2 ∧ 0 < f e := by
  have ha : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  have hb : ∀ᶠ e : ℝ in 𝓝[>] 0, e ≤ log 2 :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (log_pos (by norm_num)))
  have hc : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < f e :=
    hf.continuousWithinAt.eventually (lt_mem_nhds h)
  exact (ha.and (hb.and hc)).exists


/-- For the injectivity test we can place the width strictly below
the second-end mass of a seam thin from the auxiliary side. -/
theorem inner {a b w : ℝ} {m : ℕ} (h : w < m * (exp b - exp a)) :
    ∃ u v : ℝ, u < v ∧ v ≤ u + log 2 ∧
    ∃ p : Cut Seam, edge p.val ∧
      (∀ s ∈ Ico u v, ∀ x, 0 < p.val x → p.val x ≤ exp s ∧ s+x.t ∈ Ico a b) ∧
      w < m * mass (rev p.val) := by
  let f (e : ℝ) := m * (exp (b-e-e) - exp (a+e)) - w
  obtain ⟨e,he,he',hf⟩ := skinny (f := f) (by unfold f; fun_prop)
    (by simpa [f] using h)
  refine ⟨0,e,he,by simpa,
    ⟨Seam.plateau a (a+e) (b-e-e) (b-e), Seam.plateau_nonneg _ _ _ _⟩,
    Seam.plateau_compact _ _ _ _, ?_, (sub_pos.mp hf).trans_le ?_⟩
  · rintro s ⟨hs,hs'⟩ x hx
    have ⟨l,r⟩ := Seam.plateau_support hx.ne'
    exact ⟨(Seam.plateau_le_one ..).trans (one_le_exp_iff.mpr hs), by constructor <;> linarith⟩
  · exact mul_le_mul_of_nonneg_left (le_nu (by linarith) (by linarith)) (by positivity)


/-- Surjectivity test: thick outer approximation. -/
theorem outer {a b w : ℝ} {m : ℕ} (h : m * (exp b - exp a) < w) (le : a ≤ b) :
    ∃ u v : ℝ, u < v ∧ v ≤ u + log 2 ∧
    ∃ p : Cut Seam, edge p.val ∧
      (∀ s ∈ Ico u v, ∀ x : TimeAxis, s+x.t ∈ Ico a b → exp s ≤ p.val x) ∧
      m * mass (rev p.val) < w := by
  let f (e : ℝ) := w - m * (exp (b+e+e) - exp (a-e))
  obtain ⟨e,he,he',hf⟩ := skinny (f := f) (by unfold f; fun_prop)
    (by simpa [f] using h)
  refine ⟨-e,0,neg_lt_zero.mpr he,by linarith,
    ⟨Seam.plateau (a-e) a (b+e) (b+e+e), Seam.plateau_nonneg _ _ _ _⟩,
    Seam.plateau_compact _ _ _ _, ?_, lt_of_le_of_lt ?_ (sub_pos.mp hf)⟩
  · rintro s ⟨hs,hs'⟩ x ⟨hl,hr⟩
    exact (exp_le_one_iff.mpr hs'.le).trans
      (Seam.plateau_one (by linarith) (by linarith) (by constructor <;> linarith)).ge
  · exact mul_le_mul_of_nonneg_left (nu_le (by linarith) ..) (by positivity)

end BSD.P4.Sep

end OAI.NumberTheory.BirchSwinnertonDyer
