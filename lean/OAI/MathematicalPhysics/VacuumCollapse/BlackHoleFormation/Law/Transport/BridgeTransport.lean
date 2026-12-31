module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Transport.BridgeSlopes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Compact gap transport, proof

* Work in an upper-barrier sublevel. Along any successful signal
  we can follow it forward locally if positive and not on top.
  Can't hit depth zero (the corresponding points aren't retained).
  So, by compactness, a success on top.
* For failure, maximize the lower barrier on the compact failure set.
  Value is positive, so depth positive; could step locally to improve
  it (failure propagates forwards!), except on top.

The `transfer` theorem follows by elementary estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Transport

set_option autoImplicit false
noncomputable section

open SmoothBranching SmoothBranching.Ultra.Extensions
open scoped SmoothBranching.Ultra.Grow

open Filter Set SmoothBranching.Ultra
open scoped Topology Matrix Matrix.Norms.Elementwise

/-! ## Scalar barriers in one variable -/

section
variable {M t : ℝ} {q τ : ℝ → ℝ} {q' τ' : ℝ} {d : ℝ → V 3} {d' : V 3}

lemma sup_eq (v : V 3) : ∃ i, ‖v‖ = |v i| :=
  let ⟨i, hi⟩ := Finite.exists_max fun i => ‖v i‖
  ⟨i, le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr hi) (norm_le_pi_norm v i)⟩

lemma high_drop (hq : HasDerivAt q q' t) (ht : HasDerivAt τ τ' t)
    (hd : ∀ i, HasDerivAt (fun s => d s i) (d' i) t)
    (h : ∀ i, q' + 2 * d t i * d' i < M * (q t + d t i ^ 2) * τ') :
    ∀ᶠ s in 𝓝[>] t,
      Real.exp (-M * τ s) * (q s + ‖d s‖^2) < Real.exp (-M * τ t) * (q t + ‖d t‖^2) := by
  have e : ∀ᶠ s in 𝓝[>] t, ∀ i,
      Real.exp (-M * τ s) * (q s + (d s i)^2) <
        Real.exp (-M * τ t) * (q t + (d t i)^2) := by
    refine eventually_all.mpr fun i => ?_
    have g := ((ht.const_mul (-M)).exp.fun_mul
      (hq.fun_add ((hd i).fun_mul (hd i)))).neg
    simp only [sq]
    refine (right_pos g ?_).mono fun _ hh => neg_lt_neg_iff.mp hh
    linear_combination (Real.exp (-M * τ t)) * h i
  filter_upwards [e] with s he
  obtain ⟨i, hi⟩ := sup_eq (d s)
  rw [hi, sq_abs]
  exact (he i).trans_le (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (sq_le_sq.mpr ((norm_le_pi_norm (d t) i).trans (le_abs_self _)))) (Real.exp_pos _).le)

lemma gain (hq : HasDerivAt q q' t)
    (hd : ∀ i, HasDerivAt (fun s => d s i) (d' i) t) (h : ∀ i, |d' i| < q') :
    ∀ᶠ s in 𝓝[>] t, q t - ‖d t‖ < q s - ‖d s‖ := by
  have e : ∀ᶠ s in 𝓝[>] t, ∀ i,
      (q t - d t i < q s - d s i) ∧ (q t + d t i < q s + d s i) :=
    eventually_all.mpr fun i =>
      let ⟨a, b⟩ := abs_lt.mp (h i)
      (right_pos (hq.sub (hd i)) (sub_pos.mpr b)).and
        (right_pos (hq.add (hd i)) (neg_lt_iff_pos_add'.mp a))
  filter_upwards [e] with s he
  obtain ⟨i, hi⟩ := sup_eq (d s)
  obtain ⟨a, b⟩ := abs_le.mp (show |d t i| ≤ _ from norm_le_pi_norm (d t) i)
  rcases le_total 0 (d s i) with g | g
  · rw [hi, abs_of_nonneg g]
    exact (sub_le_sub le_rfl b).trans_lt (he i).1
  · rw [hi, abs_of_nonpos g, sub_neg_eq_add, sub_eq_add_neg]
    exact (add_le_add le_rfl a).trans_lt (he i).2

lemma low_gain (hq : HasDerivAt q q' t) (ht : HasDerivAt τ τ' t)
    (hd : ∀ i, HasDerivAt (fun s => d s i) (d' i) t)
    (h : ∀ i, |d' i| < Real.exp (M * (M + 2 * τ t)) * (q' + 2 * (M * q t * τ'))) :
    ∀ᶠ s in 𝓝[>] t, Real.exp (M * (M + 2 * τ t)) * q t - ‖d t‖ <
      Real.exp (M * (M + 2 * τ s)) * q s - ‖d s‖ := by
  have e := gain ((((ht.const_mul 2).const_add M).const_mul M).exp.fun_mul hq) hd
    (fun i => (h i).trans_eq (by ring))
  exact e

end

/-! ## Signal germs in corridor coordinates -/

namespace Presented

variable {a : Test} {c : Corridor} {x : V 4} (h : Presented a c x)
include h

public lemma cd : CdAt (flat 4) a.M 1 a.e x :=
  h.chart.symm_cdAt h.source

lemma back : CdAt a.M (flat 4) 1 a.e.symm (a.e x) :=
  h.chart.cdAt (a.e.map_source h.source)

lemma back_time {v} (hv : a.g.time (a.e x) v) :
    c.g.time x (jac a.M (flat 4) a.e.symm (a.e x) *ᵥ v) := by
  have i := h.chart.jac_left_inv (a.e.map_source h.source)
  rw [a.e.left_inv h.source] at i
  rw [← h.time, Matrix.mulVec_mulVec]
  exact (show (jac (flat 4) a.M a.e x * _) *ᵥ v = v from
    i ▸ Matrix.one_mulVec _).symm ▸ hv

lemma lift (g : (a.g.cone (a.e x)).Good) {p : ℝ → a.M} {I : Set ℝ} {t : ℝ}
    (ht : t ∈ I) (he : p t = a.e x) (hp : a.g.TimelikeGerm p I t) :
    ∃ q : ℝ → V 4, ∃ v,
      q t = x ∧ HasDerivAt q v t ∧ c.g.time x v ∧ p =ᶠ[𝓝[I] t] a.e ∘ q := by
  obtain ⟨r, eqr, hr, k, hk, hv⟩ := hp
  have er : r t = a.e x := (eqr.eq_of_nhdsWithin ht).symm.trans he
  rw [er] at hv
  have vt := (g.time_smul_iff hk).mp hv
  let e := a.e
  have hx : x ∈ e.source := h.source
  have hd := h.back
  let q := e.symm ∘ r
  have eq : q t = x := by
    change e.symm (r t) = x
    rw [er, e.left_inv hx]
  have rt : r t ∈ e.target := by rw [er]; exact e.map_source hx
  rw [← er] at hd
  have cq : CdAt line (flat 4) 1 q t :=
    CdAt.comp (M := line) (N := a.M) (P := flat 4) (f := r) (g := e.symm) t hd hr
  have germ : r =ᶠ[𝓝 t] a.e ∘ q := by
    filter_upwards [hr.continuousAt (e.open_target.mem_nhds rt)] with _ ht
    exact (e.right_inv ht).symm
  refine ⟨q, _, eq, hasVelAt_flat_iff.mp (cq.hasVelAt le_rfl), ?_,
    eqr.trans (germ.filter_mono nhdsWithin_le_nhds)⟩
  have hf : CdAt (flat 4) a.M 1 a.e (q t) := eq.symm ▸ h.cd
  rw [vel_congr germ, vel_comp t hf cq, eq] at vt
  exact (h.time _).mp vt

variable [Lor.PathTheory]

lemma persist (g : a.g.GoodOn a.D) (yes : a.yes x) :
    ∀ᶠ y in 𝓝 x, a.yes y := by
  obtain ⟨z, hz, hc⟩ := yes
  have hr := h.room (h.retained.mp hc.left_mem)
  obtain ⟨_, h₁, h₂⟩ := hc.split_left (nhdsWithin_le_nhds (interior_mem_nhds.mpr hr))
  have e := (h₁.mono inter_subset_right).eventually_left (g.mono interior_subset)
    isOpen_interior
  filter_upwards [h.cd.continuousAt.eventually e] with _ hy
  exact ⟨z, hz, (hy.mono interior_subset).trans h₂⟩

lemma step (g : a.g.GoodOn a.D) (hp : 0 < c.q x) {q : ℝ → V 4} {t} (eq : q t = x)
    {v} (hd : HasDerivAt q v t) (hv : c.g.time x v) :
    ∀ᶠ s in 𝓝[>] t, a.g.Chron a.D (a.e x) (a.e (q s)) := by
  subst x
  exact g.eventually_chron_of_hasVel hasVelAt_const
    ((h.cd.hasJacAt le_rfl).comp_hasVelAt _ (hasVelAt_flat_iff.mpr hd))
    rfl (h.room hp) (by simpa only [sub_zero] using (h.time _).mpr hv)

end Presented

/-! ## A compact barrier argument -/

def high (M : ℝ) (c : Corridor) (x y : V 4) :=
  highFactor M y * (c.q y + ‖c.label y - c.label x‖ ^ 2)

def low (M : ℝ) (c : Corridor) (x y : V 4) :=
  lowFactor M y * c.q y - ‖c.label y - c.label x‖

lemma high_cont {M} : Continuous (highFactor M) := by
  unfold highFactor; fun_prop

lemma low_cont {M} : Continuous (lowFactor M) := by
  unfold lowFactor; fun_prop

/-- Ready to take a step from y in a controlled set T containing x,y. -/
structure Ready (M : ℝ) (c : Corridor) (T : Set (V 4)) (x y : V 4)
    : Prop where
  here : Local c y
  q : DifferentiableAt ℝ c.q y
  label : DifferentiableAt ℝ c.label y
  slopes : Slopes M c y (c.label y - c.label x)
  enter : ∀ᶠ z in 𝓝 y, z ∈ c.K → high M c x z < high M c x y → z ∈ T

section
variable {M : ℝ} {c : Corridor} {T : Set (V 4)} {x y : V 4}

namespace Ready

lemma proj {p : ℝ → V 4} {t v} (hp : HasDerivAt p v t) :
    HasDerivAt (fun s => p s 0) (v 0) t :=
  (ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hp

variable (h : Ready M c T x y)
include h

lemma along {p : ℝ → V 4} {t v} (he : p t = y) (hp : HasDerivAt p v t) :
    HasDerivAt (fun s => c.q (p s)) (c.dq y v) t ∧
    ∀ i, HasDerivAt (fun s => (c.label (p s) - c.label x) i) (c.da i y v) t := by
  subst y
  exact ⟨h.q.hasFDerivAt.comp_hasDerivAt t hp, fun i =>
    ((differentiableAt_pi.mp h.label i).hasFDerivAt.comp_hasDerivAt t hp).sub_const _⟩

lemma forward (hy : 0 < c.q y) (hn : y ∉ c.top)
    {p : ℝ → V 4} {t v} (he : p t = y) (hp : HasDerivAt p v t) (hv : c.g.time y v) :
    ∀ᶠ s in 𝓝[>] t, p s ∈ T := by
  subst y
  have g := proj hp
  obtain ⟨q, d⟩ := h.along rfl hp
  have high_lt := high_drop (M := M) (d := fun s => c.label (p s) - c.label x)
    (d' := fun i => c.da i (p t) v) q g d (fun i => h.slopes.1 i v hv)
  have cont := hp.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi t))
  filter_upwards [cont.eventually h.enter, cont.eventually (h.here.step hy hn),
    right_pos g (h.here.pos hv), high_lt] with _ into step adv lt
  exact into (step adv) lt

lemma improve [Lor.PathTheory] {a : Test} (hy : 0 < c.q y) (hn : y ∉ c.top)
    (g : a.g.GoodOn a.D) (present : Presented a c y) :
    ∃ z ∈ T, low M c x y < low M c x z ∧ a.g.Chron a.D (a.e y) (a.e z) := by
  obtain ⟨v, hv, hd⟩ := h.slopes.2
  let p (s : ℝ) := y + s • v
  have he : p 0 = y := by simp [p]
  have hp : HasDerivAt p v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y
  obtain ⟨q, d⟩ := h.along he hp
  have lt : ∀ᶠ s in 𝓝[>] (0 : ℝ), low M c x (p 0) < low M c x (p s) := by
    have e := low_gain (M := M) (d := fun s => c.label (p s) - c.label x)
      (d' := fun i => c.da i y v) q (proj hp) d (by rw [he]; exact hd)
    exact e
  rw [he] at lt
  obtain ⟨_, hz⟩ := ((h.forward hy hn he hp hv).and (lt.and
    (present.step g hy he hp hv))).exists
  exact ⟨_, hz⟩

end Ready
end

structure Stage (M : ℝ) (c : Corridor) (a : Test) (T : Set (V 4)) (x : V 4) : Prop where
  good : a.g.GoodOn a.D
  compact : IsCompact T
  start : x ∈ T
  depth : 0 < c.q x
  cont : ContinuousOn (low M c x) T
  present : ∀ y ∈ T, Presented a c y
  ready : ∀ y ∈ T, 0 < c.q y → Ready M c T x y

namespace Stage

variable [Lor.PathTheory]

variable {M : ℝ} {c : Corridor} {a : Test} {T : Set (V 4)} {x : V 4}
    (h : Stage M c a T x)
include h

lemma yes (hx : a.yes x) :
    ∃ y ∈ T, y ∈ c.top ∧ 0 < c.q y ∧ a.yes y ∧
      (x = y ∨ c.g.Chron {w ∈ T | 0 < c.q w} x y) := by
  obtain ⟨_, hz, p, hp, hd, e₀, rfl⟩ := hx
  have left {y} (hy : y ∈ T) := a.e.left_inv (h.present _ hy).source
  let S := p ⁻¹' (a.e '' T)
  have ck := (h.compact.image_of_continuousOn
    (a.e.continuousOn.mono (fun _ hw => (h.present _ hw).source))).isClosed
  have cs : IsClosed (S ∩ Icc 0 1) := by
    rw [inter_comm]
    exact hp.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc ck
  have nsub : ¬ Icc 0 1 ⊆ S := by
    intro sub
    obtain ⟨_, hw, ew⟩ := sub (right_mem_Icc.mpr zero_le_one)
    exact (h.present _ hw).away (ew.symm ▸ hz)
  obtain ⟨t, ht', sub, bad⟩ : ∃ t ∈ Ico (0 : ℝ) 1, Icc 0 t ⊆ S ∧ S ∉ 𝓝[>] t := by
    by_contra! no
    exact nsub (cs.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset ⟨x, h.start, e₀.symm⟩ no)
  have ht := Ico_subset_Icc_self ht'
  obtain ⟨y, hy, e⟩ := sub (right_mem_Icc.mpr ht.1)
  have g := h.present y hy
  have ey := e.symm ▸ hd ht
  have yp := g.retained.mp ey
  have cy := hp.chron_of_lt hd ht'.2 (Icc_subset_Icc ht.1 le_rfl)
  refine ⟨y, hy, ?_, yp, ⟨_, hz, e.symm ▸ cy⟩, ?_⟩
  · by_contra n
    obtain ⟨q, _, eq, dq, hv, e'⟩ := g.lift (I := Icc 0 1 ∩ Ici t) (h.good.good _ ey)
      ⟨ht, le_refl t⟩ e.symm (hp.right t ht)
    apply bad
    filter_upwards [(h.ready y hy yp).forward yp n eq dq hv,
      (eventually_nhdsWithin_iff.mp e').filter_mono nhdsWithin_le_nhds,
      Ioc_mem_nhdsGT ht'.2] with s hs es st
    exact ⟨q s, hs, (es ⟨⟨ht.1.trans st.1.le, st.2⟩, st.1.le⟩).symm⟩
  rcases ht.1.eq_or_lt with rfl | lt
  · exact Or.inl ((left h.start).symm.trans (by rw [← e₀, ← e, left hy]))
  right
  have it := Icc_subset_Icc le_rfl ht.2 (a₁ := 0)
  have hc : a.g.Chron ((a.e '' T) ∩ a.D) (p 0) (p t) :=
    (hp.mono it).chron_of_lt (fun _ hi => ⟨sub hi, hd (it hi)⟩) lt Subset.rfl
  rw [← left h.start, ← left hy, ← e₀, e]
  refine hc.map ?_ ?_ ?_
  · rintro _ ⟨⟨w, hw, rfl⟩, ha⟩
    rw [left hw]
    exact ⟨hw, (h.present w hw).retained.mp ha⟩
  · rintro _ ⟨⟨_, hw, rfl⟩, _⟩
    exact (h.present _ hw).back
  · rintro _ ⟨⟨_, hw, rfl⟩, _⟩
    rw [left hw]
    exact fun _ => (h.present _ hw).back_time

lemma no (hx : ¬ a.yes x) :
    ∃ y ∈ T, y ∈ c.top ∧ 0 < c.q y ∧ ¬ a.yes y ∧ low M c x x ≤ low M c x y := by
  let F := T \ interior {y | a.yes y}
  have ex : x ∈ F := ⟨h.start, fun m => hx (show x ∈ _ from interior_subset m)⟩
  have cf : IsCompact F := h.compact.diff isOpen_interior
  obtain ⟨y, ⟨hy, fy⟩, max⟩ := cf.exists_isMaxOn ⟨x, ex⟩ (h.cont.mono sdiff_subset)
  have g := h.present y hy
  have ny : ¬ a.yes y :=
    fun yes => fy (mem_interior_iff_mem_nhds.mpr (g.persist h.good yes))
  have yp : 0 < c.q y := by
    have lx : 0 < low M c x x := by
      simpa [low] using (show 0 < lowFactor M x * c.q x from mul_pos (Real.exp_pos _) h.depth)
    have ly := sub_pos.mp (lx.trans_le (max ex))
    exact pos_of_mul_pos_right ((norm_nonneg _).trans_lt ly) (Real.exp_pos _).le
  refine ⟨y, hy, ?_, yp, ny, max ex⟩
  by_contra n
  obtain ⟨z, hz, lt, hc⟩ := (h.ready y hy yp).improve yp n h.good g
  refine lt.not_ge (max ⟨hz, fun ok => ny ?_⟩)
  obtain ⟨w, hw, hw'⟩ := show z ∈ {y | a.yes y} from interior_subset ok
  exact ⟨w, hw, hc.trans hw'⟩

end Stage

/-! ## Starting near the axis -/

variable {I : Set ℝ} {C : ℝ → Corridor} {S : Set Pair} {M : ℝ}

def region (S : Set Pair) (M : ℝ) (C : ℝ → Corridor) (b : ℝ) (x : V 4) :=
  Prod.mk b ⁻¹' S ∩ high M (C b) x ⁻¹' Iic (high M (C b) x x)

lemma region_prop (h : Crop I C S) (M b : ℝ) (x : V 4) :
    IsCompact (region S M C b x) ∧ ContinuousOn (low M (C b) x) (region S M C b x) := by
  have cp : IsCompact (Prod.mk b ⁻¹' S) :=
    (h.compact.image continuous_snd).of_isClosed_subset
      (h.compact.isClosed.preimage (continuous_const.prodMk continuous_id))
      (fun y hy => ⟨(b, y), hy, rfl⟩)
  have q : ContinuousOn (C b).q (Prod.mk b ⁻¹' S) :=
    fun _ hy => (diff_slice (h.nice hy).q).continuousAt.continuousWithinAt
  have l : ContinuousOn (C b).label (Prod.mk b ⁻¹' S) :=
    fun _ hy => (diff_slice (h.nice hy).label).continuousAt.continuousWithinAt
  have hi : ContinuousOn (high M (C b) x) (Prod.mk b ⁻¹' S) :=
    high_cont.continuousOn.mul (q.add ((l.sub continuousOn_const).norm.pow 2))
  exact ⟨cp.of_isClosed_subset
    (hi.preimage_isClosed_of_isClosed cp.isClosed isClosed_Iic) inter_subset_left,
    ((low_cont.continuousOn.mul q).sub (l.sub continuousOn_const).norm).mono
      inter_subset_left⟩

variable {b : Hy ℝ} {a : Hy Test} {x y : Hy (V 4)}

lemma factors (h : Crop I C S) (M : ℝ) (hx : Ev ((b, x) ∈ S)) :
    highFactor M x ≐ 1 ∧ Ev (0 < highFactor M x) ∧ lowFactor M x ≐ 1 ∧ Ev (0 < lowFactor M x) :=
  let ⟨_, _, hn⟩ := h.compact.exists_near hx
  ⟨unit_size (hn.snd.map_nhds high_cont.continuousAt) (Real.exp_pos _).ne',
    .of_forall (Real.exp_pos _),
    unit_size (hn.snd.map_nhds low_cont.continuousAt) (Real.exp_pos _).ne',
    .of_forall (Real.exp_pos _)⟩

lemma controlled (r : Regular I C) (h : Crop I C S) (hx : Start I C b x)
    (hy : Ev (y ∈ region S M C b x)) :
    (C b).q y + ‖(C b).label y - (C b).label x‖^2 ≲ (C b).q x ∧
    ‖(C b).label y - (C b).label x‖ ≺ 1 ∧
    Close I C b y := by
  have e : Ev (high M (C b) x y ≤ highFactor M x * (C b).q x) :=
    hy.mono fun hy => (show high M (C b) x y ≤ high M (C b) x x from hy.2).trans_eq (by
      simp [high])
  have mem : Ev ((b, y) ∈ S) := hy.left
  have yp := mem.mono fun m => (h.nice m).depth
  obtain ⟨fx, px, _⟩ := factors h M (h.mem hx.1)
  obtain ⟨fy, py, _⟩ := factors h M mem
  unfold high at e
  have hi : (C b).q y + ‖(C b).label y - (C b).label x‖^2 ≲ (C b).q x := by
    ugrow [e, yp, fx, px, fy, py]
  refine ⟨hi, ?_, h.close mem ?_⟩ <;> ugrow [hi, r.small hx.1, yp]

lemma exists_stage (r : Regular I C) (h : Crop I C S) (ha : Trial I C b a)
    (hx : Start I C b x) : ∃ M, Ev (Stage M (C b) a (region S M C b x) x) := by
  obtain ⟨M, hm⟩ := r.slopes
  have present : Ev (∀ y ∈ region S M C b x, Presented a (C b) y) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hy => ha.present (controlled r h hx hy).2.2
  have ready : Ev (∀ y ∈ region S M C b x, 0 < (C b).q y → Ready M (C b) (region S M C b x) x y) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ev_imp.mpr fun hp => ?_
    obtain ⟨_, hd, cy⟩ := controlled r h hx hy
    filter_upwards [hy, hm ⟨cy, hp⟩ hd, h.slice_room cy] with _ hy hard room
    have g := h.nice hy.1
    refine ⟨g.here, diff_slice g.q, diff_slice g.label, hard, ?_⟩
    exact room.mono fun _ into hk lt => ⟨into hk, lt.le.trans hy.2⟩
  refine ⟨M, ?_⟩
  filter_upwards [ha.good, h.mem hx.1, hx.2, present, ready] with _ g m p pr rd
  obtain ⟨cp, ct⟩ := region_prop h M b x
  exact ⟨g, cp, ⟨m, le_refl (high M (C b) x x)⟩, p, ct, pr, rd⟩

public lemma dist_shift (u v w : Hy (V 3)) : dist u w - dist v w ≲ dist u v :=
  .of_abs_le (.of_forall ((abs_dist_sub_le ..).trans (le_abs_self _)))

section
variable {p q : Hy Prop} {u v e f s : Hy ℝ}

public lemma Compared.change (h : Compared p u e s) (hs : Ev (0 ≤ s))
    (he : Ev (p ↔ q)) (hu : u ≐ v) (hf : e ≐ f) :
    Compared q v f s := by
  have hf' : s + e^2 ≐ s + f^2 := by ugrow [hs, hf]
  have hq := ev_iff.mp he
  exact ⟨fun y => hf'.2.trans ((h.1 (hq.mpr y)).trans hu.1),
    fun n => hu.2.trans ((h.2 (ev_not.mpr (mt hq.mp (ev_not.mp n)))).trans hf'.1)⟩

lemma shift_lower (h : u ≲ s + e^2) (hs : Ev (0 ≤ s)) (hu : u ≺ 1) (hf : e - f ≲ u) :
    u ≲ s + f^2 := by
  ugrow [h, hs, hu, hf]

public lemma Compared.shift (h : Compared p u e s) (hs : Ev (0 ≤ s)) (hu : u ≺ 1)
    (hf : e - f ≲ u) : Compared p u f s :=
  ⟨fun y => by ugrow [h.1 y, hs, hu, hf],
    fun n => shift_lower (h.2 n) hs hu hf⟩

end

lemma Stage.cross [Lor.PathTheory] {c : Corridor} {a : Test} {T : Set (V 4)} {x : V 4}
    (h : Stage M c a T x) :
    ∃ y ∈ T, y ∈ c.top ∧ 0 < c.q y ∧ (a.yes x ↔ a.yes y) ∧
      (¬ a.yes x → low M c x x ≤ low M c x y) := by
  by_cases hx : a.yes x
  · obtain ⟨y, hy, t, p, g⟩ := h.yes hx
    exact ⟨y, hy, t, p, iff_of_true hx g.1, fun n => (n hx).elim⟩
  · obtain ⟨y, hy, t, p, n, g⟩ := h.no hx
    exact ⟨y, hy, t, p, iff_of_false hx n, fun _ => g⟩

/-- Carry a quadratic comparison from top crossings to any near-axis
point of positive depth. The target and cost scale s (and reference address z)
can themselves depend on the experiment. -/
public theorem transfer [Lor.PathTheory] {b s : Hy ℝ} {a : Hy Test} {z : Hy (V 3)}
    (hc : Regular I C) (ha : Trial I C b a) (hs : Ev (0 ≤ s))
    (top : ∀ ⦃y : Hy (V 4)⦄, Start I C b y → Ev (y ∈ (C b).top) → Result C b a z s y)
    {x : Hy (V 4)} (hx : Start I C b x) : Result C b a z s x := by
  obtain ⟨S, h⟩ := hc.crop
  obtain ⟨M, st⟩ := exists_stage hc h ha hx
  obtain ⟨y, hy⟩ := ev_exists.mp (st.mono Stage.cross)
  simp only [ev_and, ev_iff] at hy
  obtain ⟨hy, t, p, yes, no⟩ := hy
  obtain ⟨hi, _, cy⟩ := controlled hc h hx hy
  have cmp := top ⟨cy, p⟩ t
  have d := dist_shift ((C b).label y) ((C b).label x) z
  simp only [← dist_eq_norm] at hi
  constructor
  · intro e
    ugrow [hs, d, hi, p, cmp.1 (yes.mp e)]
  · intro e
    have lo := e.mp no
    simp only [low, sub_self, norm_zero, sub_zero] at lo
    obtain ⟨_, _, fy, py⟩ := factors h M (h.mem cy)
    obtain ⟨_, _, fx, px⟩ := factors h M (h.mem hx.1)
    have lower : (C b).q x ≲ (C b).q y ∧
        ‖(C b).label y - (C b).label x‖ ≲ (C b).q y := by
      ugrow [lo, fy, py, fx, px, hx.2, p]
    simp only [← dist_eq_norm] at lower
    have ey := ev_not.mpr (mt yes.mpr (ev_not.mp e))
    exact lower.1.trans (shift_lower (cmp.2 ey) hs (hc.small cy) (d.trans lower.2))

/-- Through-route of a successful trial. The passage stays in a set of
near-axis positive-depth points. -/
public lemma through [Lor.PathTheory]
    (hc : Regular I C) (ha : Trial I C b a) (hx : Start I C b x) (yes : Ev (a.yes x)) :
    ∃ (U : Hy (Set (V 4))) (y : Hy (V 4)),
      Ev (x ∈ U ∧ y ∈ U ∧ y ∈ (C b).top ∧ a.yes y ∧
        (x = y ∨ (C b).g.Chron U x y)) ∧
      ∀ z : Hy (V 4), Ev (z ∈ U) → Start I C b z := by
  obtain ⟨S, h⟩ := hc.crop
  obtain ⟨M, st⟩ := exists_stage hc h ha hx
  obtain ⟨y, hy⟩ := ev_exists.mp (yes.mp (st.mono Stage.yes))
  refine ⟨{w ∈ region S M C b x | 0 < (C b).q w}, y, ?_, ?_⟩
  · filter_upwards [st, hy] with _ s ⟨hy, t, p, tr⟩
    exact ⟨⟨s.start, s.depth⟩, ⟨hy, p⟩, t, tr⟩
  · intro _ hz
    exact ⟨(controlled hc h hx hz.left).2.2, hz.right⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Transport
