module

public import OAI.NumberTheory.BSD.C09.Derivative.Wedge
public import OAI.NumberTheory.BSD.C09.Derivative.Layer
public import OAI.NumberTheory.BSD.C09.Wave.Moments
public import OAI.NumberTheory.BSD.C08.Diag.Exhaust

noncomputable section
open Filter Topology MeasureTheory

namespace OAI.NumberTheory.BSD.C09.Derivative

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G : PhaseGroup} {C : Cost G}
variable {N : Numerics} {ord : ι → ℕ} {B : WGraph ι}
namespace Trial
variable (T : Trial N ord B) (L : LayerModel N C)

@[expose] public section

/-- Auxiliary normalized discrepancy with actual widths held fixed. -/
def g (W : ℝ) (P : ι → Profile G) (n : ℕ) :=
  T.factor n *
    ((W - ∑ i, (P i).mass) * N.vol (T.graph n) (T.widths n) -
      L.probe (T.graph n) (T.widths n) P W)

end

/-- Taking the layer expectation of a price costs the first moment. -/
private lemma mean_price {μ : Measure ℝ} {m d : ℝ}
    (h : LawMoments μ m d) (A : WGraph ι) (i : ι) :
    Integrable (fun t => T.price (frame A (Pi.single i t))) μ ∧
    (∫ t, T.price (frame A (Pi.single i t)) ∂μ) =
      m * T.price (frame A 0) + T.price (wide (Pi.single i d)) := by
  have := h.finite
  have e (t : ℝ) : T.price (wide (Pi.single i t)) = t * T.price (wide (Pi.single i 1)) := by
    rw [← smul_eq_mul, ← map_smul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  have e' (t) :
      T.price (frame A (Pi.single i t)) =
        T.price (frame A 0) + t * T.price (wide (Pi.single i 1)) := by
    rw [frame_decomp, map_add, e]
  simp_rw [e']
  refine ⟨(integrable_const _).add (h.integrable.mul_const _), ?_⟩
  rw [integral_add (integrable_const _) (h.integrable.mul_const _), integral_const,
    integral_mul_const, h.mass, h.moment, e d]
  rfl

variable [N.Basic]
variable (i : ι) {W : ℝ} (P : ι → Profile G) (hP : ∀ j, C.Regular (P j))
variable {p q : Profile G}
open Function

include hP

private lemma layer (hp : C.Regular p) (hq : C.Regular q) (hpq : p ≤ q)
    (hw : q.mass < W) (A : WGraph ι)
    (hoff : ∀ j ≠ i, ∀ k ≠ i, A j k = 0)
    (hr : ∀ j ≠ i, (P j).Rect ((A i j).profile G) (q - p)) :
    Up (fun n => T.g L W (update P i q) n - T.g L W (update P i p) n)
      ((q.mass - p.mass) * T.price (frame A 0) +
        T.price (wide (Pi.single i (C.h q W - C.h p W)))) := by
  have m := L.moments hp hq hpq hw
  have := m.finite
  have reg {r} (h : C.Regular r) (j) : C.Regular (update P i r j) := by
    rcases eq_or_ne j i with rfl|hj
    · simpa
    simpa [hj] using hP j
  have step (n) :
      Integrable (fun t => T.gain n A (Pi.single i t)) (L.law W p q) ∧
      T.g L W (update P i q) n - T.g L W (update P i p) n ≤
        ∫ t, T.gain n A (Pi.single i t) ∂(L.law W p q) := by
    have h := L.layer (W := W) (T.graph n) (T.widths n) i (reg hp) (reg hq)
      (by simpa) (fun j hj => by simp [hj]) (by simpa) A hoff
      (fun j hj => by simpa [hj] using hr j hj)
    simp only [update_self] at h
    obtain ⟨hi,hle⟩ := h
    simp_rw [T.gain_scaled]
    refine ⟨(hi.sub (integrable_const _)).const_mul _, ?_⟩
    rw [integral_const_mul, integral_sub hi (integrable_const _), integral_const, m.mass,
      smul_eq_mul, g, g, ← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (T.factor_pos n).le
    have e : ∑ j, (update P i q j).mass - ∑ j, (update P i p j).mass = q.mass - p.mass := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    linear_combination hle - (N.vol (T.graph n) (T.widths n)) * e
  obtain ⟨hi,e⟩ := T.mean_price m A i
  rw [← e]
  obtain ⟨b,hb⟩ := T.domination i
  exact (Up.integral (fun n => (step n).1) hi (fun _ => T.gain_up _ _)
    (m.integrable.abs.mul_const b)
    (hb.mono fun _ h t => h t A)).mono (.of_forall fun n => (step n).2)

private lemma inner (hC : C.Good) (hp : C.Regular p) (hq : C.Regular q)
    (hpq : p ≤ q) (hw : q.mass < W)
    (v : ι → WaveSum) (hv : ∀ j, ((v j).profile G).Inside (star (P j))) :
    Up (fun n => T.g L W (update P i q) n - T.g L W (update P i p) n)
      (T.price (wedge i (info ∘ v) (profileMom q - profileMom p)) +
        T.price (wide (Pi.single i (C.h q W - C.h p W)))) := by
  have : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ j, ∀ {F : Profile G} {z}, F.Thin z ε →
      (P j).Rect (((v j).profile G).tr z) F := by
    refine eventually_all.mpr fun j => ?_
    obtain ⟨δ,hδ,h⟩ := (hv j).rect
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ)] with ε hε F z hF
    simpa using (h (hF.mono hε.le)).star
  obtain ⟨ε,hrect,hε⟩ := (this.and self_mem_nhdsWithin).exists
  change 0 < ε at hε
  have chain := hC.chain hp hq hpq (half_pos hε)
  clear hp hq hpq
  induction chain with
  | refl =>
    simpa using (Up.tendsto (tendsto_const_nhds (x := (0:ℝ))))
  | @tail b c _ step ih =>
    obtain ⟨hb,hc,hbc,z₀,hz₀,hthin⟩ := step
    obtain ih := ih ((Profile.mass_mono hbc).trans_lt hw)
    suffices hstep :
        Up (fun n => T.g L W (update P i c) n - T.g L W (update P i b) n)
          (T.price (wedge i (info ∘ v) (profileMom c - profileMom b)) +
            T.price (wide (Pi.single i (C.h c W - C.h b W)))) by
      apply ((hstep.add ih).mono (.of_forall fun n => by rw [sub_add_sub_cancel])).weaken
      rw [add_add_add_comm, ← map_add, ← map_add, sub_add_sub_cancel,
        ← map_add T.price, ← map_add wide, ← Pi.single_add, sub_add_sub_cancel]
    have hne : c - b ≠ 0 := by
      intro e
      have : 0 < (c - b) z₀ := by simp [hz₀]
      simp [e] at this
    have e : profileMom c - profileMom b = profileMom (c - b) :=
      sub_eq_iff_eq_add.mpr (by rw [← profileMom_add, tsub_add_cancel_of_le hbc])
    rw [e]
    apply Up.ray_average (p := T.price.comp (wedge i (info ∘ v))) hne
    intro z hz
    have hz' : (c - b).Thin z ε :=
      ⟨hthin.height.trans (by linarith only [hε]), fun {x} hx => by
        linarith only [dist_triangle_right x z z₀, hthin.dist hx, hthin.dist hz]⟩
    have em : c.mass - b.mass = (c - b).mass := congrArg Prod.fst e
    rw [← em, LinearMap.comp_apply, wedge_ray]
    refine T.layer L i P hP hb hc hbc hw _ (fun _ hj _ hk => fan_off i _ hj hk) ?_
    intro j hj
    rw [fan_spoke i hj, WaveSum.profile_tr]
    exact hrect j hz'

omit hP

end Trial

@[expose] public section

def pack (G : PhaseGroup) (p : ι → WaveSum) := fun i => (p i).profile G

def width (p : ι → WaveSum) (W : ℝ) := W - ∑ i, (p i).mass

def refund (p : ι → WaveSum) := fun i => -(p i).comass

def side (u v : WaveSum) : M :=
  (u.mass * v.comass, v.mass * u.comass, star v.q * u.q, u.amp * v.err)

def pot (C : Cost G) (W : ℝ) (p : ι → WaveSum) : Frame ι :=
  (fun i j => if i = j then 0 else side (p i) (p j),
    fun i => C.h (pack G p i) W)

def mark (C : Cost G) (W : ℝ) (p : ι → WaveSum) : Frame ι :=
  pot C W p + width p W • wide (refund p)

end

variable {p q : ι → WaveSum} {d W : ℝ}

omit [DecidableEq ι] in
public lemma Ready.width_pos (h : Ready p W d) : 0 < width p W := sub_pos.mpr h.room

omit [DecidableEq ι] in
private lemma side_flip (h : Ready p W d) (i j) :
    side (p i) (p j) = flip (side (p j) (p i)) := by
  simp [side, flip, h.ratio]
  ring

private lemma side_profile (hG : G.Standard) (u v) :
    side u v = info (star v) * profileMom (u.profile G) := by
  simp [side, info, profileMom, WaveSum.mass_profile _ hG, WaveSum.comass_profile _ hG,
    WaveSum.amp_profile _ hG, WaveSum.mixed_profile _ hG, mul_comm]

private lemma pot_change (hG : G.Standard) (hp : Ready p W d) (hq : Ready q W d)
    (i) (hoff : ∀ j ≠ i, p j = q j) :
    pot C W q - pot C W p =
      wedge i (info ∘ fun j => star (p j)) (profileMom (pack G q i) - profileMom (pack G p i)) +
        wide (Pi.single i (C.h (pack G q i) W - C.h (pack G p i) W)) := by
  refine Prod.ext ?_ ?_
  · funext j k
    simp only [pot, wedge, LinearMap.coe_mk, AddHom.coe_mk, wide, LinearMap.inr_apply,
      Prod.fst_sub, Prod.fst_add, add_zero, Pi.sub_apply, Function.comp_apply, pack]
    split_ifs with hjk hj hk
    · exact sub_self _
    · subst j
      rw [side_profile hG, side_profile hG, mul_sub, hoff k (Ne.symm hjk)]
    · subst k
      rw [side_flip hq, side_flip hp, side_profile hG, side_profile hG, mul_sub, hoff j hjk, map_sub]
    · rw [hoff j hj, hoff k hk, sub_self]
  funext j
  rcases eq_or_ne j i with rfl|hj
  · simp [pot, wedge, wide]
  simp [pot, wedge, wide, hj, pack, hoff j hj]

@[expose] public section

structure Input {G} (C : Cost G) : Prop where
  phase : G.Standard
  cost : C.Good
  reg (p : WaveSum) : C.Regular (p.profile G)
  trim (p : WaveSum) : ∃ v : ℕ → WaveSum,
    (∀ n, ((v n).profile G).Inside (p.profile G)) ∧
    Tendsto (info ∘ v) atTop (𝓝 (info p))

end

namespace Trial
variable (T : Trial N ord B) (L : LayerModel N C) [N.Basic] (H : Input C)
open Function

include H

private lemma sweep (hp : Ready p W d) (hq : Ready q W d) (hpq : ∃ r, q = p+r) :
    Up (fun n => T.g L W (pack G q) n - T.g L W (pack G p) n)
      (T.price (pot C W q - pot C W p)) := by
  refine Ready.sweep (R := fun x y =>
    Up (fun n => T.g L W (pack G y) n - T.g L W (pack G x) n)
      (T.price (pot C W y - pot C W x))) ?_ ?_ ?_ hp hq hpq
  · intro; simpa using Up.tendsto (tendsto_const_nhds (x := (0:ℝ)))
  · intro _ _ _ h h'
    simpa only [← map_add, sub_add_sub_cancel] using h'.add h
  intro x y hx hy i r he hoff
  have le : pack G x i ≤ pack G y i := by simp [pack, he]
  have hw : (pack G y i).mass < W := by
    simpa [pack, WaveSum.mass_profile _ H.phase] using hy.gt_mass i
  have update_eq : update (pack G x) i (pack G y i) = pack G y := by
    funext j
    rcases eq_or_ne j i with rfl|hj
    · simp
    simp [hj, pack, hoff j hj]
  choose v hv lim using fun j => H.trim (star (x j))
  have lim' : Tendsto (fun n => info ∘ (fun j => v j n)) atTop (𝓝 (info ∘ fun j => star (x j))) :=
    tendsto_pi_nhds.mpr lim
  rw [pot_change H.phase hx hy i hoff, map_add]
  apply Up.of_limit ((T.price.continuous_of_finiteDimensional.tendsto _).comp
    (((continuous_wedge i _).tendsto _).comp lim') |>.add_const _)
  refine .of_forall fun n => ?_
  have h := T.inner L i (pack G x) (fun _ => H.reg _) H.cost (p := pack G x i) (q := pack G y i)
    (H.reg _) (H.reg _) le hw (fun j => v j n)
    (fun j => by simpa [pack] using hv j n)
  rw [update_eq, update_eq_self] at h
  exact h

omit H

@[expose] public section

/-- Normalized ordinary loss on the magnified graph, at widths
compensating for the probe. -/
def loss (W : ℝ) (p : ι → WaveSum) (n : ℕ) :=
  T.factor n * (width p W * N.vol (T.graph n) (T.widths n + refund p)
    - N.vol ((T.graph n).aug p)
      (Sum.elim (T.widths n + refund p) (fun _ => width p W)))

end

public lemma loss_nonneg (hp : Ready p W d) (n) : 0 ≤ T.loss W p n :=
  mul_nonneg (T.factor_pos n).le (sub_nonneg.mpr (N.vol_aug_le _ _ _ hp.width_pos.le))

private lemma loss_zero (h : Ready (ι := ι) 0 W d) (n) : T.loss W 0 n = 0 := by
  rw [loss, N.vol_aug_zero, max_eq_right h.width_pos.le, sub_self, mul_zero]

include H in
private lemma loss_g (n) :
    T.loss W p n = T.g L W (pack G p) n + width p W * T.gain n 0 (refund p) := by
  unfold loss g pack
  rw [L.probe_wave, T.gain_scaled]
  simp only [WaveSum.mass_profile _ H.phase, add_zero, Edges.mass_zero, sub_zero]
  have e : (fun i => T.widths n i - (p i).comass) = T.widths n + refund p := by
    simp [sub_eq_add_neg]
    rfl
  unfold width
  rw [e]
  ring

include L H in
public theorem loss_sweep (hp : Ready p W d) (hq : Ready q W d) (hpq : ∃ r, q = p+r) :
    Up (fun n => T.loss W q n - T.loss W p n) (T.price (mark C W q - mark C W p)) := by
  rw [mark, mark, add_sub_add_comm, map_add, map_sub T.price (_ • _), map_smul,
    map_smul, smul_eq_mul, smul_eq_mul]
  apply ((T.sweep L H hp hq hpq).add (Up.tendsto
    (((T.width_exact _).const_mul _).sub ((T.width_exact _).const_mul _)))).mono
  exact .of_forall fun n => by rw [T.loss_g L H, T.loss_g L H, add_sub_add_comm]

private lemma mark_zero (hC : C.Good) (W) : mark (ι := ι) C W 0 = 0 := by
  have : refund (ι := ι) 0 = 0 := by funext; simp [refund]
  simp [mark, this, pot, side, pack, hC.h_zero]
  exact ⟨funext fun _ => funext fun _ => by split <;> rfl, rfl⟩

include L H in
public theorem loss_up (hp : Ready p W d) :
    Up (T.loss W p) (T.price (mark C W p)) := by
  simpa [T.loss_zero hp.zero, mark_zero H.cost] using
    T.loss_sweep L H hp.zero hp ⟨p, by simp⟩

include L H in
public theorem loss_down (hp : Ready p W d) (hq : Ready q W d) (hpq : ∃ r, q = p+r) :
    Up (fun n => -T.loss W p n) (T.price (mark C W q - mark C W p)) :=
  (T.loss_sweep L H hp hq hpq).mono (.of_forall fun n => by linarith only [T.loss_nonneg hq n])

@[expose] public section

def newP (n : ℕ) (p : ι → WaveSum) (i) :=
  (p i).weight (Real.log (T.ep n)) (-Real.log (T.ep n))

def newK (n : ℕ) (p : ι → WaveSum) :=
  (T.x n).k + T.ep n • refund p

end

/-- Rescale the probe to a large width and the base back to its original
scale. The normalized loss is precisely an ordinary loss here. -/
public lemma loss_eq (n : ℕ) :
    T.loss W p n =
      width p W / T.ep n * N.vol (B + (T.x n).A) (T.newK n p) -
      N.vol ((B + (T.x n).A).aug (T.newP n p))
        (Sum.elim (T.newK n p) (fun _ => width p W / T.ep n)) := by
  have he := T.ep_pos n
  have ek : T.ep n • (T.widths n + refund p) = T.newK n p := by
    rw [smul_add, T.widths_shrink]; rfl
  rw [loss, mul_sub]
  refine congrArg₂ (· - ·) ?_ ?_
  · rw [← ek, ← T.graph_shrink, N.vol_scale _ _ _ he, factor]
    ring
  let s : ι ⊕ Unit → ℝ := Sum.elim (fun _ => Real.log (T.ep n)) (fun _ => -Real.log (T.ep n))
  have ef : T.factor n = ∏ i, Real.exp (s i) := by
    simp [s, Fintype.prod_sum_type, Real.exp_neg, Real.exp_log he, factor, div_eq_mul_inv]
  rw [ef, ← N.vol_weight, Edges.weight_aug]
  have e : s ∘ Sum.inl = fun _ => Real.log (T.ep n) := rfl
  rw [e, Edges.weight_const, Real.exp_log he, T.graph_shrink]
  refine congrArg₂ N.vol rfl ?_
  funext i
  cases i with
  | inl i => simp [s, Real.exp_log he, ← ek, mul_add]
  | inr _ => simp [s, Real.exp_neg, Real.exp_log he, div_eq_mul_inv, mul_comm]

end Trial

private lemma mark_edge (i j) :
    (mark C W p).1 i j = if i = j then 0 else side (p i) (p j) := by
  simp [mark, pot, wide]

public lemma budget_mark (hG : G.Standard) (h : Ready p W d) (i) :
    budget (mark C W p) i = C.energy ((p i).profile G) (W - (p i).mass) := by
  rw [Cost.energy, WaveSum.mass_profile _ hG, WaveSum.comass_profile _ hG, sub_add_cancel,
    max_eq_left (sub_nonneg.mpr (h.gt_mass i).le)]
  change (mark C W p).2 i - ∑ j, ((mark C W p).1 j i).1 = _
  have e (j) : ((mark C W p).1 j i).1 =
      ((p j).mass - if j = i then (p i).mass else 0) * (p i).comass := by
    rw [mark_edge]
    split
    · subst j; simp
    simp [side]
  simp_rw [e]
  simp [mark, pot, wide, refund, width, pack, ← Finset.sum_mul, Finset.sum_sub_distrib]
  ring

public lemma off_mark {i j} (h : i ≠ j) :
    matrix N (mark C W p) i j = star (p i).q * (p j).q := by
  rw [off_matrix _ _ h.symm]
  · simp [mark_edge, h.symm, side]
  · simp [mark_edge, h, h.symm, side]

public lemma Plan.fault_mark {W d : ℕ → ℝ} {x : QCol ι} {p : ℕ → ι → WaveSum}
    (h : Plan ord W d x p) (ho : Function.Injective ord) (C : Cost G) :
    Tendsto (fun s => fault ord (mark C (W s) (p s))) atTop (𝓝 0) := by
  apply fault_zero
  · intro i j
    rcases eq_or_ne i j with rfl|hne
    · simp [mark_edge]
    simpa [mark_edge, hne, side] using h.prod_err i j
  · intro i j hij
    rcases eq_or_ne i j with rfl|hne
    · simp [mark_edge]
    simpa [mark_edge, hne, side] using h.separated (hij.lt_of_ne (ho.ne hne))

namespace Trial

variable (T : Trial N ord B) (L : LayerModel N C)
variable {W d : ℕ → ℝ} {x : QCol ι} {p q : ℕ → ι → WaveSum}

private lemma price_lim (ho : Function.Injective ord)
    (hp : Plan ord W d x p) {D : QHerm ι}
    (mp : Tendsto (fun s => matrix N (mark C (W s) (p s))) atTop (𝓝 D)) :
    Tendsto (fun s => T.price (mark C (W s) (p s))) atTop (𝓝 (T.grad D)) := by
  have h := ((T.grad.continuous.tendsto _).comp mp).add ((hp.fault_mark ho C).const_mul T.fee)
  rw [mul_zero, add_zero] at h
  exact h

include L in
/-- The two sweeps squeeze normalized loss to the limiting price, first
taking the contact-scale limit and then letting wave error tend to zero. -/
public theorem loss_lim [N.Basic] (H : Input C) (ho : Function.Injective ord)
    (hp : Plan ord W d x p) (hq : Plan ord W d 0 q) (hpq : ∀ s, ∃ r, q s = p s + r)
    {D : QHerm ι}
    (mp : Tendsto (fun s => matrix N (mark C (W s) (p s))) atTop (𝓝 D))
    (mq : Tendsto (fun s => matrix N (mark C (W s) (q s))) atTop (𝓝 0)) :
    Tendsto (fun sn : ℕ × ℕ => T.loss (W sn.1) (p sn.1) sn.2)
      (atTop.curry atTop) (𝓝 (T.grad D)) := by
  have lp := T.price_lim ho hp mp
  have lq := T.price_lim ho hq mq
  rw [map_zero] at lq
  refine tendsto_order.mpr ⟨fun b hb => eventually_curry_iff.mpr ?_, fun b hb => eventually_curry_iff.mpr ?_⟩
  · filter_upwards [(lq.sub lp).eventually_lt_const (show 0 - T.grad D < -b by linarith)] with s hs
    exact (T.loss_down L H (hp.ready s) (hq.ready s) (hpq s) (-b)
      (by rw [map_sub]; exact hs)).mono fun _ h => neg_lt_neg_iff.mp h
  · exact (lp.eventually_lt_const hb).mono fun s hs => T.loss_up L H (hp.ready s) b hs

end Trial
end OAI.NumberTheory.BSD.C09.Derivative
