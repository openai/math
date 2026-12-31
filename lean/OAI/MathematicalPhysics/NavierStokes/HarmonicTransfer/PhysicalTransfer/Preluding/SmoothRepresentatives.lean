module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalTransfer.ConstructionOnSequenceOfRegimes
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.Analysis.AsymptoticField.DescendJet
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Lift
import OAI.Analysis.AsymptoticField.DirectionalJets

/-!
# Smooth representatives of pulses and reading their budgets

Capped derivatives give collars inside transition endpoints, allowing
us to correct there with cutoffs at moderate width. To also enforce range
on a scalar transition we normalize between the real min and max.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open SmoothRepresentative OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.PhysicalTransfer.Preluding

open Analysis.AsymptoticField Metric Set Filter
open scoped Topology ContDiff FastCol FastVJet FastVector FastNormed

variable [Scale]

section Pulse

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a b : 𝓡} {L A : ℝ} {f : 𝓡 → Col E}

/-- Global derivative cap on a waveform. -/
structure Cap (f : 𝓡 → Col E) (L A : ℝ) : Prop where
  pos : 0 < L
  reg : Regular f
  jet (x) : JetBound (closedBall 0 L⁻¹) f x A

private theorem Cap.fringe (h : Cap f L A) {s : Set 𝓡} (ho : IsOpen s) {c : Col E}
    (he : ∀ t ∈ s, f t = c) (ha : a ∈ closure s) : ∀ᶠ t in 𝓝 a, f t = c := by
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff.mp ha _ isOpen_ball (mem_ball_self (inv_pos.mpr h.pos))
  refine (isOpen_ball.eventually_mem (mem_ball_comm.mp hz)).mono fun t ht => sub_eq_zero.mp ?_
  refine (h.reg.sub (.const c)).taylor_zero isOpen_univ
    (fun y _ => (h.jet y).sub (.const c)) (subset_univ _) (mem_ball_iff_norm.mp ht) ?_
  exact (ho.eventually_mem hz').mono fun _ h => sub_eq_zero.mpr (he _ h)

theorem Cap.before (h : Cap f L A) {c : Col E} (he : ∀ t, t ≤ a → f t = c) :
    ∀ᶠ t in 𝓝 a, f t = c :=
  h.fringe isOpen_Iio (fun t ht => he t ht.le) (closure_Iio a ▸ self_mem_Iic)

theorem Cap.after (h : Cap f L A) {c : Col E} (he : ∀ t, b ≤ t → f t = c) :
    ∀ᶠ t in 𝓝 b, f t = c :=
  h.fringe isOpen_Ioi (fun t ht => he t ht.le) (closure_Ioi b ▸ self_mem_Ici)

private theorem Cap.collar (h : Cap f L A) {c d : Col E} (hab : a < b)
    (hL : ∀ t, t ≤ a → f t = c) (hR : ∀ t, b ≤ t → f t = d) :
    ∃ x y, a < x ∧ x < y ∧ y < b ∧
      (∀ t, t ≤ x → f t = c) ∧ (∀ t, y ≤ t → f t = d) := by
  obtain ⟨m, ha, hb⟩ := exists_between hab
  obtain ⟨x, ax, hx⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (mem_nhdsWithin_of_mem_nhds
    ((h.before hL).and (gt_mem_nhds ha)))
  obtain ⟨y, yb, hy⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp (mem_nhdsWithin_of_mem_nhds
    ((h.after hR).and (lt_mem_nhds hb)))
  have xm : x < m := (hx ⟨ax, le_rfl⟩).2
  have my : m < y := (hy ⟨le_rfl, yb⟩).2
  exact ⟨x, y, ax, xm.trans my, yb,
    fun t ht => (le_or_gt t a).elim (hL t) (fun at' => (hx ⟨at', ht⟩).1),
    fun t ht => (le_or_gt b t).elim (hR t) (fun tb => (hy ⟨ht, tb⟩).1)⟩

section Clips

structure Window (lo hi : RepresentativeSequence ℝ) (a b : 𝓡) : Prop where
  left : Represents lo a
  right : Represents hi b
  lt : a < b

variable {lo hi : RepresentativeSequence ℝ}

/-- Smooth transition in an interval, with exact endpoint values and range. -/
structure Ends (lo hi : ℝ) (d : E) (s : Set E) (g : ℝ → E) : Prop where
  smooth : ContDiff ℝ ∞ g
  left : ∀ t, t ≤ lo → g t = 0
  right : ∀ t, hi ≤ t → g t = d
  range : ∀ t, g t ∈ s

/-- A cutoff for joining the endpoint values with a smooth lift. -/
theorem cutoff (hl : Represents lo a) (hh : Represents hi b) (hab : a < b) :
    ∃ l' l, SMRep l' l ∧
      (∀ t, t ≤ a → l t = 0) ∧
      (∀ t, b ≤ t → l t = (1 : 𝓡)) ∧
      (Ev i, Ends (lo i) (hi i) 1 (Icc 0 1) (l' i)) := by
  have hp := sub_pos.mpr hab
  refine ⟨_, _, cramp.sm hl (hh.sub hl) hp.ne', fun _ => cramp.left hp,
    fun _ ht => cramp.right hp (by simpa using ht), (hl.lt hh hab).mono fun i hi => ?_⟩
  have p := sub_pos.mpr hi
  exact ⟨cramp.raw_smooth _ _,
    fun _ => cramp.raw_left p, fun _ ht => cramp.raw_right p (by simpa using ht),
    fun _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩

-- Stitch a lift (with its range only sound in the window) to its true endpoint values.
-- No change at an interior peak, needed to make the normalized dip hit 1.
private theorem Cap.finish (h : Cap f L A) (w : Window lo hi a b) {d' : E}
    (hL : ∀ t, t ≤ a → f t = 0) (hR : ∀ t, b ≤ t → f t = fixed d')
    {s : Set E} (hc : Convex ℝ s) (hc0 : 0 ∈ s) (hcd : d' ∈ s)
    {g : ℕ → ℝ → E} (hg : SMRep g f)
    (hgood : Ev i, ContDiff ℝ ∞ (g i) ∧ MapsTo (g i) (Icc (lo i) (hi i)) s) :
    ∃ g' : ℕ → ℝ → E, SMRep g' f ∧
      (Ev i, Ends (lo i) (hi i) d' s (g' i)) ∧
      (∀ z Z, Represents z Z → f Z ≠ 0 → f Z ≠ fixed d' → Ev i, g' i (z i) = g i (z i)) := by
  obtain ⟨hl, hh, hab⟩ := w
  obtain ⟨x, y, ax, xy, yb, fx, fy⟩ := h.collar hab hL hR
  have hx := represents_reprSeq x
  have hy := represents_reprSeq y
  obtain ⟨l', l, hll, _, l1, lg⟩ := cutoff hl hx ax
  obtain ⟨r', r, hrr, r0, _, rg⟩ := cutoff hy hh yb
  let gg i t := (1 - r' i t) • (l' i t • g i t) + r' i t • d'
  refine ⟨gg, ?_, ?_, ?_⟩
  · have gl : SMRep (fun i t => l' i t • g i t) f := (hll.smul hg).congr fun t _ => by
      dsimp only
      rcases le_total t x with le | le
      · rw [fx _ le, smul_zero]
      · rw [l1 _ le, one_smul]
    refine (((SMRepOn.one.sub hrr).smul gl).add
      (hrr.smul (.const (represents_fixed d')))).congr fun t _ => ?_
    dsimp only
    rcases le_total t y with le | le
    · rw [r0 _ le, zero_smul, sub_zero, one_smul, add_zero]
    · rw [fy _ le, ← add_smul, sub_add_cancel, one_smul]
  · filter_upwards [lg, rg, hgood, hl.lt hy (ax.trans xy)] with i l r g₀ ay
    have h0 t (ht : t ≤ lo i) : gg i t = 0 := by
      simp [gg, l.left _ ht, r.left _ (ht.trans ay.le)]
    have h1 t (ht : hi i ≤ t) : gg i t = d' := by simp [gg, r.right _ ht]
    refine ⟨((contDiff_const.sub r.smooth).smul (l.smooth.smul g₀.1)).add
      (r.smooth.smul contDiff_const), h0, h1, fun t => ?_⟩
    rcases le_total t (lo i) with le | tl
    · exact (h0 t le).symm ▸ hc0
    rcases le_total (hi i) t with le | th
    · exact (h1 t le).symm ▸ hcd
    have lv := l.range t
    have rv := r.range t
    refine hc ?_ hcd (sub_nonneg.mpr rv.2) rv.1 (sub_add_cancel ..)
    simpa using hc hc0 (g₀.2 ⟨tl, th⟩) (sub_nonneg.mpr lv.2) lv.1 (sub_add_cancel ..)
  · intro z Z hz hL hR
    have xz : x < Z := lt_of_not_ge fun h => hL (fx Z h)
    have zy : Z < y := lt_of_not_ge fun h => hR (fy Z h)
    filter_upwards [hx.lt hz xz, hz.lt hy zy, lg, rg] with i h₁ h₂ l r
    simp [gg, l.right _ h₁.le, r.left _ h₂.le]

/-- Smooth representative with exact support (nonzero locus) constraint. -/
structure Lift (lo hi : RepresentativeSequence ℝ) (g : ℕ → ℝ → E) (f : 𝓡 → Col E) : Prop where
  rep : SMRep g f
  ends : Ev i, Ends (lo i) (hi i) 0 univ (g i)

/-- Smooth representative with support (as nonzero locus). -/
theorem Window.lift [CompleteSpace E] (w : Window lo hi a b) (h : Cap f L A)
    (hs : ∀ t, f t ≠ 0 → t ∈ Ioo a b) :
    ∃ g, Lift lo hi g f := by
  obtain ⟨g, hg, hsmooth⟩ := RegOn.exists_sMRep h.reg
  obtain ⟨q, hq, hq', _⟩ := h.finish (d' := 0) w
    (fun t ht => of_not_not fun hn => ht.not_gt (hs _ hn).1)
    (fun t ht => by rw [fixed_zero]; exact of_not_not fun hn => ht.not_gt (hs _ hn).2)
    (convex_univ) trivial trivial hg (holds_of_all fun i => ⟨hsmooth i, mapsTo_univ ..⟩)
  exact ⟨q, hq, hq'⟩

variable {f₀ : 𝓡 → 𝓡}

private theorem Window.argmax (w : Window lo hi a b)
    {g : ℕ → ℝ → ℝ} (hg : SMRep g f₀) (hc : ∀ i, Continuous (g i))
    {v} (hle : ∀ t, f₀ t ≤ v) (hit : ∃ t ∈ Icc a b, f₀ t = v) :
    ∃ (y : RepresentativeSequence ℝ) (z : 𝓡), Represents y z ∧ f₀ z = v ∧
      (Ev i, IsMaxOn (g i) (Icc (lo i) (hi i)) (y i)) := by
  obtain ⟨hl, hh, hab⟩ := w
  let S i := Icc (lo i) (hi i)
  have ab := hl.lt hh hab
  obtain ⟨y, hy⟩ : ∃ y : RepresentativeSequence ℝ, Ev i, y i ∈ S i ∧ IsMaxOn (g i) (S i) (y i) :=
    holds_exists.mp (ab.mono fun i h => isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr h.le) (hc i).continuousOn)
  obtain ⟨mem, top⟩ := holds_and.mp hy
  obtain ⟨z, _, hz⟩ := hl.capture_Icc hh mem
  obtain ⟨t, ht, ht'⟩ := hit
  obtain ⟨x, xin, hx⟩ := hl.hit_Icc hh (ab.mono fun _ => le_of_lt) ht
  refine ⟨y, z, hz, le_antisymm (hle z) (ht'.symm.trans_le ?_), top⟩
  exact (hg.repOn trivial hx).le (hg.repOn trivial hz) ((xin.and top).mono fun _ h => h.2 h.1)

/-- For the fade and dip: exact endpoint values, range, and a point with value one. -/
theorem Window.transition (w : Window lo hi a b) (h : Cap f₀ L A)
    {d : ℝ} (hd : d ∈ Icc 0 1)
    (hL : ∀ t, t ≤ a → f₀ t = 0) (hR : ∀ t, b ≤ t → f₀ t = fixed d)
    (hs : ∀ t, f₀ t ∈ Icc 0 1) (hit : ∃ t ∈ Icc a b, f₀ t = 1) :
    ∃ g : ℕ → ℝ → ℝ, SMRep g f₀ ∧
      (Ev i, Ends (lo i) (hi i) d (Icc 0 1) (g i) ∧ ∃ t, g i t = 1) := by
  obtain ⟨g, hg, hcont⟩ := RegOn.exists_sMRep h.reg
  obtain ⟨y, z, hy, hz, max⟩ := w.argmax hg (fun i => (hcont i).continuous)
    (fun t => (hs t).2) hit
  obtain ⟨x, _, hx, hw, min⟩ := w.argmax hg.neg (fun i => (hcont i).continuous.neg)
    (fun t => neg_le_neg (hs t).1) ⟨a, ⟨le_rfl, w.lt.le⟩, congrArg Neg.neg (hL a le_rfl)⟩
  let u i := g i (x i)
  let v i := g i (y i)
  have hu : Represents u (0 : 𝓡) := (neg_inj.mp hw) ▸ hg.repOn trivial hx
  have hv : Represents v (1 : 𝓡) := hz ▸ hg.repOn trivial hy
  let q i t := (g i t - u i) * (v i - u i)⁻¹
  have hq : SMRep q f₀ :=
    ((hg.sub (.const hu)).mul (.const ((hv.sub hu).inv (by simp)))).congr fun _ _ => by simp
  have uv := hu.lt hv zero_lt_one
  have good : Ev i, ContDiff ℝ ∞ (q i) ∧ MapsTo (q i) (Icc (lo i) (hi i)) (Icc 0 1) := by
    filter_upwards [max, min, uv] with i hx hn luv
    have p := sub_pos.mpr luv
    refine ⟨((hcont i).sub contDiff_const).mul contDiff_const, fun t ht => ?_⟩
    exact ⟨mul_nonneg (sub_nonneg.mpr (neg_le_neg_iff.mp (hn ht))) (inv_pos.mpr p).le,
      (mul_inv_le_iff₀ p).mpr ((sub_le_sub (hx ht) le_rfl).trans_eq (one_mul _).symm)⟩
  obtain ⟨g', hg', ends, safe⟩ := h.finish w hL hR (convex_Icc ..)
    ⟨le_rfl, zero_le_one⟩ hd hq good
  refine ⟨g', hg', ends.and ?_⟩
  by_cases he : f₀ z = fixed d
  · have : d = 1 := fixed_injective (he.symm.trans (hz.trans fixed_one.symm))
    exact ends.mono fun i ht => ⟨_, (ht.right _ le_rfl).trans this⟩
  -- Otherwise clipping preserves the peak since there the value is neither endpoint.
  filter_upwards [safe y z hy (by simp [hz]) he, uv] with i s h
  exact ⟨y i, s.trans (mul_inv_cancel₀ (sub_pos.mpr h).ne')⟩

end Clips

end Pulse

/-! ## Budgets with slack, and their transfer -/

/-- Real budget with strict slack over a Col norm bound. -/
def Margin (A : ℝ) (R : RepresentativeSequence ℝ) : Prop :=
  ∃ r : 𝓡, Represents R r ∧ 0 < r ∧ 0 < A ∧ A < ‖r‖

theorem margin_pow (a b : ℝ) (hab : a < b) :
    Margin (Real.exp a) (scalePower b) :=
  ⟨cpowN b, represents_cpowN _, cpowN_pos _, Real.exp_pos _, by rwa [norm_cpowN, Real.exp_lt_exp]⟩

theorem margin_T (a : ℝ) (ha : a < 1) :
    Margin (Real.exp a) (fun i => (tempos i).T) :=
  ⟨emissionTimescale, represents_emissionTimescale, cpowN_pos _,
    Real.exp_pos _, by rwa [norm_cpowN, Real.exp_lt_exp]⟩

theorem margin_acc [p : Params] (a : ℝ) (ha : a < -p.B 1000) :
    Margin (Real.exp a) (fun i => (tempos i).acc) :=
  ⟨_, represents_acc, inv_pos.mpr (cpowN_pos _), Real.exp_pos _,
    by rwa [norm_inv, norm_cpowN, ← Real.exp_neg, Real.exp_lt_exp]⟩

variable {lo hi : RepresentativeSequence ℝ} {a b : 𝓡} {D A : ℝ} {R Q : RepresentativeSequence ℝ}

theorem Margin.pos (h : Margin A R) : 0 < A := h.choose_spec.2.2.1

theorem Margin.mul_pow (h : Margin A R) (g : Margin D Q) (j : ℕ) :
    Margin (A * D ^ j) (fun i => R i * Q i ^ j) := by
  obtain ⟨r, hr, rp, ap, lt⟩ := h
  obtain ⟨q, hq, qp, dp, lt'⟩ := g
  refine ⟨_, hr.mul (hq.pow _), by positivity, by positivity, ?_⟩
  rw [norm_mul, norm_pow]
  exact mul_lt_mul lt (pow_le_pow_left₀ dp.le lt'.le _) (by positivity) (norm_nonneg _)

theorem Margin.pow (h : Margin D Q) {j : ℕ} (hj : j ≠ 0) :
    Margin (D ^ j) (fun i => Q i ^ j) := by
  obtain ⟨q, hq, qp, dp, lt⟩ := h
  refine ⟨_, hq.pow _, by positivity, by positivity, ?_⟩
  rw [norm_pow]
  exact pow_lt_pow_left₀ lt dp.le hj

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : 𝓡 → Col E} {g : ℕ → ℝ → E}

/-- Derivatives on a closed interval. No care is needed about
representatives of its endpoints. -/
theorem Window.read (w : Window lo hi a b) (h : SMRepOn g f (Icc a b))
    (hf : Cap f D A) {j : ℕ} (ha : Margin (A * D ^ j) R) :
    Ev i, ∀ t ∈ Icc (lo i) (hi i), ‖iteratedDeriv j (g i) t‖ ≤ R i := by
  obtain ⟨_, hr, hp, _, hm⟩ := ha
  exact test_Icc w.left w.right fun x z hx hz _ =>
    SMRepOn.norm_iteratedDeriv h (col_uniqueDiffOn_Icc w.lt) hx hz (hf.jet z) hf.pos hr hp.le hm

omit [Scale] in
theorem Ends.supp {l r : ℝ} {s : Set E} {u : ℝ → E}
    (h : Ends l r 0 s u) (t : ℝ) (ht : u t ≠ 0) : t ∈ Ioo l r :=
  ⟨lt_of_not_ge fun he => ht (h.left _ he), lt_of_not_ge fun he => ht (h.right _ he)⟩

/-- If we control a derivative on its window we control it throughout. -/
theorem Window.throughout (w : Window lo hi a b) {d : E} {s : Set E}
    (h : Ev i, Ends (lo i) (hi i) d s (g i)) {j : ℕ} (P : ℕ → E → Prop)
    (hp : Ev i, ∀ t ∈ Icc (lo i) (hi i), P i (iteratedDeriv j (g i) t)) :
    Ev i, ∀ t, P i (iteratedDeriv j (g i) t) := by
  filter_upwards [w.left.lt w.right w.lt, h, hp] with i lt e p t
  have out {S : Set ℝ} {c : E} (u : UniqueDiffOn ℝ S) (eq : EqOn (g i) (fun _ => c) S)
      {z : ℝ} (tz : t ∈ S) (hz : z ∈ S) (mem : z ∈ Icc (lo i) (hi i)) :
      P i (iteratedDeriv j (g i) t) := by
    have aux x (hx : x ∈ S) : iteratedDeriv j (g i) x = if j = 0 then c else 0 := by
      rw [← iteratedDerivWithin_eq_iteratedDeriv u
         (e.smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) hx,
         iteratedDerivWithin_congr eq hx,
         iteratedDerivWithin_const]
    rw [aux _ tz, ← aux _ hz]
    exact p z mem
  rcases le_total t (lo i) with ht | left
  · exact out (uniqueDiffOn_Iic _) e.left ht self_mem_Iic ⟨le_rfl, lt.le⟩
  rcases le_total (hi i) t with ht | right
  · exact out (uniqueDiffOn_Ici _) e.right ht self_mem_Ici ⟨lt.le, le_rfl⟩
  exact p t ⟨left, right⟩

theorem Lift.add (h : Lift lo hi g f) {f' g'} (h' : Lift lo hi g' f') :
    Lift lo hi (g + g') (f + f') where
  rep := h.rep.add h'.rep
  ends := by
    filter_upwards [h.ends, h'.ends] with i e m
    exact ⟨e.smooth.add m.smooth,
      fun t ht => by simp [e.left _ ht, m.left _ ht],
      fun t ht => by simp [e.right _ ht, m.right _ ht], fun _ => trivial⟩

theorem Lift.widen (h : Lift lo hi g f) {c d : RepresentativeSequence ℝ}
    (hc : Ev i, c i < lo i) (hd : Ev i, hi i < d i) :
    Lift c d g f := ⟨h.rep, by
  filter_upwards [h.ends, hc, hd] with i e l r
  exact ⟨e.smooth, fun _ ht => e.left _ (ht.trans l.le),
    fun _ ht => e.right _ (r.le.trans ht), e.range⟩⟩

theorem Lift.rate (h : Lift lo hi g f) (w : Window lo hi a b)
    (hf : Cap f D A) (ha : Margin A R) (hd : Margin D Q) (k : ℕ) :
    Ev i, ∀ j ≤ k, ∀ t, ‖iteratedDeriv j (g i) t‖ ≤ R i * Q i ^ j :=
  test_range fun j _ => w.throughout h.ends (fun i x => ‖x‖ ≤ R i * Q i ^ j)
    (w.read (h.rep.mono (subset_univ _)) hf (ha.mul_pow hd j))

end

structure Fader (k : ℕ) (l r d Q : ℝ) (u : ℝ → ℝ) : Prop
    extends Ends l r d (Icc 0 1) u where
  peak : ∃ t, u t = 1
  rate : ∀ j ≤ k, ∀ t, |iteratedDeriv j u t| ≤ Q ^ j

theorem Window.fader {f : 𝓡 → 𝓡} (w : Window lo hi a b) (hf : Cap f D 1)
    {d : ℝ} (hd : d ∈ Icc 0 1) (hL : ∀ t, t ≤ a → f t = 0)
    (hR : ∀ t, b ≤ t → f t = fixed d)
    (hs : ∀ t, f t ∈ Icc 0 1) (hit : ∃ t ∈ Icc a b, f t = 1)
    (hm : Margin D Q) (k : ℕ) :
    ∃ g : ℕ → ℝ → ℝ, SMRep g f ∧ (Ev i, Fader k (lo i) (hi i) d (Q i) (g i)) := by
  obtain ⟨g, hg, h⟩ := w.transition hf hd hL hR hs hit
  have rate : Ev i, ∀ j ≤ k, ∀ t, |iteratedDeriv j (g i) t| ≤ Q i ^ j := by
    refine test_range fun j _ => ?_
    by_cases hj : j = 0
    · subst j
      exact h.mono fun i hi t => by
        have ht := hi.1.range t
        simpa [abs_of_nonneg ht.1] using ht.2
    have m : Margin (1 * D ^ j) (fun i => Q i ^ j) := by rw [one_mul]; exact hm.pow hj
    exact w.throughout (holds_and.mp h).1 (fun i x => |x| ≤ Q i ^ j)
      (w.read (hg.mono (subset_univ _)) hf m)
  refine ⟨g, hg, ?_⟩
  filter_upwards [h, rate] with i p q using ⟨p.1, p.2, q⟩

variable [Capacity] {f : 𝓡 → Col (VJet degree)} {g : ℕ → Waveform}

theorem Lift.pulse (h : Lift lo hi g f) (w : Window lo hi a b)
    (hf : Cap f D D) (hd : Margin D Q) (k : ℕ) :
    Ev i, Pulse k (lo i) (hi i) (g i) (Q i) := by
  filter_upwards [h.rate w hf hd hd k, h.ends] with i p q
  exact ⟨q.smooth, fun ht => q.supp _ ht, fun j hj t => by rw [pow_add, pow_one]; exact p j hj t⟩

variable [p : Params] [HarmCol]

def see (x : AsymptoticVector3) : Col (VJet degree) →L[𝓡] AsymptoticVector3 := VJet.cevalL (Rc⁻¹ • x)

theorem see_norm {x : AsymptoticVector3} (hx : ‖x‖ ≤ ‖Rc‖) (j) : ‖see x j‖ ≤ ‖j‖ := by
  have hx' : ‖Rc⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul, norm_inv]
    exact (inv_mul_le_one₀ (norm_pos_iff.mpr Slot.Rc_pos.ne')).mpr hx
  exact (VJet.cjet_ceval_unit j hx').norm

theorem see_represents {y : RepresentativeSequence R3}
    {x : CEu 3} {j : ℕ → VJet degree} {z : Col (VJet degree)}
    (hy : Represents y x) (hj : Represents j z) :
    Represents (fun i => (tempos i).eval (j i) (y i)) (CEu.ofVc (see x.toVc z)) :=
  Rep.toEuclid (VJet.represents_ceval hj (Rep.ofEuclid ((represents_Rc.inv Slot.Rc_pos.ne').smul hy)))

abbrev radius := scalePowerNorm (0.75 * Ex.ap)

omit [Capacity] [HarmCol] in
private theorem test_workspace [FarApart] {P : ℕ → R3 → Prop}
    (h : ∀ y (x : CEu 3), Represents y x → ‖x.toVc‖ ≤ radius → Ev i, P i (y i)) :
    Ev i, ∀ y, ‖y‖ ≤ (tempos i).workRad → P i y := by
  have r : Represents (fun i => (tempos i).workRad) (cpowN (Ex.Rc * 0.70)) := by
    exact (represents_cpowN _).congr (holds_of_all fun i => Real.rpow_mul (Scale.pos i).le _ _)
  refine test_norm (CEu 3) r fun y x hy hx _ => h y x hy (hx.trans ?_)
  rw [norm_cpowN]
  exact Real.exp_le_exp.mpr (by separate)

/-- Suppression throughout the real workspace. `f` can be another
extension of the represented difference on the time interval. -/
theorem Window.eval [FarApart] (w : Window lo hi a b)
    (h : SMRepOn g f (Icc a b)) (hr : Regular f)
    (hf : ∀ x, ‖x‖ ≤ radius → ∀ z ∈ Icc a b,
      JetBound (closedBall 0 D⁻¹) (fun t => see x (f t)) z A)
    (d : 0 < D) {j : ℕ} (ha : Margin (A * D ^ j) R) :
    Ev i, ∀ t ∈ Icc (lo i) (hi i), ∀ y, ‖y‖ ≤ (tempos i).workRad →
      ‖(tempos i).eval (iteratedDeriv j (g i) t) y‖ ≤ R i := by
  obtain ⟨_, hr', hp, _, hm⟩ := ha
  refine test_Icc w.left w.right fun t z ht hz _ => test_workspace fun y x hy hx => ?_
  have rf : RegularAt f z := ⟨univ, isOpen_univ, trivial, hr⟩
  have h1 := SMRepOn.iteratedDeriv_represents h (col_uniqueDiffOn_Icc w.lt) ht hz rf j
  refine (see_represents hy h1).ev_bound hr' hp.le ?_
  have h2 := (hf x.toVc hx z hz).bound_ones d j
  rw [rf.cdr.cds_clm] at h2
  exact h2.trans_lt hm

theorem Lift.eval [FarApart] [Spec] (h : Lift lo hi g f)
    (w : Window lo hi a b) (hr : Regular f)
    (hf : ∀ x, ‖x‖ ≤ radius → ∀ z, JetBound (closedBall 0 D⁻¹) (fun t => see x (f t)) z A)
    (ha : Margin A R) (hd : Margin D Q) :
    Ev i, ∀ j ≤ Spec.k, ∀ t y, ‖y‖ ≤ (tempos i).workRad →
      ‖(tempos i).eval (iteratedDeriv j (g i) t) y‖ ≤ R i * Q i ^ j := by
  refine test_range fun j _ => ?_
  have m := ha.mul_pow hd j
  have e := w.eval (h.rep.mono (subset_univ _)) hr
    (fun x hx z _ => hf x hx z) hd.pos m
  exact w.throughout h.ends (fun i x => ∀ y, ‖y‖ ≤ (tempos i).workRad →
    ‖(tempos i).eval x y‖ ≤ R i * Q i ^ j) e

end HarmonicTransfer.PhysicalTransfer.Preluding

end

end OAI.MathematicalPhysics.NavierStokes
