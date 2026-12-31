module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.D.Depth.Runs
import OAI.MathematicalPhysics.NewtonianGravity.CompDiff
import OAI.MathematicalPhysics.NewtonianGravity.Trop.Tactic

/-!
# Depth: planar periods and sessions

Our goal is `sessions`; see also the explanatory note (Running at the
right depth) before the section on fitting the powers. We first analyze
the execution of renewed programs and compare traces.

First we prove `campaign`. Given a program and requested power, we
get a **single** job and radix. For every positive depth, we get a period in
the model and linked period in any sufficiently accurate implementation
of the job. The latter period implements every instruction of the program,
with errors decaying into depth as requested. Moreover, the periods
have controlled length, traces with depth-independent bounds, and
actual trace deviations from model controlled proportionally to the error
at root. The period estimates assume existence of an implementation.

Each trace in the child is a trace in the parent composed with **one**
input map from the substitution step. The corresponding trace in a
second implementation is factored in the same way. The input maps are
strongly contracting, so we can propagate bounds, including on the
difference, with **no loss** (using small-scale norm), except for
an additive cost proportional to the difference of input maps.

This leads to uniform bounds, at **every** intermediate time,
and a uniform estimate of differences in terms of root differences.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.D.Depth

open Symp Metric Set Filter
open scoped Topology ContDiff
open scoped OAI.MathematicalPhysics.NewtonianGravity.Two.Fast

open Renewal Force

/-! ## Norm units -/

variable {k : ℕ} {r B δ : ℝ} {f g : Plane → Plane} {x : Plane}

lemma unscale (h : CScaled k r f x B) (hr : 0 < r) (hs : r ≤ 1) (n : ℕ) (hn : k ≤ n) :
    CScaled k 1 f x ((r ^ n)⁻¹ * B) := by
  refine ⟨h.contDiffAt, fun j hj => ?_⟩
  have hjb := h.bound j hj
  rw [abs_of_pos hr] at hjb
  apply (le_inv_mul_iff₀ (pow_pos hr n)).mpr
  rw [abs_one, one_pow, mul_one, mul_comm]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hr.le hs (hj.trans hn)) (norm_nonneg _)).trans hjb

lemma tighten {F : ℝ} (h : CScaled k (F * r) f x (F * B))
    (h₀ : ‖f x‖ ≤ B) (hF : 1 ≤ F) : CScaled k r f x B := by
  refine ⟨h.contDiffAt, fun j hj => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj'
  · simpa only [pow_zero, mul_one, norm_iteratedFDeriv_zero] using h₀
  have hp := zero_lt_one.trans_le hF
  have hjb := h.bound j hj
  rw [abs_mul, abs_of_pos hp, mul_pow] at hjb
  apply (mul_le_mul_iff_right₀ hp).mp
  apply le_trans _ hjb
  rw [mul_left_comm F]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (le_self_pow₀ hF hj'.ne') (by positivity)) (norm_nonneg _)

/-- A strong contraction to first order, with bounded higher derivatives.
Then we can feed it scaled balls of radius `F*r` to get derivative bounds
`r`, for small `r`. -/
lemma inner_scaled (h : CBound k f x B) {F : ℝ}
    (hF : 0 < F) (hr : 0 < r) (h1 : F * r ≤ 1)
    (h2 : B * F ^ 2 * r ≤ 1) (hf : ‖fderiv ℝ f x‖ ≤ F⁻¹) :
    CScaled k (F * r) (fun y => f y - f x) x r := by
  refine ⟨h.sub_center.contDiffAt, fun j hj => ?_⟩
  rw [abs_of_pos (mul_pos hF hr)]
  match j with
  | 0 => simpa only [norm_iteratedFDeriv_zero, sub_self, norm_zero, zero_mul] using hr.le
  | 1 =>
    rw [norm_iteratedFDeriv_one, fderiv_sub_const, pow_one]
    trop [hf, hF, hr]
  | i + 2 =>
    have powle : (F * r) ^ (i + 2) ≤ (F * r) ^ 2 :=
      pow_le_pow_of_le_one (mul_pos hF hr).le h1 (Nat.le_add_left ..)
    apply (mul_le_mul (h.sub_center.bound _ hj) powle (by positivity) h.nonneg).trans
    trop [h2, hr]

/-! ## Pullback estimate -/

/-- Pair of traces under control at input scale `r`.
Model trace and actual trace; one extra derivative on the former. -/
structure Twins (k : ℕ) (r B δ : ℝ) (f g : Plane → Plane) (x : Plane) : Prop where
  model : CScaled (k + 1) r f x B
  diff : CScaled k r (g - f) x δ

lemma Twins.congr (h : Twins k r B δ f g x) {f' g'} (hf : f' =ᶠ[𝓝 x] f) (hg : g' =ᶠ[𝓝 x] g) :
    Twins k r B δ f' g' x :=
  ⟨h.model.congr hf, h.diff.congr (hg.sub hf)⟩

/-- Cost for pullback by one step. A multiplicative cost `a` on the
trace and on the difference; additive error on the difference
proportional to error `ε` in the step taken.
`C` bounds derivatives of the step. -/
def Transfer (k : ℕ) (r C a b : ℝ) (Extra : (Plane → Plane) → Plane → Prop) : Prop :=
  ∀ {B δ} {f g : Plane → Plane} {X : Set Plane}, Convex ℝ X →
    (∀ x ∈ X, Twins k r B δ f g x) →
    ∀ {u v : Plane → Plane} {y : Plane}, u y ∈ X → v y ∈ X →
    CBound (k + 1) u y C → CBound (k + 1) v y C → Extra u y → Extra v y →
    ∀ {ε}, CBound k (v - u) y ε →
      Twins k r (a * B) (a * δ + b * B * ε) (f ∘ u) (g ∘ v) y

lemma transfer {C a : ℝ} {Extra : (Plane → Plane) → Plane → Prop}
    (hr : 0 < r) (hs : r ≤ 1)
    (step : ∀ {j}, j ≤ k + 1 → ∀ {u y}, CBound (k + 1) u y C → Extra u y →
      ∀ {f : Plane → Plane} {B}, CScaled j r f (u y) B → CScaled j r (f ∘ u) y (a * B)) :
    ∃ b > 0, Transfer k r C a b Extra := by
  refine ⟨lipCoeff k C * (r ^ (k + 1))⁻¹,
    mul_pos (lipCoeff_pos ..) (by positivity), ?_⟩
  intro B δ f g X conv h u v y h'u h'v hu hv eu ev ε hdiff
  refine ⟨step le_rfl hu eu (h _ h'u).model, ?_⟩
  have left := step (Nat.le_succ k) hv ev (h _ h'v).diff
  have outer (z) (hz : z ∈ segment ℝ (v y) (u y)) :=
    cScaled_one.mp (unscale (h _ (conv.segment_subset h'v h'u hz)).model hr hs _ le_rfl)
  have right := CBound.comp_sub outer
    (hv.of_le (Nat.le_succ _)).sub_center (hu.of_le (Nat.le_succ _)).sub_center hdiff
  rw [← mul_assoc (lipCoeff ..) _ B] at right
  apply (left.add (right.scaled (by rw [abs_of_pos hr]; exact hs))).congr
  exact Eventually.of_forall fun z => (sub_add_sub_cancel _ _ _).symm

lemma ordinary_transfer (k : ℕ) (C : ℝ) :
    ∃ a > 0, ∃ b > 0, Transfer k 1 C a b (fun _ _ => True) := by
  refine ⟨(k + 1).factorial * (max 1 C) ^ (k + 1), ?_, transfer one_pos le_rfl ?_⟩
  · have := (k + 1).factorial_pos; positivity
  intro j hj u y hu _ f B outer
  apply cScaled_one.mpr
  apply ((cScaled_one.mp outer).comp (hu.of_le hj)).mono
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le hj))
      (pow_le_pow_right₀ (le_max_left ..) hj) (by positivity) (by positivity))
    outer.nonneg

def ContractsAt (θ : ℝ) (f : Plane → Plane) (x : Plane) : Prop :=
  ‖fderiv ℝ f x‖ < θ

/-- Requested contraction threshold (takes account of derivative order). -/
def threshold (k : ℕ) : ℝ := ((k + 1).factorial : ℝ)⁻¹

lemma threshold_pos (k : ℕ) : 0 < threshold k :=
  inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))

lemma contractive_transfer (k : ℕ) {C : ℝ} (hc : 0 < C) :
    ∃ r > 0, r ≤ 1 ∧ ∃ b > 0, Transfer k r C 1 b (ContractsAt (threshold k)) := by
  let F : ℝ := (k + 1).factorial
  have hf : 1 ≤ F := Nat.one_le_cast.mpr (Nat.factorial_pos _)
  let r := min F⁻¹ (C * F ^ 2)⁻¹
  have hr : 0 < r := by unfold r; trop [hf, hc]
  have hr1 : F * r ≤ 1 := by unfold r; trop [hf]
  have hr2 : C * F ^ 2 * r ≤ 1 := by unfold r; trop [hf, hc]
  have hs : r ≤ 1 := by trop [hf, hr1]
  refine ⟨r, hr, hs, transfer hr hs ?_⟩
  intro j hj u y hu he f B outer
  have inner := (inner_scaled hu (zero_lt_one.trans_le hf) hr hr1 hr2 (le_of_lt he)).of_le hj
  rw [one_mul]
  refine tighten ?_ outer.norm_le hf
  exact (outer.comp' inner hr).mono (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.factorial_le hj)) outer.nonneg)

/-! ## Iterating -/

variable {m : Machine 2} {L N : Layer m} {P Q : Plane → Plane} {X : Set Plane} {n : ℕ}

lemma Traces.mono {H H' : (Plane → Plane) → (Plane → Plane) → Plane → Prop}
    (h : Traces L N P Q n H) (t : ∀ {f g x}, H f g x → H' f g x) :
    Traces L N P Q n H' where
  chart p x hx := t (h.chart p x hx)
  edge e i hi x hx := t (h.edge e i hi x hx)

variable {s : Scheme m} {q : Request 2} {M : ℝ} {K D : ℕ} {η C : ℝ}

lemma child_traces {θ b ε : ℝ} (hp : s.Planned q M)
    (t : Transfer k r C 1 b (ContractsAt θ))
    (ml : L.Runs P X n) (mr : N.Runs Q X n)
    (sl : s.Safe q M θ L.T) (sr : s.Safe q M θ N.T)
    (bl : s.Bounds q M (fun f x => CBound K (f L.T) x C))
    (br : s.Bounds q M (fun f x => CBound K (f N.T) x C))
    (cmp : s.Compared q M N.T L.T K ε)
    (hk : k + 1 ≤ K)
    (tr : Traces L N P Q n (Twins k r B δ)) :
    Traces (L.child s M) (N.child s M) P Q (s.len * n)
      (Twins k r B (δ + b * B * ε)) := by
  have k' := (Nat.le_succ _).trans hk
  suffices Traces (L.child s M) (N.child s M) P Q (s.len * n)
      (Twins k r (1 * B) (1 * δ + b * B * ε)) by simpa only [one_mul]
  constructor
  · intro p x hx
    exact t (convex_closedBall ..) (tr.chart m.cut)
      (interior_subset (sl.emb_in p hx)) (interior_subset (sr.emb_in p hx))
      ((bl.emb p x hx).of_le hk) ((br.emb p x hx).of_le hk)
      (sl.emb_contracts p x hx) (sr.emb_contracts p x hx)
      ((cmp.emb p x hx).of_le k')
  intro e i hi x hx
  rw [← hp.length e] at hi
  obtain ⟨u, a, hu, j, hj, rfl⟩ := exists_read hi ml.pos
  have tl := sl.through _ _ _ hu
  have tu := sr.through _ _ _ hu
  exact (t (hp.enlarges.edge a).convex (tr.edge a j hj)
    (interior_subset (tl.1 hx)) (interior_subset (tu.1 hx))
    ((bl.place _ _ _ hu x hx).of_le hk) ((br.place _ _ _ hu x hx).of_le hk)
    (tl.2.2 x hx) (tu.2.2 x hx)
    ((cmp.place _ _ _ hu x hx).of_le k')).congr
    (ml.read (hp.trail _) (Layer.child_playable sl hx) hu _)
    (mr.read (hp.trail _) (Layer.child_playable sr hx) hu _)

lemma summed {A C M : ℝ} {D : ℕ} (ha : 0 < A) (hc : 0 < C) (hm : 1 < M) (hd : 0 < D) :
    ∃ B > 0, ∀ δ, 0 < δ → ∃ cost : ℕ → ℝ, cost 0 = δ ∧
      (∀ i, cost (i + 1) = cost i + A * (C * δ * (M⁻¹ ^ i) ^ D)) ∧
      ∀ i, cost i ≤ B * δ := by
  let x := M⁻¹ ^ D
  have hi := inv_pos.mpr (zero_lt_one.trans hm)
  have hx : 0 < x := pow_pos hi _
  have hx1 : x < 1 := pow_lt_one₀ hi.le (inv_lt_one_of_one_lt₀ hm) hd.ne'
  let S := (1 - x)⁻¹
  have hs : 0 < S := inv_pos.mpr (sub_pos.mpr hx1)
  refine ⟨1 + A * (C * S), by positivity, fun δ hδ =>
    ⟨fun i => δ + A * (C * δ * ∑ j ∈ Finset.range i, x ^ j), by simp, ?_, ?_⟩⟩
  · intro i
    simp only
    rw [Finset.sum_range_succ, mul_add, mul_add, ← add_assoc, pow_right_comm _ i D]
  · intro i
    rw [add_mul, one_mul, mul_assoc A, mul_right_comm C]
    have hg := hasSum_geometric_of_lt_one hx.le hx1
    have bound : ∑ j ∈ Finset.range i, x ^ j ≤ S :=
      (hg.summable.sum_le_tsum _ (fun j _ => pow_nonneg hx.le _)).trans (le_of_eq hg.tsum_eq)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left bound (by positivity)) ha.le)

/-- Uniform trace comparison, including charts alone and traces at every
intermediate time, independent of depth. -/
theorem compare_traces (h : s.Ready q M (threshold k) K D η C)
    (hk : k + 1 ≤ K - 1) (hd : 0 < D) (hb : 0 < B) :
    ∃ B' > 0, ∃ F > 0,
      ∀ {L N : Layer m} {P Q X n} {δ : ℝ}, 0 < δ →
      Paired L N P Q X n K η B δ →
      ∀ i, Traces (L.level s M i) (N.level s M i) P Q
        (s.len ^ i * n) (Twins k 1 B' (F * δ)) := by
  obtain ⟨r, hr, hs, b, hb', t⟩ := contractive_transfer k h.cost
  obtain ⟨A, ha, budget⟩ := summed (mul_pos hb' hb) h.cost
    (one_lt_two.trans_le h.radix) hd
  let G := (r ^ (k + 1))⁻¹
  have hg : 0 < G := inv_pos.mpr (pow_pos hr _)
  refine ⟨G * B, mul_pos hg hb, G * A, mul_pos hg ha, ?_⟩
  intro L N P Q X n δ hδ p i
  obtain ⟨cost, first, next, bound⟩ := budget δ hδ
  suffices tr : Traces (L.level s M i) (N.level s M i) P Q
      (s.len ^ i * n) (Twins k r B (cost i)) by
    rw [mul_assoc]
    exact tr.mono fun hx =>
      ⟨unscale hx.model hr hs _ le_rfl, unscale (hx.diff.mono (bound i)) hr hs _ (k.le_succ)⟩
  induction i with
  | zero =>
    rw [Layer.level_zero, Layer.level_zero, pow_zero, one_mul, first]
    have hk' := hk.trans (Nat.sub_le ..)
    have hr' : |r| ≤ 1 := (abs_of_pos hr).trans_le hs
    exact p.traces.mono fun hx =>
      ⟨(hx.1.of_le hk').scaled hr', (hx.2.of_le (k.le_succ.trans hk')).scaled hr'⟩
  | succ i ih =>
    rw [Layer.level_succ, Layer.level_succ, pow_succ', mul_assoc, next]
    refine child_traces h.toPlanned t
      (p.model.level h p.left i) (p.actual.level h p.right i)
      (Layer.safe_level h p.left i) (Layer.safe_level h p.right i)
      ?_ ?_ ?_ hk ih
    · rw [Layer.level_table]; exact h.bounded p.left i
    · rw [Layer.level_table]; exact h.bounded p.right i
    · rw [Layer.level_table, Layer.level_table]
      exact h.compare p.right p.left (p.close.mono (Nat.sub_le ..) le_rfl) hδ i

/-! ## At depth: programs

A period has a fixed number of slots (machine *cycles* times phases)
and implements all instructions of `p`. We'll slot in at depth.
-/

open Sync
variable {W : m.Phase} {p : Program} {ε F : ℝ}

def slots (m : Machine 2) : ℕ := 2 * Nat.card m.Phase

def Fleet (W : m.Phase) (p : Program) (k : ℕ) (ε F : ℝ) : Prop :=
  ∀ g ∈ p.gates,
    ∃ l w, Realizes W W l g.dom w ∧ w.act = g.go ∧ l.length = slots m ∧
      ∃ t, ε ≤ t ∧ ∃ C, C ≤ F ∧ Reads l g.dom w k t C

lemma fleet (he : Estimate) (hm : m.Regular)
    {rq : SyncReq 2} (rts : Routes m rq)
    (hp : p.Valid) (cover : Covers rq p) (k : ℕ) :
    ∃ ε > 0, ∃ F > 0, Fleet rts.W p k ε F := by
  suffices h : ∀ᶠ F in atTop, Fleet rts.W p k F⁻¹ F by
    obtain ⟨F, hf, h⟩ := ((eventually_gt_atTop 0).and h).exists
    exact ⟨_, inv_pos.mpr hf, _, hf, h⟩
  unfold Fleet
  apply hp.finite.eventually_all.mpr
  intro g hg
  obtain ⟨b, hb, hdom, hact⟩ := cover g hg
  have hr : Realizes rts.W rts.W (rts.thru ⟨b, hb⟩) g.dom b.word :=
    hdom ▸ rts.thru_ok ⟨b, hb⟩
  obtain ⟨t, ht, C, _, rd⟩ := he hm (hp.compact _ hg) hr k
  filter_upwards [tendsto_inv_atTop_zero.eventually (eventually_le_nhds ht),
    eventually_ge_atTop C] with F hFt hFC
  exact ⟨_, _, hr, hact, rts.length _, t, hFt, C, hFC, rd⟩

/-- A chart and scale. -/
structure Base where
  A : Plane ≃ Plane
  d : ℝ

def Layer.base (L : Layer m) (W : m.Phase) : Base := ⟨L.A W, L.d⟩

/-- Implementation for one period (an instruction), from the two bases.
Requires accuracy `ζ` of the actual endpoint and accuracy `δ` relative
to the model for all intermediate traces. -/
structure Tour (X : Set Plane) (P Q : Plane → Plane) (S U : Base)
    (T k : ℕ) (B δ ζ : ℝ) (g : Gate) (x : Plane) : Prop where
  left : Lands X S.d S.A x
  right : Lands X U.d U.A x
  stays : Stays Q X T (U.A x)
  traces : ∀ i < T, Twins k 1 B δ (orbit P i S.A) (orbit Q i U.A) x
  through : CBound k (U.A.symm ∘ orbit Q T U.A - g.go) x ζ

lemma tour (hm : m.Regular) (fl : Fleet W p k ε F) (he : 0 < ε) {a b : ℝ}
    (t : Transfer k 1 F a b (fun _ _ => True))
    (ml : L.Runs P X n) (mr : N.Runs Q X n)
    (hl : Root L.T (k + 1) ε) (hr : Root N.T (k + 1) ε)
    {δ' ζ : ℝ} (hd : 0 < δ') (hz : 0 < ζ)
    (cmp : N.T.Close L.T k δ') (err : N.T.Close nominal k ζ)
    (tr : Traces L N P Q n (Twins k 1 B δ))
    {g : Gate} (hg : g ∈ p.gates) {x} (hx : x ∈ thickening ε g.dom) :
    Tour X P Q (L.base W) (N.base W) (slots m * n) k (a * B)
      (a * δ + b * B * (F * δ')) (F * ζ) g x := by
  obtain ⟨l, w, reach, hw, len, e, he', D, hc, rd⟩ := fl g hg
  have hx' : x ∈ cthickening e (src g.dom w false) :=
    thickening_subset_cthickening _ _ (thickening_mono he' _ hx)
  have rl := hl.mono he'
  have rr := hr.mono he'
  have pl : Playable L l id x := Layer.playable_probe rd rl hx'
  have pr : Playable N l id x := Layer.playable_probe rd rr hx'
  have hxm : x ∈ m.disk := ball_subset_closedBall (rd.disk rl _ _ hx' [] List.nil_prefix)
  rw [← len]
  obtain ⟨hit, stay⟩ := mr.path reach.trail pr
  refine ⟨ml.chart _ _ hxm, mr.chart _ _ hxm, stay, ?_, ?_⟩
  · intro i hi
    obtain ⟨u, e', hu, j, hj, rfl⟩ := exists_read hi ml.pos
    have pref : u <+: l := (List.prefix_append _ _).trans hu
    exact (t (hm.edge e').convex (tr.edge e' j hj) (pl _ _ hu).1 (pr _ _ hu).1
      ((rd.bound rl _ _ hx' u pref).mono hc) ((rd.bound rr _ _ hx' u pref).mono hc)
      trivial trivial
      ((rd.compare rr rl hd cmp _ _ hx' u pref).mono (mul_le_mul_of_nonneg_right hc hd.le))).congr
      (ml.read reach.trail pl hu _) (mr.read reach.trail pr hu _)
  · have h := rd.compare rr (root_nominal (he.le.trans he')) hz err _ _ hx' l (List.prefix_refl _)
    rw [probe_false, probe_false, reach.run_nominal] at h
    rw [← hw]
    apply (h.mono (mul_le_mul_of_nonneg_right hc hz.le)).congr
    exact hit.mono fun y hy =>
      congrArg (· - w.act y)
        ((congrArg (N.A W).symm hy).trans ((N.A W).symm_apply_apply _))

variable {θ : ℝ}

def decay (M : ℝ) (D i : ℕ) : ℝ := (M⁻¹ ^ i) ^ D

lemma decay_bounds (h : 1 < M) (D i : ℕ) : decay M D i ∈ Ioc 0 1 :=
  have h₁ := inv_pos.mpr (zero_lt_one.trans h)
  have h₂ := (inv_lt_one_of_one_lt₀ h).le
  ⟨pow_pos (pow_pos h₁ i) D,
    pow_le_one₀ (pow_nonneg h₁.le _) (pow_le_one₀ h₁.le h₂)⟩

lemma level_ready (h : s.Ready q M θ K D η C) (hk : k ≤ K - 1)
    {τ : ℝ} (ht : 0 < τ) (ht' : τ ≤ η) (htc : C * τ ≤ ε) (hl : Root L.T K τ) (i : ℕ) :
    Root (L.level s M i).T k ε ∧
      (L.level s M i).T.Close nominal k (ε * decay M D i) := by
  have ⟨d1, d2⟩ := decay_bounds (one_lt_two.trans_le h.radix) D i
  have he : 0 ≤ ε := (mul_pos h.cost ht).le.trans htc
  rw [Layer.level_table]
  have c : (s.level L.T i).Close nominal (K - 1) (C * τ * decay M D i) :=
    (h.error hl ht ht' i).table
  have c' := c.mono hk (mul_le_mul_of_nonneg_right htc d1.le)
  exact ⟨⟨(h.safe (hl.mono ht') i).regular,
    c'.mono le_rfl (mul_le_of_le_one_right he d2)⟩, c'⟩

def span (s : Scheme m) (n i : ℕ) : ℕ := slots m * (s.len ^ i * n)

lemma tours (h : s.Ready q M (threshold k) K D η C)
    (hk : k + 1 ≤ K - 1) (hd : 0 < D)
    (fl : Fleet W p k ε F) (he : 0 < ε) (hf : 0 < F)
    {τ : ℝ} (ht : 0 < τ) (ht' : τ ≤ η) (htc : C * τ ≤ ε) (hb : 0 < B) :
    ∃ H > 0, ∃ G > 0, ∃ Z > 0,
      ∀ {L N : Layer m} {P Q X n} {δ : ℝ}, 0 < δ →
      Paired L N P Q X n K τ B δ →
      ∀ i g, g ∈ p.gates → ∀ x ∈ thickening ε g.dom,
        Tour X P Q ((L.level s M i).base W) ((N.level s M i).base W)
          (span s n i) k H (G * δ) (Z * decay M D i) g x := by
  obtain ⟨H, hh, G, hg, tr⟩ := compare_traces h hk hd hb
  obtain ⟨a, ha, b, hb', t⟩ := ordinary_transfer k F
  have hc := h.cost
  refine ⟨a * H, mul_pos ha hh, a * G + b * H * (F * C), by positivity,
    F * ε, mul_pos hf he, ?_⟩
  intro L N P Q X n δ hδ pair i g hg x hx
  have l := pair.left.mono ht'
  have r := pair.right.mono ht'
  have traces := tr hδ {pair with left := l, right := r} i
  have ⟨l', _⟩ := level_ready h hk ht ht' htc pair.left i
  have ⟨r', err⟩ := level_ready h hk ht ht' htc pair.right i
  have ⟨d1, d2⟩ := decay_bounds (one_lt_two.trans_le h.radix) D i
  have cmp : (s.level N.T i).Close (s.level L.T i) (K - 1) (C * δ * decay M D i) :=
    (h.compare r l (pair.close.mono (Nat.sub_le ..) le_rfl) hδ i).table
  rw [add_mul, mul_assoc a G, mul_assoc (b * H), mul_assoc F C, mul_assoc F ε]
  refine tour h.enlarges.toRegular fl he t (pair.model.level h l i) (pair.actual.level h r i)
    l' r' (mul_pos hc hδ) (mul_pos he d1) ?_ (err.mono k.le_succ le_rfl) traces hg hx
  rw [Layer.level_table, Layer.level_table]
  exact cmp.mono (k.le_succ.trans hk) (mul_le_of_le_one_right (mul_pos hc hδ).le d2)

/-! ## Campaign

All that will be needed from renewal, packaged as estimates versus
depth. This disconnects the remaining scale choices from the machinery.
-/

structure Campaign where
  J : Job
  M : ℝ
  d₀ : ℝ
  span : ℝ
  buf : ℝ
  H : ℝ
  G : ℝ
  Z : ℝ
  err₀ : ℝ
  σ₀ : ℝ

structure Campaign.Run (c : Campaign) (k D : ℕ) (p : Program) (i : ℕ)
    (R : Rate) (K : ℝ) (w : Return) (T : ℕ) (S U : Base) : Prop where
  long : 4 ≤ T
  short : T ≤ c.span * c.M ^ i
  lower : c.d₀ * (c.M⁻¹ ^ i) ^ 2 ≤ S.d
  upper : U.d ≤ c.d₀
  pos : 0 < U.d
  chart : ∀ x ∈ ball 0 4096, Lands c.J.disk U.d U.A x
  roads : ∀ σ, 0 < σ → σ ≤ c.σ₀ → OnRoads w U.A σ
  tours : ∀ g ∈ p.gates, ∀ x ∈ thickening c.buf g.dom,
    Tour c.J.disk c.J.model.T w.Q S U T k c.H
      (c.G * R.err K) (c.Z * (c.M⁻¹ ^ i) ^ D) g x

structure Campaign.Ready (c : Campaign) (k D : ℕ) (p : Program) : Prop where
  job : c.J.Ok
  radix : 1 < c.M
  dyadic : ∃ t : ℕ, c.M = 2 ^ t
  d_pos : 0 < c.d₀
  span_pos : 0 < c.span
  buf_pos : 0 < c.buf
  h_pos : 0 < c.H
  g_pos : 0 < c.G
  z_pos : 0 < c.Z
  err_pos : 0 < c.err₀
  σ_pos : 0 < c.σ₀
  /-- At any positive depth we provide the base in model coordinates.
  Given actual implementation we get the corresponding base and period
  estimates. For convenience even checks on the model itself (e.g.
  chart properties) may be conditional on such an implementation
  existing; we'll of course have this (ask for angle π/2). -/
  works : ∀ i : ℕ, 0 < i → ∃ T S,
    ∀ {w : Return} {R K θ₀}, w.Valid c.J R K θ₀ → R.err K ≤ c.err₀ →
      ∃ U, c.Run k D p i R K w T S U

lemma span_bounds (h : s.Planned q M) (hn : 0 < n) :
    ∃ t > 0, ∀ i : ℕ, 0 < i → 4 ≤ span s n i ∧ span s n i ≤ t * M ^ i := by
  have : Nonempty m.Phase := ⟨m.gate⟩
  have := h.enlarges.finite
  have hs : 2 ≤ slots m := Nat.le_mul_of_pos_right _ Nat.card_pos
  have hs' : (0 : ℝ) < slots m := Nat.cast_pos.mpr ((by decide : 0 < 2).trans_le hs)
  refine ⟨(slots m : ℝ) * n, mul_pos hs' (Nat.cast_pos.mpr hn), fun i hi => ⟨?_, ?_⟩⟩
  · have hlen : 1 ≤ s.len := Nat.le_trans (by decide) h.len_lb
    exact Nat.mul_le_mul hs (((h.len_lb.trans (le_self_pow₀ hlen hi.ne')).trans
      (Nat.le_mul_of_pos_right _ hn)) : 2 ≤ s.len ^ i * n)
  · rw [span, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, mul_assoc, mul_comm (n : ℝ)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h.len_ub _) (by positivity))
      hs'.le

/-- A campaign for any requested program and decay power. -/
theorem campaign (seed : Seed) (hw : Highway) (he : Estimate) (hs : Sync.Spec)
    (hr : Renewal.Spec) (hp : p.Valid) (k : ℕ) (hd : 0 < D) :
    ∃ c : Campaign, c.Ready k D p := by
  -- Get routes and a machine.
  obtain ⟨rq, vr, radius, cover, M₀, roads⟩ := hw p hp
  obtain ⟨q, vq, radq, routes⟩ := hs 2 le_rfl rq vr 4096
  have one := radq.trans radius
  obtain ⟨n₀, hn₀, renew⟩ := hr
  obtain ⟨n, large, m, s, K, η, C, order, h⟩ :=
    (((tendsto_radix hn₀).eventually (eventually_ge_atTop M₀)).and
      (renew 2 le_rfl q vq _ (threshold_pos k) (k + 4) D)).exists
  let M := radix n₀ n
  obtain ⟨disk, ⟨rts⟩⟩ := routes m h.enlarges
  obtain ⟨ξ, hξ, σ₀, hσ₀, pads⟩ := roads vq one rts h large (by omega)
  obtain ⟨ε, hε, F, hF, fl⟩ := fleet he h.enlarges.toRegular rts hp cover k
  -- Small enough tolerance, then get the job by modeling the root.
  let τ := min (min η ξ) (ε / C)
  have ht : 0 < τ := lt_min (lt_min h.tolerance hξ) (div_pos hε h.cost)
  have htn : τ ≤ η := (min_le_left ..).trans (min_le_left ..)
  have htx : τ ≤ ξ := (min_le_left ..).trans (min_le_right ..)
  have htc : C * τ ≤ ε := (le_div_iff₀' h.cost).mp (min_le_right ..)
  obtain ⟨J, hJ, L, nslot, hn, dpos, B, hB, err₀, herr₀, roots⟩ :=
    seed vq one h.enlarges K τ ht
  obtain ⟨time, htime, times⟩ := span_bounds h.toPlanned hn
  obtain ⟨H, hH, G, hG, Z, hZ, tours⟩ :=
    tours h (by omega) hd fl hε hF ht htn htc hB
  -- Constants complete.
  let c : Campaign := ⟨J, M, L.d, time, ε, H, G * B, Z, err₀, σ₀⟩
  refine ⟨c, hJ, one_lt_two.trans_le h.radix, ⟨_, radix_eq ..⟩, dpos, htime,
    hε, hH, mul_pos hG hB, hZ, herr₀, hσ₀, ?_⟩
  intro i hi
  refine ⟨span s nslot i, (L.level s M i).base rts.W, ?_⟩
  intro w R K' angle valid err
  have hδ : 0 < R.err K' := Real.exp_pos _
  obtain ⟨N, dN, align, pair⟩ := roots _ hδ err _ (meets_return valid)
  have model := pair.left.mono htn
  have actual := pair.right.mono htn
  have atlevel := pair.actual.level h actual i
  have lower := (Layer.scale dpos h model i).1
  have upper := (Layer.scale pair.actual.d_pos h actual i).2.trans_eq dN
  refine ⟨(N.level s M i).base rts.W, (times _ hi).1, (times _ hi).2, lower,
    upper, atlevel.d_pos,
    fun x hx => atlevel.chart rts.W x (ball_subset_closedBall (ball_subset_ball disk.le hx)),
    pads hJ valid pair.actual align (pair.right.mono htx) i hi, ?_⟩
  rw [show c.G = G * B from rfl, mul_assoc]
  exact tours (mul_pos hB hδ) pair i

end OAI.MathematicalPhysics.NewtonianGravity.Two.D.Depth

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.D.Depth

open Symp Metric Set Filter
open scoped Topology ContDiff
open scoped OAI.MathematicalPhysics.NewtonianGravity.Two.Fast

open Renewal Force
open Real (exp)

/-! ## Fitting the powers

Notation: `M` machine radix, `i` depth, `K` implementation scale
parameter, `D` requested decay power.

Take `N=(M^i)^8`, thus `N` can absorb both time length and inverse
detection strength. Make `i` such that `N` lies between two suitable
small powers of `exp K`. We use the tape to afford the very small
spatial tube and coupling, and `D` to pay for inverse tape scales.
-/

structure Pace (p : Program) (R : Rate) (D : ℕ) (M K : ℝ) (i : ℕ)
    (s : Setting) : Prop where
  precision : s.N = (M ^ i) ^ 8
  err : R.err K ≤ (s.N ^ 4096)⁻¹
  band : (2 ^ s.b : ℝ)⁻¹ ≤ exp (-R.E * K)
  tape : p.sigma s ≤ exp (-R.C * K) * exp (-R.E * K) * (s.N ^ 4096)⁻¹
  tiny : p.sigma s ≤ (s.N ^ 4096)⁻¹
  decay : (M⁻¹ ^ i) ^ D ≤ p.sigma s ^ 2 * exp (-R.E * K) * (s.N ^ 4096)⁻¹

variable {M K : ℝ} {R : Rate} {p : Program} {D : ℕ}

lemma find_depth (hm : 1 < M) {h : ℝ} (hh : 0 < h) (n : ℕ) :
    ∀ᶠ K in atTop, ∃ i : ℕ, n < i ∧
      ((M ^ i) ^ 8) ^ 4096 ≤ exp (h * K) ∧ exp (h * K) ≤ ((M ^ i) ^ 8) ^ 8192 := by
  let base := (M ^ 8) ^ 4096
  have hb : 1 < base :=
    one_lt_pow₀ (one_lt_pow₀ hm (by decide)) (by decide)
  have tend : Tendsto (fun K => exp (h * K)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hh)
  filter_upwards [tend.eventually (eventually_ge_atTop (base ^ (n + 1)))] with K hK
  obtain ⟨i, lo, hi⟩ := exists_nat_pow_near ((one_le_pow₀ hb.le).trans hK) hb
  have ni : n < i := Nat.lt_of_succ_lt_succ
    ((pow_lt_pow_iff_right₀ hb).mp (hK.trans_lt hi))
  have upper := hi.le.trans (pow_le_pow_right₀ hb.le (show i + 1 ≤ i * 2 by omega))
  have eq : base ^ i = ((M ^ i) ^ 8) ^ 4096 := by
    rw [pow_right_comm M i, pow_right_comm (M ^ 8) i]
  rw [pow_mul _ i, eq, ← pow_mul _ 4096] at upper
  exact ⟨i, ni, eq.symm.trans_le lo, upper⟩

lemma make_setting (hm : 1 < M) (hd : ∃ t : ℕ, M = 2 ^ t)
    {B : ℕ} (hb : 1000 ≤ B) (w₀ : ℕ) :
    ∀ᶠ i : ℕ in atTop, ∃ s : Setting, s.Valid ∧ w₀ ≤ s.w ∧
      s.N = (M ^ i) ^ 8 ∧ (2 ^ s.b : ℝ) = s.N ^ B := by
  obtain ⟨t, ht⟩ := hd
  have tp : 0 < t := Nat.pos_of_ne_zero <| by rintro rfl; rw [pow_zero] at ht; exact hm.ne' ht
  filter_upwards [eventually_ge_atTop w₀, (tendsto_pow_atTop_atTop_of_one_lt hm).eventually
    (eventually_ge_atTop (8 * (B : ℝ)))] with i hi hM
  let s : Setting := ⟨(t * i) * 8, (t * i) * 8 * B⟩
  have hMi : M ^ i = 2 ^ (t * i) := by rw [ht, pow_mul]
  have eq : s.N = (M ^ i) ^ 8 := by rw [hMi, ← pow_mul]; rfl
  refine ⟨s, ⟨?_, ?_⟩, (hi.trans (Nat.le_mul_of_pos_left _ tp)).trans
    (Nat.le_mul_of_pos_right _ (by decide)), eq, pow_mul (2 : ℝ) s.w B⟩
  · rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hb
  · rw [eq]
    have a : ((t * i : ℕ) : ℝ) ≤ M ^ i := by
      rw [hMi]
      exact_mod_cast (Nat.lt_two_pow_self (n := t * i)).le
    change (((t * i) * 8 * B : ℕ) : ℝ) ≤ _
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    trop [a, hM, (one_le_pow₀ (n := i) hm.le), Nat.cast_nonneg (α := ℝ) B]

lemma band_power (hr : R.Ok) :
    ∃ B : ℕ, 1000 ≤ B ∧
      ∀ {N K : ℝ}, 1 ≤ N → 0 ≤ K → exp (R.h * K) ≤ N ^ 8192 →
        (N ^ B)⁻¹ ≤ exp (-R.C * K) * exp (-R.E * K) * (N ^ 4096)⁻¹ := by
  obtain ⟨j, hj⟩ := exists_nat_gt ((R.C + R.E) / R.h)
  refine ⟨8192 * j + 4096, by omega, ?_⟩
  intro N K hN hK hi
  have g : exp ((R.C + R.E) * K) ≤ N ^ (8192 * j) := calc
    _ ≤ exp ((j : ℝ) * (R.h * K)) := Real.exp_le_exp_of_le <| by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((div_lt_iff₀ hr.h_pos).mp hj).le hK
    _ ≤ _ := by
      rw [Real.exp_nat_mul, pow_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hi _
  rw [pow_add, ← Real.exp_add, ← add_mul, ← neg_add, neg_mul, Real.exp_neg, mul_inv]
  trop [g, hN, Real.exp_pos ((R.C + R.E) * K)]

lemma schedule (hr : R.Ok) (hp : p.Valid) :
    ∃ D : ℕ, 0 < D ∧ ∀ {M : ℝ}, 1 < M → (∃ t : ℕ, M = 2 ^ t) →
      ∀ i₀ w₀ : ℕ, ∀ᶠ K : ℝ in atTop,
        ∃ i : ℕ, i₀ < i ∧ ∃ s : Setting,
          s.Valid ∧ w₀ ≤ s.w ∧ Pace p R D M K i s := by
  obtain ⟨B, hB, band⟩ := band_power hr
  refine ⟨8 * ((B * p.exp) * 2 + B + 4096), by positivity, ?_⟩
  intro M hm hd i₀ w₀
  obtain ⟨j, big⟩ := eventually_atTop.1 ((eventually_ge_atTop i₀).and
    (make_setting hm hd hB w₀))
  filter_upwards [eventually_ge_atTop 0, find_depth hm hr.h_pos j] with K hK h
  obtain ⟨i, ji, lo, hi⟩ := h
  obtain ⟨_, s, vs, ws, eq, eqB⟩ := big i ji.le
  refine ⟨i, (big j le_rfl).1.trans_lt ji, s, vs, ws, ?_⟩
  rw [← eq] at lo hi
  have hn : 1 ≤ s.N := by rw [eq]; exact one_le_pow₀ (one_le_pow₀ hm.le)
  have cost : p.sigma s = ((s.N ^ B) ^ p.exp)⁻¹ := by
    rw [Program.sigma, pow_mul, pow_right_comm, eqB]
  have sig : p.sigma s ≤ (s.N ^ B)⁻¹ := by
    rw [cost]
    have g : 1 ≤ s.N ^ B := one_le_pow₀ hn
    trop [g, le_self_pow₀ g hp.exponent.ne']
  have cap := band hn hK hi
  have small {c : ℝ} (hc : 0 < c) : exp (-c * K) ∈ Ioc 0 1 :=
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by trop [hc, hK])⟩
  obtain ⟨c₁, c₂⟩ := small hr.C_pos
  obtain ⟨e₁, e₂⟩ := small hr.E_pos
  have lower : (s.N ^ B)⁻¹ ≤ exp (-R.E * K) := by trop [cap, c₂, e₁, hn]
  refine ⟨eq, ?_, eqB.symm ▸ lower, sig.trans cap, ?_, ?_⟩
  · rw [Rate.err, neg_mul, Real.exp_neg]
    trop [hn, lo]
  · trop [cap, sig, c₁, c₂, e₁, e₂, hn]
  · rw [inv_pow, inv_pow, pow_mul _ 8, ← eq, pow_add, pow_add,
      pow_mul _ _ 2, pow_mul _ B p.exp, cost]
    trop [lower, hn]

/-! ## Detection -/

def monitor (J : Job) (T : ℕ) (S : Base) : Force.Model :=
  ⟨T, fun j => obsX ∘ orbit J.model.T j S.A⟩

open U in
lemma sensitive (J : Job) (H : ℝ) :
    ∃ A : ℝ, ∀ (T : ℕ) (S : Base) (x : Plane),
      Lands J.disk S.d S.A x → ‖fderiv ℝ S.A x‖ ≤ H →
      ∀ t : ℝ, 0 ≤ t →
        (∀ j < 4, |fderiv ℝ ((monitor J T S).read j) x (pos 0 1)| ≤ t) →
          S.d ^ 2 ≤ A * t := by
  let o := Soft.obs J.model.m J.model.b
  have co : ContDiff ℝ ω o := Soft.analytic_obs ..
  have ci : ContDiff ℝ ω o.symm :=
    Soft.contDiff_obs_symm contDiff_const contDiff_const contDiff_id
  have hd : IsCompact J.disk := isCompact_closedBall ..
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  obtain ⟨B, bound⟩ := (hd.image co.continuous).exists_bound_of_continuousOn
    (ci.continuous_fderiv hn).continuousOn
  let v := pos 0 1
  let w := mom 0 1
  refine ⟨‖std 2‖ * B * (H * ‖w‖), ?_⟩
  intro T S x l hdiff t ht low
  -- Read vector in four-position coordinates.
  have fo := (co.differentiable hn _).comp x l.canAt.differentiableAt
  have dv : ‖fderiv ℝ (o ∘ S.A) x v‖ ≤ t := by
    refine (pi_norm_le_iff_of_nonneg ht).mpr (fun j => ?_)
    have eq : (monitor J T S).read j.val = fun y => (o ∘ S.A) y j :=
      funext fun y => (Soft.obs_iterate _ _ _ j).symm
    have hz := low _ j.isLt
    rw [eq, fderiv_apply fo] at hz
    exact hz
  have dx : ‖fderiv ℝ S.A x v‖ ≤ B * t := by
    have ie : o.symm ∘ o ∘ S.A = ⇑S.A := funext fun _ => o.symm_apply_apply _
    rw [← ie, fderiv_comp x (ci.differentiable hn _) fo]
    exact ((fderiv ℝ o.symm _).le_opNorm _).trans (mul_le_mul
      (bound _ ⟨_, l.mem, rfl⟩) dv (norm_nonneg _)
      ((norm_nonneg _).trans (bound _ ⟨_, l.mem, rfl⟩)))
  -- Pair with the momentum.
  have pair := l.canAt.preserves v w
  change _ = S.d ^ 2 * std 2 v w at pair
  have pair0 : std 2 v w = 1 := by simp [v, w, pos, mom, std_apply]
  rw [pair0, mul_one] at pair
  have est := (std 2).le_opNorm₂ (fderiv ℝ S.A x v) (fderiv ℝ S.A x w)
  rw [pair, Real.norm_of_nonneg (sq_nonneg _)] at est
  have dw := ((fderiv ℝ S.A x).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right hdiff (norm_nonneg _))
  apply est.trans
  rw [mul_right_comm (‖std 2‖ * B), mul_assoc _ B t]
  exact mul_le_mul (mul_le_mul_of_nonneg_left dx (norm_nonneg (std 2))) dw
    (norm_nonneg _) (mul_nonneg (norm_nonneg (std 2)) ((norm_nonneg _).trans dx))

variable {c : Campaign} {r : ℕ}

lemma good_model (h : c.Ready (r + 6) D p) :
    ∀ᶠ i in atTop,
      ∀ {s : Setting}, s.N = (c.M ^ i) ^ 8 →
      ∀ {R K w T S U}, c.Run (r + 6) D p i R K w T S U →
        Force.Model.Works r p s (monitor c.J T S) := by
  obtain ⟨A, sense⟩ := sensitive c.J c.H
  have big := tendsto_pow_atTop_atTop_of_one_lt h.radix
  filter_upwards [big.eventually (eventually_ge_atTop c.span),
    big.eventually (eventually_ge_atTop c.H),
    big.eventually (eventually_gt_atTop (A / c.d₀ ^ 2))]
    with i span H det
  intro s eq R K w T S U run
  have size : 1 ≤ c.M ^ i := one_le_pow₀ h.radix.le
  have hn : 0 < s.N := by trop [size, eq]
  refine ⟨run.short.trans (by trop [size, span, eq]),
    lt_of_lt_of_le (by decide) run.long, ?_, ?_⟩
  · intro g hg x hx j hj
    have tr := run.tours g hg x (self_subset_thickening h.buf_pos _ hx)
    exact (((cScaled_one.mp (tr.traces j hj).model).of_le
      (by omega : r + 3 ≤ r + 6 + 1)).mono (by trop [size, H, eq] : c.H ≤ s.N)).fst.apply 0
  · intro g hg x hx
    have tr := run.tours g hg x (self_subset_thickening h.buf_pos _ hx)
    have dx : ‖fderiv ℝ S.A x‖ ≤ c.H :=
      (cScaled_one.mp (tr.traces 0 (lt_of_lt_of_le (by decide) run.long)).model).norm_fderiv_le
        (Nat.succ_pos _)
    have lo := run.lower
    rw [inv_pow] at lo
    have detect : A * s.N⁻¹ < S.d ^ 2 := by trop [det, h.d_pos, size, eq, lo]
    by_contra! low
    exact detect.not_ge (sense T S x tr.left dx s.N⁻¹ (inv_pos.mpr hn).le
      (fun j hj => (low j (hj.trans_le run.long)).le))

/-! ## Sessions -/

lemma good_trial (h : c.Ready (r + 6) D p) (hl : r + 10 ≤ R.low) :
    ∀ᶠ i in atTop, ∀ {s K}, Pace p R D c.M K i s →
      ∀ {w : Return} {θ₀}, w.Valid c.J R K θ₀ →
      ∀ {T S U}, c.Run (r + 6) D p i R K w T S U →
        Trial.Good ⟨c.J, R, K, w, U.A, U.d⟩ r p c.buf (1 + c.H) s (monitor c.J T S) θ₀ := by
  have big : Tendsto (fun i : ℕ => (c.M ^ i) ^ 8) atTop atTop :=
    (tendsto_pow_atTop (by decide : 8 ≠ 0)).comp (tendsto_pow_atTop_atTop_of_one_lt h.radix)
  filter_upwards [big.eventually (eventually_ge_atTop c.G),
    big.eventually (eventually_ge_atTop c.Z),
    big.eventually (eventually_ge_atTop c.d₀),
    big.eventually (eventually_ge_atTop c.σ₀⁻¹)] with i hg hz hd hs
  intro s K pace w θ₀ hw T S U run
  rw [← pace.precision] at hg hz hd hs
  have hn : 1 ≤ s.N := by rw [pace.precision]; exact one_le_pow₀ (one_le_pow₀ h.radix.le)
  have lower : exp (-R.E * K) ≤ w.ε := hw.bounds.lower
  have he := Real.exp_pos (-R.E * K)
  have hsigma : 0 < p.sigma s := inv_pos.mpr (pow_pos (by positivity) _)
  have small : c.G * R.err K ≤ (s.N ^ 2000)⁻¹ := by trop [h.g_pos, hg, hn, pace.err]
  refine ⟨hw, hl, ?_, pace.band.trans lower, run.pos, ?_, ?_, run.chart,
    run.roads _ hsigma (by trop [pace.tiny, hn, hs, h.σ_pos]),
    fun g hg x hx => ⟨(run.tours g hg x hx).right, (run.tours g hg x hx).stays⟩, ?_, ?_⟩
  · change R.err K ≤ (s.N ^ 2000)⁻¹
    trop [pace.err, hn]
  · change U.d * p.sigma s ≤ 1
    trop [pace.tiny, run.upper, hd, hn, hsigma]
  · change U.d * p.sigma s ≤ exp (-R.C * K) * (w.ε * (s.N ^ 2000)⁻¹)
    trop [pace.tape, run.upper, hd, hn, lower, hsigma, he]
  · intro g hg x hx j hj
    have tr := (run.tours g hg x hx).traces j hj
    have model := (cScaled_one.mp tr.model).of_le (r + 6).le_succ
    have diff := (cScaled_one.mp tr.diff).mono small
    refine ⟨(model.fst.apply 0).mono (le_add_of_nonneg_left zero_le_one), ?_,
      diff.fst.apply 0⟩
    have d1 := diff.mono (by trop [hn] : (s.N ^ 2000)⁻¹ ≤ 1)
    exact (d1.add model).congr (Eventually.of_forall fun _ => (sub_add_cancel _ _).symm)
  · intro g hg' x hx
    apply (run.tours g hg' x hx).through.mono
    change c.Z * (c.M⁻¹ ^ i) ^ D ≤ p.sigma s ^ 2 * (w.ε * (s.N ^ 2000)⁻¹)
    trop [h.z_pos, hz, pace.decay, he, lower, hn]

/-- Sessions at any requested order. -/
public theorem sessions (seed : Seed) (hw : Highway)
    (he : Sync.Estimate) (hs : Sync.Spec) (hr : Renewal.Spec)
    {av} (supply : Polished av) : Sessions av := by
  intro r p hp
  obtain ⟨R, hR, hl, provide⟩ := supply (r + 10)
  obtain ⟨D, hD, sched⟩ := schedule hR hp
  obtain ⟨c, h⟩ := campaign seed hw he hs hr hp (r + 6) hD
  refine ⟨c.buf, h.buf_pos, 1 + c.H, add_pos one_pos h.h_pos, ?_⟩
  intro w₀
  have big := (tendsto_pow_atTop_atTop_of_one_lt h.radix).eventually
    (eventually_ge_atTop c.err₀⁻¹)
  obtain ⟨i₀, ready⟩ := eventually_atTop.1
    (big.and ((good_model h).and (good_trial h hl.ge)))
  obtain ⟨K, supplyK, i, hi, s, hs, hw₀, pace⟩ :=
    ((provide c.J h.job).and_eventually (sched h.radix h.dyadic i₀ w₀)).exists
  obtain ⟨size, gmodel, gtrial⟩ := ready _ hi.le
  have hm : 1 ≤ c.M ^ i := one_le_pow₀ h.radix.le
  have hn : 1 ≤ s.N := by rw [pace.precision]; exact one_le_pow₀ hm
  have err : R.err K ≤ c.err₀ := by trop [pace.err, pace.precision, h.err_pos, hm, size]
  obtain ⟨T, S, play⟩ := h.works i (Nat.zero_le i₀ |>.trans_lt hi)
  refine ⟨s, hs, hw₀, monitor c.J T S, ?_, ?_⟩
  · have angle : Real.pi / 2 ∈ R.angles K := by
      refine ⟨⟨le_rfl, div_le_div_of_nonneg_right
        (le_mul_of_one_le_left Real.pi_pos.le (by norm_num)) (by positivity)⟩, ?_⟩
      change R.err K ≤ |Real.sin _|
      rw [Real.sin_pi_div_two, abs_one]
      trop [hn, pace.err]
    obtain ⟨w, _, valid⟩ := supplyK _ angle
    obtain ⟨U, run⟩ := play valid err
    exact gmodel pace.precision run
  · intro θ₀ ok
    have err' : R.err K ≤ (s.N ^ 400)⁻¹ := by trop [hn, pace.err]
    obtain ⟨w, avw, valid⟩ := supplyK θ₀ ⟨⟨ok.lo, ok.hi⟩, err'.trans ok.avoids⟩
    obtain ⟨U, run⟩ := play valid err
    exact ⟨_, avw, gtrial pace valid run⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.D.Depth
