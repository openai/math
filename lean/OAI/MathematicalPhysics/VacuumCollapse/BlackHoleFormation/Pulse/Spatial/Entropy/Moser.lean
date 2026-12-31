module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Entropy.Calculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear

/-!
# Commutators and tame estimates

These are pointwise Moser estimates allowing high orders to be expensive.
A single factor (the "peak") is charged for all high-order estimates. It may be
large. In applications it comes from a function controlled via a square integral;
low-order estimates also satisfy a supremum bound.

As well as products and smooth compositions we give an estimate for the error in
commuting probes past a coefficient.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Entropy

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Ultra
open Set Filter Topology
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {A B : Hy ℝ}

section

variable {p : Hy Pt} {d : Hy ℝ}

/-! ## Product estimates on one probe -/

section

variable {f : Hy (Pair (E →L[ℝ] F))} {g : Hy (Pair E)}

private theorem leibniz (hf : Clean f p) (hg : Clean g p) (i : Probe) (a : Letter) :
    Ev ((i.inner a).eval d (f.act g) p =
      i.eval d (f.act (g.D a.dir)) p + i.eval d ((f.D a.dir).act g) p) := by
  filter_upwards [hf.diff, hg.diff,
    (hf.act (hg.D a.dir)).eval_add ((hf.D a.dir).act hg) i (d := d)]
    with _ hf hg h
  rw [← h, Probe.eval_inner]
  refine i.eval_congr fun b => ?_
  filter_upwards [hf b, hg b] with _ hf hg
  exact a.dir.D_apply hf hg

/-- To estimate a product commutator, it suffices to test all terms with
total cost equal to that of the probe and positive cost on the coefficient. -/
theorem comm_estimate (hf : Clean f p) (hg : Clean g p) (i : Probe)
    (h : ∀ j k : Probe, j.cost + k.cost = i.cost → 0 < j.cost →
      (j.eval d f p) (k.eval d g p) ◁ A) :
    i.eval d (f.act g) p - f i.owner p (i.eval d g p) ◁ A := by
  induction i using Probe.inner_induction generalizing f g with
  | nil t =>
    cases t with
    | endpt => exact .sub_of_eq (.of_forall rfl)
    | diff =>
      refine (h ⟨[], .diff⟩ (.pt true) rfl Nat.zero_lt_one).congr (.of_forall ?_)
      intro _
      change d⁻¹ • (f false p (g false p) - f true p (g true p)) -
        f false p (d⁻¹ • (g false p - g true p)) =
        (d⁻¹ • (f false p - f true p)) (g true p)
      rw [map_smul, ← smul_sub, map_sub, sub_sub_sub_cancel_left, smul_apply, sub_apply]
  | inner i a ih =>
    have e := ih hf (hg.D a.dir) fun j k hj => h j (k.inner a) (by simp [← hj, add_assoc])
    have g' := ih (hf.D a.dir) hg fun j k hj _ => h (j.inner a) k
      (by simp [← hj, add_right_comm]) (by simp)
    have r := g'.via (h ((Probe.pt i.owner).inner a) i (by simp [add_comm]) (by simp))
    refine (e.add r).congr ?_
    filter_upwards [leibniz hf hg i a (d := d)] with _ he
    rw [he, add_sub_right_comm]
    rfl

theorem act_estimate (hf : Clean f p) (hg : Clean g p) (i : Probe)
    (h : ∀ j k : Probe, j.cost + k.cost = i.cost →
      (j.eval d f p) (k.eval d g p) ◁ A) :
    i.eval d (f.act g) p ◁ A :=
  (comm_estimate hf hg i fun j k he _ => h j k he).via
    (h (.pt i.owner) i (by simp))

end

/-! ## Commuting the normal derivative

We will always commute the normal derivative at positive depth. We multiply
it by x (so it commutes), and use the product lemma; no loss in x since all
words applied to x return x or zero.
-/

def depthField : Pair ℝ := fun _ => Pt.x

theorem depth_clean : Clean depthField p :=
  fun _ => .of_forall fun _ => xform.contDiff.contDiffAt

private theorem walk_depth (w : Word) :
    walk w Pt.x = Pt.x ∨ walk w Pt.x = fun _ => 0 := by
  have zero (v : Word) : walk v (fun _ => (0 : ℝ)) = fun _ => 0 := by
    induction v with
    | nil => rfl
    | cons a w ih =>
      have h : a.dir.D (fun _ => (0 : ℝ)) = fun _ => 0 := by ext; simp [Dir.D]
      rw [walk, h, ih]
  induction w with
  | nil => exact .inl rfl
  | cons a w ih =>
    have eq : a.dir.D Pt.x = fun p => (a.dir.val p).x := by
      ext p
      change a.dir.D xform p = _
      rw [Dir.D, xform.hasFDerivAt.fderiv]
      rfl
    rw [walk, eq]
    cases a
    · exact ih
    · exact .inr (zero w)
    · exact .inr (zero w)

theorem eval_depth (i : Probe) : i.eval d depthField p ≲ p.x := by
  refine .of_abs_le (.of_forall ?_)
  intro _
  obtain ⟨w, b|_⟩ := i
  · change |walk w Pt.x p| ≤ _
    rcases walk_depth w with h|h
    · rw [h]
    · rw [h, abs_zero]; exact abs_nonneg _
  · simp [Probe.eval, depthField, Tag.get]

theorem dx_comm (hx : Ev (p.x ≠ 0)) {f : Hy (Pair E)}
    (hf : Smooth f p) (L : E →L[ℝ] F) (i : Probe)
    (h : ∀ k : Probe, k.cost < i.cost → L (k.eval d (f.D .X) p) ◁ A) :
    L (dx (i.eval d f) p) - L (i.eval d (f.D .X) p) ◁ A := by
  let M := (ContinuousLinearMap.id ℝ ℝ).smulRight L
  refine Costs.of_smul hx ?_
  refine (comm_estimate (depth_clean.map M) (hf.clean.D .X) i (d := d) ?_).congr ?_
  · intro j k he hj
    refine (Costs.smul (eval_depth (p := p) (d := d) j) (h k (by omega))).congr ?_
    filter_upwards [depth_clean.eval_map j M (p := p) (d := d)] with _ he
    rw [he]
    rfl
  · filter_upwards [hf.eval_D i Dir.N_commuting (d := d),
      (hf.clean.D .N).eval_map i L (d := d)] with _ hD hm
    have e : (depthField.map M).act (f.D .X) = (f.D .N).map L := by
      funext b y
      change y.x • L (dx (f b) y) = L (Dir.N.D _ _)
      rw [D_N, map_smul]
    rw [e, hm, hD, D_N, map_smul, smul_sub]
    rfl

theorem dx_estimate (hx : Ev (p.x ≠ 0)) {f : Hy (Pair E)}
    (hf : Smooth f p) (i : Probe)
    (h : ∀ k : Probe, k.cost ≤ i.cost → k.eval d (f.D .X) p ◁ A) :
    dx (i.eval d f) p ◁ A :=
  (dx_comm hx hf (.id ℝ _) i (fun k hk => h k hk.le)).via (h i le_rfl)

/-- A readout of one probed field, up to a specified scale of errors. -/
structure Reads (i : Probe) (d : Hy ℝ) (p : Hy Pt) (A : Hy ℝ)
    (f : Hy (Pair E)) (x : Hy E) : Prop where
  clean : Clean f p
  err : i.eval d f p - x ◁ A

namespace Reads

variable {i : Probe} {f g : Hy (Pair E)} {x y : Hy E}

theorem add (hf : Reads i d p A f x) (hg : Reads i d p A g y) :
    Reads i d p A (f + g) (x + y) := by
  refine ⟨hf.clean.add hg.clean, (hf.err.add hg.err).congr ?_⟩
  filter_upwards [hf.clean.eval_add hg.clean i (d := d)] with _ he
  rw [he, add_sub_add_comm]

theorem add_small (hf : Reads i d p A f x)
    (hg : Clean g p) (h : i.eval d g p ◁ A) :
    Reads i d p A (f + g) x := by
  refine ⟨hf.clean.add hg, (hf.err.add h).congr ?_⟩
  filter_upwards [hf.clean.eval_add hg i (d := d)] with _ he
  rw [he, add_sub_right_comm]

theorem balance (hf : Reads i d p A f x) (hg : Reads i d p A g y)
    {s : Hy (Set Pt)} (hs : Ev (UniqueDiffOn ℝ s ∧ p ∈ s))
    (he : Ev (∀ b, EqOn (f b) (g b) s)) : x - y ◁ A :=
  (hf.err.symm.trans (.sub_of_eq (hf.clean.balance hg.clean i hs he))).trans hg.err

theorem adjust (hf : Reads i d p A f x) (h : x - y ◁ A) : Reads i d p A f y :=
  ⟨hf.clean, hf.err.trans h⟩

end Reads

end

/-! ## Per-probe fees -/

/-- Parameters of a local tame estimate. Besides point, difference
denominator and order, we specify a factor to charge for high orders,
meaning those strictly above (n+1)/2. -/
structure Lens where
  p : Hy Pt
  d : Hy ℝ
  n : ℕ
  peak : Hy ℝ
  high : 1 ≲ peak

namespace Lens

variable (l : Lens)

/-- The per-probe multiplier. -/
def fee (k : ℕ) : Hy ℝ := if 2*k ≤ l.n+1 then 1 else l.peak

theorem low {k : ℕ} (hk : 2*k ≤ l.n+1) : @l.fee k = (1 : Hy ℝ) := by
  funext
  rw [fee, ite_eq_left hk]

theorem one_fee (k : ℕ) : 1 ≲ l.fee k := by
  unfold fee; split
  · exact .rfl
  · exact l.high

theorem fee_peak (k : ℕ) : l.fee k ≲ l.peak := by
  unfold fee; split
  · exact l.high
  · exact .rfl

theorem without_fee (k : ℕ) : A ≲ A * l.fee k := by
  simpa only [mul_one] using (Bound.refl A).mul (l.one_fee k)

theorem low_fee {k : ℕ} (hk : 2*k ≤ l.n+1) : A * l.fee k ≲ A := by
  rw [l.low hk]; simp only [mul_one]; exact .rfl

theorem fee_mono {j k : ℕ} (h : j ≤ k) : l.fee j ≲ l.fee k := by
  by_cases hj : 2*j ≤ l.n+1
  · rw [l.low hj]; exact l.one_fee _
  · have hk : ¬ 2*k ≤ l.n+1 := by omega
    simp only [fee, ite_eq_right hj, ite_eq_right hk]
    exact .rfl

theorem fee_mul {j k m : ℕ} (h : j + k = m) (hm : m ≤ l.n+1) :
    l.fee j * l.fee k ≲ l.fee m := by
  by_cases hj : 2*j ≤ l.n+1
  · simp only [l.low hj, one_mul]; exact l.fee_mono (by omega)
  · simp only [l.low (k := k) (by omega), mul_one]; exact l.fee_mono (by omega)

theorem bill {C : Hy ℝ} {j k m : ℕ} (h : j + k = m) (hm : m ≤ l.n+1)
    (hab : A*B ≲ C) :
    (A * l.fee j) * (B * l.fee k) ≲ C * l.fee m :=
  (Bound.of_ev_eq (.of_forall (mul_mul_mul_comm ..))).trans
    (hab.mul (l.fee_mul h hm))

end Lens

/-! ## Tame estimates -/

/-- Bounds paying a fee on high orders only. -/
structure Tame (l : Lens) (A : Hy ℝ) (f : Hy (Pair E)) : Prop where
  clean : Clean f l.p
  get (i : Probe) : i.cost ≤ l.n → i.eval l.d f l.p ◁ A * l.fee i.cost

/-- For coefficients: bounds with an extra factor on positive orders. -/
structure Symbol (l : Lens) (A : Hy ℝ) (f : Hy (Pair E)) : Prop where
  tame : Tame l 1 f
  gain (i : Probe) : i.cost ≤ l.n → 0 < i.cost → i.eval l.d f l.p ◁ A * l.fee i.cost

variable {l : Lens} {f g : Hy (Pair E)}

namespace Tame

theorem val (hf : Tame l A f) (b : Bool) : f b l.p ◁ A :=
  (hf.get (.pt b) (by simp)).mono (l.low_fee (by simp))

theorem peak (hf : Tame l A f) (i : Probe) (hi : i.cost ≤ l.n) :
    i.eval l.d f l.p ◁ A * l.peak :=
  (hf.get i hi).mono (.mul .rfl (l.fee_peak _))

theorem flat (hf : Clean f l.p)
    (h : ∀ i : Probe, i.cost ≤ l.n → i.eval l.d f l.p ◁ A) :
    Tame l A f :=
  ⟨hf, fun i hi => (h i hi).mono (l.without_fee _)⟩

theorem depth : Tame l l.p.x depthField :=
  flat depth_clean fun i _ => .of_real (eval_depth i)

theorem mono (hf : Tame l A f) (h : A ≲ B) : Tame l B f :=
  ⟨hf.clean, fun i hi => (hf.get i hi).mono (h.mul .rfl)⟩

theorem add (hf : Tame l A f) (hg : Tame l A g) : Tame l A (f + g) :=
  ⟨hf.clean.add hg.clean, fun i hi =>
    ((hf.get i hi).add (hg.get i hi)).congr (hf.clean.eval_add hg.clean i)⟩

theorem prod {g : Hy (Pair F)} (hf : Tame l A f) (hg : Tame l A g) :
    Tame l A (f.prod g) :=
  ⟨hf.clean.prod hg.clean, fun i hi =>
    ((hf.get i hi).prod (hg.get i hi)).congr (hf.clean.eval_prod hg.clean i)⟩

theorem map (hf : Tame l A f) (L : E →L[ℝ] F) : Tame l A (f.map L) :=
  ⟨hf.clean.map L, fun i hi =>
    ((hf.get i hi).map L).congr (hf.clean.eval_map i L)⟩

theorem act {f : Hy (Pair (E →L[ℝ] F))} (hf : Tame l A f) (hg : Tame l B g) :
    Tame l (A*B) (f.act g) :=
  ⟨hf.clean.act hg.clean, fun i hi => act_estimate hf.clean hg.clean i fun j k he =>
    ((hf.get j (by omega)).act (hg.get k (by omega))).mono (l.bill he (by omega) .rfl)⟩

theorem act_one {f : Hy (Pair (E →L[ℝ] F))} (hf : Tame l 1 f) (hg : Tame l A g) :
    Tame l A (f.act g) :=
  (hf.act hg).mono (.of_ev_eq (.of_forall (one_mul _)))

theorem transfer (hf : Tame l A f) (hg : Clean g l.p)
    {s : Hy (Set Pt)} (hs : Ev (UniqueDiffOn ℝ s ∧ l.p ∈ s))
    (he : Ev (∀ b, EqOn (g b) (f b) s)) : Tame l A g :=
  ⟨hg, fun i hi => (hf.get i hi).congr (hg.balance hf.clean i hs he)⟩

end Tame

/-! ## Smooth composition -/

variable {e : E} {s : E → F}

theorem near_cd {n : ℕ} {x : Hy E} (hs : ContDiffAt ℝ ∞ s e)
    (hx : Near (𝓝 e) x) : Ev (ContDiffAt ℝ n s x) := by
  have h : ContDiffAt ℝ n s e := hs.of_le (WithTop.coe_le_coe.mpr le_top)
  exact hx.ev (h.eventually (by simp))

private theorem near_both {p : Hy Pt} {n : ℕ} (hs : ContDiffAt ℝ ∞ s e)
    (hx : ∀ b, Near (𝓝 e) (f b p)) : Ev (∀ b, ContDiffAt ℝ n s (f b p)) :=
  eventually_all.mpr fun b => near_cd hs (hx b)

theorem Clean.post {p : Hy Pt} (hf : Clean f p) (hs : ContDiffAt ℝ ∞ s e)
    (hx : ∀ b, Near (𝓝 e) (f b p)) : Clean (f.post s) p := by
  intro n
  filter_upwards [hf n, near_both (n := n) hs hx] with _ hf hs
  exact fun b => (hs b).comp _ (hf b)

private theorem chain {p : Hy Pt} {d : Hy ℝ} (hf : Clean f p)
    (hs : ContDiffAt ℝ ∞ s e) (hx : ∀ b, Near (𝓝 e) (f b p))
    (i : Probe) (a : Letter) :
    Ev ((i.inner a).eval d (f.post s) p =
      i.eval d ((f.post (fderiv ℝ s)).act (f.D a.dir)) p) := by
  filter_upwards [hf 1, near_both (n := 1) hs hx] with _ hf hs
  rw [Probe.eval_inner]
  refine i.eval_congr fun b => ?_
  filter_upwards [diff_near (hf b) (by rw [Nat.cast_one]),
    (hf b).continuousAt.eventually (diff_near (hs b) (by rw [Nat.cast_one]))]
    with _ hf hs
  exact a.dir.D_comp hs hf

private theorem pair_diff (hs : ContDiffAt ℝ ∞ s e) {x y : Hy E}
    (hx : Near (𝓝 e) x) (hy : Near (𝓝 e) y) {d : Hy ℝ}
    (h : d • (x - y) ◁ A) : d • (s x - s y) ◁ A :=
  (Costs.smul (abs_same d).2 (Costs.gap hs hx hy)).mono
    ((Bound.of_ev_eq (.of_forall (norm_smul ..).symm)).trans h)

@[elab_as_elim]
theorem Probe.cases_inner {motive : Probe → Prop}
    (nil : ∀ t, motive ⟨[], t⟩)
    (inner : ∀ (i : Probe) a, motive (i.inner a)) (i : Probe) : motive i :=
  i.inner_induction nil (fun i a _ => inner i a)

private theorem compose (hf : Tame l A f) (ha : A ≲ 1)
    (hs : ContDiffAt ℝ ∞ s e) (hx : ∀ b, Near (𝓝 e) (f b l.p))
    (i : Probe) (hi : i.cost ≤ l.n) :
    i.eval l.d (f.post s) l.p ◁ 1 * l.fee i.cost ∧
      (0 < i.cost → i.eval l.d (f.post s) l.p ◁ A * l.fee i.cost) := by
  induction i using (measure Probe.cost).wf.induction generalizing F with
  | h i ih =>
    cases i using Probe.cases_inner with
    | nil t =>
      cases t with
      | endpt b =>
        exact ⟨(Costs.of_near ((hx b).map_nhds hs.continuousAt)).mono (l.without_fee _),
          fun h => (Nat.lt_irrefl 0 h).elim⟩
      | diff =>
        have hp := pair_diff hs (hx false) (hx true) (hf.get ⟨[], .diff⟩ hi)
        exact ⟨hp.mono (ha.mul .rfl), fun _ => hp⟩
    | inner i a =>
      suffices (i.inner a).eval l.d (f.post s) l.p ◁ A * l.fee (i.inner a).cost from
        ⟨this.mono (ha.mul .rfl), fun _ => this⟩
      have hd : ContDiffAt ℝ ∞ (fderiv ℝ s) e := hs.fderiv_right (by simp)
      refine Costs.congr ?_ (chain hf.clean hs hx i a)
      refine act_estimate (hf.clean.post hd hx) (hf.clean.D a.dir) i fun j k he => ?_
      have hj : j.cost < (i.inner a).cost := by rw [Probe.cost_inner]; omega
      have hm : j.cost + (k.inner a).cost = (i.inner a).cost := by
        rw [Probe.cost_inner, Probe.cost_inner, ← add_assoc, he]
      exact ((ih j hj hd (by omega)).1.act (hf.get (k.inner a) (by omega))).mono
        (l.bill hm (by omega) (.of_ev_eq (.of_forall (one_mul _))))

/-- Smooth coefficient depending on a tame field. -/
theorem Tame.post (hf : Tame l A f) (ha : A ≲ 1)
    (hs : ContDiffAt ℝ ∞ s e) (hx : ∀ b, Near (𝓝 e) (f b l.p)) :
    Symbol l A (f.post s) :=
  ⟨⟨hf.clean.post hs hx, fun i hi => (compose hf ha hs hx i hi).1⟩,
    fun i hi => (compose hf ha hs hx i hi).2⟩

/-! ## Principal derivatives -/

theorem Tame.D_eval (hf : Tame l A f) (hs : Smooth f l.p)
    (hp : Ev l.p.Regular) {r : Dir} (hr : r.Principal)
    (i : Probe) (hi : i.cost < l.n) :
    r.D (i.eval l.d f) l.p ◁ A * l.fee (i.cost+1) := by
  refine hr.cost hp fun a => ?_
  have h := hf.get (i.outer a) (by rw [Probe.cost_outer]; exact hi)
  rw [Probe.cost_outer] at h
  exact h.congr ((hs.eval_outer i a).mono Eq.symm)

theorem Symbol.D (hf : Symbol l A f) (hp : Ev l.p.Regular) (hn : 1 ≤ l.n)
    {r : Dir} (hr : r.Principal) (b : Bool) :
    r.D (f b) l.p ◁ A := by
  refine hr.cost hp fun a => ?_
  have h := hf.gain ((Probe.pt b).inner a) hn Nat.zero_lt_one
  exact h.mono (l.low_fee (k := 1) (by omega))

namespace Symbol

variable {f : Hy (Pair (E →L[ℝ] F))} {i : Probe}

private theorem aux (hf : Symbol l A f) (hg : Clean g l.p)
    (hh : ∀ k : Probe, k.cost < l.n → k.eval l.d g l.p ◁ B * l.fee (k.cost+1))
    (hi : i.cost ≤ l.n)
    {x : Hy E} (hx : Ev (x = i.eval l.d g l.p)) :
    Reads i l.d l.p (A * B * l.peak) (f.act g) (f i.owner l.p x) := by
  refine ⟨hf.tame.clean.act hg,
    (comm_estimate hf.tame.clean hg i (d := l.d) ?_).congr
      (hx.mono fun h => by rw [h])⟩
  intro j k he hj
  exact ((hf.gain j (by omega) hj).act (hh k (by omega))).mono
    ((l.bill (m := i.cost+1) (by omega) (by omega) .rfl).trans (.mul .rfl (l.fee_peak _)))

theorem read (hf : Symbol l A f) (hg : Tame l B g)
    (hi : i.cost ≤ l.n) :
    Reads i l.d l.p (A * B * l.peak) (f.act g) (f i.owner l.p (i.eval l.d g l.p)) :=
  hf.aux hg.clean (fun k hk => (hg.get k hk.le).mono
    (.mul .rfl (l.fee_mono (Nat.le_succ _)))) hi (.of_forall rfl)

/-- Commuting a principal term up to top order. -/
theorem read_D (hf : Symbol l A f) (hg : Tame l B g) (hs : Smooth g l.p)
    (hp : Ev l.p.Regular) {r : Dir} (hr : r.Principal)
    (hi : i.cost ≤ l.n) :
    Reads i l.d l.p (A * B * l.peak) (f.act (g.D r)) (f i.owner l.p (r.D (i.eval l.d g) l.p)) :=
  hf.aux (hg.clean.D r)
    (fun k hk => (hg.D_eval hs hp hr k hk).congr (hs.eval_D k hr.comm))
    hi ((hs.eval_D i hr.comm).mono Eq.symm)

end Symbol

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Entropy
