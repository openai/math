module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Ram.Law
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveSolveAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveLawCalc
import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSolveSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.JOrder
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.BoxDensity
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemCongr
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveTurn

/-!
# Preparing and solving on the slab

The reference AP solution pulls back to an exact solution on
positive ramified depth; we also need an extension across zero.
Similarly for the corner solutions. We always use a folded
extension (absolute value in the depth change; the weight
retains its sign). For each perturbation we use the exact
corner solution near the initial face and fix the scri trace
everywhere. The residual identity implies that all the jets
needed for Goursat theory already vanish.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Ram

set_option autoImplicit false
noncomputable section

open SmoothBranching
open Set Filter
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-!
## Residual jets for folded fields

Pull the field along x ↦ |x|^(2N+1), scaling as in the signed
version. This gains two ways:

* can use the convergence hypothesis at the corner;
* residual jets vanish automatically on x = 0.

The second point uses regularity of the unramified field, **without
requiring bounds on it**. The proof takes the residual identity at
positive depth and approaches zero.
-/

section

open Function (uncurry)

@[expose] public def double (N : ℕ) (s : Pt → State) (p : Pt) :=
  scale (weight N p.w) (s (fold N p))

variable {s : Pt → State} {N : ℕ} {p : Pt}

public lemma double_eq (hw : 0 ≤ p.w) :
    double N s p = pull N s p := by rw [double, pull, fold_eq_ram _ hw]

lemma spin_double (h : IsEquiv s) : IsEquiv (double N s) := by
  intro p hp d hd
  change scale (weight N p.w) (s ((fold N p).turn d)) = _
  rw [h (fold N p) hp d hd]
  exact scale_turn ..

lemma dom_double {l : Pt → ℝ} (hw : 0 ≤ p.w) :
    (coeff N l p, double N s p) ∈ (law N).dom ↔
      (s (ram N p)).Good (ram N p).w (l (ram N p)) := by
  rw [double_eq hw, pull_dom]

lemma double_resid {l : Pt → ℝ} (hw : 0 < p.w)
    (hs : DifferentiableAt ℝ s (ram N p)) :
    (law N).resid (coeff N l) (double N s) p =
      weight N p.w • coScale (weight N p.w) (apRes 1 l s (ram N p)) := by
  exact (resid_congr ((continuousAt_fst.snd.eventually (lt_mem_nhds hw)).mono
    fun _ hx => double_eq hx.le)).trans (pull_resid N hs)

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Derivatives of the given order agree at a point if the
fields agree toward the open quadrant. -/
lemma jet_eq {z : Y × Pt} {f g : Y × Pt → State} {n : ℕ}
    (cf : ContDiffAt ℝ n f z) (cg : ContDiffAt ℝ n g z)
    (hw : 0 ≤ z.2.w)
    (eq : ∀ᶠ x in 𝓝 z, z.2.v < x.2.v → 0 < x.2.w → f x = g x) :
    iteratedFDeriv ℝ n f z = iteratedFDeriv ℝ n g z := by
  let U : Set (Y × Pt) := univ ×ˢ ((Ioi z.2.v ×ˢ Ioi 0) ×ˢ univ)
  have op : IsOpen U := isOpen_univ.prod ((isOpen_Ioi.prod isOpen_Ioi).prod isOpen_univ)
  have fr : ∃ᶠ x in 𝓝 z, x ∈ U := by
    rw [← mem_closure_iff_frequently]
    simp only [U, closure_prod_eq, closure_univ, closure_Ioi]
    exact ⟨trivial, ⟨self_mem_Ici, hw⟩, trivial⟩
  refine (eqJet_frequently cf cg ((fr.and_eventually eq.eventually_nhds).mono
    fun _ h => ?_)).eq _ le_rfl
  filter_upwards [op.mem_nhds h.1, h.2] with x hx e using e hx.2.1.1 hx.2.1.2

lemma flat_weight {z : Y × Pt} {r : Y × Pt → State} {j : ℕ}
    (hw : z.2.w = 0) (c : ContDiffAt ℝ j r z) (hj : j < N) :
    iteratedFDeriv ℝ j (fun x => weight N x.2.w • r x) z = 0 := by
  have h : JOrder N (fun x => x.2.w ^ N) z := by
    simpa only [mul_one] using
      (JOrder.of_val (f := fun x : Y × Pt => x.2.w)
        contDiffAt_snd.fst.snd hw).pow N
  have g : JOrder N (fun x => weight N x.2.w) z := by
    simpa only [zero_add] using! (JOrder.of_cd
      (f := fun _ => Real.sqrt (denom N)) contDiffAt_const).mul h
  have jet : EqJet j (fun x => weight N x.2.w) (fun _ => 0) z :=
    ⟨g.cd_nat j, contDiffAt_const, fun _ hi => by
      rw [iteratedFDeriv_fun_zero, g.jet (hi.trans_lt hj)]; rfl⟩
  rw [(jet.smul (.refl c)).eq _ le_rfl]
  simp only [zero_smul, iteratedFDeriv_fun_zero]; rfl

/-- Vanishing of residual jets on both faces.

* On scri this only needs regularity and nondegeneracy:
  on the positive side of x = 0, the residual has a weight
  factor with many vanishing derivatives. Take limits.
* At positive depth we ask for an actual solution just inside. -/
lemma fold_jet {z : Y × Pt} {s : Y → Pt → State} {l : Pt → ℝ} {j : ℕ}
    (large : j < N) (hw : 0 ≤ z.2.w)
    (cs : ContDiffAt ℝ (j + 1) (uncurry s) (z.1, ram N z.2))
    (cl : ContDiffAt ℝ j l (ram N z.2))
    (good : (s z.1 (ram N z.2)).Good (ram N z.2).w (l (ram N z.2)))
    (solve : 0 < z.2.w → ∀ᶠ x in 𝓝 (z.1, ram N z.2),
      z.2.v < x.2.v → FullAt 1 l (s x.1) x.2) :
    iteratedFDeriv ℝ j (fun x =>
      (law N).resid (coeff N l) (double N (s x.1)) x.2) z = 0 := by
  let r (x : Y × Pt) := (x.1, ram N x.2)
  let f (x : Y × Pt) := (law N).resid (coeff N l) (double N (s x.1)) x.2
  let g (x : Y × Pt) := coScale (weight N x.2.w) (apRes 1 l (s x.1) (ram N x.2))
  have cr : ContDiffAt ℝ j r z :=
    contDiffAt_fst.prodMk ((cd_ram N).contDiffAt.comp _ contDiffAt_snd)
  have cf : ContDiffAt ℝ j f z := by
    have cb : ContDiffAt ℝ (j + 1) (uncurry s) (z.1, fold N z.2) := by rwa [fold_eq_ram _ hw]
    have c : ContDiff ℝ (j + 1) (fold N) := by
      simpa only [Nat.cast_succ] using cd_fold N large
    exact (sound N).cd_joint_resid (a₀ := fun _ => coeff N l)
      (u₀ := fun y => double N (s y))
      (contDiffAt_snd.fst.snd.prodMk (cl.comp z cr.snd))
      ((cd_scale.contDiffAt.comp _ ((cd_weight N).contDiffAt.comp _
        contDiffAt_snd.fst.snd)).clm_apply (cb.comp z
          (contDiffAt_fst.prodMk (c.contDiffAt.comp _ contDiffAt_snd))))
      le_rfl (WithTop.coe_le_coe.mpr le_top) ((dom_double hw).mpr good)
  have d : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ (s x.1) (ram N x.2) := by
    filter_upwards [cr.continuousAt.eventually (cs.eventually (by simp))] with x cx
    exact (cx.comp (ram N x.2) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by simp)
  rcases hw.eq_or_lt with h | h
  · have w := (cd_weight N (n := j)).contDiffAt.comp z contDiffAt_snd.fst.snd
    have e : ContDiffAt ℝ j (fun y : Y × Pt => apRes 1 l (s y.1) y.2) (r z) := by
      unfold apRes
      exact apLaw_sound.cd_joint_resid (a₀ := fun _ => apParam 1 l)
        (contDiffAt_const.prodMk (contDiffAt_snd.fst.snd.prodMk
          (cl.comp (r z) (f := Prod.snd) contDiffAt_snd)))
        cs le_rfl (WithTop.coe_le_coe.mpr le_top) good
    have cg : ContDiffAt ℝ j g z :=
      (cd_coScale.contDiffAt.comp z w).clm_apply (e.fun_comp z cr)
    exact (jet_eq cf (w.smul cg) hw
      (d.mono fun _ dx _ hp => double_resid hp dx)).trans
        (flat_weight h.symm cg large)
  · refine (jet_eq cf (g := fun _ => 0) contDiffAt_const hw ?_).trans ?_
    · filter_upwards [cr.continuousAt.eventually (solve h), d] with x e dx hv hw
      exact (double_resid hw dx).trans (by
        rw [((e hv).reduced dx).res, map_zero, smul_zero])
    · simp only [iteratedFDeriv_fun_zero]; rfl

end

/-!
## Preparation at both faces

Patch the bottom discrepancies to the corner discrepancies
with a v-cutoff and add back the reference solution; then fold.
Corner and scri data are both reproduced with the requisite scaling.
All jets of the ramified residual to the relevant order vanish
on the incoming faces.
-/

namespace Stage

open Function (uncurry)
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable (T : Stage Y)

section
open SmoothBranching.Extensions

def shift (p : Pt) := (p.v - T.a) / T.δ

lemma cd_shift {n : ℕ∞ω} : ContDiff ℝ n T.shift :=
  (contDiff_fst.fst.sub contDiff_const).div_const T.δ

/-- Unramified preparant for deck D. -/
def patch (D : Deck Y) (y : Y) (p : Pt) :=
  mix (T.shift p)
    (T.s y p + (D.corner p - T.R.corner p))
    (T.s y p + (D.bot y p - T.R.bot y p))

lemma patch_ref : T.patch T.R = T.s := by
  funext y p; simp [patch, mix.same]

public abbrev Valid (D : Deck Y) := Sound T.n T.U T.B T.δ T.l D

variable {T} {D : Deck Y} (hd : T.Valid D) {y : Y} {p : Pt}

lemma equiv_add_sub {a b c : Pt → State} (h : IsEquiv a)
    (i : IsEquiv b) (j : IsEquiv c) :
    IsEquiv (fun p => a p + (b p - c p)) := by
  intro p hp d hd
  dsimp only
  rw [h _ hp _ hd, i _ hp _ hd, j _ hp _ hd]
  exact ((map_add (State.turnL d) (a p) (b p - c p)).trans
    (congrArg (_ + ·) (map_sub (State.turnL d) _ _))).symm

lemma small_corner (hp : p ∈ T.bulk.base) (h : T.shift p ≤ 1) :
    p ∈ T.square.base :=
  ⟨⟨⟨hp.1.1.1, sub_le_iff_le_add'.mp ((div_le_one T.pos).mp h)⟩,
    ⟨hp.2.ge, hp.2.le.trans T.pos.le⟩, hp.1.2.2⟩, hp.2⟩

lemma patch_low (D : Deck Y) (hy : y ∈ T.U) (hp : p ∈ T.square.set)
    (h : T.shift p ≤ 1 / 2) :
    T.patch D y p = D.corner p := by
  rw [patch, mix.low h, T.agree y hy hp, add_sub_cancel]

lemma patch_axis (D : Deck Y) (hy : y ∈ T.U) (hp : p ∈ T.square.axis) :
    T.patch D y p = D.corner p :=
  patch_low D hy hp.1 (by simp [shift, show p.v = T.a from hp.2])

include hd

lemma patch_equiv (hy : y ∈ T.U) : IsEquiv (T.patch D y) :=
  mix.spin (fun _ _ _ _ => rfl)
    (equiv_add_sub (T.base.sol y hy).equiv
      (hd.corner y hy).equiv (T.base.ref.corner y hy).equiv)
    (equiv_add_sub (T.base.sol y hy).equiv (hd.equiv y hy) (T.base.ref.equiv y hy))

lemma patch_bot (hy : y ∈ T.U) (hp : p ∈ T.bulk.base) :
    T.patch D y p = D.bot y p := by
  have b : T.s y p = T.R.bot y p := ((T.base.sol y hy).onSet p hp.1).bot hp.2
  apply mix.eq
  · intro h
    have c := small_corner hp h
    rw [T.agree y hy c.1, add_sub_cancel]
    exact ((hd.corner y hy).onSet p c.1).bot c.2
  · intro _; rw [b, add_sub_cancel]

lemma patch_cd (hy : y ∈ T.U) (hp : p ∈ T.bulk.set)
    (corner : T.shift p ≤ 1 → p ∈ T.square.set)
    (bot : 1 / 2 ≤ T.shift p → p ∈ T.bulk.base) :
    ContDiffAt ℝ T.n (uncurry (T.patch D)) (y, p) := by
  have cs := T.base.cd (y, p) ⟨hy, hp⟩
  refine mix.cd (n := T.n) (T.cd_shift.contDiffAt.comp (y, p) contDiffAt_snd)
    (a := fun z => T.s z.1 z.2 + (D.corner z.2 - T.R.corner z.2))
    (b := fun z => T.s z.1 z.2 + (D.bot z.1 z.2 - T.R.bot z.1 z.2)) ?_ ?_
  · intro h
    have c := corner h
    exact cs.add ((((hd.corner y hy).cd _ c).sub ((T.base.ref.corner y hy).cd _ c)).comp
      (y, p) contDiffAt_snd)
  · exact fun h => cs.add ((hd.cd _ ⟨hy, bot h⟩).sub (T.base.ref.cd _ ⟨hy, bot h⟩))

/-- In unramified coordinates the patch provides an actual
solution just inside the axis. -/
lemma patch_interior (hy : y ∈ T.U) (hv : p.v = T.a)
    (hw : 0 < p.w) (lt : p.w < T.δ) (hu : p.u ≠ 0) :
    ∀ᶠ x in 𝓝 (y, p), p.v < x.2.v → FullAt 1 T.l (T.patch D x.1) x.2 := by
  have sv : T.shift p < 1 / 2 := by simp [shift, hv]
  have near : ∀ᶠ q in 𝓝 p, p.v < q.v → q ∈ T.square.set ∧ T.shift q ≤ 1 / 2 := by
    filter_upwards [continuousAt_fst.fst.eventually (gt_mem_nhds
      (hv.trans_lt (lt_add_of_pos_right _ T.pos))),
      continuousAt_fst.snd.eventually (Icc_mem_nhds hw lt),
      continuousAt_snd.eventually_ne hu,
      (T.cd_shift (n := 0)).continuous.continuousAt.eventually (gt_mem_nhds sv)]
      with q b d u s v using ⟨⟨⟨hv.ge.trans v.le, b.le⟩, d, u⟩, s.le⟩
  filter_upwards [continuousAt_snd.eventually near.eventually_nhds,
    continuousAt_fst.eventually (T.base.opened.mem_nhds hy)]
    with x hx hy v
  refine ((hd.corner _ hy).onSet _ (hx.self_of_nhds v).1).full.congr ?_ EventuallyEq.rfl
  filter_upwards [hx, continuousAt_fst.fst.eventually (lt_mem_nhds v)]
    with q h v using (patch_low D hy (h v).1 (h v).2).symm

omit hd

/-- An open set around the ramified scri segment, with room
in the reference domain on its quadrant part. -/
def Zone (T : Stage Y) (p : Pt) : Prop :=
  p.v < T.b + T.δ ∧ depth T.N p.w < T.δ

lemma near_zone (hp : p ∈ T.line.set) : ∀ᶠ q in 𝓝 p, Zone T q := by
  have c := ((depth T.N).continuous.continuousAt.comp (continuousAt_fst (p := p)).snd)
  exact (continuousAt_fst.fst.eventually (gt_mem_nhds
    (hp.1.2.trans_lt (lt_add_of_pos_right _ T.pos)))).and (c.eventually (gt_mem_nhds
      (show depth T.N p.w < T.δ by rw [T.zero hp, depth_zero]; exact T.pos)))

lemma in_bulk (hq : p ∈ T.line.quadrant) (hz : Zone T p) :
    ram T.N p ∈ T.bulk.set := by
  have hv : p.v ∈ Icc T.a (T.b + T.δ) := ⟨hq.1, hz.1.le⟩
  exact ⟨hv, ⟨(depth_zero T.N).ge.trans ((depth T.N).monotone hq.2.1),
    hz.2.le.trans ((T.room _ hv).le.trans (le_add_of_nonneg_right T.pos.le))⟩, hq.2.2⟩

include hd in
lemma patch_flat (hy : y ∈ T.U) (hz : Zone T p)
    (hp : p ∈ T.line.front ∪ T.line.bottom)
    {j : ℕ} (hj : j < T.n) :
    iteratedFDeriv ℝ j (fun x : Y × Pt =>
      (law T.N).resid (coeff T.N T.l) (double T.N (T.patch D x.1)) x.2) (y, p) = 0 := by
  have q : p ∈ T.line.quadrant := hp.elim (·.1) (·.1)
  have bulk := in_bulk q hz
  have cl := (T.base.lapse _ bulk).1.of_le (Nat.cast_le.mpr hj.le)
  have le : (j : ℕ∞ω) + 1 ≤ T.n := by exact_mod_cast Nat.succ_le_iff.mpr hj
  have lt := hj.trans_le T.large
  rcases (show 0 ≤ p.w from q.2.1).eq_or_lt with w | w
  · have b : ram T.N p ∈ T.bulk.base :=
      ⟨bulk, show depth T.N p.w = 0 by rw [← w, depth_zero]⟩
    have c := patch_cd hd hy bulk (fun h => (small_corner b h).1) (fun _ => b)
    refine fold_jet lt w.le (c.of_le le) cl
      (by rw [patch_bot hd hy b]; exact (hd.scri y hy _ b).good)
      (fun wp => ((ne_of_gt wp) w.symm).elim)
  · have v : p.v = T.a := hp.elim (·.2) (fun h => (w.ne' h.2).elim)
    have d : 0 < (ram T.N p).w :=
      (depth_zero T.N).symm.trans_lt ((depth T.N).strictMono w)
    have b : ram T.N p ∈ T.square.axis :=
      ⟨⟨⟨v.ge, v.le.trans (le_add_of_nonneg_right T.pos.le)⟩, ⟨d.le, hz.2.le⟩, q.2.2⟩, v⟩
    have h : T.shift (ram T.N p) < 1 / 2 := by simp [shift, show (ram T.N p).v = T.a from v]
    have c := patch_cd hd hy bulk (fun _ => b.1) (fun g => (h.not_ge g).elim)
    refine fold_jet lt w.le (c.of_le le) cl
      ?_ (fun _ => patch_interior hd hy v d hz.2 q.2.2)
    rw [patch_axis D hy b]; exact ((hd.corner y hy).onSet _ b.1).full.good

lemma ref_exact (hy : y ∈ T.U) (hz : Zone T p)
    (q : p ∈ T.line.quadrant) :
    (law T.N).resid (coeff T.N T.l) (double T.N (T.s y)) p = 0 := by
  rcases (show 0 ≤ p.w from q.2.1).eq_or_lt with w | w
  · have h := patch_flat T.base.ref hy hz (.inr ⟨q, w.symm⟩)
      ((by decide : 0 < 2).trans_le T.two)
    rw [patch_ref, ← norm_eq_zero, norm_iteratedFDeriv_zero, norm_eq_zero] at h
    exact h
  · have sol := T.base.sol y hy
    have b := in_bulk q hz
    have n : 1 ≤ (T.n : ℕ∞ω) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) T.two
    have d := ((sol.cd _ b).of_le n).differentiableAt one_ne_zero
    have red : ReducedAt 1 T.l (T.s y) (ram T.N p) := (sol.onSet _ b).full.reduced d
    rw [double_resid w d, red.res, map_zero, smul_zero]

variable (T)

/-! ### Convergence -/

-- Add the discrepancy of data to a possibly different
-- background s. Introduces no error as the discrepancy vanishes.

lemma offset {n : ℕ} {z : Y × Pt}
    {f : ℕ → Y × Pt → State} {s g : Y × Pt → State}
    (hs : ContDiffAt ℝ n s z) (t : TendsCAt n atTop f g z) :
    TendsCAt n atTop (fun i x => s x + (f i x - g x)) s z := by
  simpa only [sub_self, add_zero] using hs.tendsCAt.add (t.sub t.contDiffAt.tendsCAt)

lemma conv_folded :
    StrongNear T.n atTop
      (fun i z => T.patch (T.D i) z.1 (fold T.N z.2))
      (fun z => T.s z.1 (fold T.N z.2))
      (T.K ×ˢ T.line.set) := by
  intro z hz
  let f (x : Y × Pt) := (x.1, fold T.N x.2)
  have fix : f z = z := Prod.ext rfl (fold_fixed _ (T.zero hz.2))
  have cf : ContDiff ℝ T.n f :=
    contDiff_fst.prodMk (T.cd_fold.comp contDiff_snd)
  have sb : f z ∈ T.U ×ˢ T.bulk.set := by
    rw [fix]
    exact ⟨T.base.subset hz.1, T.line_bulk hz.2⟩
  have cs := ((T.base.cd _ sb).fun_comp z cf.contDiffAt).eventually (by simp)
  have b : (f z).2 ∈ T.bulk.base := ⟨sb.2, by rw [fix]; exact T.zero hz.2⟩
  unfold patch
  refine mix.strong_same (n := T.n)
    (.of_forall fun _ => T.cd_shift.contDiffAt.fun_comp _ cf.contDiffAt.snd) ?_ ?_
  · intro h
    have sq := small_corner b h
    rw [fix] at sq
    filter_upwards [cs, T.folded z ⟨hz.1, sq⟩] with x cx tx
    exact offset cx tx
  · intro _
    have t := T.base.bottom (f z) (by rw [fix]; exact ⟨hz.1, T.line_base hz.2⟩)
    filter_upwards [cs, (cf.continuous.tendsto z).eventually t] with x cx tx
    exact offset cx (cf.contDiffAt.tendsCAt.andThen tx)

/-! ### Boundary sign and prepared-problem input -/

lemma incoming (hy : y ∈ T.U) (hz : Zone T p) (u : State) :
    (law T.N).Incoming T.line p (coeff T.N T.l p, u) where
  front h := boundary_v _ _ _ _
    (((T.base.sol y hy).onSet _ (in_bulk h.1 hz)).full.good.1)
  bottom h := by
    rw [show deriv T.line.bot p.v = 0 from deriv_const _ _, coeff,
      show p.w = 0 from h.2]
    exact boundary_scri _ _ _

lemma timely (hy : y ∈ T.K) (hp : p ∈ T.line.set) :
    (law T.N).Timely (-1) (coeff T.N T.l p, double T.N (T.s y) p) := by
  have g : (T.s y p).Good p.w (T.l p) :=
    ((T.base.sol y (T.base.subset hy)).onSet _ (T.line_bulk hp)).full.good
  rw [coeff, double, ram_fixed _ (T.zero hp), fold_fixed _ (T.zero hp), T.zero hp]
  apply timely_zero _ _ _ neg_one_lt_zero
  rw [(scale_frame _ _).good, depth_zero, ← T.zero hp]
  exact g

public abbrev model (y : Y) := double T.N (T.s y)

lemma prepared (descent : apLaw.Descends State.turnL (apParam 1 T.l)) {k : ℕ} (hk : k < T.n) :
    (law T.N).Prepared State.turnL T.line T.K k False atTop
      (fun _ => coeff T.N T.l) T.model (fun _ _ => 0)
      (fun _ _ => coeff T.N T.l) (fun i y => double T.N (T.patch (T.D i) y))
      (fun _ _ _ => 0) where
  timely := ⟨-1, fun _ hz => timely T hz.1 hz.2⟩
  conv_g _ _ := .of_forall fun _ => contDiffAt_const.tendsCAt
  smooth := False.elim
  conv_a z hz := by
    have c : ContDiffAt ℝ T.n T.l (ram T.N z.2) := by
      rw [ram_fixed _ (T.zero hz.2)]
      exact (T.base.lapse _ (T.line_bulk hz.2)).1
    have cz : ContDiffAt ℝ T.n (fun x => coeff T.N T.l x.2) z :=
      contDiffAt_snd.fst.snd.prodMk
        (c.fun_comp z ((cd_ram T.N).contDiffAt.fun_comp z contDiffAt_snd))
    exact (cz.eventually (by simp)).mono fun _ cx => (cx.of_le (Nat.cast_le.mpr hk)).tendsCAt
  conv_h z hz := by
    have w : ContDiff ℝ T.n (fun z : Y × Pt => scale (weight T.N z.2.w)) :=
      cd_scale.comp ((cd_weight T.N).comp contDiff_snd.fst.snd)
    exact (T.conv_folded z hz).mono fun _ h =>
      (w.contDiffAt.tendsCAt.clm_apply h).of_le (Nat.cast_le.mpr hk)
  spin := by
    filter_upwards [tendsto_fst.eventually T.base.perturb, tendsto_snd.eventually T.nearU]
      with z hd hy
    exact ⟨descends _ T.base.inv descent, spin_double (patch_equiv hd hy),
      fun _ _ d _ => (map_zero (State.turnL d)).symm⟩
  exact₀ z hz := by
    filter_upwards [continuousAt_snd.eventually (near_zone hz.2),
      continuousAt_fst.eventually (T.near_U hz.1)] with x hx hy hp
    exact ref_exact hy hx hp
  incoming z hz := by
    filter_upwards [tendsto_snd.eventually (continuousAt_snd.eventually (near_zone hz.2))]
      with x hx
    exact incoming T (T.base.subset hz.1) hx _
  prepared z hz := by
    filter_upwards [tendsto_fst.eventually T.base.perturb,
      tendsto_snd.eventually ((continuousAt_snd.eventually (near_zone hz.2)).and
        (continuousAt_fst.eventually (T.near_U hz.1)))]
      with x hd hx hp j hj
    simp only [sub_zero]
    exact patch_flat hd hx.2 hx.1 hp ((or_false _).mp hj |>.trans_lt hk)

end

/-!
## Solving the ramified system on a thin slab
-/

@[expose] public section

/-- Constant-width physical slab, on which we first have a
solution upstairs (with the new radial coordinate). -/
abbrev slab (h : ℝ) : Box := ⟨T.a, T.b + h, 0, fun _ => h⟩

/-- Same region upstairs. -/
def sheet (h : ℝ) : Set Pt := ram T.N ⁻¹' (T.slab h).set

abbrev Band (h : ℝ) : Prop := h ∈ Ioo 0 T.δ

variable {T} {h : ℝ} {p : Pt}

lemma Band.good (hh : T.Band h) : (T.slab h).Good where
  time := T.good.time.trans (lt_add_of_pos_right _ hh.1)
  depth _ _ := hh.1
  cd_bot _ _ := .of_forall fun _ => contDiffAt_const
  cd_top _ _ := .of_forall fun _ => contDiffAt_const

lemma Band.sub (hh : T.Band h) : (T.slab h).set ⊆ T.bulk.set := by
  intro p hp
  have hv : p.v ∈ Icc T.a (T.b + T.δ) :=
    Icc_subset_Icc le_rfl (add_le_add (le_refl T.b) hh.2.le) hp.1
  exact ⟨hv, Icc_subset_Icc le_rfl ((hh.2.trans (T.room _ hv)).le.trans
    (le_add_of_nonneg_right T.pos.le)) hp.2.1, hp.2.2⟩

lemma Band.axis (hh : T.Band h) : (T.slab h).axis ⊆ T.square.axis :=
  fun _ hp => ⟨⟨⟨hp.1.1.1, hp.2.le.trans (le_add_of_nonneg_right T.pos.le)⟩,
    Icc_subset_Icc le_rfl hh.2.le hp.1.2.1, hp.1.2.2⟩, hp.2⟩

lemma back_mem (hp : p ∈ (T.slab h).set) : back T.N p ∈ T.sheet h := by
  change ram T.N (back T.N p) ∈ (T.slab h).set
  rwa [ram_back]

private lemma sheet_nonneg (hp : p ∈ T.sheet h) : 0 ≤ p.w :=
  (depth T.N).le_iff_le.mp ((depth_zero T.N).le.trans hp.2.1.1)

variable (T)

private lemma sheet_small {r : ℝ} (hr : 0 < r) :
    ∃ h, T.Band h ∧ T.sheet h ⊆ (T.line.fatten r).set := by
  obtain ⟨h, h₀, hδ, h₁, h₂⟩ := (eventually_mem_nhdsWithin.and
    ((small_lt T.pos).and ((small_lt hr).and
      (small_lt ((depth_zero T.N).symm.trans_lt ((depth T.N).strictMono hr)))))).exists
  refine ⟨h, ⟨h₀, hδ⟩, ?_⟩
  intro p hp
  have v := hp.1
  have w := (depth T.N).le_iff_le.mp (hp.2.1.2.trans h₂.le)
  exact ⟨Icc_subset_Icc (sub_le_self T.a hr.le) (add_le_add (le_refl T.b) h₁.le) v,
    ⟨(sub_le_self 0 hr.le).trans (sheet_nonneg hp), w.trans (zero_add r).ge⟩, hp.2.2⟩

/-- Ramified solution and agreement on both faces, including
joint regularity at parameter y. -/
structure OnSheet (k : ℕ) (h : ℝ) (D : Deck Y) (r : Y → Pt → State) (y : Y) : Prop where
  spin : IsEquiv (r y)
  cd : ∀ p ∈ T.sheet h, ContDiffAt ℝ k (uncurry r) (y, p)
  dom : ∀ p ∈ T.sheet h, (coeff T.N T.l p, r y p) ∈ (law T.N).dom
  res : ∀ p ∈ T.sheet h, (law T.N).resid (coeff T.N T.l) (r y) p = 0
  axis : ∀ p ∈ T.sheet h, p.v = T.a → r y p = pull T.N D.corner p
  bot : ∀ p ∈ T.sheet h, p.w = 0 → r y p = pull T.N (D.bot y) p

/-- Ramified slabs of uniform thickness and strong convergence
to the folded pullback of the reference solution. -/
structure Cover (k : ℕ) (h : ℝ) (r : ℕ → Y → Pt → State) : Prop where
  band : T.Band h
  valid : ∀ᶠ z in atTop ×ˢ 𝓝ˢ T.K, T.OnSheet k h (T.D z.1) (r z.1) z.2
  strong : StrongNear k atTop (fun i => uncurry (r i)) (uncurry T.model) (T.K ×ˢ T.sheet h)

lemma exists_cover [SolveAPI] [FiniteDimensional ℝ Y] {k : ℕ} (hk : k + 40 < T.n) :
    ∃ h r, T.Cover k h r := by
  obtain ⟨r, strong, ε, pos, sol⟩ := SolveAPI.goursat (sound T.N) State.spinAction
    T.tidy T.base.compact (T.prepared (apLaw_descends 1 T.base.inv) hk)
  have rf : ∀ᶠ z in atTop ×ˢ 𝓝ˢ T.K, RadialSpin (r z.1 z.2) :=
    sol.mono fun _ hz => IsEquiv.radialSpin hz.1
  have rg : ∀ᶠ y in 𝓝ˢ T.K, RadialSpin (T.model y) :=
    Eventually.mono T.nearU fun y hy => (spin_double (T.base.sol y hy).equiv).radialSpin
  obtain ⟨d, hd, lt, cd, s⟩ := (eventually_mem_nhdsWithin.and ((small_lt pos).and
    ((strong.fatten_cd T.base.compact T.tidy rf).and
      (strong.fatten_margin T.base.compact T.tidy rf rg)))).exists
  obtain ⟨h, hh, sub⟩ := T.sheet_small hd
  refine ⟨h, r, hh, ?_, fun x hx => s x ⟨hx.1, sub hx.2⟩⟩
  filter_upwards [cd, sol, tendsto_snd.eventually T.nearU, tendsto_fst.eventually T.base.perturb]
    with z c hz hu valid
  have H p (hp : p ∈ T.sheet h) := (hz.2 p (T.line.fatten_mono lt.le (sub hp))).2.2
  refine ⟨hz.1, fun p hp => c p (sub hp), fun p hp => (H p hp).1,
    fun p hp => (H p hp).2.1 ⟨hp.1.1, sheet_nonneg hp, hp.2.2⟩, ?_, ?_⟩
  · intro p hp hv
    rw [(H p hp).2.2 (.inl hv.le), double_eq (sheet_nonneg hp),
      pull, patch_axis _ hu (hh.axis ⟨hp, hv⟩)]
    rfl
  · intro p hp hw
    have w : (ram T.N p).w = 0 := by rw [ram_fixed _ hw, hw]
    rw [(H p hp).2.2 (.inr hw.le), double_eq (sheet_nonneg hp),
      pull, patch_bot valid hu ⟨hh.sub hp, w⟩]
    rfl

end
end Stage

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Ram
