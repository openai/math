module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Chorus.ParaBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcXSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.CuspAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Displacement
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.MessageReg
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Quiet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PullFacts

/-!
# Local suppression for cusp para residuals

Second implementation file for ParaAPI.
For deep schedules, first treat the local differential wave operator
`op` (not yet para). Get suppression through moderately high
derivatives. This applies local cancellation (`sym_quiet`) in
aligned coordinates.

Much of this file concerns the change between lab and aligned
coordinates, if in lab case: covariance, quantitative bounds,
bringing coefficients into aligned coordinates. We use that
chart changes preserve time (even definitionally), so hypotheses
depending only on time are available in either chart.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Chorus

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open scoped Price

open Set Filter Topology Cyl Wedge ER Torus Gauge Wave

variable {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
  {c : Config} {lab : Bool}
  {G : Gauge} {k : ℕ∞} {M : Mask ι} {s : ℝ}
  {p : ℋ P} {cap : ℋ (ι → ℝ)} {t : ℋ ℝ} {a : ℋ ℝ}

/-! ## Time-space reassociation -/

section

variable [Fintype ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : ℋ (X 3)}

/-- Pull the time variable into the parameters. -/
lemma pitch {f : ℋ (P × X 4 → E)}
    (h : G.Sym k f (p, X.cons t x) (Sum.elim cap 1) a M.left) :
    G.Sym k (fun q => f (q.1.1, X.cons q.1.2 q.2))
      ((p, t), x) (Sum.elim (Sum.elim cap 1) 1) a M.left.left := by
  rw [Mask.via_left]
  exact h.comp_mask (f := fun q : (P × ℝ) × X 3 => (q.1.1, X.cons q.1.2 q.2))
    ((Fits.fst_proj.comp Fits.fst_proj).prodMk
      (.xcons (Fits.snd_proj.comp Fits.fst_proj) Fits.snd_proj))
    (Tied.fst_fst.prodMk Tied.untagged)

lemma unpitch {f : ℋ ((P × ℝ) × X 3 → E)} {z : ℋ (X 4)}
    (h : G.Sym k f ((p, z 0), X.tail z) (Sum.elim (Sum.elim cap 1) 1) a M.left.left) :
    G.Sym k (fun q => f ((q.1, q.2 0), X.tail q.2)) (p, z) (Sum.elim cap 1) a M.left := by
  rw [Mask.via_left] at h
  exact h.comp_mask (f := fun q : P × X 4 => ((q.1, q.2 0), X.tail q.2))
    ((Fits.fst_proj.prodMk (Fits.snd_proj.coord 0)).prodMk Fits.snd_proj.xtail)
    ((Tied.fst.prodMk Tied.untagged).prodMk Tied.untagged)

end

/-! ## Symbol estimates for the chart change algebra -/

private lemma sym_mul {f g : ℋ (P → ℝ)}
    (hf : G.Sym k f p cap 1 M) (hg : G.Sym k g p cap 1 M) :
    G.Sym k (fun q => f q * g q) p cap 1 M := by simpa only [mul_one] using hf.mul hg

/-- Inverting a 2-jet: abstractly, even the inverse Jacobian is
a symbol by hypothesis. Applied with Jacobian of the actual inverse. -/
lemma sym_invert {f : ℋ (P → Change)}
    (hf : G.Sym k f p cap 1 M) (hi : G.Sym k (fun q => (f q).1.inv) p cap 1 M) :
    G.Sym k (fun q => (f q).invert) p cap 1 M := by
  have hh l : G.Sym k (fun q => (f q).hess l) p cap 1 M :=
    .pi fun i => (hf.snd.apply i).apply l
  unfold Change.invert
  refine hi.prodMk (.pi fun i => .pi fun n => .pi fun j =>
    .neg (.sum _ fun l _ => sym_mul ((hi.apply n).apply l) ?_))
  simpa only [mul_one] using (((hh l).pull hi).apply i).apply j

lemma sym_ell {f : ℋ (P → WP)} (hf : G.Sym k f p cap 1 M) :
    G.Sym k (fun q => (f q).ell) p cap 1 M := by
  apply Sym.pi
  exact Fin.cases
    (.pi (Fin.cases (.const Dom.refl) fun j => (hf.snd.apply j).neg))
    (fun i => .pi (Fin.cases (hf.snd.apply i).neg fun j => ((hf.fst.apply i).apply j).neg))

/-- Wave coefficients transformed using an inverse 2-jet. -/
lemma sym_pull {f : ℋ (P → Coeff IdS)} {g : ℋ (P → Change)}
    (hf : G.Sym k f p cap 1 M) (hg : G.Sym k g p cap 1 M) :
    G.Sym k (fun q => (f q).pull (g q)) p cap 1 M := by
  have he := sym_ell hf.fst
  have hm := he.pull hg.fst.tp
  simp only [mul_one] at hm
  refine Sym.prodMk (.prodMk (.pi fun i => .pi fun j => ((hm.apply i.succ).apply j.succ).neg)
    (.pi fun i => ((hm.apply 0).apply i.succ).neg)) (.pi ?_)
  rintro (_ | n)
  · exact hf.snd.apply none
  refine .pi fun i => .pi fun j => .sub (.sum _ fun z _ => sym_mul ((hg.fst.apply n).apply z)
    (((hf.snd.apply (some z)).apply i).apply j)) ?_
  split_ifs
  · exact .sum _ fun i _ => .sum _ fun j _ => sym_mul ((he.apply i).apply j)
      (((hg.snd.apply i).apply n).apply j)
  · exact .zero

lemma sym_jac {f : ℋ (P → X 4 → X 4)} {z : ℋ (X 4)}
    (h : G.Drift (k + 1) (fun q => f q.1 q.2) (p, z) (Sum.elim cap 1) 1 M.left) :
    G.Sym k (fun q => jac (f q.1) q.2) (p, z) (Sum.elim cap 1) 1 M.left := by
  refine .pi fun i => .pi fun j => ?_
  simp only [jac_apply]
  simpa using (h.pd_fiber j le_rfl).apply i

/-! ## Covariance -/

lemma op_congr {f g : TenF} {z : X 4} (A : LinearEq IdS) (h : f =ᶠ[𝓝 z] g) :
    op A f z = op A g z := by rw [op, op, Coeff.acc_congr _ h, pds_congr _ h]

lemma op_zero {f : TenF} {z : X 4} (A : LinearEq IdS) (h : f =ᶠ[𝓝 z] 0) :
    op A f z = 0 := by
  rw [op_congr A h, op, Coeff.acc_zero, sub_zero]
  exact pds_zero _

namespace Score

omit [Axes P ι]

variable {b : P → Chorus c} {p : P} {L : ℝ} {z : X 4} (h : Score lab L b p (z 0))
include h

lemma waves : ∀ᶠ q in 𝓝 (p, z), Score lab L b q.1 (q.2 0) := by
  have hc : ContinuousAt (fun q : P × X 4 => (q.1, q.2 0)) (p, z) := by fun_prop
  exact hc.eventually h.near

lemma pose_reg : CAt 2 (b p).toConductor.pose (z 0) := by
  have hl : (2 : ℕ∞) ≤ 5 * c.D := by norm_cast; price only [h.room]
  have hz : CAt 2 (fun t : ℝ => (p, t)) (z 0) := contDiffAt_const.prodMk contDiffAt_id
  exact (hz.thenPost (h.slots.lower hl)).fst.fst

lemma phi_reg : CAt 2 (b p).toConductor.phi z := chart_reg h.pose_reg h.valid

lemma waves_at : ∀ᶠ x in 𝓝 z, Score lab L b p (x 0) :=
  (continuousAt_const.prodMk continuousAt_id).eventually h.waves

lemma invert : (b p).psi ∘ (b p).phi =ᶠ[𝓝 z] id :=
  h.waves_at.mono fun _ g => unchart_chart g.valid

lemma jac_inv :
    (jac (b p).phi z).inv = jac (b p).psi ((b p).phi z) := by
  have hs : CAt 2 (b p).psi ((b p).phi z) := unchart_reg h.pose_reg h.valid
  apply Mat.inv_eq_left_inv
  rw [← jac_comp (hs.diff (by decide)) (h.phi_reg.diff (by decide)), jac_congr h.invert, jac_id]

lemma op_phi :
    op ((b p).coeff true) ((b p).song L) z =
      op (b p).A ((b p).field true L) ((b p).phi z) := by
  have he : (b p).field true L ∘ (b p).phi =ᶠ[𝓝 z] (b p).song L := by
    filter_upwards [h.invert] with x hx using congrArg ((b p).song L) hx
  rw [← op_congr _ he]
  exact LinearEq.acc_align _ (h.field_reg (chart_time _ _) true) h.phi_reg
    (chart_det (h.pose_reg.lower (by decide)) h.valid).ne'
    (changeJet_time (h.phi_reg.diff (by decide)) (Eventually.of_forall (chart_time _)))

/-- Application of `op` in lab at z: can compute in aligned, at ψ(z). -/
lemma op_psi :
    op (b p).A ((b p).field true L) z =
      op ((b p).coeff true) ((b p).song L) ((b p).psi z) := by
  have hi : (b p).phi ((b p).psi z) = z := chart_unchart h.valid
  rw [op_phi (z := (b p).psi z) h, hi]

lemma op_support (hz : 2 < ‖X.tail z‖) :
    op (b p).A ((b p).field lab L) z = 0 := by
  apply op_zero
  filter_upwards [h.waves_at,
    X.continuous_tail.norm.continuousAt.eventually (lt_mem_nhds hz)] with x e hx
  exact (congrArg ((b p).field lab L) (X.cons_tail x).symm).trans (field_support e.valid hx)

end Score

/-! ## Quantitative chart changes -/

namespace Bounds

variable [Fintype ι] {b : ℋ (P → Chorus c)} {L : ℋ ℝ} {B : ℋ (Set (X 3))} {S μ : ℋ ℝ}

section
open scoped Dominance

variable {z : ℋ (X 4)} (h : Bounds G lab L b p (z 0) B cap M a S)
include h

/-- Changes both ways, positive derivative bounds, even at
spatially unbounded points. -/
lemma changes :
    G.Drift (5 * c.D) (fun q => (b q.1).phi q.2) (p, z) (Sum.elim cap 1) 1 M.left ∧
    G.Drift (5 * c.D) (fun q => (b q.1).psi q.2) (p, z) (Sum.elim cap 1) 1 M.left := by
  have hd : G.Drift (5 * c.D) Prod.snd (p, z) (Sum.elim cap 1) 1 M.left := drift_snd
  have hh (σ : ChartWay) :=
    (σ.single hd (fun q => (b q.1).toConductor.pose)
      (h.slots.fiber (hd.apply 0).fits_one).fst.fst h.pose).drift.add hd
  simp only [sub_add_cancel] at hh
  exact ⟨hh .fwd, hh .back⟩

/-- Jet inversion for our chart. -/
lemma jet (hk : k + 1 + 1 ≤ 5 * c.D) :
    G.Sym k (fun q => invChange (b q.1).phi q.2) (p, z) (Sum.elim cap 1) 1 M.left := by
  have hk₁ := le_self_add.trans hk
  have hf := h.changes.1
  have hg := (changes (z := (b p).phi z) h).2
  refine sym_invert (f := fun q : P × X 4 => changeJet (b q.1).phi q.2) ?_ ?_
  · have hj := sym_jac (f := fun q => (b q).phi) (hf.lower hk)
    refine (hj.lower le_self_add).prodMk (.pi fun i => ?_)
    simpa only [Pi.one_apply, mul_one] using hj.pd_fiber i (l := k) le_rfl
  refine ((sym_jac (f := fun q => (b q).psi) (hg.lower hk₁)).fiber
    (hf.lower (le_self_add.trans hk₁)).fits_one).congr ?_
  evt [h.score] with h
  exact h.waves.mono fun q h => h.jac_inv

omit [Fintype ι] in
lemma base (hl : k ≤ 5 * c.D) :
    G.Sym k (fun q => (b q.1).A q.2) (p, z) (Sum.elim cap 1) 1 M.left := by
  simpa only [X.cons_tail] using! (h.coeff (X.tail z)).lower hl

/-- Bounds for coefficients in aligned coordinates. -/
lemma aligned (hk : k + 1 + 1 ≤ 5 * c.D) :
    G.Sym k (fun q => (b q.1).coeff lab q.2) (p, z) (Sum.elim cap 1) 1 M.left := by
  have hl : k ≤ 5 * c.D := le_self_add.trans (le_self_add.trans hk)
  cases lab with
  | false => exact h.base hl
  | true =>
    exact sym_pull ((base (z := (b p).phi z) h hl).fiber
      (h.changes.1.lower hl).fits_one) (h.jet hk)

/-! ## Suppression -/

variable (hb : Deep b L p (z 0) μ) (hm : ¬ G.Dom (1 : ℋ ℝ) μ)
include hb hm

omit [NormedSpace ℝ P] [Axes P ι] h [Fintype ι] in
/-- Only interested in a neighborhood of the aligned focus where we can remove the cutoff. -/
lemma remove_cut (hn : G.Dom (X.tail z - focus) (μ ^ (c.α / 4))) :
    Ev ((fun q : P × X 4 => op ((b q.1).coeff lab) ((b q.1).song L) q.2) =ᶠ[𝓝 (p, z)]
      fun q => op ((b q.1).coeff lab) ((b q.1).emit (total c (b q.1).v L (b q.1).profiles)) q.2) := by
  have hx : Cv (X.tail z - focus) 0 := by
    refine cv_zero_iff.mpr fun e => hm ?_
    dominance only [hn, e, c.α_pos, hb.pos]
  have hc := (hx.post continuous_len.continuousAt).ev (gt_mem_nhds
    (show len (0 : X 3) < 1 / 150 by norm_num))
  evt [hc] with hc
  have hl : Continuous (fun x : X 4 => len (X.tail x - focus)) := by fun_prop
  filter_upwards [continuousAt_snd.eventually (hl.continuousAt.eventually (gt_mem_nhds hc))] with q hq
  apply op_congr
  filter_upwards [hl.continuousAt.eventually (ge_mem_nhds hq)] with x hx
  unfold song cusp
  rw [cut_one hx, one_smul]; rfl

/-- Local cancellation estimate in aligned coordinates. -/
lemma suppression :
    G.Sym 600000 (fun q => op ((b q.1).coeff lab) ((b q.1).song L) q.2)
      (p, z) (Sum.elim cap 1) (a * (S * μ ^ ((c.r : ℝ) - 10000))) M.left := by
  by_cases hnear : G.Dom (X.tail z - focus) (μ ^ (c.α / 4))
  case neg =>
    have e := h.silence hb hnear
    simp only [X.cons_tail] at e
    refine Sym.zero.congr ?_
    evt [e] with e
    filter_upwards [e.eventually_nhds] with q hq
    exact op_zero _ ((continuousAt_const.prodMk continuousAt_id).eventually hq)
  refine Sym.congr ?_ (remove_cut hb hm hnear)
  -- Apply local cancellation at depth μ. Get gain α D/20; spacetime derivative cost μ⁻¹.
  have hs : c.α ≤ 0.000001 := Ev.const_iff.mp (h.score.mono fun g => g.good.α_small)
  have hk : (600000 : ℕ∞) + 2 ≤ 5 * c.D := by norm_cast; price only [h.room]
  have hm₁ : G.Dom μ 1 := by dominance only [hb.pos, hb.small]
  have hi : G.Dom (1 : ℋ ℝ) μ⁻¹ := by dominance only [hm₁, hb.pos]
  refine Sym.trade (sym_quiet
    (r := fun q : P => (b q).toConductor)
    (A := fun q => (b q).coeff lab)
    (f := fun q => total c (b q).v L (b q).profiles)
    (B := 1) (U := fun _ => μ⁻¹) (S := S * μ ^ ((c.r : ℝ) - 1000000))
    (x := z)
    (h.score.mono fun g => g.exactness.mono fun _ e => ⟨e.1, e.2.1⟩)
    (h.score.mono fun g => g.waves.mono fun q g => total_law g.good g.clock g.playlist q.2)
    hb.pos hm₁ Dom.refl (fun _ => hi) (fun _ => by dominance only [hb.pos, hm₁, hs])
    hnear h.pose h.temporal
    (h.rate.lower (by norm_cast; price only [h.room]))
    (h.slots.lower hk) (h.metric.lower hk) (h.amp.lower hk)
    (fun y _ => aligned (z := X.cons (z 0) y) h (by norm_cast; price only [h.room])) ?_
    ) μ⁻¹ ?_ ?_
  · -- Word estimates input to `sym_quiet`
    intro w hw
    have hy : G.Dom (X.tail z) 1 := by dominance only [hnear, hm₁, hb.pos, c.α_pos]
    have hh := h.receive_deep hb hy (by decide : 600000 ≤ _) hw
      (r := (c.r : ℝ) - 1000000) (by price only)
    push_cast at hh
    refine (unpitch (z := z) hh).cost ?_
    rintro (_ | _)
    · exact Dom.refl
    · exact hi
  -- `trade`: restore unit costs, paying μ⁻¹ per derivative (covered by suppression).
  · rintro (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.one_apply, mul_one]
    · dominance only [hi]
    · exact Dom.refl
  · intro n hn
    norm_cast at hn
    simp only [one_pow, mul_one]
    dominance only [hb.pos, hm₁, hn, h.room.2.2]

/-- Thus in chosen coordinates. -/
lemma differential :
    G.Sym 600000 (fun q => op (b q.1).A ((b q.1).field lab L) q.2)
      (p, z) (Sum.elim cap 1) (a * (S * μ ^ ((c.r : ℝ) - 10000))) M.left := by
  cases lab with
  | false => exact h.suppression hb hm
  | true =>
    have hk : (600000 : ℕ∞) ≤ 5 * c.D := by norm_cast; price only [h.room]
    refine ((suppression (z := (b p).psi z) h hb hm).fiber
      (h.changes.2.lower hk).fits_one).congr ?_
    evt [h.score] with h
    exact h.waves.mono fun q g => g.op_psi

end

variable (h : Bounds G lab L b p t B cap M a S)
include h

/-- Pay 500000 derivatives for spatial Sobolev. Use support (again). -/
lemma quiet_facet (hb : Deep b L p t μ) (hm : ¬ G.Dom (1 : ℋ ℝ) μ) :
    Facet G 1000 500000 (fun q => slice (op (b q.1).A ((b q.1).field lab L)) q.2)
      (p, t) (Sum.elim cap 1) (a * (S * μ ^ ((c.r : ℝ) - 10000))) M.left := by
  refine Facet.of_support (l := 500000) (by norm_num) (by norm_num) ?_ ?_
  · exact fun x _ => pitch ((differential (z := X.cons t x) h hb hm).lower (by decide))
  evt [h.score] with h
  filter_upwards [h.near] with q h x hx using Score.op_support (z := X.cons q.2 x) h (by simpa)

/-- Also get a periodic representative for the coefficients, here agreeing globally. -/
lemma coeff_facet (hs : s ≤ 1000000) :
    ∃ u : ℋ (P × ℝ → Fld 3 s (Coeff IdS)), G.Sym 1000 u (p, t) (Sum.elim cap 1) 1 M.left ∧
      Ev (∀ᶠ q in 𝓝 (p, t), (u q).val = slice (b q.1).A q.2) := by
  have hp : Ev (∀ᶠ q in 𝓝 (p, t), Per (slice (b q.1).A q.2)) := by
    evt [h.score] with h; exact h.exactness.mono fun _ h => h.2.2
  refine Facet.of_periodic (l := 1000000) (by norm_num) (by simpa) (fun x => ?_) hp
  exact pitch ((h.coeff x).lower (by norm_cast; price only [h.room]))

end Bounds

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Chorus
