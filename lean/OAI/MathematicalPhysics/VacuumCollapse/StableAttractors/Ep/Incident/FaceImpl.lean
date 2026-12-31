module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentFaceKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Incident.Signal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentPrintKit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotPd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.PrintVariation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcMetaSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentFace

/-!
# Incident calibration tables

Consequences of the single-row signal theory. Sharp variation
cost by reparameterizing the low line at the natural scale,
including the polarization gains. Regularity in the arc sense
and covariance in the low prescription for the resulting real
bias correction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Incident

set_option autoImplicit false

noncomputable section

open scoped EvRW

open Fifth Fifth.Canon PrintVariation
open Filter Topology
open scoped ContDiff Accelerate FastAdditive

section
open scoped Price

-- Common kit hypotheses throughout. Explicit Ladder assumption for `price`.

set_option linter.unusedSectionVars false
variable [Epoch] [Optics] [PrintKit] [Ladder]

variable {f : ℋ Fibre} {x : ℋ (X 4)} {n : ℕ}

/-! ## Calibration Face; plot and shifts with LF -/

lemma nudge (n : ℕ) : 0.05*m*n ≤ 0.12*m*n :=
  mul_le_mul_of_nonneg_right (by price) (by positivity)

lemma face_ok (hf : Ev (f ∈ fibres)) (fast : ℋ Bool) :
    Face.Ok (printFace f fast) (nom f.sender) (sight f) :=
  let h := cal_ok 0 hf fast
  let ht := h.tip
  { pol := frame_ok hf
    coef :=
      { symm := fun _ _ _ _ => .all (symmetry ..)
        reg := fun _ hx n _ α => (h.table (wide hx) α).kmono
          (by unfold flashTop; price only [nudge n])
        minus_small := fun _ hx n _ α => ((h.read (wide hx) α).2 ht).neg.mono
          (by price only [nudge n]) }
    plus_bound := fun _ hx n _ α => ((h.read (wide hx) α).2 ht).pos.mono
      (by price only [nudge n])
    plus_lower := fun _ hx => h.lower (wide hx) ht (.all rfl) }

lemma test_fine (α : Word n) (w : Switch n) : Fine (test α w) :=
  ⟨_, test_good (by unfold flashTop; price) α w⟩

lemma table_plot (k : ℋ ℤ) (hf : Ev (f.sender = false)) (α : Word n)
    {e : ℋ (ℝ → LF)}
    (he : ∀ t : ℋ ℝ, K.Bd 0 t → Disk (e t))
    (hp : lfView.Plot .arc e) (hx : Wide x) :
    K.Plot .arc (fun t => (probe k f (e t)).coef n α x) :=
  .sum _ fun w _ =>
    .smul (.const_bd (weight_sym (early_mem hf) hx α w).kval)
      (probe_plot k hf (test_fine α w) he hp hx)

lemma table_sync (hf : Ev (f.sender = false)) (α : Word n)
    {τ : RefTime} {k : ℋ ℤ} (ht : τ.has (mark k))
    {e v : ℋ LF} (he : Disk e) (hv : Disk v)
    (ha : τ.Agrees lfView e v) (hx : Wide x) :
    K.Negl ((probe k f e).coef n α x -
      (probe (k+τ.epochs) f v).coef n α x) := by
  simp only [Lamp.coef, ← Finset.sum_sub_distrib]
  intro b
  refine .sum _ fun w _ => ?_
  exact (((weight_sym (early_mem hf) hx α w).kval.smul
    (probe_sync hf (test_fine α w) ht he hv ha hx b)).mono (by price)).congr (.all (smul_sub ..))

/-! ## Sharp bound for printVar -/

variable {v : ℋ LF}

/-- Bound for a plotted, bounded LF observable's variation: cost 1.01, not 10. -/
lemma var_bd (hv : PrintDir v) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℋ (LF → E)} {b : ℝ}
    (hp : ∀ e : ℋ (ℝ → LF),
      (∀ t : ℋ ℝ, K.Bd 0 t → Disk (e t)) →
      lfView.Plot .arc e → K.Plot .arc (fun t => F (e t)))
    (hb : ∀ e : ℋ LF, Disk e → K.Bd b (F e)) :
    K.Bd (1.01+b) (printVar v F) := by
  -- Inflate printLine; compose with t ↦ s*t to recover printLine.
  let s : ℋ ℝ := K.val ^ (1.01-10 : ℝ)
  have hs : K.Mag (1.01-10) s := K.pow_mag _
  let e : ℋ (ℝ → LF) := fun t => printLine v (s⁻¹*t)
  have good (t : ℋ ℝ) (ht : K.Bd 0 t) : Disk (e t) :=
    (hv.const_smul ((hs.inv.bd.mul ht).div PrintKit.gain.lo)).grow (by price)
  have const : lfView.Plot .arc (fun _ => v) :=
    fun _ hx => .const_bd (hv.bare_sym (d := lfView) (by price) _ hx).kval
  have plot : lfView.Plot .arc e := const.smul (by
    simp only [div_eq_mul_inv]
    exact .mul (.mul (.const_bd hs.inv.bd) (K.plot_id _)) (.const_bd PrintKit.gain.inv.bd))
  have n := (hp e good plot).pcoeff_comp_mul (hs.bd.mono (by price)) 1
  have q := hs.bd.smul (Scale.pcoeff_bd (m := .arc) (f := fun t => F (e t))
    (fun t ht => hb _ (good t ht)) 1)
  refine ((PrintKit.gain.bd.smul ((n _).add q)).mono (by price)).congr ?_
  evt [hs.lo.ne_zero] with hn
  simp only [e, inv_mul_cancel_left₀ hn, printVar, zpow_one, sub_add_cancel]

lemma var_reg (k : ℋ ℤ) (hv : PrintDir v) (hf : Ev (f.sender = false))
    (α : Word n) (hx : Wide x) :
    K.Sym z (1.04 - 0.05*m*n) (dFace k v f n α) x := by
  refine Ret.renew (b := 10 + (0.003+flashTop-0.12*m*n)) (fun y hy => ?_) (fun y hy => ?_)
  · have wy := hx.step le_rfl hy
    have eq [Cur] : dFace k v f n α = printVar v (fun e => (probe k f e).coef n α) := by
      funext y
      simp only [dFace, printVar, Pi.smul_apply, Scale.pcoeff_apply]
    simp only [eq]
    exact (Gauge.Sym.kconst PrintKit.gain.bd).ksmul
      (Scale.sym_pcoeff (m := .arc)
        (fun t ht => (probe_ok k hf (PrintKit.line hv ht)).table wy α) 1)
  · have wy := hx.step le_rfl hy
    have hb := var_bd (F := fun e => (probe k f e).coef n α y) hv
      (fun _ he hp => table_plot k hf α he hp wy)
      (fun _ he => ((probe_ok k hf he).table wy α).kval)
    exact hb.mono (by unfold flashTop; price only [nudge n])

open ER

lemma plot_minus {E : ℋ (Fin 2 → X 4)} (he : K.Bd 0 E)
    {g : ℋ (ℝ → Ten ℂ)} (hg : K.Plot .arc g) :
    K.Plot .arc (fun t => minus E (g t)) := by
  simp only [minus_eq]
  exact hg.linear_map ((hel (-Complex.I) E).restrictScalars ℝ)
    (fun _ hy => hel_bd he hy (-Complex.I))

/-- Varied table: symbol cost, improved negative-helicity bound. -/
lemma face_var (k : ℋ ℤ) (hv : PrintDir v) (hf : Ev (f.sender = false)) :
    Face.OkVar (printFace f true) (dFace k v f) where
  symm n _ α σ := .all (by
    intro
    funext x
    simp only [dFace, symmetry])
  reg _ hx _ _ α := var_reg k hv hf α (wide hx)
  minus_small x hx n _ α := by
    change K.Bd _ (minus ((frame f).e x) _)
    have wy := wide hx
    have he := (frame_reg (early_mem hf) wy).2.kval
    have hb := var_bd (F := fun e => minus ((frame f).e x) ((probe k f e).coef n α x none))
      hv
      (fun _ he' hp => plot_minus he ((table_plot k hf α he' hp wy).eval none))
      (fun _ he => let h := probe_ok k hf he; ((h.read wy α).2 h.tip).neg)
    refine (hb.mono (by price only [nudge n])).congr ?_
    evt []
    let L := (hel (-Complex.I) ((frame f).e x)).restrictScalars ℝ
    simp only [minus_eq, dFace, printVar, Pi.smul_apply, Scale.pcoeff_apply]
    change _ = L _
    rw [map_smul, ← K.pcoeff_map]
    rfl

/-! ## Bias as a single polarization

Feed all observation inputs through one LF-dependent plot.
Then printBias is its printVar; this immediately gives linearity
in powers on the variation ball, and regularity will follow from
the uniform plot and covariance rules.
-/

lemma zero_world : World 0 := Scale.Bd.zero

lemma small {y : ℋ (X 4)} (hy : K.Bd (-1) (y-0)) : World y :=
  (hy.mono (by price)).congr (.all (sub_zero ..))

lemma grad_negl {g h : ℋ (X 4 → X 4)}
    (hg : ∀ x : ℋ (X 4), World x → K.Sym z 0.001 g x)
    (hh : ∀ x : ℋ (X 4), World x → K.Sym z 0.001 h x)
    (he : ∀ x : ℋ (X 4), World x → K.Negl (g x - h x)) :
    K.Negl (grad4 g 0 - grad4 h 0) := by
  intro b
  have hz : z ≤ 1 := by price
  exact .pi fun i => Ret.same_pd (fun y hy =>
    let hy := small hy
    ⟨(hg y hy).kcost hz, (hh y hy).kcost hz, he y hy⟩) i b

def addr : Fibre := .early 0

lemma sender : Ev (addr.sender = false) := .all rfl

/-- The infinitesimal chart data entering the bias calculation. -/
abbrev ch [Cur] (k : ℤ) (v : LF) :=
  ((printFix k v).v 0, grad4 (printFix k v).v 0, (printFix k v).d)

omit [Optics] [PrintKit] [Ladder] in
lemma snd_zero [Cur] (k : ℤ) (v : LF) :
    (printChange k v 0).2 = (printFix k v).d := by
  have s (w : LF) : (printBase false k w).s 0 = printScale 0 := by
    simp [printBase, printFraction]
  change _ + ((printBase false k v).s 0 - (printBase false k 0).s 0) / _ = _
  rw [s, s, sub_self, zero_div, add_zero]

lemma ch_sync {τ : RefTime} {k : ℋ ℤ} (ht : τ.has (mark k))
    {w : ℋ LF} (hv : PrintDir v) (hw : PrintDir w) (ha : τ.Agrees lfView v w) :
    K.Negl (ch k v - ch (k+τ.epochs) w) := by
  have g := grad_negl (PrintKit.fix k hv).v (PrintKit.fix (k+τ.epochs) hw).v
    (fun _ hx => (PrintKit.change_sync hv hw ha ht hx).fst)
  have h := PrintKit.change_sync hv hw ha ht zero_world
  exact h.fst.prodMk (g.prodMk
    (h.snd.congr (.all (by intro; rw [Prod.snd_sub, snd_zero, snd_zero]))))

lemma ch_homogeneous (k : ℋ ℤ) (hv : PrintDir v) :
    Ev (∀ t : ℝ, ch k (t • v) = t • ch k v) := by
  have hs : Ev (∀ᶠ x in 𝓝 0, ∀ t : ℝ,
      printChange k (t • v) x = t • printChange k v x) :=
    Scale.monad_nhds fun _ hx => PrintKit.change_smul k hv (small (hx _))
  evt [hs, ((PrintKit.fix k hv).v _ zero_world).uc.diff le_top] with hs hd
  intro t
  have g : (printFix k (t • v)).v =ᶠ[𝓝 0] fun x => t • (printFix k v).v x :=
    hs.mono fun _ hx => congrArg Prod.fst (hx t)
  refine Prod.ext g.eq_of_nhds (Prod.ext ?_ ?_)
  · funext i
    exact (pd_congr i g).trans (pd_clm i (t • ContinuousLinearMap.id ℝ _) hd)
  · have h := congrArg Prod.snd (hs.self_of_nhds t)
    rw [Prod.smul_snd, snd_zero, snd_zero] at h
    exact h

lemma ch_plot (k : ℋ ℤ) {f : ℋ (ℝ → LF)}
    (hf : ∀ t : ℋ ℝ, K.Bd 0 t → PrintDir (f t)) (hp : lfView.Plot .arc f) :
    K.Plot .arc (fun t => ch k (f t)) := by
  have h := PrintKit.change_plot k hf hp zero_world
  have g := Scale.plot_local_pds (fs := fun t => (printFix k (f t)).v) (m := .arc)
    (fun t ht _ hy => (PrintKit.fix k (hf t ht)).v _ (small hy.bd))
    (fun _ hy => (PrintKit.change_plot k hf hp (small hy.bd)).fst)
  exact h.fst.prodMk ((Scale.Plot.pi (fun i => g [i])).prodMk
    (by simpa only [snd_zero] using h.snd))

/-- Data as used in `biasInput`; here sampled at LF argument v, not a variation,
except the chart data which uses v directly as variation input (homogeneous). -/
abbrev sampleBias [Cur] (k : ℤ) (v : LF) : BiasInput :=
  let b := printBase false k v
  ((b.g 0, b.s 0), ch k v, (probe k addr v).coef 0 Fin.elim0 0)

lemma dir_of_good (hv : Disk v) : PrintDir v := hv.grow (by price)

lemma sample_plot (k : ℋ ℤ) {f : ℋ (ℝ → LF)}
    (hf : ∀ t : ℋ ℝ, K.Bd 0 t → Disk (f t))
    (hp : lfView.Plot .arc f) :
    K.Plot .arc (fun t => sampleBias k (f t)) :=
  let h := PrintKit.plot false k hf hp zero_world
  (h.fst.fst.prodMk h.snd.fst).prodMk
    ((ch_plot k (fun t ht => dir_of_good (hf t ht)) hp).prodMk
      (table_plot k sender Fin.elim0 hf hp (wide zero_world)))

lemma sample_sync {τ : RefTime} {k : ℋ ℤ} (ht : τ.has (mark k))
    {w : ℋ LF} (hv : Disk v) (hw : Disk w)
    (ha : τ.Agrees lfView v w) :
    K.Negl (sampleBias k v - sampleBias (k+τ.epochs) w) := by
  have h := PrintKit.agrees false hv hw ha ht zero_world
  exact (h.fst.fst.prodMk h.snd.fst).prodMk
    ((ch_sync ht (dir_of_good hv) (dir_of_good hw) ha).prodMk
      (table_sync sender Fin.elim0 ht hv hw ha (wide zero_world)))

lemma ch_coeff (k : ℋ ℤ) (hv : PrintDir v) :
    Ev (printVar v (ch k) = ch k v) := by
  evt [ch_homogeneous k hv, PrintKit.gain.lo.ne_zero] with h hn
  simp only [printVar, printLine, h]
  simp only [div_eq_mul_inv, mul_smul, Scale.pcoeff_arc_smul, ite_true]
  rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

section
omit [Epoch] [Optics] [PrintKit] [Ladder]
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma var_prod [Cur] {v : LF} {f : LF → E × F} {δ : E × F} :
    printVar v f = δ ↔
      printVar v (fun l => (f l).1) = δ.1 ∧ printVar v (fun l => (f l).2) = δ.2 := by
  simp only [printVar, ← Scale.pcoeff_fst, ← Scale.pcoeff_snd]
  exact Prod.ext_iff
end

lemma sample_coeff (k : ℋ ℤ) (hv : PrintDir v) :
    Ev (printVar v (sampleBias k) =
      biasInput (dPrint false k v) (printFix k v) (dFace k v addr)) := by
  evt [PrintKit.coeff, ch_coeff k hv] with coeff hc
  obtain ⟨hg, hs⟩ := var_prod.mp (coeff false k v 0)
  exact var_prod.mpr ⟨var_prod.mpr ⟨(var_prod.mp hg).1, (var_prod.mp hs).1⟩,
    var_prod.mpr ⟨hc, rfl⟩⟩

structure Stencil (L : ℋ (BiasInput →L[ℝ] ℝ)) : Prop where
  bd : K.Bd 1.02 L
  read : Ev (∀ k v, printBias k v =
    L (biasInput (dPrint false k v) (printFix k v) (dFace k v addr)))

namespace Stencil

variable {L : ℋ (BiasInput →L[ℝ] ℝ)} (st : Stencil L)

/-- Sample all inputs of the linear reading. -/
def signal [Cur] (L : BiasInput →L[ℝ] ℝ) (k : ℤ) (v : LF) : ℝ :=
  L (sampleBias k v)

include st

lemma signalPlot (k : ℋ ℤ) (f : ℋ (ℝ → LF))
    (hf : ∀ t : ℋ ℝ, K.Bd 0 t → Disk (f t)) (hp : lfView.Plot .arc f) :
    K.Plot .arc (fun t => signal L k (f t)) :=
  .clm_apply (.const_bd st.bd) (sample_plot k hf hp)

lemma polar (k : ℋ ℤ) (hv : PrintDir v) :
    Ev (printVar v (signal L k) = printBias k v) := by
  evt [st.read, sample_coeff k hv] with hr hc
  rw [hr, ← hc]
  simp only [signal, printVar, Scale.pcoeff_map, map_smul]

lemma add (k : ℋ ℤ) {w : ℋ LF} (hv : PrintDir v) (hw : PrintDir w) :
    K.Negl (printBias k (v+w) - (printBias k v + printBias k w)) := by
  have hp : PrintDir (v+w) := hv.add hw
  evrw [← st.polar k hp, ← st.polar k hv, ← st.polar k hw]
  exact var_add (arc (st.signalPlot k)) hv hw

lemma smul (k : ℋ ℤ) (hv : PrintDir v) {t : ℋ ℝ} (ht : K.Bd 0 t) :
    K.Negl (printBias k (t • v) - t * printBias k v) := by
  have hp : PrintDir (t • v) := (hv.const_smul ht).grow (by price)
  evrw [← st.polar k hp, ← st.polar k hv]
  exact var_smul (arc (st.signalPlot k)) hv ht

lemma plot (k : ℋ ℤ) {f : ℋ (ℝ → LF)}
    (hf : ∀ t : ℋ ℝ, K.Bd 0 t → PrintDir (f t))
    (hp : lfView.Plot .arc f) :
    K.Plot .arc (fun t => printBias k (f t)) := by
  refine Scale.Plot.congr (f := fun t => printVar (f t) (signal L k)) ?_
    (fun t ht => st.polar k (hf t ht))
  refine .smul (.const_bd PrintKit.gain.bd) ?_
  exact Scale.Plot.pcoeff_right (m' := .arc)
    (fun s hs => st.signalPlot k _ (fun t ht => PrintKit.line (hf t ht) hs)
      (hp.smul (.const_bd (hs.bd.div PrintKit.gain.lo)))) 1

lemma sync {τ : RefTime} {w : ℋ LF} (hv : PrintDir v) (hw : PrintDir w)
    (ha : τ.Agrees lfView v w) :
    τ.Sync (fun k => printBias k v) (fun k => printBias k w) := by
  intro k hk
  evrw [← st.polar k hv, ← st.polar (k + τ.epochs) hw]
  refine var_congr fun t ht => ?_
  simp only [signal, ← map_sub]
  intro b
  exact (st.bd.clm_apply (sample_sync hk (PrintKit.line hv ht) (PrintKit.line hw ht)
    (agree_line ha ht) (b - 1.02))).mono (by price)

end Stencil

end

/-! ## Instantiating Canon observations -/

public theorem tables_ready : Usually (Optics → PrintKit → FaceKit) := by
  filter_upwards [ladder, observe_ok, bias_stencil, M_ok] with _ _ obs stencil mul
  intro _ _
  have obs_ok (k : ℋ ℤ) {v : ℋ LF} (hv : PrintDir v)
      {f : ℋ Fibre} (hf : Ev (f.sender = false)) :
      Obs.Ok (printObs k v f) (sight f) := by
    have hm := early_mem hf
    have h := obs _ _ _ (PrintKit.clean_nom _).regular.toOk
      (SightKit.ok hm) (face_ok hm true) _ _ _
      (PrintKit.sized false k hv) (PrintKit.fix k hv) (face_var k hv hf)
    evrw [hf] at h
    exact h
  obtain ⟨L, hL, h⟩ := stencil _ _ _
    (PrintKit.clean_nom _).regular.toOk
    (SightKit.ok (early_mem sender)) (face_ok (early_mem sender) true)
  have st : Stencil L := ⟨hL, h.mono fun h _ _ => h _ _ _⟩
  exact {
    row := face_ok
    multiplier := fun hf fast _ hx => mul _ _ _
      (PrintKit.clean_nom _).regular.toOk (SightKit.ok hf) (face_ok hf fast) _ hx
    var := fun k _ hv _ hf => face_var k hv hf
    obs := fun k _ hv _ hf => obs_ok k hv hf
    bias := fun k _ hv => ((obs_ok k hv sender).bias_reg _ zero_world).kval
    bias_sync := st.sync
    bias_add := fun k _ _ hv hw => st.add k hv hw
    bias_smul := fun k _ hv _ hr => st.smul k hv hr
    bias_plot := fun k _ hf hp => st.plot k hf hp
  }

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Incident
