module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.NF.Leaf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.NF.Junction
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CkRouteAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ReaderAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonPatch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.PolyBudget
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Presentation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency

/-!
# Gate moments and the intertwining result

Compiler IX. Running the spectral model agrees to high accuracy
with the actual passage on the schedule, on band inputs, with
simultaneous reader/calibration.

* `intertwine`: the assembled result as used in the logic transfer. See
  `Intertwine` in LiftAPI.
* `Launch`: study one path sent from one stamp with four inputs
  rendered from spectra. Use `Fleet` for everything received by
  a single receiver.
* `Launch.entry`: gate moment approximation. Change variables in
  the quartic source integral to the **four input labels**.
  On their tiny support approximate the geometry by polynomials;
  by resonance replace the output label by the signed combination.
  Use the ignition formula from Leaf. This now matches the model
  moment given the compiler's choice of gate coefficients
  (Melody, `Launch.page`); the model formula is exact by
  independence of variables (Split/Reel).
* `Launch.session`, `through`: use Junction for the rest of the
  path. This includes reverting calibration to that of the issued
  instruction.
* `receiver`: render the update, taking account of the logic
  synthesis cutoff and write envelope charge.

Cf. Cn4–5, Ve.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.NF

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped FilterAll Ultra.UPar

section

open Ultra Param Cal Code Stab EAlg Split Quad Pass Paths
open Set MeasureTheory
open Ultra.Budget (level)
open scoped ContDiff FastInstances

/-! ## Taylor comparison -/

section
variable [Scale] [Fact Scale.Ok]

lemma halo₀ {x : Hy (V 4)} (hx : Cost nearσ x) : ‖x - 0‖ ≺[level YY] 1 := by
  simpa using halo hx

lemma mic {x y : Hy (V 4)} {a : Hy ℝ} (h : Cost a (x-y)) (ha : Ev (nearσ ≤ a)) :
    Mic a y x := ⟨halo (h.mono ha), h.bound⟩

namespace Fine
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : Hy (V 4 → E)} (hf : Fine f) {x : Hy (V 4)}
include hf

lemma tiny {n : Hy ℕ} (hn : Ev (order ≤ n))
    (h : jnorm n f 0 ≲[level YY] hh ^ (300 * (A:ℝ))) (hx : Cost nearσ x) :
    Cost (200*A) (f x) := by
  have j := (hf (halo (Cost.zero (E := V 4)))).of_le (show Ev (order ≤ _) by upar)
  have p := PolyBound.cut_of_jet (Budget.level_powers YY) std_order
    (JetAt.of_bound h (filter_all _ => ⟨¡j.cd, jnorm_mono ¡hn⟩))
  exact ((Cost.of_bound ((p.val (halo hx).bound).mono level_le_sub)).mono
    (by upar)).of_diff (hf.error hx)

lemma switch (hg : Fine g) {n : Hy ℕ} (hn : Ev (order ≤ n))
    (h : Ev (jnorm n (f - g) 0 = 0)) (hx : Cost nearσ x) :
    Cost (200*A) (f x - Taylor.cut order g x) :=
  let fg : Fine (f - g) := fun _ t => (hf t).sub (hg t)
  (fg.tiny hn (.of_le (.of_forall (jnorm_nonneg ..)) (filter_all _ =>
    (¡h).trans_le (Real.rpow_nonneg (¡scaleOk.pos).le _))) hx).tri (hg.error hx)

lemma move (hz : Ev (f 0 = 0)) {a : Hy ℝ} (hx : Cost a x) (ha : Ev (nearσ ≤ a)) :
    Cost a (f x) :=
  (Cost.of_zero hz).of_diff (hf.displace hx ha)

lemma cont (hx : Cost nearσ x) : Ev (ContinuousAt f x) :=
  (hf (halo hx)).cd.mono fun d => d.continuousAt

lemma diff (hx : Cost nearσ x) : Ev (DifferentiableAt ℝ f x) := by
  have p : Ev (1 ≤ J-1) := by upar
  exact filter_all _ => (¡(hf (halo hx)).cd).differentiableAt
    (by exact_mod_cast (Nat.ne_zero_of_lt ¡p))

end Fine
end

/-! ## Resonance -/

lemma charge_eq (u : V 4) : Split.charge u = ∑ i, Hb.sign i * u i := by
  norm_num [Split.charge, Fin.sum_univ_succ, Hb.sign]; ring_nf

-- Cf. BootPlan.gateJump

lemma hingeRatio_eq [Device] [UIdx] (g : Gate) (y : ℕ) :
    hingeRatio g = cal.h (g.nextY y) / cal.h y := by
  unfold hingeRatio Gate.nextY
  split
  · rw [Calendar.h_add, mul_div_cancel_left₀ _ (cal.h_pos y).ne']
    rw [Calendar.h, Calendar.H, Calendar.base_eq, Calendar.level, mul_one,
      Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    rfl
  · exact (div_self (cal.h_pos y).ne').symm

def discord (h : Hinge) (r : ℝ) (x : V 4) : ℝ :=
  (h.arm none).phase (h.mark+x) - r * h.signed (h.mark+x)

section
variable {h : Hy Hinge} (p : Hinge.Logic h) {r : Hy ℝ}
include p

lemma discord_fine (hr : r ≲[level YY] 1) : Fine (discord h r) := by
  intro x hx
  have hx' : ‖(h.mark+x) - h.mark‖ ≺[level YY] 1 := by simpa
  have out := (FacePatch.patch_congr p.arm_out.phase p.center_out).halo hx'
  have si : JetAt (level YY) J 1 h.signed (h.mark+x) :=
    JetAt.sum fun i _ => by
      simpa using ((p.U.halo hx').apply i).const_smul (.const (Hb.sign i))
  have z := si.const_smul hr
  simp only [mul_one, smul_eq_mul] at z
  exact ((out.sub z).comp_add_left _).of_le (.of_forall (Nat.sub_le ..))

variable [Scale] [Fact Scale.Ok]

lemma label_gap (hr : r ≲[level YY] 1) (d : Hinge.ResonantJet h r)
    {u : Hy (V 4)} (hu : Cost nearσ u) :
    Cost (200*A) (label (h.patch u) - r * Split.charge u) := by
  have hx := (fine p.offset).move p.offset_zero hu (.of_forall le_rfl)
  refine ((discord_fine p hr).tiny (n := J) (by upar) ?_ hx).of_eq ?_
  · let f : Hy (V 4 → ℝ) := fun y => (h.arm none).phase y - r * h.signed y
    change jnorm J (fun x => f (h.mark+x)) 0 ≲[_] _
    simp only [jnorm_comp_add_left, add_zero]
    exact d
  · filter_upwards [p.right.halo (halo₀ hu)] with _ e
    rw [charge_eq]
    conv_lhs => rhs; rhs; rw [← e]
    rfl
end

section

/-! ## Actual gate coordinates -/

namespace Key
abbrev cloth [Ribbons] [UIdx] (k : Key) := Ribbons.hinge k.w.src k.i
end Key

variable [Built] [Device] [Program] [Annual] [Schedule] [Bench] [Stock] [Colors] [Ribbons]
variable [Scale] [Fact Scale.Ok] [RibbonsOK] {k : Hy Key}

namespace Licensed
variable (l : Licensed k)
include l

omit [Fact Scale.Ok] in
lemma cloth : Hinge.Logic k.cloth :=
  (RibbonsOK.sharp l.alive).logic l.emitter

omit [Fact Scale.Ok] in
lemma seam : Hinge.Jets k.cloth k.paper := RibbonsOK.jets l.alive l.emitter

lemma offset_cost {u : Hy (V 4)} {a : Hy ℝ} (hu : Cost a u) (ha : Ev (nearσ ≤ a)) :
    Cost a (k.cloth.offset u) :=
  (fine l.cloth.offset).move l.cloth.offset_zero hu ha

lemma patch_cost {u : Hy (V 4)} {a : Hy ℝ} (hu : Cost a u) (ha : Ev (nearσ ≤ a)) :
    Cost a (k.cloth.patch u) :=
  (fine l.cloth.patch).move l.cloth.patch_zero hu ha

omit [Fact Scale.Ok] in
lemma jac_fine : Fine k.cloth.jac :=
  fun _ h => l.cloth.jac.halo (by simpa only [sub_zero])

lemma dye {u : Hy (V 4)} (hu : Cost nearσ u) : Ev (k.dye (k.cloth.offset u) = u) := by
  filter_upwards [l.cloth.right.halo (halo₀ hu), mark_eq (k := k)] with _ p e
  unfold Key.dye
  simp only [Key.point, ← e]
  exact p

lemma phase {u : Hy (V 4)} (hu : Cost nearσ u) {q : Hy ℝ} (hq : Cost 0 q) :
    Near (100*A) (Micro.cis (-(q*label (k.cloth.patch u) / k.h)))
      (Micro.cis (-(q*Split.charge u / k.hIn))) := by
  have r := (RibbonsOK.focused l.alive).resonance l.emitter
  have g : hingeRatio k.w.src ≲[level YY] 1 := by
    unfold hingeRatio
    apply Budget.Bound.of_le <;> apply Filter.Eventually.of_forall <;> intro <;> split
    · positivity
    · simp
    · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    · exact le_rfl
  have e := hq.neg.mul_left (l.h.inv.cost.mul (label_gap l.cloth g r hu))
  refine ⟨cis_cost _, cis_cost _, Cost.of_le ?_ (.of_forall (Micro.norm_cis_sub_le ..))⟩
  simp only [← Real.norm_eq_abs]
  apply Cost.norm
  refine (e.mono (by upar)).of_eq ?_
  filter_upwards [l.h.pos] with _ p
  rw [show hingeRatio k.w.src = k.h / k.hIn from hingeRatio_eq _ k.y]
  field_simp
  ring

variable [ColorsOK]

lemma paper_offset {u : Hy (V 4)} (hu : Cost nearσ u) :
    Cost (100*A) (k.args (k.cloth.offset u) - k.inside (k.T⁻¹ • u)) := by
  have d := (fine l.cloth.offset).switch l.offset (by upar) l.seam.offset hu
  refine ((vars_cost (l.spread.inv.cost.smul d)).mono (by upar)).of_eq ?_
  filter_upwards [l.T.pos, l.args] with _ p e
  rw [e, smul_sub, Key.inside, smul_inv_smul₀ p.ne']
  funext i; cases i <;> simp [Key.spaceVars]

lemma paper_back {u : Hy (V 4)} (hu : Cost nearσ u) {x : Hy Mono} (sx : Std YY x) :
    Near (100*A)
      (k.gain * (k.cloth.jac u : ℂ) * mon x (transverse (k.cloth.patch u)))
      (k.back x (k.T⁻¹ • u)) := by
  have a := l.jac_fine.switch l.jac (by upar) l.seam.jac hu
  have b := (fine l.cloth.patch).switch l.patch (by upar) l.seam.patch hu
  have c : Near (100*A) (k.cloth.jac u) (Complex.ofReal (Taylor.cut order k.paper.jac u)) :=
    ⟨(l.jac_fine.eval hu).ofReal, (l.jac.cut hu).ofReal,
      (a.ofReal.mono (by upar)).congr (.of_forall (Complex.ofReal_sub ..))⟩
  refine (((Near.refl l.gain.ofReal).mul c).mul
    (Near.power (transverse_cost ((fine l.cloth.patch).eval hu))
      (transverse_cost (l.patch.cut hu)) ?_ sx)).congr (.of_forall rfl) ?_
  · exact (transverse_cost b).mono (by upar)
  filter_upwards [l.T.pos] with _ p
  simp [Key.back, smul_inv_smul₀ p.ne']

end Licensed

/-! ## Burning the fold -/

variable [Drum] [Quartic] [Ink]

structure Launch (k : Hy Key) (n : Hy Fld) (f : Hy Arr) (F : Hy CFld) (r : Hy Journey) :
    Prop where
  l : Licensed k
  valid : ValidN n
  ball : ArrBall 0 f
  fold : SentFold 0 n (lift f) k.w.src k.i F
  ok : JourneyOK n k.i k.y k.path r

/-- Rebase the aperture cut source at an emission by its dominant cost.
Here `u` is input labels, related to output chart coordinates by the hinge patch. -/
def Key.heat [UIdx] (k : Key) (r : Journey) (F : CFld) (u : V 4) : Ten ℂ :=
  (k.hIn ^ (-4*Param.a+2)) • r.cut (k.cloth.patch u) • F (k.cloth.point u)

variable {n : Hy Fld} {f : Hy Arr} {F : Hy CFld} {r : Hy Journey}
namespace Launch
variable (s : Launch k n f F r)
include s

omit [Bench] [Stock] [Colors] [Fact Scale.Ok] [RibbonsOK] in
lemma cont : Ev (Continuous F) := s.fold.smooth.mono fun d => d.continuous

omit [Bench] [Stock] [Colors] [RibbonsOK] in
lemma size (z : Hy (V 4)) : Cost (4*Param.a+-A) (F z) :=
  (Cost.of_bound (s.fold.cost z).val).mono (by upar)

omit [Bench] [Stock] [Colors] [Fact Scale.Ok] [RibbonsOK] in
lemma damp {z : Hy (V 4)} : Cost 0 (r.cut z) :=
  (Cost.const (1:ℝ)).of_le (s.ok.cut.mono fun d => d.2 _)

lemma loc {u : Hy (V 4)} (hu : Cost nearσ u) :
    Ev (r.src.loc (k.cloth.patch u) = k.cloth.point u) := by
  filter_upwards [s.ok.src, s.l.cloth.unpack.halo (halo₀ hu)] with _ e p
  rw [e]; exact p

omit [Bench] [Stock] [Colors] [RibbonsOK] in
lemma cool {v : Hy (Ten ℂ)} (hv : ‖v‖ ≺[powb] 1) (z : Hy (V 4)) :
    Cost (1.99*A) (k.hIn ^ (-4*Param.a+2) • r.cut z • v) :=
  ((raised s.l.input (by upar)).cost.smul
    (s.damp.smul_left (Cost.of_bound
      (scaleOk.negl_iff.mp hv (4*Param.a+2*A) (by upar))))).mono (by upar)

variable [LiftAPI]

omit [Bench] [Stock] [Colors] [Fact Scale.Ok] [RibbonsOK] in
lemma lit : ∀ i : Fin 4, Lit k.w.src k.i i (lift f i) :=
  LiftAPI.lit (.const _) s.ball s.l.stamp.toStamp

lemma heat_source {u : Hy (V 4)}
    (h : Mic (0.8*σ0) k.cloth.mark (k.cloth.point u)) :
    Cost (1.99*A)
      (k.heat r F u - r.cut (k.cloth.patch u) • k.hIn ^ 2 •
        qRoot n (orient (lift f)) (k.point (k.cloth.offset u))) := by
  have t := s.fold.source s.lit _ h
  refine (s.cool t (k.cloth.patch u)).congr ?_
  filter_upwards [s.l.wave, s.l.input.pos, mark_eq (k := k)] with _ w pos me
  change 0 < k.hIn at pos
  rw [w, smul_comm (k.hIn^_) (r.cut _), smul_sub, smul_sub, smul_comm (r.cut _),
    smul_smul (k.hIn^_) (k.hIn^_),
    ← Real.rpow_add pos, show -4*Param.a+2+4*Param.a = (2:ℕ) by push_cast; ring,
    Real.rpow_natCast, Key.point, ← me]
  rfl

lemma cold [DeviceOK] [StampOK] [CanvasOK] [RootOK] {u : Hy (V 4)}
    (hu : Cost nearσ u) (h : ¬ Cost tempoσ u) :
    Cost (1.99*A) (k.heat r F u) := by
  rcases s.fold.tail s.lit (k.cloth.point u) with p|p
  · have t := s.l.fringe (s.l.offset_cost hu (.of_forall le_rfl))
      (fun z => h (z.congr (s.l.dye hu))) s.valid s.ball
    have q : Cost 0 (k.hIn ^ 2) := (s.l.input.cost.pow (.const 2)).mono (by upar)
    refine Cost.of_diff ?_ (s.heat_source (p.mono (by upar)))
    exact s.damp.smul_left (q.smul_left (Cost.of_bound (scaleOk.negl_iff.mp t _ (by upar))))
  exact s.cool p _

variable [WriterMap] [BuiltOK] [DeviceOK] [ScheduleOK] [StampOK] [CanvasOK] [ColorsOK]
variable [Driver] [Scope] [DriverOK] [DriverAgrees] [ScanAPI] [SpecTheory] [RootOK]

lemma bright_sum {u : Hy (V 4)} (hu : Cost tempoσ u) :
    Cost (1.99*A) (k.heat r F u - ∑ b ∈ inputs,
      k.pixelSum (k.reader n) f b
        (k.args (k.cloth.offset u)) (k.sketch (k.cloth.offset u))) := by
  have x := s.l.offset_cost hu (by upar)
  have m : Mic (0.8*σ0) k.cloth.mark (k.cloth.point u) :=
    mic ((x.mono (by upar)).of_eq (.of_forall (add_sub_cancel_left ..))) (by upar)
  have e : Ev (r.cut (k.cloth.patch u) = 1) :=
    s.ok.cut_one (mic (((s.l.patch_cost hu (by upar)).mono (by upar)).of_eq
      (.of_forall (sub_zero _))) (by upar))
  refine Cost.tri ?_ (s.l.ignition s.valid s.ball (x.mono (by upar)))
  exact (s.heat_source m).congr (e.mono fun p => by rw [p, one_smul])

lemma fire {u : Hy (V 4)} (hu : Cost tempoσ u) (i : SymIx) :
    Near (1.99*A) (k.heat r F u i)
      (∑ b ∈ inputs, k.pixelSum (k.reader n) f b (k.inside (k.T⁻¹ • u)) u i) := by
  have u₀ := hu.mono (show Ev (nearσ ≤ _) by upar)
  have y := s.l.inner ((s.l.T.inv.cost.smul hu).mono (by upar))
  have x := s.l.paper_offset u₀
  have d : Cost (200*A) (k.sketch (k.cloth.offset u) - u) := by
    apply vec
    intro j
    exact (s.l.sketch (s.l.offset_cost u₀ (.of_forall le_rfl)) j).symm.congr
      ((s.l.dye u₀).mono fun e => by rw [e]; rfl)
  have b := Near.sum (x := fun b => k.pixelSum (k.reader n) f b (k.args (k.cloth.offset u))
      (k.sketch (k.cloth.offset u)) i)
    (y := fun b => k.pixelSum (k.reader n) f b (k.inside (k.T⁻¹ • u)) u i) std_inputs fun b hb =>
    s.l.pixels (m := k.reader n) (wire_unit s.l.send s.valid) s.ball hb
      (y.of_diff (x.mono (by upar))) x d i
  have p := coord (s.bright_sum hu) i
  simp only [Pi.sub_apply, Finset.sum_apply] at p
  exact ⟨b.left.of_diff (p.mono (by upar)), b.right, p.tri (b.gap.mono (by upar))⟩

end Launch

/-! ## Model entry patch -/

end

section
variable [Built] [Device] [Pulp]

namespace Movie
variable [UIdx] (M : Movie) (k : Key)

open Micro

def page (x : Mono) (i : SymIx) (u : V 4) : ℂ :=
  ∑ b ∈ inputs, Split.patch k.plan (k.recipe (M.reels b)) (k.scene (M.f b)) k.T k.W x i u

def beam (x : Mono) (i : SymIx) (q : ℝ) (u : V 4) : ℂ :=
  cis (-(q*Split.charge u / k.hIn)) * M.page k x i u

structure Ready : Prop where
  ok : k.Valid
  rap : ∀ b ∈ inputs, ∀ j, Rapid (M.f b j)

variable {M} {k}
namespace Ready
variable (h : M.Ready k) (x : Mono) (i : SymIx) (q : ℝ)
include h

lemma cont : Continuous (M.beam k x i q) := by
  refine Continuous.mul ?_ (continuous_finsetSum _ fun b m =>
    Split.patch_cont (h.ok.scene (h.rap b m)) ..)
  unfold cis Split.charge
  fun_prop

lemma zero (u : V 4) (j : Fin 4) (p : 2*k.frame.HIn j < |u j|) :
    M.beam k x i q u = 0 :=
  mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b m =>
    Split.patch0 (h.ok.scene (h.rap b m)) _ _ _ _ p)

lemma patch_eq :
    M.patch k i x q = norming k.hIn ^ 4 * hintegral volume (M.beam k x i q) := by
  unfold Movie.patch
  simp only [Finset.sum_apply]
  rw [Finset.sum_congr rfl (fun b hb => h.ok.source_gate (M.reels b) (h.rap b hb) i x q),
    ← Finset.mul_sum, ← map_sum]
  refine congrArg (fun f => _ * hintegral volume f) ?_
  ext u
  rw [Finset.sum_apply, ← Finset.mul_sum]
  rfl

end Ready
end Movie

end

open Micro

lemma hint {f : V 4 → ℂ} {s : Set (V 4)} (hc : Continuous f) (hs : IsCompact s)
    (hf : ∀ x ∉ s, f x = 0) :
    hintegral volume f = ∫ u in s, f u :=
  (hintegral_eq _ (hc.integrable_of_hasCompactSupport (.intro hs hf))).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero hf).symm

def reading [UIdx] (r : Journey) (F : CFld) (x : Mono) (i : SymIx) (q : ℝ) (z : V 4) :=
  cis (-(q*label z/r.h)) * (mon x (transverse z) * trigger r F z i)

def opened [UIdx] (h : Hinge) (r : Journey) (F : CFld)
    (x : Mono) (i : SymIx) (q : ℝ) (u : V 4) :=
  norming r.h * (h.jac u • reading r F x i q (h.patch u))

/-- Regularity and domain hypotheses for the moment integrals. -/
structure Window [UIdx] (h : Hinge) (r : Journey) (F : CFld) (s : Set (V 4)) : Prop where
  compact : IsCompact s
  diff : ∀ u ∈ s, DifferentiableAt ℝ h.patch u
  jac : ContinuousOn h.jac s
  inj : InjOn h.patch s
  covers : ∀ z, r.cut z ≠ 0 → z ∈ h.patch '' s
  cont : Continuous (trigger r F)

namespace Window
variable [UIdx] {h : Hinge} {r : Journey} {F : CFld} {s : Set (V 4)}
variable (w : Window h r F s) (x : Mono) (i : SymIx) (q : ℝ)
include w

lemma patch : ContinuousOn h.patch s :=
  fun u m => (w.diff u m).continuousAt.continuousWithinAt

lemma read : Continuous (reading r F x i q) := by
  have c := w.cont
  unfold reading mon cis
  simp only [Taylor.powMon_eq_prod]
  have h : Continuous label := continuous_apply _
  have t : ∀ j, Continuous (fun z => transverse z j) := by
    intro j
    refine Fin.cases (continuous_apply _) (fun _ => continuous_apply _) j
  fun_prop

lemma entry :
    moments r.h label transverse (fun z => trigger r F z i) x q =
      ∫ u in s, opened h r F x i q u := by
  change _ * hintegral volume (reading r F x i q) = _
  rw [hint (w.read ..) (w.compact.image_of_continuousOn w.patch),
    integral_image_eq_integral_abs_det_fderiv_smul _ w.compact.measurableSet
      (fun u m => (w.diff u m).hasFDerivAt.hasFDerivWithinAt) w.inj,
    ← integral_const_mul]
  · rfl
  intro z hz
  have t : r.cut z = 0 := not_ne_iff.mp (mt (w.covers z) hz)
  simp [reading, trigger, t]

lemma smooth : ContinuousOn (opened h r F x i q) s :=
  continuousOn_const.mul (w.jac.smul ((w.read ..).comp_continuousOn w.patch))

lemma diff_entry [Built] [Device] [Pulp] {M : Movie} {k : Key} (p : M.Ready k)
    (t : ∀ u ∉ s, M.beam k x i q u = 0) :
    moments r.h label transverse (fun z => trigger r F z i) x q - M.patch k i x q =
      ∫ u in s, opened h r F x i q u - norming k.hIn ^ 4 * M.beam k x i q u := by
  rw [w.entry, p.patch_eq, hint (p.cont ..) w.compact t,
    ← integral_const_mul, ← integral_sub]
  · exact (w.smooth x i q).integrableOn_compact w.compact
  · exact (continuousOn_const.mul (p.cont ..).continuousOn).integrableOn_compact w.compact

end Window

/-! ## Normalizing -/

namespace Key
variable [UIdx] [Built] [Device] (k : Key)

lemma ratio (hi : 0 < k.hIn) (ho : 0 < k.h) :
    norming k.h * (k.h ^ (-4*Param.a-1) : ℝ) =
      norming k.hIn ^ 4 * k.gain * (k.hIn ^ (-4*Param.a+2) : ℝ) := by
  have a : k.h ^ (-4*Param.a-1) = (k.h ^ (4*Param.a+2))⁻¹ * k.h := by
    rw [← Real.rpow_neg ho.le, ← Real.rpow_add_one ho.ne']
    ring_nf
  have b : k.hIn ^ (-4*Param.a+2) = (k.hIn ^ (4*Param.a+2))⁻¹ * k.hIn^4 := by
    rw [← Real.rpow_neg hi.le, ← Real.rpow_natCast, ← Real.rpow_add hi]
    ring_nf
  rw [gain, Real.div_rpow hi.le ho.le, a, b]
  unfold norming
  norm_cast
  field_simp

variable [Ribbons]

/-- Contribution to a gate moment, pulled to input labels and normalized.
This uses the actual source; compare against `Movie.beam`. -/
def flake (r : Journey) (F : CFld) (x : Mono) (i : SymIx) (q : ℝ) (u : V 4) : ℂ :=
  let z := k.cloth.patch u
  cis (-(q*label z / k.h)) *
    (k.gain * (k.cloth.jac u : ℂ) * mon x (transverse z) * k.heat r F u i)

lemma flake_eq (hi : 0 < k.hIn) (ho : 0 < k.h) {r : Journey} (F : CFld)
    (x : Mono) (i : SymIx) (q : ℝ) (u : V 4) (hw : r.h = k.h)
    (e : r.src.loc (k.cloth.patch u) = k.cloth.point u) :
    opened k.cloth r F x i q u = norming k.hIn ^ 4 * k.flake r F x i q u := by
  unfold opened reading trigger flake heat
  simp only [e, hw, Pi.smul_apply, Complex.real_smul]
  rw [mul_left_comm (mon _ _), mul_left_comm (cis _), mul_left_comm (k.cloth.jac u : ℂ),
    ← mul_assoc, k.ratio hi ho]
  ac_rfl

end Key

/-! ## The tray of integration -/

variable [Scale] [Fact Scale.Ok]

/-- Integrate on a closed ball covering even the enter-aperture
calculation. -/
def tray : Hy (Set (V 4)) := Metric.closedBall 0 (hh ^ nearσ)

lemma on_tray {u : Hy (V 4)} (hu : Cost (0.5*σ0) u) : Ev (u ∈ tray) :=
  (hu.norm_lt (.base nearσ) (by upar) (by upar) (by upar)).mono
    fun h => mem_closedBall_zero_iff.mpr h.le

lemma tray_cost {u : Hy (V 4)} (hu : Ev (u ∈ tray)) : Cost nearσ u :=
  (ExactCost.base _).cost.of_le (hu.mono mem_closedBall_zero_iff.mp)

lemma tray_integral {f : Hy (V 4 → ℂ)} {a : Hy ℝ}
    (hf : ∀ u : Hy (V 4), Cost nearσ u → Cost a (f u)) :
    Cost a (∫ u in tray, f u) := by
  refine (bounded_integral (f := tray.indicator f) (.const 1) ?_ ?_).congr
    (.of_forall (integral_indicator measurableSet_closedBall))
  · have e := (ExactCost.base nearσ).cost.lt (.const one_pos) (by upar) (by upar) (by upar)
    exact e.mono fun p u hu =>
      indicator_of_notMem (mt mem_closedBall_zero_iff.mp (p.trans hu).not_ge) _
  intro u
  by_cases m : Ev (u ∈ tray)
  · exact (hf u (tray_cost m)).of_eq (m.mono fun t => indicator_of_mem t _)
  exact .of_zero ((ev_not.mpr m).mono fun t => indicator_of_notMem t _)

lemma tray_cover {h : Hy Hinge} (p : Hinge.Logic h) {z : Hy (V 4)}
    (hz : Cost (0.5*σ0) z) : Ev (z ∈ h.patch '' tray) := by
  have loc : Ev ((h.arm none).loc 0 = h.mark) := by
    filter_upwards [p.unpack.halo (halo₀ Cost.zero), p.point_zero, p.patch_zero] with _ a b c
    rwa [b,c] at a
  have v := hz.mono (show Ev (nearσ ≤ _) by upar)
  have d : Cost (0.5*σ0) ((h.arm none).loc z - h.mark) := by
    have t := (p.arm_out.loc_lip (halo v) (halo Cost.zero)).mono level_le_sub
    simp only [sub_zero] at t
    exact (Cost.of_bound (t.trans hz.bound)).congr (loc.mono fun e => by rw [e])
  have f : Fine (fun x => h.U (h.mark+x)) := by
    intro x hx
    refine ((p.U.halo ?_).comp_add_left _).of_le (.of_forall (Nat.sub_le ..))
    simpa
  have m := on_tray (f.move (by simpa using p.U_zero) d (by upar))
  simp only [add_sub_cancel] at m
  exact filter_all _ => ⟨_, ¡m, ¡(p.patch_right.halo (halo₀ v))⟩

section
variable [Built] [Device] [Program] [Annual] [Schedule] [Ribbons] [Drum] [Quartic] [Ink]
variable [Bench] [Stock] [Colors] [RibbonsOK]
variable {k : Hy Key} {n : Hy Fld} {f : Hy Arr} {F : Hy CFld} {r : Hy Journey}
namespace Launch
variable (s : Launch k n f F r)
include s

omit [Bench] [Stock] [Colors] [Fact Scale.Ok] [RibbonsOK] in
lemma thin {z : Hy (V 4)} (hz : Ev (r.cut z ≠ 0)) :
    Cost (0.5*σ0) z := by
  simpa using Cost.of_bound (s.ok.cut_support hz).2

lemma trigger_c : Ev (Continuous (trigger r F)) := by
  have supp : Ev (∀ z ∉ tray, trigger r F z = 0) := by
    refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    have p : Ev (r.cut z = 0) :=
      not_not.mp fun t => ev_not.mp hz (on_tray (s.thin (ev_not.mpr t)))
    exact p.mono fun e => by simp [trigger, e]
  simp only [continuous_iff_continuousAt]
  refine ev_forall.mpr fun z => ?_
  by_cases t : Ev (z ∈ tray)
  · filter_upwards [s.l.cloth.arm_out.loc_cd.halo (halo₀ (tray_cost t)),
      s.ok.src, s.cont, s.ok.cut] with _ d e c a
    unfold trigger
    rw [e]
    exact (a.1.continuousAt.smul (c.continuousAt.comp d.continuousAt)).const_smul
      (r.h ^ (-4*Param.a-1))
  filter_upwards [ev_not.mpr t, supp] with _ t h
  exact continuousAt_const.congr
    ((Metric.isClosed_closedBall.isOpen_compl.eventually_mem t).mono fun u m => (h u m).symm)

lemma window : Ev (Window k.cloth r F tray) := by
  have d := s.l.cloth
  have diff : Ev (∀ u ∈ tray, DifferentiableAt ℝ k.cloth.patch u) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun t => (fine d.patch).diff (tray_cost t)
  have jac : Ev (∀ u ∈ tray, ContinuousAt k.cloth.jac u) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun t => s.l.jac_fine.cont (tray_cost t)
  have left : Ev (∀ u ∈ tray, k.cloth.U ((k.cloth.arm none).loc (k.cloth.patch u)) = u) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun t => d.patch_left.halo (halo₀ (tray_cost t))
  have cover : Ev (∀ z, r.cut z ≠ 0 → z ∈ k.cloth.patch '' tray) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun t => tray_cover d (s.thin t)
  filter_upwards [diff, jac, left, cover, s.trigger_c] with _ a b c e f
  refine ⟨isCompact_closedBall .., a, fun u h => (b u h).continuousWithinAt, ?_, e, f⟩
  intro u hu v hv h
  rw [← c u hu, ← c v hv, h]

end Launch
end

lemma Near.lower {x y : Hy ℂ} {a b : Hy ℝ} (h : Near a x y) (p : Ev (b ≤ a)) :
    Near b x y := ⟨h.left, h.right, h.gap.mono p⟩

lemma Movie.span [Built] [Device] [Pulp] {k : Hy Key} {M : Hy Movie}
    (m : Ev (M.Ready k)) (g : Gearing k) (x : Hy Mono) (i : Hy SymIx) (q : Hy ℝ)
    {u : Hy (V 4)} (p : Ev (M.beam k x i q u ≠ 0)) :
    Cost tempoσ u := by
  refine vec fun j => ?_
  have b : Cost tempoσ (2*k.frame.HIn j) :=
    ((Cost.const (2:ℝ)).mul_left (g.lift j).cost).mono (by upar [ap_limits (Gearing.feeder k j)])
  exact b.of_le (filter_all _ => le_of_not_gt fun t => (¡p) ((¡m).zero x i q u j t))

/-! ## Actual movie and entry comparison -/

namespace Key
variable [Built] [Device] [Bench] [Stock] [Colors] [Annual] [Driver] [Ink] [UIdx]

def duplicate (k : Key) (m : Fld) (r : Journey) (b : Input) : Reel :=
  { k.clean m b with row := fun j => (r.spool j).coeff }

def movie (k : Key) (n : Fld) (f : Arr) (r : Journey) : Movie where
  reels := k.duplicate (k.reader n) r
  signal := fun j => f k.i ⟨k.w.src, j⟩

end Key

variable [Built] [Device] [Program] [Annual] [Schedule] [Ribbons] [Drum] [Quartic] [Ink]
variable [Bench] [Stock] [Colors] [Driver]
variable {k : Hy Key} {n : Hy Fld} {f : Hy Arr} {F : Hy CFld} {r : Hy Journey}
namespace Launch
variable (s : Launch k n f F r)
include s

omit [Fact Scale.Ok] in
lemma ready [BuiltOK] : Ev ((k.movie n f r).Ready k) := by
  have p : Ev (∀ b ∈ inputs, ∀ i, Rapid (k.desk f b i)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun t => (s.l.desk s.ball t).rapid
  exact filter_all _ => ⟨¡s.l.valid, ¡p⟩

variable [ScanAPI]

omit [Bench] [Stock] [Colors] [Driver] [Fact Scale.Ok] in
lemma reader : ReadCost 0 (k.reader n) := wire_unit s.l.send s.valid

variable [Pulp] [Scope] [DriverOK] {x : Hy Mono} (hx : Ev (x ∈ rows order))
include hx

lemma page (i : SymIx) (u : Hy (V 4)) :
    Ev ((k.movie n f r).page k x i u = k.back x (k.T⁻¹ • u) *
      ∑ b ∈ inputs, k.pixelSum (k.reader n) f b (k.inside (k.T⁻¹ • u)) u i) := by
  have sh : Ev (∀ b ∈ inputs, Tagged.Shape (strikeCap-1) Finset.univ
      (k.lyric (k.reader n) b x i)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hb => s.l.sheet s.reader hb hx i
  filter_upwards [s.l.valid, sh] with _ v sh
  rw [Movie.page, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b hb =>
    peg_sum (sh b hb) v.strike_pos (k.scene (k.desk f b)) k.T k.W u

variable [WriterMap] [BuiltOK] [DeviceOK] [ScheduleOK] [StampOK] [CanvasOK] [ColorsOK]
variable [DriverAgrees] [SpecTheory] [RootOK] [RibbonsOK] [LiftAPI]
variable {q : Hy ℝ} (hq : Cost 0 q)
include hq

lemma flake (i : SymIx) {u : Hy (V 4)} (hu : Cost nearσ u) :
    Cost (1.99*A) (k.flake r F x i q u - (k.movie n f r).beam k x i q u) := by
  have p : Ev (1.99*(A:ℝ) ≤ 100*A) := by upar
  have a := (s.l.phase hu hq).lower p
  have b := (s.l.paper_back hu (rows_std.of_mem_fs hx)).lower p
  by_cases h : Cost tempoσ u
  · exact (a.mul (b.mul (s.fire h i))).gap.of_eq
      ((s.page hx i u).mono fun e => by rw [Movie.beam, e]; rfl)
  · refine (a.left.mul_left (b.left.mul_left (coord (s.cold hu h) i))).sub (.of_zero ?_)
    exact not_not.mp fun t => h (Movie.span s.ready s.l.toGearing _ _ _ (ev_not.mpr t))

lemma resid (i : SymIx) {u : Hy (V 4)} (hu : Cost nearσ u) :
    Cost (1.981*A) (opened k.cloth r F x i q u -
      norming k.hIn ^ 4 * (k.movie n f r).beam k x i q u) := by
  refine ((((norming_cost s.l.input).pow (.const 4)).mul (s.flake hx hq i hu)).mono
    (by upar)).of_eq ?_
  filter_upwards [s.l.input.pos, s.l.h.pos, s.ok.wave, s.loc hu] with _ a b c d
  rw [k.flake_eq a b F x i q u c d, mul_sub]
  rfl

theorem entry (i : Hy SymIx) :
    Cost (1.981*A) (moments r.h label transverse (fun z => trigger r F z i) x q -
      (k.movie n f r).patch k i x q) := by
  have t : Ev (∀ u ∉ tray, (k.movie n f r).beam k x i q u = 0) := by
    refine ev_forall.mpr fun u => ev_imp.mpr fun m => ?_
    by_contra e
    have c := Movie.span s.ready s.l.toGearing x i q (ev_not.mpr e)
    exact ev_not.mp m (on_tray (c.mono (by upar)))
  refine Cost.of_eq (tray_integral ?_) (filter_all _ => (¡s.window).diff_entry x i q ¡s.ready ¡t)
  intro u hu
  exact coord (vec (f := fun j => opened k.cloth r F x j q u -
    norming k.hIn ^ 4 * (k.movie n f r).beam k x j q u)
      (fun j => s.resid hx hq j hu)) i

end Launch

end

section

open Ultra Param Cal Code Stab EAlg Split Quad Pass Paths
open Set MeasureTheory
open Ultra.Budget (level)
open scoped ContDiff FastInstances

/-! ## Sessions on the powered wire -/

variable [Built] [Device] [Program] [Annual] [Schedule]
variable [Scale] {k : Hy Key}

lemma Licensed.focus (l : Licensed k) {n : Hy ℕ} (hn : Ev (n < k.last)) :
    Ev (∀ p, lbl p + (k.rc.focus (layout.link k.path n)).poly p =
      k.readLabel n (lbl p) + Pulp.well (k.lens n) (Shine.tilt k.path k.i n) k.h (lbl p) (sp p)) := by
  let e : Hy Link := layout.link k.path n
  have b : Ev (e.src.bank = Calendar.bank k.out) := l.node n
  filter_upwards [hn, l.valid, l.outside.live.lens (l.link hn), l.link hn,
    l.outside.operation, b, l.outside.Q, l.outside.wave] with _ h v t m op b q w
  intro p
  let f := k.rc.focus e
  have d : k.readLabel n (lbl p) = lbl p + (f.shift + f.dil * lbl p) := by
    rw [Key.readLabel]
    split
    · rename_i hn
      obtain ⟨x,y⟩ := op e m b k.w ((v.operation h k.w).mpr ⟨hn, rfl⟩)
      change f.shift = k.frame.ξ at x
      change f.dil = k.frame.d at y
      rw [x,y]; ring
    · rename_i hn
      have z : ¬ (f.shift ≠ 0 ∨ f.dil ≠ 0) := fun p => by
        obtain ⟨g,r⟩ := t.operation p
        exact hn ((v.operation h g).mp r).1
      push Not at z
      rw [z.1, z.2]; ring
  dsimp only [e] at b
  rw [d]
  simp only [Focus.poly, t.D, t.m, t.lin, t.quad, t.defocus, b, q, w, v.lens h, add_zero]
  change _ + (_ + (f.shift + f.dil * lbl p)) = _
  rw [add_comm _ (f.shift + _), ← add_assoc]
  rfl

variable [Fact Scale.Ok] [Ribbons] [Drum] [Quartic] [Ink]
variable [Bench] [Stock] [Colors] [Driver]
variable {n : Hy Fld} {f : Hy Arr} {F : Hy CFld} {r : Hy Journey}
namespace Launch
variable (s : Launch k n f F r)
include s

lemma twin (b : Hy Input) {j : Hy ℕ} (hj : Ev (j < k.last)) :
    Twin k (k.duplicate (k.reader n) r b) j (arrival r j) := by
  have a : Ev (j+1 < layout.len k.w) := hj.mono fun h => by rw [← k.len]; exact Nat.succ_lt_succ h
  have ap {p : Hy Vec} (h : Ev (InAperture k.h p)) : Ev (InAperture r.h p) := by
    filter_upwards [s.ok.wave,h] with _ w p
    rw [w]; exact p
  refine ⟨ev_forall.mpr fun p => ev_imp.mpr fun h =>
    (s.ok.phase a (ap h)).1.mono (fun d => (continuous_apply 0).continuousAt.add d.continuousAt),
    fun p h => ?_⟩
  refine ((Cost.of_bound (s.ok.phase a (ap h)).2.val).mono (by upar)).congr ?_
  filter_upwards [s.l.focus hj] with _ e
  change _ - (k.rc.focus (layout.link k.path j)).poly p = _ - _
  unfold arrival
  rw [show k.ideal (k.duplicate (k.reader n) r b) j p = _ from (e p).symm, add_sub_add_left_eq_sub]

open scoped Matrix.Norms.Elementwise FastInstances.Elementwise in
lemma perturb (b : Hy Input) :
    Perturb k throughCost (k.duplicate (k.reader n) r b) (k.clean (k.reader n) b) := by
  intro j x hj hx i l
  have a : Ev (j < layout.len k.w) := hj.mono fun h => by rw [← k.len]; exact Nat.lt_succ_of_le h
  have d : Ev (x.card ≤ inkDepth) :=
    (hx.and (by upar)).mono fun p => p.1.trans p.2
  have p := Cost.of_bound (s.ok.ink a d)
  change Cost throughCost
    (((k.duplicate (k.reader n) r b).row j x - (k.clean (k.reader n) b).row j x) i l)
  exact (p.mono (by upar)).of_norm_le (.of_forall (Matrix.norm_entry_le_entrywise_sup_norm _))

variable [Scope] [Shapes] [Pilot] [Paint] [Pulp] [ShineOK]
variable [ColorsOK] [DriverOK] [InkOK] [ScanAPI]

lemma clean {b : Hy Input} (hb : Ev (b ∈ inputs)) :
    Loaded k (k.clean (k.reader n) b) :=
  s.l.loaded s.reader hb

lemma loaded {b : Hy Input} (hb : Ev (b ∈ inputs)) :
    Loaded k (k.duplicate (k.reader n) r b) where
  toGearing := s.l.toGearing
  tilt := (s.clean hb).tilt
  clear := (s.clean hb).clear
  fee := (s.clean hb).fee
  row hj hx i l := ((s.clean hb).row hj hx i l).of_diff ((s.perturb b hj hx i l).mono (by upar))
  gate := (s.clean hb).gate

variable [WriterMap] [BuiltOK] [DeviceOK] [ScheduleOK] [StampOK] [CanvasOK]
variable [DriverAgrees] [SpecTheory] [RootOK] [RibbonsOK] [LiftAPI]

theorem session : Session n k r F (k.movie n f r) where
  rc := s.ok
  live hb := ⟨s.loaded hb, (s.l.desk s.ball hb).band_in⟩
  row _ _ _ := .of_forall rfl
  phase _ _ h := s.twin _ h
  cont := s.cont
  size := s.size
  entry hx _ := s.entry hx
  trigger_c := s.trigger_c

variable [PulpOK]

theorem through {v : Hy ℝ} {Y : Hy Vec} (hv : Cost pin v) (hy : Cost σ0 Y) :
    Cost throughCost (k.cape k.last v •
      (r.last k.path F v Y -
        stageOut k.h (play k.frame (k.write (k.reader n)) (k.movie n f r).signal) v Y)) :=
  s.session.transfer (fun b hb =>
    (s.loaded hb).compare (s.clean hb) (s.perturb b) (.of_forall rfl) (.of_forall rfl)) hv hy

end Launch

end
section
open scoped Ultra.Grow

open Ultra Param Cal Code Stab EAlg Split Quad Pass Paths
open Set MeasureTheory
open Ultra.Budget (level)
open scoped ContDiff FastInstances

/-! ## Rendering at a receiving terminal -/

lemma play_restrict [UIdx] (F : Frame) (r : Alt → Table) (g : Fin 4 → Signal)
    (c : Chan) (hc : c ∈ channels) :
    play F (restrict (∑ a, r a)) g c = (∑ a, play F (r a) g) c := by
  rw [Finset.sum_apply]
  unfold play
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [restrict, ite_eq_left ⟨hc, hi, hp⟩]
  simp only [Finset.sum_apply]
  exact (map_sum (termLM F p _) _ _).symm

lemma inv_cost [Scale] [Fact Scale.Ok] {v b : Hy ℝ}
    (h : hh ^ (-b) ≲[sub] v) : Cost b v⁻¹ := by
  have z := (ExactCost.base (-b)).inv
  simp only [neg_neg] at z
  exact Cost.of_real (Budget.Bound.trans (by ugrow [h,(ExactCost.base (-b)).pos]) z.upper)

variable [Built] [Device] [Annual] [Ribbons]

lemma core_eq [UIdx] (g i j h x) :
    corePort g i j h x =
      Spec.lip g i j ((inFace g i j).phase x) •
        stageOut (gateH g i) h ((inFace g i j).phase x) (sideCoord (inFace g i j) x) := by
  funext p
  simp only [corePort_apply, Complex.real_smul, Pi.smul_apply, stageOut_eq]
  rfl

open Ribbons (mark)
section

variable [Scale]

structure Spot (g : Hy Gate) (i : Hy ℤ) (j : Fin 4) (x : Hy (V 4)) (b : Hy ℝ) : Prop where
  stamp : Stamp g i
  here : Mic σ0 (mark g i) x
  fee : Ev (b = 0) ∨
    Ev (g.kind = .write) ∧ EnvTag j ((inFace g i j).phase x) b

variable {g : Hy Gate} {i : Hy ℤ} {j : Fin 4} {x : Hy (V 4)} {b : Hy ℝ}

omit [Ribbons] in
lemma lip_cost (v : Hy ℝ) : Cost 0 (Spec.lip g i j v) :=
  .of_one (Spec.lip_bound ..)

omit [Annual] in
lemma Spot.std_cost (p : Spot g i j x b) : Std YY b := by
  rcases p.fee with e|⟨_, e | ⟨_, c, s, _, _, t⟩⟩
  · exact (Std.const 0).congr (e.mono Eq.symm)
  · exact (Std.const 0).congr (e.mono Eq.symm)
  exact Std.congr (by ustd [s, show Std YY σE from by upar, show Std YY S from by upar])
    (t.mono Eq.symm)

lemma Spot.coords [Program] [Bench] [Stock] [Colors] [StampOK] [RibbonsOK]
    (p : Spot g i j x b) :
    Cost σ0 ((inFace g i j).phase x) ∧ Cost σ0 (sideCoord (inFace g i j) x) := by
  have c := p.stamp.inCenter j
  have f := (in_soft p.stamp j).sharp
  have z := ((RibbonsOK.sharp p.stamp.alive).ingress p.stamp.mem).U_zero
  have z' : Ev ((inFace g i j).phase (inFace g i j).center = 0) := filter_all _ =>
    by rw [¡c]; exact congrFun ¡z j
  have h := (Mic.of_eq c).trans p.here
  have a := h.smaller (halo_lipschitz (fun _ e => (f.phase.halo e).of_le (by upar))
    h.tiny ((Mic.refl (p := 0) _).tiny))
  refine ⟨(Cost.of_bound a.bound).congr (z'.mono fun t => by rw [t, sub_zero]), ?_⟩
  apply Cost.of_bound
  simpa only [sub_zero] using (side_mic f h).bound

variable [Fact Scale.Ok] [BuiltOK] [Program] [Schedule] [WriterMap]
variable [DeviceOK] [ScheduleOK] [AnnualOK] [Drum] [Quartic] [Ink]
variable {k : Hy Key} {n : Hy Fld} {f : Hy Arr} {F : Hy CFld} {r : Hy Journey}

namespace Launch
variable (s : Launch k n f F r) (p : Spot g i j x b)
variable (d : Ev (k.w.dst = ⟨g,j⟩)) (rc : Recv k.w i k.i k.y)

omit [Ribbons] [Fact Scale.Ok] [Drum] [Quartic] [Ink] in
include rc d in
lemma wave : Ev (gateH g i = k.h) :=
  recv_wave rc (d.mono (congrArg Terminal.gate))

omit [WriterMap] [DeviceOK] [ScheduleOK] [AnnualOK] in
include s p d in
lemma cape_inv : Cost b (k.cape k.last ((inFace g i j).phase x))⁻¹ := by
  refine Cost.of_eq (x := (veil k.frame.H (trainK k.w.dst) ((inFace g i j).phase x))⁻¹) ?_
    (filter_all _ => by rw [Key.cape, (¡s.l.valid).load_last])
  apply inv_cost
  rcases p.fee with e|⟨w,t⟩
  · exact .of_abs_le (e.mono fun t => by
      rw [t, neg_zero, Real.rpow_zero, abs_one]
      exact (veil_ge ..).trans (le_abs_self _))
  exact env_weight (mem_dst s.l.send.mem) (filter_all _ => by rw [¡d]; exact ¡w)
    (d.mono (congrArg Terminal.slot)) t s.l.receiver.same

include s p d rc

lemma edge (h : Ev (Spec.lip g i j ((inFace g i j).phase x) ≠ 1)) :
    Cost (throughCost+b) (r.last k.path F ((inFace g i j).phase x) (sideCoord (inFace g i j) x)) := by
  let q : Hy ℝ := k.h ^ liftσ k.ap
  have c : ExactCost (liftσ k.ap) q := raised s.l.h (std_liftσ _)
  have t : Ev (k.w.dst.gate.kind ≠ .write ∧ q ≤ |((inFace g i j).phase x)|) := by
    filter_upwards [d, wave d rc, h, c.pos] with _ e w h q0
    have z : (gateH g i ^ liftσ (layout.aperture ⟨g,j⟩)) = q := by
      rw [w, ← e]; rfl
    rw [Spec.lip, z] at h
    split at h
    · rename_i gl
      rw [e]
      refine ⟨?_, le_of_not_gt fun t => h (win_one ?_)⟩
      · simpa [Gate.shelf] using gl
      rw [abs_div, abs_of_pos q0, div_le_one q0]; exact t.le
    exact (h rfl).elim
  have w : hh ^ liftσ k.ap ≲[sub] |((inFace g i j).phase x)| :=
    c.lower.trans (.of_le (c.pos.mono le_of_lt) t.right)
  have a := (s.ok.tail t.left s.cont (by upar) (fun z => (s.size z).bound) w
    (sideCoord (inFace g i j) x)).val
  rcases p.fee with e|⟨e,_⟩
  · exact (Cost.of_bound a).mono (by upar [e])
  · exfalso
    obtain ⟨_, h,d,e⟩ := (t.left.and (d.and e)).exists
    rw [d] at h; exact h e

lemma discard : Cost (throughCost+b) ((1-Spec.lip g i j ((inFace g i j).phase x)) •
    r.last k.path F ((inFace g i j).phase x) (sideCoord (inFace g i j) x)) := by
  by_cases h : Ev (Spec.lip g i j ((inFace g i j).phase x) = 1)
  · exact .of_zero (h.mono fun e => by rw [e, sub_self, zero_smul])
  exact ((Cost.const _).sub (lip_cost ((inFace g i j).phase x))).smul_left
    (s.edge p d rc (ev_not.mpr h))

variable [Bench] [Stock] [Colors] [Driver]
variable [Scope] [Shapes] [Pilot] [Paint] [Pulp] [ShineOK]
variable [ColorsOK] [DriverOK] [InkOK] [ScanAPI] [PulpOK]
variable [StampOK] [CanvasOK] [DriverAgrees] [SpecTheory] [RootOK] [RibbonsOK] [LiftAPI]

lemma receiver :
    Cost (throughCost+b)
      (deliver (inFace g i j) (r.last k.path F) x -
        corePort g i j (play k.frame (k.write (k.reader n)) (k.movie n f r).signal) x) := by
  have z := s.through (p.coords.1.mono (by upar)) p.coords.2
  have c : Cost 0 (Spec.lip g i j ((inFace g i j).phase x)) := lip_cost _
  refine ((s.discard p d rc).add
    (c.smul_left (((s.cape_inv p d).smul z).mono
      (.of_forall (add_comm _ _).le)))).congr ?_
  filter_upwards [wave d rc] with _ w
  rw [inv_smul_smul₀ (ne_of_gt (zero_lt_one.trans_le (Key.cape_ge ..))), sub_smul, one_smul,
    smul_sub, sub_add_sub_cancel, core_eq, w]
  rfl

end Launch

/-- Simultaneous journey data at a receiver. -/
structure Fleet (t : Hy Terminal) (i : Hy ℤ) (n : Hy Fld) (f : Hy Arr)
    (G : Hy (Gate → ℤ → CFld)) (R : Hy (Route → Journey)) : Prop where
  valid : ValidN n
  ball : ArrBall 0 f
  fold (g : Hy Gate) (k : Hy ℤ) : StampOn .logic g k → Ev (emit g k ≠ none) →
    SentFold 0 n (lift f) g k (G g k)
  ok (p : Hy Route) (k : Hy ℤ) (y : Hy ℕ) : Ev (p.wire.dst = t) →
    Recv p.wire i k y → JourneyOK n k y p (R p)

variable [WireOK]
variable {G : Hy (Gate → ℤ → CFld)} {R : Hy (Route → Journey)}

namespace Fleet
variable (h : Fleet ⟨g,j⟩ i n f G R)
include h

omit [Fact Scale.Ok] in
lemma launch (d : Ev (k.w.dst = ⟨g,j⟩)) (rc : Recv k.w i k.i k.y) :
    Launch k n f (G k.w.src k.i) (R k.path) :=
  have l : Licensed k := license rc.sends
  ⟨l, h.valid, h.ball, h.fold _ _ l.stamp
    (l.send.emits.eq.mono fun e => by simp [e]), h.ok _ _ _ d rc⟩

variable [Bench] [Stock] [Colors] [Driver]
variable [Scope] [Shapes] [Pilot] [Paint] [Pulp] [ShineOK]
variable [ColorsOK] [DriverOK] [InkOK] [ScanAPI] [PulpOK]
variable [StampOK] [CanvasOK] [DriverAgrees] [SpecTheory] [RootOK] [RibbonsOK] [LiftAPI]
variable [Cabinet] [Installed]
variable (p : Spot g i j x b)
include p

lemma parcel_paid (w : Hy Wire) (mw : Ev (w ∈ layout.wires)) (d : Ev (w.dst = ⟨g,j⟩)) :
    Cost (throughCost+b)
      (deliver (inFace g i j) (parcel w i G R) x - corePort g i j (line w i n f) x) := by
  by_cases z : Ev (recv w i = none)
  · exact .of_zero (z.mono fun z => by simp [parcel, line, z])
  obtain ⟨u,e⟩ := ev_exists.mp ((ev_not.mpr z).mono fun ne => Option.ne_none_iff_exists'.mp ne)
  have rc : Recv w i u.1 u.2 := ⟨mw, p.stamp.alive, e⟩
  let t : Hy (Alt → Table) :=
    fun a => (keyFor w u.1 u.2 a).write (wireReader w u.1 u.2 n)
  let y : Hy (Alt → Signal) := fun a =>
    play (pulseFrame w u.2) (t a) (fun l => f u.1 ⟨w.src,l⟩)
  let M : Hy (Alt → Msg) := fun a =>
    (R ⟨w,a⟩).last ⟨w,a⟩ (G w.src u.1)
  have c : Ev (corePort g i j (line w i n f) = corePort g i j (∑ a, y a)) := by
    filter_upwards [Installed.records rc.sends, rc.eq] with _ e v
    refine corePort_congr _ _ _ fun i hi => ?_
    simp only [line, v, shot, Spec.patch, e]
    exact play_restrict _ t _ i hi
  refine (Cost.sum_diff (.const Finset.univ)
    (f := fun a => deliver (inFace g i j) (M a) x)
    (g := fun a => corePort g i j (y a) x)
    (fun a _ => (h.launch (k := keyFor w u.1 u.2 a) d rc).receiver p d rc)).of_eq ?_
  filter_upwards [c,rc.eq] with _ c v
  simp only [c, parcel, v, map_sum, Finset.sum_apply]
  rfl

lemma done :
    Cost (throughCost+b)
      (stampCut σ0 g i x • deliver (inFace g i j) (manifest ⟨g,j⟩ i G R) x -
        render g i (update n f) j x) := by
  simp only [render_apply, port_apply, update, manifest, map_sum, Finset.sum_apply, ← smul_sub]
  have sg := (BuiltOK.std_layout.map (·.gates)).of_mem_fs p.stamp.mem
  have sw := BuiltOK.std_layout.map₂ sg (fun l g => l.wires.filter fun w => w.dst = ⟨g,j⟩)
  have c : Cost 0 (stampCut σ0 g i x) := .of_one (Spec.cut_bound ..)
  refine c.smul_left (Cost.sum_diff sw fun w hw => ?_)
  have m := hw.mono fun z => Finset.mem_filter.mp z
  exact h.parcel_paid p w m.left m.right

end Fleet
end

variable [BuiltOK] [Program] [Schedule] [WriterMap]
variable [DeviceOK] [ScheduleOK] [AnnualOK] [Drum] [Quartic] [Ink]
variable [Bench] [Stock] [Colors] [Driver]
variable [Scope] [Shapes] [Pilot] [Paint] [Pulp] [ShineOK]
variable [ColorsOK] [DriverOK] [InkOK] [ScanAPI] [PulpOK]
variable [StampOK] [CanvasOK] [DriverAgrees] [SpecTheory] [RootOK] [RibbonsOK] [LiftAPI]
variable [WireOK] [Cabinet] [Installed] [Signals] [RouteAPI]

theorem intertwine : Intertwine where
  agree {_} {n} hn {f} hf {s g i} h {x} hx j {b} hb := by
    have : Fact Scale.Ok := ⟨h.ok⟩
    have p : Spot g i j x b := by
      refine ⟨h.toStamp, hx, hb.imp_right ?_⟩
      rintro ⟨rfl, t⟩
      exact ⟨by simpa [Gate.shelf] using h.shelf, t⟩
    have sig := LiftAPI.lift_ball (.const _) hf
    obtain ⟨G,R,fold,ok,t⟩ := RouteAPI.arrives s ⟨g,j⟩ i h hn (.const _) sig (.const 0)
      (fun g k hg _ => ⟨by simpa using sig.grant (.const _) g k,
        0, LiftAPI.lit (.const _) hf hg.toStamp _⟩)
    have a : Fleet ⟨g,j⟩ i n f G R := ⟨hn,hf,fold,ok⟩
    have z : Std YY (throughCost+b) :=
      (show Std YY throughCost by upar).map₂ p.std_cost (· + ·)
    exact (((Cost.of_bound (scaleOk.negl_iff.mp (t _ hx) _ z)).tri
      (a.done p)).mono (by upar)).bound

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Spec.NF.intertwine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.NF
