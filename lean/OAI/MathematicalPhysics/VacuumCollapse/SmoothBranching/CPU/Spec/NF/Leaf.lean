module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.NF.Melody
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.LiftAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonActual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CkQuart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ReaderAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketJets

/-!
# Gate execution: leaf inputs

Compiler part VIII. Match a spectral input to tags on the gate canvas.
See Cn.

* The tags come from differentiating the slow envelope of a pulse.
  Spectral concentration (even with the aperture lip cutoff) means
  that these stay within bounds.
* The rendering decomposes exactly multilinearly over the channels
  occurring in the spectral model.
* We match the rendered channel to its tagged expression, on a
  deep patch where label coordinates are very small.

Main results:

* `Licensed.ignition`: normalized physical quartic matches the
  polynomial gate source, rephased back to incoming voices
  at canvas times (`sketch`).
* `Licensed.fringe`: negligible outside a very small label patch.
* `Licensed.pixels`: stability under changing label arguments
  (will switch to actual phases to change coordinates for the moment).

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.NF

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Ultra.UPar
section
open scoped FilterAll

open Ultra Cal Param Code Stab EAlg Split Quad
open scoped ContDiff FastInstances

/-! ## Canvas polynomials -/

section
variable [Scale] [Fact Scale.Ok]

lemma typed_poly {d : Hy ℕ} (sd : Std YY d) {f : Hy (V 4 → ℝ)}
    (h : Ev (Taylor.IsPoly d f)) (m : Mild f) {x : Hy (V 4)} (hx : Cost 0 x) :
    Typed 0 0 f x := by
  intro k sk
  refine Jet.of_le (jet_of_top (sk.map₂ sd (fun i j => i + (j+1))) (.of_forall le_rfl)
    (fun _ _ => h.mono fun hp => hp.contDiffAt) ?_ ?_) (.of_forall (Nat.le_add_right ..))
  · intro y hy
    have y0 := hx.of_diff (Cost.of_bound hy.2)
    have st := sd.map (Taylor.through (Fin 4))
    apply Cost.bound
    refine Cost.of_eq ?_ (h.mono fun hp => hp.eq_sum y)
    refine Cost.sum st fun s hs => ?_
    have u : Cost 0 (Taylor.mon s y) :=
      (y0.norm.pow_zero_cost ((st.of_mem_fs hs).map Multiset.card)).of_le
        (.of_forall (Taylor.norm_mon_le ..))
    exact u.mul_left (.of_one ((m s).mono level_le_sub))
  · intro y _
    apply Cost.real
    exact Cost.of_zero (h.mono fun hp => by rw [hp.iterated_zero (by omega) _, norm_zero])

omit [Scale] [Fact Scale.Ok] in
lemma norm_cis (x : ℝ) : ‖Micro.cis x‖ = 1 := by simp [Micro.cis, Complex.norm_exp]

end

/-! ## Voices for one incoming channel tuple -/

open Setup (signed)

section
variable [Built] [Device] [Scale]

structure Choir (k : Hy Key) (f : Hy (Fin 4 → Spec1)) : Prop extends Gearing k where
  band_in : ∀ i : Hy (Fin 4), Band 0 (f i)

namespace Choir
variable {k : Hy Key} {f : Hy (Fin 4 → Spec1)} (h : Choir k f)
include h

lemma rapid : Ev (∀ i, Rapid (f i)) :=
  ev_forall.mpr fun _ => (h.band_in _).rapid

lemma scene : Ev (k.scene f).Valid :=
  filter_all _ => (¡h.valid).scene ¡h.rapid

variable [Fact Scale.Ok] [SpecTheory]

lemma tap (i : Hy (Fin 4)) {j : Hy ℕ} (sj : Std YY j) :
    Band 0 ((k.scene f).tap k.W i j) := by
  have g := h.frame f 0
  have bw := h.band
  have p : hh ^ e ≲[sub] k.W := (scaleOk.rpow_le (by upar)).trans bw.lower
  have t :=
    ((h.band_in i).mask_moment (.const _) g.waveIn (g.aperIn i) (.const 0)).mul_offset_pow
      (.const _) p sj
  refine t.congr (.of_forall ?_)
  intro
  ext q
  simp only [Pi.mul_apply, Setup.tap, offset, Pi.pow_apply, Complex.ofReal_div,
    Complex.ofReal_sub, Complex.ofReal_one]
  rfl

lemma voice (i : Hy (Fin 4)) {j : Hy ℕ} (sj : Std YY j) (u : Hy ℝ) :
    Cost 0 (Split.voice (k.scene f) k.W i j u) :=
  .of_bound ((h.tap i sj).syn_bound (.const _) _ u)

lemma soft (i : Hy (Fin 4)) {j : Hy ℕ} (sj : Std YY j) (u : Hy ℝ) :
    Cost 0 (note (k.scene f) k.W i j u) :=
  (h.voice i sj u).of_norm_eq (.of_forall (by simp [note, norm_cis]))

lemma typed (i : Hy (Fin 4)) {j : Hy ℕ} (sj : Std YY j) (u : Hy ℝ) :
    Typed (1-e/4) 0 (note (k.scene f) k.W i j) u := by
  intro n sn
  refine ⟨h.scene.mono (fun v =>
    ((smooth_note v ..).of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).contDiffAt), ?_⟩
  intro l hl
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have sl := sn.of_le hl
  apply Cost.bound
  refine (((h.band.cost.ofReal.div_ofReal h.input).pow sl).mul_right
    (h.soft i (sj.map₂ sl Nat.add) u)).of_eq ?_ |>.mono (by upar)
  filter_upwards [h.scene, h.band.pos] with _ hs p
  rw [note_derivatives hs (by exact_mod_cast p.ne')]
  rfl

end Choir
end

def conjSign (i : Fin 4) : ℂ →L[ℝ] ℂ :=
  (signed i).toLinearMap.toContinuousLinearMap

section
variable {s : Setup} {W : ℝ} (hs : s.Valid) (hw : (W : ℂ) ≠ 0)
include hs hw

/-- Tags differentiate as required. -/
lemma note_chain (i j) {g : V 4 → ℝ} {x : V 4} (hg : DifferentiableAt ℝ g x) (b : Fin 4) :
    pd b (fun y => signed i (note s W i j (g y))) x =
      (pd b g x * (W/s.hIn)) • signed i (note s W i (j+1) (g x)) := by
  have d := ((conjSign i).hasFDerivAt.comp x
    ((note_step hs hw i j (g x)).hasFDerivAt.comp x hg.hasFDerivAt)).fderiv
  change fderiv ℝ (fun y => signed i (note s W i j (g y))) x = _ at d
  simp only [pd, d, ContinuousLinearMap.comp_apply]
  rw [ContinuousLinearMap.toSpanSingleton_apply, ← Complex.ofReal_div,
    ← Complex.real_smul, smul_smul, map_smul]
  rfl
end

lemma carrier_cis [UIdx] (w : Canvas) (h : ℝ) (x : V 4) (i) :
    Micro.cis (w.carrier h 0 0 i x) = signed i (Micro.cis (w.U i x / h)) := by
  have z : harm 0 = 0 := by funext j; fin_cases j <;> rfl
  rw [show w.carrier h 0 0 i x = Hb.sign i * (w.U i x/h) by
    simp [Canvas.carrier, z]; ring]
  generalize w.U i x / h = t
  change Micro.cis ((if i < 2 then 1 else -1) * t) = signed i _
  unfold signed
  split
  · simp
  change _ = starRingEnd ℂ _
  rw [Micro.cis, Micro.cis, ← Complex.exp_conj]
  simp

lemma tag_scale {p : Quad.P} {d} (hp : Tagged.Shape d Finset.univ p) (x)
    (c : Fin 4 → ℂ) (t : Tagged.Tags) :
    (∏ i, c i) * p x t = p x (fun i => c i • t i) := by
  let m : MultilinearMap ℂ (fun _ : Fin 4 => ℕ → ℂ) ℂ :=
    .mk' (p x) (fun _ _ => hp.map_add x _ (Finset.mem_univ _))
      (fun _ _ => hp.map_smul x _ (Finset.mem_univ _))
  exact (m.map_smul_univ c t).symm

namespace Key
variable [Built] [Device] [Annual] [Bench] [Stock] [Colors] [UIdx] (k : Key)

/-- Gate canvas (note: `Key.scene` is already a setup for the reel). -/
abbrev art := Quad.scene k.w.src k.i

def args (x : V 4) := k.art.vars k.hIn 0 x

def sketch (x : V 4) : V 4 := fun i => k.art.U i x

variable (f : Fin 4 → Spec1)

def tags (x : V 4) : Tagged.Tags :=
  fun i j => signed i (note (k.scene f) k.W i j (k.sketch x i))

lemma rephase (x : V 4) (i j) :
    Micro.cis (k.art.carrier k.hIn 0 0 i x) * k.tags f x i j =
      bright (k.scene f) k.W (k.sketch x) i j := by
  rw [tags, carrier_cis, ← map_mul]
  exact congrArg _ (Split.rephase (k.scene f) k.W i j (k.sketch x i))

lemma chords (x : V 4) (p : Quad.P) {d} (hp : Tagged.Shape d Finset.univ p) :
    Micro.cis (∑ i, k.art.carrier k.hIn 0 0 i x) * p (k.args x) (k.tags f x) =
      p (k.args x) (bright (k.scene f) k.W (k.sketch x)) := by
  have e (c : Fin 4 → ℝ) : Micro.cis (∑ i, c i) = ∏ i, Micro.cis (c i) := by
    simp only [Micro.cis, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  rw [e, tag_scale hp]
  exact congrArg _ (funext fun i => funext fun j => k.rephase f x i j)

end Key

section Art

variable [Built] [Device] [Program] [Annual] [Schedule] [Bench] [Stock] [Colors]

namespace Licensed
variable [Scale] {k : Hy Key} (l : Licensed k)
include l

omit [Bench] [Stock] [Colors] in
lemma kind : Ev (k.w.src.kind ≠ .write) :=
  l.emitter.mono fun h => (Finset.mem_filter.mp h).2

omit [Bench] [Stock] [Colors] in
lemma stamp : StampOn .logic k.w.src k.i :=
  ⟨⟨l.gate, l.alive⟩, l.kind.mono fun h => ite_eq_right h⟩

lemma dry : Ev (k.art.write = false) :=
  l.kind.mono fun h => decide_eq_false h

lemma dry_T : Ev (∀ x, k.art.T x = 1) :=
  l.dry.mono fun e _ => by simp [Canvas.T, e]

lemma args : Ev (∀ x, k.args x = Key.spaceVars (k.spread⁻¹ • x)) := by
  have v : Ev (k.art.V = 0) := l.kind.mono fun h => ite_eq_right h
  filter_upwards [l.dry, v] with _ d v x
  funext i
  cases i <;>
    simp [Key.args, Canvas.vars, Canvas.spread, d, v,
      Key.spaceVars, Key.spread, div_eq_inv_mul]

variable [Fact Scale.Ok]

lemma args_cost {x : Hy (V 4)} (hx : Cost (1.5*σ0) x) : Cost 0 (k.args x) :=
  (vars_cost ((l.spread.inv.cost.smul hx).mono (by upar))).of_eq (l.args.mono fun e => e x)

variable [Ribbons] [CanvasOK]
omit [Fact Scale.Ok] in
lemma art : SceneOK k.w.src k.i := CanvasOK.scene_ok l.alive l.gate

lemma wave_typed {x : Hy (V 4)} (hx : Cost 0 x) (i : Fin 4) :
    Typed 0 0 (k.art.U i) x :=
  typed_poly (d := quadOrder) (by upar)
    (.of_forall ((canvas_shape ..).U i)) (l.art.limited.U i) hx

variable {f : Hy (Fin 4 → Spec1)} (h : Choir k f)
include h

lemma tags_typed [SpecTheory] {x : Hy (V 4)} (hx : Cost 0 x) (i : Fin 4)
    {j : Hy ℕ} (sj : Std YY j) :
    Typed k.art.blur (-100) (fun y => k.tags f y i j) x := by
  have p := l.wave_typed hx i
  have t : Typed (1-e/4) 0 (fun y => k.tags f y i j) x :=
    ((h.typed i sj (k.art.U i x)).precomp_zero (by upar) p.center).map (conjSign i)
  have b : Ev (k.art.blur = 1-e/8) := l.dry.mono fun e => by simp [Canvas.blur, e]
  exact (t.mono (q := 1-e/8) (by upar) (by upar)).congr_p (b.mono Eq.symm)

omit [Ribbons] [CanvasOK] [Fact Scale.Ok] [Program] [Schedule] l in
lemma tags_smooth (i : Fin 4) (j : Hy ℕ) :
    Ev (ContDiff ℝ ∞ (fun y => k.tags f y i j)) :=
  h.scene.mono fun v => (conjSign i).contDiff.comp
    ((smooth_note v ..).comp ((canvas_shape ..).U i).contDiff)

omit [Ribbons] [CanvasOK] in
lemma tags_chain (i : Fin 4) (j : Hy ℕ) :
    Ev (∀ y b, pd b (fun y => k.tags f y i j) y =
      (pd b (k.art.arg i) y / k.hIn ^ k.art.tagPower i) • k.tags f y i (j+1)) := by
  filter_upwards [h.scene, l.dry, h.band.pos] with _ v dry bw y b
  have a : DifferentiableAt ℝ (k.art.U i) y :=
    ((canvas_shape ..).U i).contDiffAt (k := 1) |>.differentiableAt one_ne_zero
  have d := note_chain (W := k.W) v (by exact_mod_cast bw.ne') i j a b
  have r : k.W / (k.scene f).hIn = (k.hIn ^ (1-e/4))⁻¹ := by
    change ((k.scene f).hIn / _) / _ = _
    rw [div_right_comm, div_self v.waveIn.ne', one_div]
    rfl
  simpa only [Canvas.arg, Canvas.tagPower, dry, Bool.false_eq_true, false_and,
    ↓reduceIte, div_eq_mul_inv] using (r ▸ d)

end Licensed

end Art

/-! ## Channel decomposition -/

/-- Keep only one channel everywhere. -/
def solo (f : Arr) (c : Chan) : Arr :=
  fun i t c' => if c = c' then f i t c' else 0

lemma orient_eq (E : Terms) (i x j) :
    orient E i x j = signed i (E i x j) := by
  unfold orient signed
  split <;> rfl

lemma orient_ball [CPU.Clock] {E : Hy Terms} (h : SignalBall 0 E) :
    SignalBall 0 (orient E) := by
  intro i
  dsimp only [orient]
  split
  · exact h _
  · exact (h _).map (starL' ℝ).toContinuousLinearMap

variable [Built] [Device]

lemma solo_ball {f : Hy Arr} (h : ArrBall 0 f) (c : Hy Chan) : ArrBall 0 (solo f c) :=
  .mk fun _ hi _ ht c' hc => by
    by_cases e : Ev (c = c')
    · exact (h.get hi ht _ hc).congr (e.mono fun ee => (ite_eq_left ee).symm)
    exact Band.zero.congr ((ev_not.mpr e).mono fun ee => (ite_eq_right ee).symm)

variable [Annual] [Ribbons]

section
variable [UIdx]

lemma lift_solo (f : Arr) :
    lift f = ∑ c ∈ channels, lift (solo f c) := by
  rw [← map_sum]
  apply lift_congr
  intro i t c hc
  simp only [Finset.sum_apply, solo, Finset.sum_ite_eq' _ _, hc, ↓reduceIte]

/-- Four selected signed inputs. -/
def solos (f : Arr) (b : Input) : Terms :=
  fun i => orient (lift (solo f (b i))) i

lemma split_lift (m : MultilinearMap ℂ (fun _ : Fin 4 => CFld) CFld) (f : Arr) :
    m (orient (lift f)) = ∑ b ∈ inputs, m (solos f b) := by
  have h : orient (lift f) =
      fun i => ∑ c ∈ channels, orient (lift (solo f c)) i := by
    funext i x j
    rw [lift_solo f, orient_eq]
    simp only [Finset.sum_apply, map_sum, orient_eq]
  rw [h, m.map_sum_finset]
  rfl

end

lemma split_root [Drum] [Quartic] [RootOK] (n : Hy Fld) (f : Hy Arr) :
    Ev (qRoot n (orient (lift f)) = ∑ b ∈ inputs, qRoot n (solos f b)) :=
  RootOK.multilinear.mono fun h =>
    let ⟨m,e⟩ := h n
    by rw [e]; exact split_lift m f

lemma solos_ball [Drum] [LiftAPI] {f : Hy Arr} (h : ArrBall 0 f) (b : Hy Input) :
    SignalBall 0 (solos f b) :=
  fun i => orient_ball (LiftAPI.lift_ball (.const 0) (solo_ball h (b i))) i

omit [Annual] [Ribbons] in
lemma Choir.close [Scale] [Fact Scale.Ok] [SpecTheory]
    {k : Hy Key} {f : Hy (Fin 4 → Spec1)} (h : Choir k f)
    (i : Hy (Fin 4)) {j : Hy ℕ} (sj : Std YY j)
    {u v : Hy ℝ} (hu : Cost (200*A) (u-v)) :
    Cost (100*A) (Split.voice (k.scene f) k.W i j u - Split.voice (k.scene f) k.W i j v) := by
  obtain ⟨z,hz⟩ := ev_exists.mp (h.scene.mono fun t =>
    patch_error (smooth_voice t (W := k.W) i j) u v 1)
  have b := Cost.of_bound ((h.tap i sj).syn_deriv (.const _) (wave_cost h.input) (.const 1) z)
  refine ((hu.abs.mul b.norm).mono (by upar)).of_le ?_
  simpa [patchSum] using! hz.right

/-! ## Rendering one channel -/

lemma port_solo [UIdx] (g i) (c) (hc : c ∈ channels)
    (f : Arr) (j : Fin 4) (x : V 4) (p : SymIx)
    (hx : stampCut σ0 g i x = 1) :
    let h := gateH g i
    let F := inFace g i j
    let u := F.phase x
    render g i (solo f c) j x p =
      if c.1 = p then
        Taylor.powMon c.2 ((h^σ0)⁻¹ • sideCoord F x) •
          (Spec.lip g i j u * syn h (f i ⟨g,j⟩ c) u)
      else 0 := by
  rcases c with ⟨p',c⟩
  simp only [render_apply, port_apply, hx, one_smul, corePort_apply, solo, Prod.mk.injEq]
  rw [Finset.sum_eq_single_of_mem c (Finset.mem_product.mp hc).2]
  · by_cases e : p' = p <;> simp [e]
    exact mul_left_comm ..
  · intro s _ h
    simp [Ne.symm h]

namespace Key

def desk (k : Key) (f : Arr) (b : Input) : Fin 4 → Spec1 :=
  fun i => f k.i ⟨k.w.src, i⟩ (b i)

variable [Bench] [Stock] [Colors] [UIdx] (k : Key)

/-- Absolute point at relative coordinate x. -/
abbrev point (x : V 4) := k.art.mark + x

/-- Actual phase at this point. -/
def dye (x : V 4) : V 4 := fun i => (inFace k.w.src k.i i).phase (k.point x)

variable (f : Arr) (b : Input) (x : V 4) (i : Fin 4)

/-- Scalar at slot monomial; evaluate voice at either actual or surrogate time. -/
def pixel (u : ℝ) (p : SymIx) : ℂ :=
  if (b i).1 = p then
    Taylor.powMon (b i).2 (k.shadeAt i (k.args x)) •
      signed i (voice (k.scene (k.desk f b)) k.W i 0 u)
  else 0

omit [Ribbons] in
lemma pixel_leaf (dry : k.art.T x = 1) :
    (k.leaf b i).leaf k.art k.hIn 0 0 x (k.tags (k.desk f b) x) i =
      k.pixel f b x i (k.sketch x i) := by
  funext p
  simp only [Cell.leaf, dry, one_pow, ite_self, one_smul, Pi.smul_apply, smul_eq_mul,
    Cell.eval, leaf, pixel, args]
  split
  · rw [mul_left_comm, k.rephase]
    simp only [bright, pow_zero, one_mul, mon, Complex.real_smul]
  · exact mul_zero _

lemma pixel_slot (hs : (k.scene (k.desk f b)).Valid) (hb : b i ∈ channels)
    (hw : gateH k.w.src k.i = k.hIn) (hl : k.w.src.shelf = .logic)
    (hy : (k.hIn^σ0)⁻¹ • sideCoord (inFace k.w.src k.i i) (k.point x) =
      k.shadeAt i (k.args x))
    (cut : stampCut σ0 k.w.src k.i (k.point x) = 1) (p : SymIx) :
    signed i (render k.w.src k.i (solo f (b i)) i (k.point x) p) =
      k.pixel f b x i (k.dye x i) p := by
  rw [port_solo _ _ _ hb _ _ _ _ cut]
  simp only [Spec.lip, hl, ↓reduceIte, hw, hy, pixel]
  split
  swap
  · exact map_zero _
  change conjSign i (_ • _) = _
  rw [map_smul, voice, Setup.tap, pow_zero, one_mul, Setup.slot,
    (hs.rapid i).syn_moment hs.waveIn (hs.aperIn i), Pi.mul_apply, moment_base]
  rfl

end Key

variable [Program] [Schedule] [Bench] [Stock] [Colors]
variable [Scale] {k : Hy Key}

omit [Scale] [Schedule] in
lemma mark_eq [RibbonsOK] : Ev (Ribbons.mark k.w.src k.i = k.art.mark) :=
  RibbonsOK.clean_mark.mono fun h => h _ _

namespace Licensed
variable (l : Licensed k)
include l

omit [Bench] [Stock] [Colors] [Ribbons] in
lemma desk [BuiltOK] {f : Hy Arr} (hf : ArrBall 0 f) {b : Hy Input} (hb : Ev (b ∈ inputs)) :
    Choir k (k.desk f b) :=
  ⟨l.toGearing, fun i => hf.get l.alive (mem_src l.send.mem i) _
    (hb.mono fun t => (mem_inputs _).mp t i)⟩

variable [Fact Scale.Ok]

lemma sketch [CanvasOK] {x : Hy (V 4)} (hx : Cost nearσ x) (i : Fin 4) :
    Cost (200*A) (k.dye x i - k.sketch x i) :=
  Cost.symm (.of_bound ((l.art.actual i).gap x (hx.mono (by upar)).bound).val)

variable [RibbonsOK]

omit l [Schedule] in
lemma point {x : Hy (V 4)} (hx : Cost nearσ x) :
    Mic 0 (Ribbons.mark k.w.src k.i) (k.point x) :=
  let h : Cost nearσ (k.point x - Ribbons.mark k.w.src k.i) :=
    hx.of_eq ((mark_eq (k := k)).mono fun e => by rw [e, Key.point, add_sub_cancel_left])
  ⟨halo h, (h.mono (by upar)).bound⟩

lemma cut {x : Hy (V 4)} (hx : Cost (1.5*σ0) x) :
    Ev (stampCut σ0 k.w.src k.i (k.point x) = 1) := by
  have h : ExactCost σ0 (k.hIn ^ σ0) := raised l.input (by upar)
  have z := hx.norm_lt h (by upar) (by upar) (by upar)
  filter_upwards [z, l.input.pos, l.wave, mark_eq (k := k)] with _ z p w m
  rw [stampCut, m, w]
  exact chi_one p (by simpa [Key.point] using z.le)

variable [StampOK] [ColorsOK]

lemma shade (x : Hy (V 4)) (i : Fin 4) :
    Ev ((k.hIn^σ0)⁻¹ • sideCoord (inFace k.w.src k.i i) (k.point x) =
      k.shadeAt i (k.args x)) := by
  let z : Hy Hb.Socket := .arm (.into ⟨k.w.src, i⟩)
  filter_upwards [l.args, RibbonsOK.clean_side, RibbonsOK.clean_center,
    mark_eq (k := k), l.stamp.inCenter i, l.spread.pos, Key.axes_ok]
    with _ args side center me ce p axes
  have e : (fun j => k.args x (.x j)) = k.spread⁻¹ • x := by simp only [args]; rfl
  rw [Key.shadeAt, e, smul_inv_smul₀ p.ne', sideCoord, ce, me, Key.point,
    Pi.add_apply, add_sub_cancel_left, sp_add]
  have cc := (center z k.i).symm.trans (ce.trans me)
  change _ • tx _ ((Ribbons.cut z k.i).side _) = _
  rw [side, ← cc, axes]
  rfl

variable [Drum] [LiftAPI] [BuiltOK]
variable {f : Hy Arr} (hf : ArrBall 0 f) {b : Hy Input} (hb : Ev (b ∈ inputs))
include hf hb

lemma pixel_slot {x : Hy (V 4)} (hx : Cost (1.5*σ0) x) (i : Fin 4) :
    Ev (solos f b i (k.point x) = k.pixel f b x i (k.dye x i)) := by
  have z := LiftAPI.lift_eq (.const 0) (solo_ball hf (b i)) l.stamp
    (point (hx.mono (by upar))) i
  filter_upwards [(l.desk hf hb).scene, hb, l.wave, l.stamp.shelf, l.shade x i, l.cut hx, z]
    with _ s b w u r c e
  funext p
  rw [solos, orient_eq, e]
  exact k.pixel_slot _ _ _ _ s ((mem_inputs _).mp b _) w u r c p

variable [SpecTheory] [CanvasOK]

lemma leaf_cost {x : Hy (V 4)} (hx : Cost (1.5*σ0) x) (i : Fin 4) :
    Cost (100*A) (solos f b i (k.point x) -
      (k.leaf b i).leaf k.art k.hIn 0 0 x (k.tags (k.desk f b) x) i) := by
  have hv := (l.desk hf hb).close i (.const 0) (l.sketch (hx.mono (by upar)) i)
  have hy := l.shadeAt i (l.args_cost hx)
  have sb := std_inputs.of_mem_fs hb
  have m := pow_cost (x := (b i).2) (by ustd [sb]) hy
  apply vec
  intro p
  refine Cost.of_eq ?_ (filter_all _ => by
    rw [¡(l.pixel_slot hf hb hx i), k.pixel_leaf _ _ _ _ ((¡l.dry_T) x)])
  by_cases e : Ev ((b i).1 = p)
  · refine (m.smul_left (signed_cost i hv)).of_eq ?_
    filter_upwards [e] with _ e
    simp only [Pi.sub_apply, Key.pixel, ite_eq_left e, map_sub, smul_sub]
  exact Cost.of_zero ((ev_not.mpr e).mono fun h => by simp [Key.pixel, h])

lemma at_point {x : Hy (V 4)} (hx : Cost (1.5*σ0) x) :
    EvalAt k.art k.hIn 0 0 x (k.tags (k.desk f b)) (k.leaf b) (solos f b) where
  vars := (l.args_cost hx).bound_one
  safe := l.dry_T.mono fun e => by simp [e]
  typed i j sj :=
    let h := l.desk hf hb
    ⟨(tags_smooth h i j).mono (fun t => t.contDiffAt),
      l.tags_typed h (hx.mono (by upar)) i (sj.mono (by decide))⟩
  chain i j _ := (l.tags_chain (l.desk hf hb) i j).mono
    (fun t => Filter.Eventually.of_forall t)
  leaf i := ((l.leaf_cost hf hb hx i).mono (by upar)).bound

end Licensed

namespace Key
variable [UIdx] (k : Key)

def reader (n : Fld) := wireReader k.w k.i k.y n

variable [Driver]

/-- Value of one input channel tuple, in reduced normalization:
driver at `v`, bright tags at `u`. -/
def pixelSum (m : Fld) (f : Arr) (b : Input) (v : Vars → ℝ) (u : V 4) : Ten ℂ :=
  (k.spark m b).eval v (bright (k.scene (k.desk f b)) k.W u)

end Key

namespace Licensed

variable (l : Licensed k)
include l

section Reader
variable [WriterMap] [DeviceOK] [ScheduleOK] [StampOK] [RibbonsOK]

lemma here (n : Hy Fld) : ReaderHere k.art.mark k.hIn (k.tuned (k.reader n)) n := by
  have tm : Ev (k.art.mark 0 ∈ Set.Icc (cal.time k.i) (cal.time (arrive k.w k.i k.y))) := by
    filter_upwards [l.stamp.here (.refl _), mark_eq (k := k), l.send.receives.lt] with _ h eq p
    rw [← eq]
    exact ⟨(cal.cycle_eq_iff.mp h).1, (cal.cycle_lt_iff.mp (lt_of_eq_of_lt h p)).le⟩
  intro X t r
  have rad : Ev (rad (sp X) < padInner true) :=
    r.mono fun h => h.trans_lt (by norm_num [padInner])
  have s : k.h ≐[sub] hh := by simpa using l.h.same
  have plate := cutRead_plateau l.alive.ok l.h.pos s rad tm t
  filter_upwards [plate, l.input.pos] with _ e p
  have p' : k.hIn ≠ 0 := p.ne'
  rw [Key.tuned, smul_smul, mul_div_cancel₀ _ p']
  exact (e n).symm

end Reader

section Source

variable [Driver] [Scope] [DriverOK] [Fact Scale.Ok]

omit [Ribbons] in
lemma shape {m : Hy Fld} (hm : ReadCost 0 m) {b : Hy Input} (hb : Ev (b ∈ inputs)) :
    Ev (∀ j, ∃ d, Tagged.Shape d Finset.univ (k.spark m b j)) := by
  refine Filter.eventually_all.mpr fun j => ?_
  obtain ⟨_, _, d⟩ := (l.spark hm hb j).1
  exact d.mono fun h => ⟨_, h⟩

omit [Ribbons] in
lemma source {m : Hy Fld} (hm : ReadCost 0 m) {b : Hy Input} (hb : Ev (b ∈ inputs))
    (f : Hy Arr) (x : Hy (V 4)) :
    Ev (k.hIn ^ 2 • (k.spark m b).source k.art k.hIn 0 0 x (k.tags (k.desk f b) x) =
      k.pixelSum m f b (k.args x) (k.sketch x)) := by
  filter_upwards [l.shape hm hb, l.dry_T, l.input.pos] with _ sh dry p
  have p' : k.hIn ≠ 0 := p.ne'
  rw [Cell.source, dry, smul_smul, mul_div_cancel₀ _ (pow_ne_zero _ p'), one_smul]
  funext j
  exact k.chords (k.desk f b) x _ (sh j).choose_spec

variable [WriterMap] [BuiltOK] [DeviceOK] [ScheduleOK] [StampOK] [RibbonsOK]
variable [Drum] [Quartic] [DriverAgrees] [LiftAPI] [CanvasOK] [ColorsOK]
variable [ScanAPI] [SpecTheory]
variable {n : Hy Fld} (hn : ValidN n) {f : Hy Arr} (hf : ArrBall 0 f)
include hn hf

lemma pixel_cost {b : Hy Input} (hb : Ev (b ∈ inputs))
    {x : Hy (V 4)} (hx : Cost (1.5*σ0) x) :
    Cost (1.99*A) (k.hIn ^ 2 • qRoot n (solos f b) (k.point x) -
      k.pixelSum (k.reader n) f b (k.args x) (k.sketch x)) := by
  have r : ReadCost 0 (k.reader n) := wire_unit l.send hn
  have v := DriverAgrees.eval l.run (l.tuned r) hn (l.here n)
    (l.leaf hb) (.const _) (solos_ball hf b) (x := x)
    (fun _ h => l.at_point hf hb (hx.of_diff ((Cost.of_bound h.2).mono (by upar))))
  have q : Cost 0 (k.hIn ^ 2) := (l.input.cost.pow (.const 2)).mono (by upar)
  have z := Cost.of_bound v
  refine (q.smul_left z).congr ?_
  filter_upwards [l.source r hb f x] with _ e
  rw [← e, smul_sub]
  rfl

lemma ignition [RootOK] {x : Hy (V 4)} (hx : Cost (1.5*σ0) x) :
    Cost (1.99*A) (k.hIn ^ 2 • qRoot n (orient (lift f)) (k.point x) -
      ∑ b ∈ inputs, k.pixelSum (k.reader n) f b (k.args x) (k.sketch x)) := by
  refine (Cost.sum std_inputs (f := fun b => k.hIn ^ 2 • qRoot n (solos f b) (k.point x) -
    k.pixelSum (k.reader n) f b (k.args x) (k.sketch x))
    (fun _ hb => l.pixel_cost hn hf hb hx)).congr ?_
  filter_upwards [split_root n f] with _ h
  rw [h, Finset.sum_apply, Finset.smul_sum, Finset.sum_sub_distrib]

end Source
end Licensed

/-! ## Fringes

Outside the joint voice support, local sparsity of the rendered leaves makes the
root negligible, even for points where we'd no longer trust the gate polynomials.
-/

namespace Licensed

variable (l : Licensed k) [Fact Scale.Ok]
include l

lemma around [CanvasOK] {x y : Hy (V 4)} (hx : Cost nearσ x) (hy : Cost (1/3) (y-x))
    (i : Fin 4) :
    Cost tempoσ (k.dye y i - k.dye x i) := by
  have mic : Mic (1/3) x y := ⟨halo (hy.mono (by upar)), hy.bound⟩
  have b : Cost (1/3) (k.sketch y i - k.sketch x i) := by
    have p := mic.mean_value (b := sub) (A := 1) (f := k.art.U i) (by
      intro z hz
      have u := hx.of_diff ((Cost.of_bound hz.2).mono (by upar))
      have p := l.wave_typed (u.mono (by upar)) i
      refine ⟨((p.jet (.const 1)).cd.mono fun h => h.differentiableAt (by simp)), ?_⟩
      simpa using p.fderiv.val)
    simp only [one_mul] at p
    exact .of_bound (p.trans hy.bound)
  have u := hx.of_diff (hy.mono (by upar))
  exact (((l.sketch u i).mono (by upar)).add (b.mono (by upar)) |>.sub
    ((l.sketch hx i).mono (by upar))).congr (.of_forall (by intro; abel))

omit [Ribbons] [Bench] [Stock] [Colors] in
lemma lip_edge (i : Hy (Fin 4)) {u : Hy ℝ} (hu : ¬ Cost tempoσ u) :
    Ev (Spec.lip k.w.src k.i i u = 0) := by
  have z := l.lift i
  have b : Cost tempoσ (2*k.frame.HIn i) :=
    ((Cost.const (2:ℝ)).mul_left z.cost).mono (by upar [ap_limits (Gearing.feeder k i)])
  have large : Ev (2*k.frame.HIn i < ‖u‖) := by
    by_contra h
    exact hu (b.of_le ((ev_not.mpr h).mono not_lt.mp))
  filter_upwards [large, z.pos, l.stamp.shelf, l.wave] with _ h p s w
  rw [Spec.lip, ite_eq_left s, w]
  apply win_zero
  change 2 ≤ |u / k.frame.HIn i|
  rw [abs_div, abs_of_pos p, le_div_iff₀ p]
  exact h.le

variable [RibbonsOK] [StampOK] [DeviceOK]

lemma inch {x : Hy (V 4)} (hx : Cost nearσ x) :
    InCh (k.point x) := by
  have ac := l.alive.congr_cycle ((l.stamp.here (.refl _)).mono Eq.symm)
  have a : InCh (Ribbons.mark k.w.src k.i) :=
    ⟨aliveYear_iff_alive.mp ac, l.stamp.inner⟩
  exact a.mic (point hx)

variable [CanvasOK] [Drum] [LiftAPI]

omit [StampOK] [DeviceOK] in
lemma silent {x y : Hy (V 4)} (hx : Cost nearσ x)
    (hy : Mic (1/3) (k.point x) y) (i : Fin 4) (hu : ¬ Cost tempoσ (k.dye x i))
    {f : Hy Arr} (hf : ArrBall 0 f) :
    Ev (orient (lift f) i y = 0) := by
  let z : Hy (V 4) := y - k.art.mark
  have e : Ev (k.point z = y) := .of_forall (add_sub_cancel ..)
  have d : Cost (1/3) (z-x) :=
    (Cost.of_bound hy.2).of_eq (.of_forall (sub_sub ..))
  have hz := hx.of_diff (d.mono (by upar))
  have a : ¬ Cost tempoσ (k.dye z i) := fun t => hu (t.of_diff (l.around hx d i).symm)
  filter_upwards [e, LiftAPI.lift_eq (.const _) hf l.stamp (point hz) i, l.lip_edge i a]
    with _ e u r
  rw [← e]
  funext j
  rw [orient_eq, u, render_apply, port_apply, Pi.smul_apply, corePort_apply]
  unfold Key.dye at r
  rw [r, zero_mul, smul_zero, map_zero]
  rfl

lemma fringe [Quartic] [RootOK] {x : Hy (V 4)} (hx : Cost nearσ x)
    (hu : ¬ Cost tempoσ (k.dye x)) {n : Hy Fld} (hn : ValidN n)
    {f : Hy Arr} (hf : ArrBall 0 f) :
    ‖qRoot n (orient (lift f)) (k.point x)‖ ≺[powb] 1 := by
  obtain ⟨i,hi⟩ := not_forall.mp (mt vec hu)
  have bal := orient_ball (LiftAPI.lift_ball (.const _) hf)
  have rw : RootWindow (k.point x 0) (orient (lift f)) :=
    ⟨0, .const _, fun _ h _ j => ⟨(bal j).typed h, (bal j).cd.mono (fun d => d.contDiffAt)⟩⟩
  refine scaleOk.negl_iff.mpr ?_
  intro a sa
  let d : Hy (Fin 4 → ℝ) := fun j => if i = j then a+rootFee else 0
  have p := (RootOK.point (l.inch hx) hn rw (d := d)
    (fun j => by dsimp [d]; split; · ustd [sa, show Std YY rootFee from by upar]
                 exact .const _)
    (fun y hy j => by
      by_cases h : i = j
      · subst j
        exact Cost.bound (.of_zero (l.silent hx hy i hi hf))
      simpa only [d, ite_eq_right h] using (bal j).val ((l.inch hx).mic hy))).1.val
  simpa [d] using p

end Licensed

end

open Ultra Cal Param Code Stab EAlg Split Quad
open scoped FastInstances

/-! ## Stability in the formal arguments -/

variable [Scale]

namespace Near

variable {a : Hy ℝ}

lemma sum {I : Type} [Nonempty I] {s : Hy (Finset I)} (hs : Std YY s)
    {x y : Hy (I → ℂ)} (h : ∀ i : Hy I, Ev (i ∈ s) → Near a (x i) (y i)) :
    Near a (∑ i ∈ s, x i) (∑ i ∈ s, y i) :=
  ⟨Cost.sum hs (fun i hi => (h i hi).left),
   Cost.sum hs (fun i hi => (h i hi).right),
   Cost.sum_diff hs (fun i hi => (h i hi).gap)⟩

lemma pow {x y : Hy ℂ} (h : Near a x y) {n : Hy ℕ} (hn : Std YY n) :
    Near a (x^n) (y^n) :=
  ⟨h.left.pow_zero_cost hn, h.right.pow_zero_cost hn, by
    simpa using prod_diff (x := fun _ => x) (y := fun _ => y) hn
      (fun _ _ => h.left) (fun _ _ => h.right) (fun _ _ => h.gap)⟩

lemma prod {I : Type} {x y : Hy (I → ℂ)}
    (h : ∀ i : I, Near a (x i) (y i)) (s : Finset I) :
    Near a (∏ i ∈ s, x i) (∏ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using refl (δ := a) (Cost.const (1:ℂ))
  | insert i _ hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

lemma power {I : Type} [Fintype I] {x y : Hy (I → ℝ)} (hx : Cost 0 x) (hy : Cost 0 y)
    (e : Cost a (x-y)) {s : Hy (Multiset I)} (hs : Std YY s) :
    Near a (Taylor.powMon s x) (Taylor.powMon s y) := by
  classical
  simp only [Taylor.powMon_eq_prod, Complex.ofReal_prod, Complex.ofReal_pow]
  refine prod (fun i => pow ?_ (hs.map (Multiset.count i))) _
  exact ⟨(coord hx i).ofReal, (coord hy i).ofReal,
    (coord e i).ofReal.congr (.of_forall (Complex.ofReal_sub ..))⟩

lemma paint [Fact Scale.Ok] {p : Hy Quad.P} (hp : Tagged.Quality driverLvl Finset.univ 0 p)
    {x y : Hy (Vars → ℝ)} (hx : Cost 0 x) (hy : Cost 0 y) (e : Cost a (x-y))
    {t s : Hy Tagged.Tags}
    (h : ∀ (i : Fin 4) (j : Hy ℕ), Std YY j → Near a (t i j) (s i j)) :
    Near a (p x t) (p y s) := by
  obtain ⟨d, sd, hs⟩ := hp.1
  have sm := (sd.mono (show driverLvl ≤ YY from by decide)).map (Taylor.through Vars)
  have sn := (sd.mono (show driverLvl ≤ YY from by decide)).map (Tagged.box Finset.univ)
  refine Near.congr ?_ (hs.mono fun g => (g.expand x t).symm)
    (hs.mono fun g => (g.expand y s).symm)
  refine sum sm fun j hj => sum sn fun n hn => ?_
  exact ((refl (.of_bound (hp.coeff scaleOk (by decide) j n))).mul
    (power hx hy e (sm.of_mem_fs hj))).mul (prod (fun i =>
      h i _ ((sn.of_mem_fs hn).map (· i))) _)

end Near

variable [Fact Scale.Ok] [SpecTheory] [Built] [Device] {k : Hy Key}

open Setup (signed)

lemma Choir.bright {f : Hy (Fin 4 → Spec1)} (h : Choir k f)
    {u v : Hy (V 4)} (d : Cost (200*A) (u-v)) (i : Fin 4) (j : Hy ℕ) (sj : Std YY j) :
    Near (100*A) (NF.bright (k.scene f) k.W u i j) (NF.bright (k.scene f) k.W v i j) :=
  let z := Near.mul
    (Near.refl ((Cost.const Complex.I).pow_zero_cost sj))
    ⟨h.voice _ sj _, h.voice _ sj _, h.close i sj (coord d i)⟩
  ⟨signed_cost _ z.left, signed_cost _ z.right,
    (signed_cost _ z.gap).congr (.of_forall (map_sub ..))⟩

namespace Licensed

variable [BuiltOK] [Program] [Schedule] [Annual] [Bench] [Stock] [Colors] [Driver]
variable [Scope] [DriverOK]
variable (l : Licensed k)
include l

lemma pixels {m : Hy Fld} (hm : ReadCost 0 m) {f : Hy Arr} (hf : ArrBall 0 f)
    {b : Hy Input} (hb : Ev (b ∈ inputs))
    {x y : Hy (Vars → ℝ)} (hx : Cost 0 x) (d : Cost (100*A) (x-y))
    {u v : Hy (V 4)} (t : Cost (200*A) (u-v)) (p : SymIx) :
    Near (100*A) (k.pixelSum m f b x u p) (k.pixelSum m f b y v p) :=
  Near.paint (l.spark hm hb p) hx (hx.of_diff (d.symm.mono (by upar))) d ((l.desk hf hb).bright t)

end Licensed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.NF
