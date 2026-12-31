module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Band.ClaimWire
import OAI.Analysis.AsymptoticField.VectorIdentities
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Shannon.Kernel


open OAI.Analysis AsymptoticField AsymptoticField.FourierTransform
open SeparatedParameters
open scoped Hyperfinite MovingDomain
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.Vertical

open PressureFeedback AsymptoticField MovingDomain Set NonlinearStack PolarPhase
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise

namespace Shannon
open Bus Wind

/-!
## Extract packets from RX.l forces

Sliding-window representation of the amplitudes `emit` displays
narrow bandwidth, independent of cost of vertical derivatives on
the force. It works in the ledger norm (i.e., keeping actual time
arcs) with no loss at normalized length. Here we keep physical
length normalization.
-/

section
variable [Scale] [param : Params]

def bandwidth (h : ℝ) := cpowN (Band.width h)
def price (h P : ℝ) := (exp (Band.width h))⁻¹ * P

abbrev Force := Point → AsymptoticVector3

def line (f : Force) (p : Point) (x : 𝓡) := f (p + mark x)

private def lamp (K : Bin) (h : ℝ) (f : Force) (ξ : 𝓡) (i : Fin 3) (p : Point) (x : 𝓡) :=
  K.amp ξ • ((window (bandwidth h * x) * line f p x i) • AsymptoticField.wave (-ξ * (vert p + x)))

/-- Spatially windowed, demodulated amplitudes with bin weight. -/
def emit (K : Bin) (h : ℝ) (f : Force) : Band.Packet :=
  fun ξ p i => intervalIntegral (-(bandwidth h)⁻¹) (bandwidth h)⁻¹ (lamp K h f ξ i p)

lemma bw_pos (h) : 0 < bandwidth h := cpowN_pos _
lemma norm_bw (h) : ‖bandwidth h‖ = exp (Band.width h) := norm_cpowN _

omit [Params] in
lemma line_zero (f : Force) (p) : line f p 0 = f p := by simp [line, mark_linear.map_zero]

variable [Separated param] {K : Bin} {h z P top : ℝ}

section
omit [Scale]

lemma h443 : hLog < param.B 443 := by unfold hLog; separate
lemma hcut : hLog ≤ cut := by unfold hLog cut; separate

lemma width_low (hh : cut ≤ h) : param.B 443 < Band.width h := by
  refine lt_of_lt_of_le ?_ (sub_le_sub_right hh _)
  unfold cut; separate

lemma width_high (h) : Band.width h < h :=
  sub_lt_self _ (by separate)

lemma width_horizontal (hh : cut ≤ h) : hLog ≤ Band.width h :=
  (h443.trans (width_low hh)).le

end

lemma zone_ok (hh : cut ≤ h) : ‖bandwidth h‖⁻¹ < (pr 443)⁻¹ := by
  rw [norm_bw, pr]
  gcongr
  exact width_low hh

def radius := (exp hLog)⁻¹

lemma width_fit (hh : cut ≤ h) : ‖bandwidth h‖⁻¹ < radius := by
  refine (zone_ok hh).trans ?_
  rw [radius, pr]
  gcongr
  exact h443

/-- Setup for synthesizing at a particular rate. -/
structure Stage (w : Wind KP) (b : Banner KP 5) (z : ℝ) : Prop where
  rig : w.Rigged b
  ok : (w.ledger z).OK
  banner : b.OK

/-- Data and hypotheses on the force. -/
structure Tune (w : Wind KP) (b : Banner KP 5) (f : Force) (z P : ℝ) : Prop
    extends Stage w b z where
  pay : w.Pays z P f

namespace Tune

variable {w : Wind KP} {b : Banner KP 5} {f : Force}
    (t : Tune w b f z P)
include t

lemma move (hh : cut ≤ h) {p x} (hp : p ∈ w.sky) (hx : x ∈ zone (bandwidth h)) :
    p + mark x ∈ w.sky :=
  t.rig.up hp ((show ‖x‖ ≤ _ from hx).trans (width_fit hh).le)

lemma shape (p) (hp : p ∈ w.sky) : Line (line f p) radius (exp z) := by
  have u x (hx : ‖x‖ < radius) := t.rig.up hp hx.le
  refine ⟨(t.pay.filed.reg t.ok.sheet).comp
    ((RegularOn.const _).add mark_regular.onSet) (fun x hx => u x hx),
    P, fun x hx => ?_⟩
  refine along (fun y => p + mark y) mark (t.pay.filed.cjet_ledger t.ok (u x hx))
    (fun _ _ _ => by simp only [mark_linear.map_add, mark_linear.map_smul, add_assoc]) ?_
  intro v hv
  refine ⟨?_, le_trans (cap_mark_le v) (by rw [mul_comm]; exact hv)⟩
  rw [show (mark v).1 = 0 by rfl, norm_zero]
  exact (t.rig.clock.pos (u x hx).1).le

variable (hh : cut ≤ h)
include hh

lemma emit_eq {p} (hp : p ∈ w.sky) (ξ i) :
    emit K h f ξ p i = K.amp ξ • (AsymptoticField.wave (-(ξ * vert p)) *
      cft (masked (line f p) (bandwidth h) i) ξ) := by
  have hci := (t.shape p hp).spectrum (bw_pos _) (width_fit hh) i ξ
  refine (((hci.const_mul _).smul (K.amp ξ)).congr (g := lamp K h f ξ i p)
    (fun _ _ => ?_)).eq
  rw [lamp, mul_add, wave_add, neg_mul ξ (vert p), ← mul_assoc, mul_comm _ (masked _ _ _ _)]
  rw [masked, ← Algebra.smul_def]

lemma quiet {ξ} (hu : max ‖bandwidth h‖ (exp z) < ‖ξ‖) :
    EqOn (emit K h f ξ) 0 w.sky := by
  intro p hp
  funext i
  simp [t.emit_eq hh hp, (t.shape p hp).vanish (bw_pos _) (width_fit hh) hu i]

private lemma lamp_ni {X : Type} {X₀ : ℕ → Type} [Model X X₀] {S : Set X}
    {p : X → Point} {x ξ : X → 𝓡} (np : NearlyInternalOn p S)
      (nx : NearlyInternalOn x S) (nξ : NearlyInternalOn ξ S)
    (na : NearlyInternalOn (fun y => K.amp (ξ y)) S)
    (mp : MapsTo p S w.sky) (mx : MapsTo x S (zone (bandwidth h))) (i) :
    NearlyInternalOn (fun y => lamp K h f (ξ y) i (p y) (x y)) S := by
  have nf := t.pay.filed.ni.comp (np.add (mark_regular.ni.after nx))
    (fun _ hy => t.move hh (mp hy) (mx hy))
  exact na.smul (((window_regular.ni.after (.mul (.const _) nx)).mul (nf.apply i)).smul
    (nξ.neg.mul ((vert_regular.ni.after np).add nx)).wave)

private lemma emit_ni (na : NearlyInternal K.amp) :
    NearlyInternalOn (Function.uncurry (emit K h f)) (univ ×ˢ w.sky) := by
  exact NearlyInternalOn.pi (fun i =>
    (t.lamp_ni hh NearlyInternalOn.id.fst.snd NearlyInternalOn.id.snd NearlyInternalOn.id.fst.fst
      (na.after NearlyInternalOn.id.fst.fst)
      (fun _ hy => hy.1.2) (fun _ hy => mem_zone hy.2) i).intervalIntegral_const)

private lemma recenter_emit (ξ i) {p d} (hp : p ∈ w.sky) (hd : ‖d‖ < ‖bandwidth h‖⁻¹) :
    emit K h f ξ p i = intervalIntegral (-(bandwidth h)⁻¹) (bandwidth h)⁻¹
      (fun x => lamp K h f ξ i p (d + x)) := by
  exact recenter
    (t.lamp_ni hh (.const _) .id (.const _) (.const _) (fun _ _ => hp) (mapsTo_id _) _)
    (by simp) (by simp) (fun x hx => by simp [lamp, window_rim (bw_pos h) hx]) hd

omit t hh [Separated param] in
/-- After sliding the integral, note the phase does not depend on `s`. -/
private lemma lamp_shift (ξ i p v s x) :
    lamp K h f ξ i (p + s • v) (-(s * vert v) + x) =
      K.amp ξ • ((window (bandwidth h * x + s * (-bandwidth h * vert v)) *
        f (p + mark x + s • (v - mark (vert v))) i) • AsymptoticField.wave (-ξ * (vert p + x))) := by
  rw [lamp, vert_add, vert_smul, line, add_assoc (vert p), add_neg_cancel_left,
    show bandwidth h * (-(s * vert v) + x) = bandwidth h * x + s * (-bandwidth h * vert v) by ring]
  have m := mark_linear.map_smul s (vert v)
  rw [smul_eq_mul] at m
  rw [mark_linear.map_add, mark_linear.map_neg, m, smul_sub,
    show p + s • v + (-(s • mark (vert v)) + mark x) =
      p + mark x + (s • v - s • mark (vert v)) by abel]

private lemma emit_fare (ξ i) (hc : ‖K.amp ξ‖ ≤ 1)
    {p v} (ray : MovingDomain.Ray (w.ledger (Band.width h)) p v) :
    Fare (fun s => emit K h f ξ (p + s • v) i) (price h P) := by
  have dir := ray.mem_dir (t.rig.ok (width_horizontal hh)).sheet
  have hv := vert_lt dir
  let lamp' s x := lamp K h f ξ i (p + s • v) (-(s * vert v) + x)
  have hd s (hs : s ∈ MovingDomain.slit) : ‖-(s * vert v)‖ < ‖bandwidth h‖⁻¹ := by
    rw [norm_bw]; trop [hv, MovingDomain.norm_le_of_slit hs]
  -- Estimate integrand after sliding: payable on this arc since the
  -- window is slowly varying and we move only horizontally in f
  -- (or just in time on temporal arcs).
  have fare x (hx : x ∈ strip (bandwidth h)) : Fare (fun s => lamp' s x) P := by
    have r := t.ok.sheet.ray (t.move hh ray.mem (mem_zone hx))
      (recut dir (by simp [mark]) z)
    have ff := (t.pay.filed.apply i).fare r
    have g : ‖-bandwidth h * vert v‖ < 1 := by simpa [norm_bw] using hv
    have fw := short_fare window_regular window_jet (bandwidth h * x) g
    dsimp [lamp']
    simp_rw [lamp_shift]
    exact ((LineExtensionBound.const ..).smul
      ((fw.mul ff).smul (LineExtensionBound.const ..))).mono (by
      trop [hc, t.pay.filed.nonneg])
  have ni : NearlyInternalOn (Function.uncurry lamp') (MovingDomain.slit ×ˢ strip (bandwidth h)) := by
    refine t.lamp_ni hh ((NearlyInternalOn.const p).add (NearlyInternalOn.id.fst.smul (.const v)))
      (((NearlyInternalOn.id.fst.mul (.const _)).neg).add NearlyInternalOn.id.snd)
        (.const _) (.const _)
      (fun _ h => ray.stays _ h.1) ?_ i
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    show ‖-(s * vert v) + x‖ ≤ ‖bandwidth h‖⁻¹
    trop [hd s hs, show ‖x‖ ≤ _ from mem_zone hx]
  have fare' := LineExtensionBound.ci ni fare
  have hz : ‖(bandwidth h)⁻¹ - -(bandwidth h)⁻¹‖ * P = price h P := by
    rw [sub_neg_eq_add, ← two_mul]; simp [price, norm_bw]
  rw [hz] at fare'
  exact fare'.congr (fun s hs => t.recenter_emit hh ξ i (ray.stays s hs) (hd s hs))

omit t hh [Separated param] in
private lemma emit_congr (ξ p u)
    (e : ∀ x ∈ zone (bandwidth h),
      f (p + mark x + (0, 0, u)) = f (p + mark x)) :
    emit K h f ξ (p + (0, 0, u)) = emit K h f ξ p := by
  funext i
  exact intervalIntegral_congr (fun x hx => by
    simp [lamp, line, add_right_comm p (0, 0, u), e x (mem_zone hx), vert])

omit t hh [Separated param] in
private lemma emit_zero (ξ p)
    (e : ∀ x ∈ zone (bandwidth h), f (p + mark x) = 0) :
    emit K h f ξ p = 0 := by
  funext i
  exact intervalIntegral_eq_zero_of_uIcc (fun x hx => by simp [lamp, line, e x (mem_zone hx)])

omit t in
private lemma tiny {x} (p : Point) (hx : x ∈ zone (bandwidth h)) :
    ‖(p + mark x).2.1 - p.2.1‖ < (pr 443)⁻¹ := by
  simpa [mark, Pi.norm_single] using lt_of_le_of_lt hx (zone_ok hh)

omit hh [Separated param] in
lemma price_nonneg (h) : 0 ≤ price h P :=
  mul_nonneg (by positivity) t.pay.filed.nonneg

lemma packet (ok : K.Ok top) :
    Band.Pays w h K.I (price h P) (emit K h f) where
  ni := (t.emit_ni hh ok.weight).mono (prod_mono (subset_univ _) (Subset.refl _))
  file ξ _ :=
    LineExtensionBound.mk' (t.price_nonneg _)
      ((t.emit_ni hh ok.weight).holdLeft (mem_univ ξ))
      (fun _ _ r => LineExtensionBound.pi (t.price_nonneg _)
        (fun i => t.emit_fare hh ξ i (ok.cost ξ) r))
  cycle ξ _ p hp i := emit_congr ξ p _ (fun _ hx => t.pay.cycle i _ (t.move hh hp hx))
  allow ξ _ p hp u hu := by
    refine emit_congr ξ p _ (fun x hx => t.pay.allow _ (t.move hh hp hx) u ?_)
    rw [t.rig.gates, mem_iUnion] at hu ⊢
    obtain ⟨i, hu⟩ := hu
    refine ⟨i, t.rig.stable (by rw [← t.rig.space]; exact hp.2.1) hu (tiny hh p hx).le ?_⟩
    intro k _
    simp [mark, pr]
    positivity
  core ξ _ p hp no := by
    refine emit_zero ξ p (fun x hx => t.pay.core _ (t.move hh hp hx)
      (t.rig.thick p.2.1 ⟨hp.2.1, no⟩ ?_).2)
    rw [Metric.mem_ball, dist_eq_norm]; exact tiny hh p hx
  quiet ξ _ p hp ht := emit_zero ξ p (fun x hx =>
    t.pay.quiet _ (t.move hh hp hx) (by simpa [mark] using ht))

lemma decode {p} (hp : p ∈ w.sky) :
    batch K.a K.b (Band.play (emit K h f)) p =
      K.scan (bandwidth h) (line f p) := by
  apply intervalIntegral_congr
  intro ξ _
  funext i
  beta_reduce
  rw [Band.play, t.emit_eq hh hp, Pi.smul_apply,
    (t.shape p hp).signal_apply (bw_pos h) (width_fit hh),
    mul_smul_comm, ← mul_assoc]
  change cre (_ • ((AsymptoticField.wave (ξ * vert p) * _) * _)) = _
  rw [← wave_add, add_neg_cancel, wave_zero, one_mul, map_smul]

lemma low_batch (ok : K.Ok h) :
    w.Batch h K.a K.b (price h P) (Band.play (emit K h f)) :=
  (t.packet hh ok).batch (fun ξ hx => .inl ⟨(width_high h).le, ok.cap ξ hx⟩)

/-- Modulation is affordable or the carrier is silent. -/
lemma runs (hi : K.High h) (ξ) (hx : ξ ∈ K.I) :
    (Band.width h ≤ z ∧ ‖ξ‖ ≤ exp z) ∨ EqOn (emit K h f ξ) 0 w.sky := by
  have bw := (Real.exp_lt_exp.mpr (width_high h)).trans_le (hi ξ hx)
  rcases le_or_gt ‖ξ‖ (exp z) with g | g
  · exact .inl ⟨Real.exp_le_exp.mp (bw.le.trans g), g⟩
  · exact .inr (t.quiet hh (by rw [norm_bw]; exact max_lt bw g))

lemma batches (ok : K.Ok top) (hi : K.High h) {a d Q}
    (sol : Band.Solution w h K.I Q (emit K h f) a d) :
    w.Batch z K.a K.b (price h P) (Band.play (emit K h f)) ∧
      w.Batch z K.a K.b Q (Band.play a) ∧ w.Batch z K.a K.b Q (Band.play d) :=
  ⟨(t.packet hh ok).batch (t.runs hh hi),
    sol.velocity.batch (fun ξ hx => (t.runs hh hi ξ hx).imp_right (fun e => (sol.zero ξ hx e).1)),
    sol.closed.batch (fun ξ hx => (t.runs hh hi ξ hx).imp_right (fun e => (sol.zero ξ hx e).2))⟩

end Tune
end

/-! ## Synthesis -/

section
variable [Scale] [param : Params]

variable {w : Wind KP} {b : Banner KP 5} {z P Q : ℝ}
variable {f g : Force}

structure Fixes (w : Wind KP) (z P : ℝ) (f a v : Force) : Prop where
  ni : NearlyInternalOn f w.sky
  velocity : w.Pays z P a
  closed : w.Pays z P v
  div : ∀ θ, ∀ t ∈ w.c.dom, ∀ x ∈ w.W, cdiv univ (w.sect θ a t) x = 0
  curl : ∀ θ, ∀ t ∈ w.c.dom, ∀ x ∈ w.W, ccurl univ (w.sect θ v t) x = 0
  law : ∀ p ∈ w.sky, w.G p *ᵥ a p + v p + w.B p *ᵥ w.lift a p = w.lift f p

/-- Admits particular solution at stated price. -/
def Cured (w : Wind KP) (z P : ℝ) (f : Force) := ∃ a v, Fixes w z P f a v

namespace Stage
variable (s : Stage w b z)
include s

lemma strip {p} (hp : p ∈ w.sky) {t} (ht : t ∈ uIcc w.anchor p.1) : (t, p.2) ∈ w.sky :=
  ⟨s.rig.ord.uIcc_subset s.rig.anchor hp.1 ht, hp.2⟩

lemma congr (h : Cured w z P f) (e : EqOn g f w.sky) : Cured w z P g := by
  obtain ⟨a, v, i⟩ := h
  exact ⟨a, v, { i with
    ni := i.ni.congr e
    law := fun p hp => (i.law p hp).trans
      (intervalIntegral_congr (fun _ ht => (e (s.strip hp ht)).symm)) }⟩

lemma lift_add (hf : NearlyInternalOn f w.sky) (hg : NearlyInternalOn g w.sky) {p} (hp : p ∈ w.sky) :
    w.lift (f + g) p = w.lift f p + w.lift g p :=
  intervalIntegral_add (hf.comp (NearlyInternalOn.id.prod (.const _)) (fun _ => s.strip hp))
    (hg.comp (NearlyInternalOn.id.prod (.const _)) (fun _ => s.strip hp))

variable [Separated param]
variable {t : 𝓡} {x : AsymptoticVector3}

lemma sect (hf : w.Pays z P f) (θ) (ht : t ∈ w.c.dom) (hx : x ∈ w.W) :
    RegularAt (w.sect θ f t) x ∧ ∀ v, dirDerivWithin univ v (w.sect θ f t) x =
      dirDerivWithin univ (0, v, b.tiltDir x v) f (t, x, w.phase x + θ) :=
  Band.section_rule s.rig s.banner (hf.filed.reg s.ok.sheet)
    (fun p hp i => hf.cycle i p hp) θ ht hx

lemma add (f' g') (hf : Cured w z P f') (hg : Cured w z P g') :
    Cured w z P (f' + g') := by
  obtain ⟨a, v, i⟩ := hf
  obtain ⟨c, u, j⟩ := hg
  refine ⟨a + c, v + u, i.ni.add j.ni, i.velocity.add j.velocity, i.closed.add j.closed, ?_, ?_, ?_⟩
  · intro θ t ht x hx
    refine ((s.sect i.velocity θ ht hx).1.cdiv_add (s.sect j.velocity θ ht hx).1).trans ?_
    rw [i.div θ t ht x hx, j.div θ t ht x hx, add_zero]
  · intro θ t ht x hx
    refine ((s.sect i.closed θ ht hx).1.ccurl_add (s.sect j.closed θ ht hx).1).trans ?_
    rw [i.curl θ t ht x hx, j.curl θ t ht x hx, add_zero]
  · intro p hp
    rw [s.lift_add i.velocity.filed.ni j.velocity.filed.ni hp, s.lift_add i.ni j.ni hp,
      ← i.law p hp, ← j.law p hp]
    simp only [Pi.add_apply, Matrix.mulVec_add]
    abel

variable {l r : 𝓡} {F : 𝓡 → Force}

omit s [Separated param] in
lemma cell (B : w.Batch z l r P F) {p} (hp : p ∈ w.sky) :
    HasCI l r (fun ξ => F ξ p) (batch l r F p) :=
  (B.ni.holdRight hp).hasCI

omit [Separated param] in
lemma lift (B : w.Batch z l r P F) {p} (hp : p ∈ w.sky) :
    HasCI l r (fun ξ => w.lift (F ξ) p) (w.lift (batch l r F) p) :=
  under (B.ni.comp (NearlyInternalOn.id.fst.prod (NearlyInternalOn.id.snd.prod (.const _)))
      (fun _ hy => ⟨hy.1, s.strip hp hy.2⟩)) (fun _ ht => cell B (s.strip hp ht))

lemma partials (B : w.Batch z l r P F) (θ) (ht : t ∈ w.c.dom) (hx : x ∈ w.W) (v i) :
    HasCI l r (fun ξ => dirDerivWithin univ v (w.sect θ (F ξ) t) x i)
      (dirDerivWithin univ v (w.sect θ (batch l r F) t) x i) := by
  rw [(s.sect B.integrate θ ht hx).2]
  have hp : (t, x, w.phase x + θ) ∈ w.sky := ⟨ht, hx, trivial⟩
  refine ((under_dirDerivWithin s.ok.sheet B.ni (fun ξ hξ => (B.pays ξ hξ).filed.filed)
    hp _).get i).congr ?_
  intro ξ hξ
  beta_reduce
  rw [(s.sect (B.pays ξ hξ) θ ht hx).2]

lemma div (B : w.Batch z l r P F) (θ) (ht : t ∈ w.c.dom) (hx : x ∈ w.W) :
    HasCI l r (fun ξ => cdiv univ (w.sect θ (F ξ) t) x)
      (cdiv univ (w.sect θ (batch l r F) t) x) := by
  exact HasCI.total fun i => s.partials B θ ht hx (asymptoticUnitVec i) i

lemma curl (B : w.Batch z l r P F) (θ) (ht : t ∈ w.c.dom) (hx : x ∈ w.W) (i) :
    HasCI l r (fun ξ => ccurl univ (w.sect θ (F ξ) t) x i)
      (ccurl univ (w.sect θ (batch l r F) t) x i) := by
  simp only [ccurl_apply]
  exact (s.partials B θ ht hx _ _).sub (s.partials B θ ht hx _ _)

/-- One-bin cure. Check constraints by differentiating under the integral. -/
lemma band {h R} {packet a v : Band.Packet}
    (input : w.Batch z l r Q (Band.play packet))
    (A : w.Batch z l r R (Band.play a)) (V : w.Batch z l r R (Band.play v))
    (sol : Band.Solution w h (uIcc l r) R packet a v)
    (bound : ‖r - l‖ * R ≤ P) :
    Cured w z P (batch l r (Band.play packet)) := by
  refine ⟨_, _, input.integrate.filed.ni, A.integrate.mono bound, V.integrate.mono bound,
    ?_, ?_, ?_⟩
  · intro θ t ht x hx
    exact (s.div A θ ht hx).equal (.zero ..) (fun ξ hξ => sol.div ξ hξ θ t ht x hx)
  · intro θ t ht x hx
    funext i
    exact (s.curl V θ ht hx i).equal (.zero ..)
      (fun ξ hξ => congrFun (sol.curl ξ hξ θ t ht x hx) i)
  · intro p hp
    refine ((((cell A hp).const_mulVec _).add (cell V hp)).add
      ((s.lift A hp).const_mulVec _)).equal (s.lift input hp) (fun ξ hξ => sol.law ξ hξ p hp)

end Stage

def stepLog := 0.001 * param.B 360

variable [Separated param]

omit [Scale] in
lemma step_pos : 0 < stepLog := by unfold stepLog; separate

namespace Tune

variable (t : Tune w b f z P) (bands : Band.Reducible w)

include t

/-- Obtain low force. -/
lemma floor : ∃ g, w.Pays cut (exp (param.B 364) * P) g ∧
    ∀ p ∈ w.sky, g p = low (cpowN cut) (line f p) := by
  have k := Bin.floor_ok cut
  refine ⟨_, (t.low_batch le_rfl k).integrate.mono ?_, fun p hp => ?_⟩
  · unfold price Band.width
    trop [k.mass, t.pay.filed.nonneg]
  · refine (t.decode le_rfl hp).trans ((t.shape p hp).floor cut (bw_pos cut)
      (width_fit le_rfl) ?_).symm
    rw [norm_bw]; exact Real.exp_lt_exp.mpr (width_high cut)

include bands

lemma bin (h) (hh : cut ≤ h) (k : Bin) (ok : k.Ok (h + stepLog)) (hi : k.High h)
    (F : Force) (eq : ∀ p ∈ w.sky, F p = k.scan (bandwidth h) (line f p)) :
    Cured w z (exp (param.B 364) * P) F := by
  have high : Band.High h k.I :=
    ⟨le_trans (by unfold cut; separate) hh, fun ξ hξ => ⟨hi ξ hξ, ok.cap ξ hξ⟩⟩
  obtain ⟨_, _, sol⟩ := bands high (t.price_nonneg h) (t.packet hh ok)
  obtain ⟨inB, a, v⟩ := t.batches hh ok hi sol
  refine t.congr (t.band inB a v sol ?_)
    (fun p hp => (eq p hp).trans (t.decode hh hp).symm)
  have m := ok.mass
  unfold stepLog at m
  unfold price Band.width
  trop [m, t.pay.filed.nonneg]

lemma carries :
    ∃ g a v, w.Carries z (exp (param.B 364) * P) f g a v := by
  obtain ⟨g, pay, eq⟩ := t.floor
  have fit : (exp (cut - param.B 363))⁻¹ < radius := by
    change (exp (Band.width cut))⁻¹ < radius
    rw [← norm_bw]; exact width_fit le_rfl
  have cured : Cured w z (exp (param.B 364) * P) (f - g) :=
    tail t.shape fit (by separate) step_pos (t.bin bands) t.add
      (fun p hp => by rw [Pi.sub_apply, eq p hp, line_zero])
  obtain ⟨a, v, i⟩ := cured
  exact ⟨g, a, v, pay, i.velocity, i.closed, i.div, i.curl, i.law⟩

end Tune
end

public theorem splitProof [PolarPhase.Kit] [Geo.SpanTheory] : SplitTheory where
  splits rig ready mount grade matches' := by
    obtain ⟨banner, bands⟩ := Band.band rig ready mount grade matches'
    intro z P hz f pf
    exact Tune.carries ⟨⟨rig, rig.ok (hcut.trans hz), banner⟩, pf⟩ bands

end Shannon
end PressureFeedback.Vertical

end

end OAI.MathematicalPhysics.NavierStokes
