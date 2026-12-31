module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.PolarMotion
import OAI.Analysis.AsymptoticField.SpatialIntegral.Param

/-!
# Linear saturation

Building a spool thread from real generators. Check products on pairs of
generators, and check horizontal averages and tiny translations on generators.
We propagate these properties through the linear saturation (uniform limits,
CI and ISum), using a common positive bandwidth.

No representation of a saturated element as a single integral mixture is
needed. In passing averages through integrals this is important: good
wavelength information may be available for individual constituents, but
there is no need to stratify or select them nearly-internally.

Another saturation appears in `PressureFeedback.MovingDomain.GeneratingColorAlgebra`. Both extend
product closure one variable at a time, then propagate closure under
a linear operator by Fubini. The domains, closure properties and
operators are different (here global, also closed under discrete sums,
and a horizontal window average in place of the primitive).
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.PlanarIsometry OAI.Analysis.AsymptoticField.SpatialIntegral
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.WaveMatch

open Excursion Analysis.AsymptoticField Asymptotic.Wind Set Filter Function
open scoped Topology FastCol

variable [Scale]

-- Treat the two aggregation operations together.
inductive Agg
| cont (a b : 𝓡)
| step (a b : 𝓡)

namespace Agg

def span : Agg → Set 𝓡
  | cont a b => uIcc a b
  | step a b => irange a b

def op : Agg → (𝓡 → 𝓡) → 𝓡
  | cont a b => intervalIntegral a b
  | step a b => isum a b

variable {A : Agg}

lemma fn (A : Agg) : IsNIFunctional A.span A.op := by
  cases A
  · exact isNIFunctional_intervalIntegral ..
  · exact isNIFunctional_isum ..

lemma bound {f : AsymptoticVector3 → 𝓡 → 𝓡} {M : ℝ}
    (hf : NearlyInternalOn (uncurry f) (univ ×ˢ A.span))
    (h : ∀ p x, x ∈ A.span → ‖f p x‖ ≤ M) : ∃ B, ∀ p, ‖A.op (f p)‖ ≤ B := by
  have hp (p) : NearlyInternalOn (f p) A.span := hf.holdLeft (mem_univ p)
  cases A
  · exact ⟨_, fun p => norm_intervalIntegral_le (hp p) (h p)⟩
  · exact ⟨_, fun p => norm_isum_bound (hp p) (h p)⟩

lemma fit (S : LaunchDepth.Shade AsymptoticVector3) {M : ℝ} {f : AsymptoticVector3 → 𝓡 → 𝓡}
    (hs : ∀ x ∈ A.span, S.fit (fun p => f p x) 0)
    (hn : NearlyInternalOn (uncurry f) (univ ×ˢ A.span))
    (hb : ∀ p x, x ∈ A.span → ‖f p x‖ ≤ M) :
    S.fit (fun p => A.op (f p)) 0 := by
  cases A
  · exact S.ci hs hn hb
  · exact S.isum hs hn hb

end Agg

abbrev Palette := (AsymptoticVector3 → 𝓡) → Prop

/-- Linear saturation (including integrals); product closure will follow. -/
inductive Sat (G : Palette) : Palette
| gen {f} : G f → Sat G f
| add {f g} : Sat G f → Sat G g → Sat G (fun p => f p + g p)
| closed {f : ℕ → AsymptoticVector3 → 𝓡} {g} :
    (∀ n, Sat G (f n)) → TendstoUniformly f g atTop → Sat G g
| aggregate {f : AsymptoticVector3 → 𝓡 → 𝓡} {M : ℝ} (A : Agg) :
    (∀ x ∈ A.span, Sat G (fun p => f p x)) →
    NearlyInternalOn (uncurry f) (univ ×ˢ A.span) → (∀ p x, x ∈ A.span → ‖f p x‖ ≤ M) →
    Sat G (fun p => A.op (f p))

variable {G : Palette} {f g : AsymptoticVector3 → 𝓡} {R : ℝ}

/-- Generator criterion for saturation as an algebra of bounded width. -/
structure Base (G : Palette) (R : ℝ) : Prop where
  pos : 0 < R
  width {f : _} : G f → LaunchDepth.HasWidth f R
  const (a) : G (fun _ => a)
  mul {f g : _} : G f → G g → Sat G (fun p => f p * g p)

namespace Sat

lemma congr (hf : Sat G f) (e : ∀ p, f p = g p) : Sat G g :=
  (funext e : f = g) ▸ hf

lemma fit (hf : Sat G f) (S : LaunchDepth.Shade AsymptoticVector3)
    (h : ∀ f, G f → S.fit f 0) : S.fit f 0 := by
  induction hf with
  | gen hg => exact h _ hg
  | add _ _ hf hg => exact S.add hf hg
  | closed _ ht hf => exact S.closed hf ht
  | aggregate A _ hn hb hf => exact A.fit S hf hn hb

lemma ni (hf : Sat G f) (h : Base G R) : NearlyInternal f := by
  induction hf with
  | gen hg => exact (h.width hg).1
  | add _ _ hf hg => exact NearlyInternalOn.add hf hg
  | closed _ ht hf => exact niOn_of_tendstoUniformlyOn hf ht.tendstoUniformlyOn
  | aggregate A _ hn _ _ => exact A.fn.ni hn

lemma bound (hf : Sat G f) (h : Base G R) : ∃ M, ∀ p, ‖f p‖ ≤ M := by
  induction hf with
  | gen hg =>
    obtain ⟨B, hB⟩ := (h.width hg).2
    exact ⟨B, fun p => hB.norm_le (.univ_norm h.pos) trivial⟩
  | add _ _ hf hg =>
    obtain ⟨_, hf⟩ := hf
    obtain ⟨_, hg⟩ := hg
    exact ⟨_, fun p => (norm_add_le ..).trans (add_le_add (hf p) (hg p))⟩
  | @closed f g _ ht hf =>
    obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.mp ht _ zero_lt_one).exists
    obtain ⟨B, hB⟩ := hf n
    exact ⟨B + 1, fun p => (norm_le_norm_add_norm_sub' _ (f n p)).trans
      (add_le_add (hB p) (by simpa [dist_eq_norm] using (hn p).le))⟩
  | aggregate A _ hn hb _ => exact A.bound hn hb

lemma width (hf : Sat G f) (h : Base G R) : LaunchDepth.HasWidth f R := by
  obtain ⟨M, hM⟩ := hf.bound h
  refine ⟨hf.ni h, M, fun p _ v hv => ?_⟩
  have hd : Disc (fun t : 𝓡 => f (p + t • v)) :=
    hf.fit (LaunchDepth.Shade.discOn fun t => p + t • v) fun g hg => by
      obtain ⟨_, hd⟩ := (h.width hg).2
      exact (hd (mem_univ p) hv).disc
  exact hd.bdisc fun _ _ => hM _

lemma limit {f g : AsymptoticVector3 → 𝓡} {u v : ℕ → AsymptoticVector3 → 𝓡}
    (ht : TendstoUniformly u f atTop) {M : ℝ}
    (hb : ∀ n ε, (∀ p, ‖f p - u n p‖ ≤ ε) →
      ∀ p, ‖g p - v n p‖ ≤ M * ε) :
    TendstoUniformly v g atTop := by
  rw [Metric.tendstoUniformly_iff] at ht ⊢
  simp only [dist_eq_norm] at ht ⊢
  intro δ hd
  obtain ⟨ε, he, hle⟩ : ∃ ε, 0 < ε ∧ M * ε < δ := by
    have hu : Tendsto (fun ε => M * ε) (𝓝[>] 0) (𝓝 0) := by
      have hi : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using hi.const_mul M
    have hp : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
    exact (hp.and (hu.eventually (gt_mem_nhds hd))).exists
  filter_upwards [ht ε he] with n hn p
  exact (hb n ε (fun q => (hn q).le) p).trans_lt hle

private lemma left (h : Base G R) (hf : Sat G f)
    (hgen : ∀ g, G g → Sat G (fun p => f p * g p))
    (hg : Sat G g) : Sat G (fun p => f p * g p) := by
  obtain ⟨M, hM⟩ := hf.bound h
  induction hg with
  | gen g => exact hgen _ g
  | add _ _ ih jh => exact (ih.add jh).congr fun _ => (mul_add ..).symm
  | closed _ ht ih =>
    refine closed ih (limit ht (M := M) ?_)
    intro n ε he p
    rw [← mul_sub]
    exact norm_mul_le_of_le (hM p) (he p)
  | @aggregate u B A _ hn hb ih =>
    refine (aggregate (f := fun p x => f p * u p x) A ih
      ((hf.ni h).liftLeft.mul hn) (M := M * B) ?_).congr fun p =>
        A.fn.smul (hn.holdLeft (mem_univ p)) _
    exact fun p x hx => norm_mul_le_of_le (hM p) (hb p x hx)

lemma mul (hf : Sat G f) (hg : Sat G g) (h : Base G R) :
    Sat G (fun p => f p * g p) :=
  left h hf (fun _ hv =>
    (left h (gen hv) (fun _ hw => h.mul hv hw) hf).congr fun _ => mul_comm ..) hg

end Sat

def Base.shade (h : Base G R) : LaunchDepth.Shade AsymptoticVector3 where
  fit f _ := Sat G f
  mono hf _ := hf
  zero _ := Sat.gen (h.const 0)
  const a := Sat.gen (h.const a)
  add hf hg := Sat.add hf hg
  mul hf hg := Sat.mul hf hg h
  closed hf ht := Sat.closed hf ht
  ci hf hn hb := Sat.aggregate (.cont _ _) hf hn hb
  isum hf hn hb := Sat.aggregate (.step _ _) hf hn hb

/-- A horizontal averaging operator. -/
structure Pane where
  k : AsymptoticVector2 × AsymptoticVector2 → 𝓡
  B : ℝ
  window : LaunchDepth.Polar.Window k B
  r : 𝓡
  s : 𝓡
  ne : r ≠ 0
  small : ‖r‖ ≤ 1
  side : ‖s‖ ≤ ‖r‖

namespace Pane

variable (w : Pane)

def kernel (f : AsymptoticVector3 → 𝓡) (p h) :=
  w.k (hor p, h) * f (p + mk3 (w.r • h) w.s)

abbrev avg := LaunchDepth.hAvg w.r w.s w.k

lemma norm (q) : ‖w.k q‖ ≤ w.B :=
  w.window.disc.norm_le (.univ_norm one_pos) trivial

lemma bound {M} (hf : ∀ p, ‖f p‖ ≤ M) (p h) : ‖w.kernel f p h‖ ≤ w.B * M :=
  norm_mul_le_of_le (w.norm _) (hf _)

lemma cut (f p h) (hh : 1 < ‖h‖) : w.kernel f p h = 0 :=
  w.window.cut_integrand f _ _ p h hh

lemma space (hf : NearlyInternal f) (p) : Spaceable (w.kernel f p) :=
  w.window.space hf _ _ p

lemma avg_bound {M} (hn : NearlyInternal f) (hf : ∀ p, ‖f p‖ ≤ M)
    (p) : ‖w.avg f p‖ ≤ w.B * M := by
  change ‖spaceIntegral (w.kernel f p)‖ ≤ _
  simpa only [one_pow, one_mul] using
    norm_spaceIntegral_le (w.space hn p).1 zero_le_one (w.cut f p) (w.bound hf p)

lemma avg_add (hf : NearlyInternal f) (hg : NearlyInternal g) :
    w.avg (fun p => f p + g p) = fun p => w.avg f p + w.avg g p := by
  funext p
  simp only [avg, LaunchDepth.hAvg, mul_add]
  exact spaceIntegral_add (w.space hf p) (w.space hg p)

lemma avg_sub (hf : NearlyInternal f) (hg : NearlyInternal g) (p) :
    w.avg (fun q => f q - g q) p = w.avg f p - w.avg g p := by
  simp only [avg, LaunchDepth.hAvg, mul_sub]
  exact spaceIntegral_sub (w.space hf p) (w.space hg p)

variable {A : Agg} {u : AsymptoticVector3 → 𝓡 → 𝓡}

lemma joint (hn : NearlyInternalOn (uncurry u) (univ ×ˢ A.span)) :
    NearlyInternalOn (fun q => w.kernel (fun p => u p q.1.2) q.1.1 q.2)
      ((univ ×ˢ A.span) ×ˢ univ) := by
  unfold kernel
  have hk := w.window.ni
  refine NearlyInternalOn.mul (by fun_prop) ?_
  let l (q : (AsymptoticVector3 × 𝓡) × AsymptoticVector2) :=
    (q.1.1 + mk3 (w.r • q.2) w.s, q.1.2)
  have hl : NearlyInternalOn l ((univ ×ˢ A.span) ×ˢ univ) := by unfold l; fun_prop
  exact hn.comp hl fun _ hq => ⟨trivial, hq.1.2⟩

lemma cube_setup {t} (ht : 0 ≤ t) (ht' : 1 < ‖t‖) (p) (hf : NearlyInternal f) :
    w.avg f p = cubeIntegral t (w.kernel f p) :=
  spaceIntegral_eq (w.space hf p).1 ht fun _ hh => w.cut _ _ _ (ht'.trans_le hh)

lemma integral (f p) : w.avg f p = spaceIntegral (w.kernel f p) :=
  rfl

lemma swap (hn : NearlyInternalOn (uncurry u) (univ ×ˢ A.span)) :
    w.avg (fun p => A.op (u p)) = fun p => A.op (fun y => w.avg (fun q => u q y) p) := by
  funext p
  have e : w.kernel (fun p => A.op (u p)) p =
      fun h => A.op (fun y => w.kernel (fun q => u q y) p h) :=
    funext fun _ => (A.fn.smul (hn.holdLeft (mem_univ _)) _).symm
  simp only [w.integral, e]
  refine IsNIFunctional.comm_spaceIntegral A.fn (f := fun y => w.kernel (fun q => u q y) p) ?_ ?_
  · have n : NearlyInternalOn (fun q => ((p, q.1), q.2)) (A.span ×ˢ (univ : Set AsymptoticVector2)) :=
      ((NearlyInternalOn.const p).prod NearlyInternalOn.id.fst).prod NearlyInternalOn.id.snd
    -- Avoid expected type propagation through the kernel
    have h := (w.joint hn).comp n
      fun _ hz => ⟨⟨trivial, hz.1⟩, trivial⟩
    exact h
  · exact ⟨1, fun y _ => w.cut (fun q => u q y) p⟩

/-- For averages, saturation lifts both membership and analytic tests. -/
lemma fit_avg (h : Base G R) (S : LaunchDepth.Shade AsymptoticVector3)
    (hgen : ∀ f, G f → S.fit (w.avg f) 0) (hf : Sat G f) : S.fit (w.avg f) 0 := by
  induction hf with
  | gen hf => exact hgen _ hf
  | add hf hg ih jh =>
    rw [w.avg_add (hf.ni h) (hg.ni h)]
    exact S.add ih jh
  | @closed f g hf ht ih =>
    refine S.closed ih (Sat.limit ht (M := w.B) ?_)
    intro n ε hε p
    have hg : NearlyInternal g := (Sat.closed hf ht).ni h
    have hn := (hf n).ni h
    rw [← w.avg_sub hg hn]
    exact w.avg_bound (hg.sub hn) hε p
  | @aggregate u _ A _ hn hb ih =>
    rw [w.swap hn]
    exact A.fit S ih
      (NearlyInternalOn.spaceIntegral (w.joint hn) ⟨1, fun x _ => w.cut (fun q => u q x.2) x.1⟩)
      (fun p y hy => w.avg_bound (hn.holdRight hy) (fun q => hb q y hy) p)

/-- Analytic gain of the operator on this input: full discs at averaging length. -/
def Wide (f : AsymptoticVector3 → 𝓡) : Prop :=
  ∀ p v, ‖v‖ ≤ ‖w.r‖ → Disc (fun t : 𝓡 => w.avg f (p + t • v))

end Pane

/-- Generator criterion for a thread: include all slow functions; check
translations at strictly smaller scales (for derivative closure) and averages
at every scale up to one. -/
structure Kit (G : Palette) (R : ℝ) : Prop extends Base G R where
  slow {f : _} : LaunchDepth.HasWidth f 1 → Sat G f
  shift {f : _} {v : AsymptoticVector3} : G f → ‖v‖ < R → Sat G (fun p => f (p + v))
  pane (w : Pane) {f : _} : G f → Sat G (w.avg f) ∧ w.Wide f

namespace Kit

variable (h : Kit G R)
include h

lemma translate (hf : Sat G f) {v : AsymptoticVector3} (hv : ‖v‖ < R) :
    Sat G (fun p => f (p + v)) :=
  hf.fit (h.toBase.shade.reindex (fun p => p + v) (by fun_prop)) fun _ hg => h.shift hg hv

lemma derivative (hf : Sat G f) (d) : Sat G (dirDerivWithin univ d f) := by
  obtain ⟨_, hd⟩ := (hf.width h.toBase).2
  obtain ⟨a, v, rfl, _, hv⟩ := NormSurj.normalize 𝓡 h.pos d
  let S := h.toBase.shade
  have hc := S.fit_dcoeff (w := 0) (fun p => hd (mem_univ p) hv)
    (fun z hz => h.translate hf (v := z • v) (by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans_lt
        (mul_lt_of_lt_one_left h.pos hz))) 1
  apply S.congr (S.const_mul a hc)
  intro p
  rw [dcoeff_one, ← LaunchDepth.Polar.dirDerivWithin_deriv h.pos hd,
    dirDerivWithin, dirDerivWithin, map_smul, smul_eq_mul]

lemma average (w : Pane) (hf : Sat G f) {A} (hb : ∀ p, ‖f p‖ ≤ A) :
    Sat G (w.avg f) ∧ DiscMap 𝓡 univ {v | ‖v‖ ≤ ‖w.r‖} (w.avg f) (w.B * A) := by
  refine ⟨w.fit_avg h.toBase h.toBase.shade (fun _ hg => (h.pane w hg).1) hf,
    fun p _ v hv => ?_⟩
  have d : Disc (fun t : 𝓡 => w.avg f (p + t • v)) :=
    w.fit_avg h.toBase (LaunchDepth.Shade.discOn fun z : 𝓡 => p + z • v)
      (fun _ hg => (h.pane w hg).2 p v hv) hf
  exact d.bdisc fun _ _ => w.avg_bound (hf.ni h.toBase) hb _

def thread (h : Kit G R) : LaunchDepth.Thread where
  shade := h.toBase.shade
  of_slow hw := h.slow hw
  derivative _ _ hf := h.derivative hf
  average _ hb hf ne le side hw := h.average ⟨_, _, hw, _, _, ne, le, side⟩ hf hb

end Kit

namespace Pane

variable (w : Pane)

lemma disc (x : AsymptoticVector2) : DiscMap 𝓡 univ {v | ‖v‖ ≤ 1} (fun p => w.k (hor p, x)) w.B := by
  intro p _ v hv
  have hd : ‖(hor v, (0 : AsymptoticVector2))‖ ≤ 1 := by
    simpa [Prod.norm_def] using (norm_hor_le v).trans hv
  exact (w.window.disc (mem_univ (hor p, x)) hd).congr fun t _ => by
    congr 1
    apply Prod.ext <;> simp

lemma slice (x) : LaunchDepth.HasWidth (fun p => w.k (hor p, x)) 1 :=
  ⟨by have := w.window.ni; fun_prop, _, w.disc x⟩

lemma avg_width (hw : LaunchDepth.HasWidth f R) (hr : R ≤ 1) : LaunchDepth.HasWidth (w.avg f) R := by
  obtain ⟨hn, M, hd⟩ := hw
  refine ⟨w.window.ni_avg hn _ _, 1 ^ 2 * (w.B * M), fun p _ v hv => ?_⟩
  refine BDisc.spaceIntegral zero_le_one (f := fun t => w.kernel f (p + t • v)) ?_
    (fun _ _ => (w.space hn _).1) (fun _ _ => w.cut f _)
  intro x
  unfold kernel
  apply (w.disc x (mem_univ p) (le_trans hv hr)).mul
  simp_rw [add_right_comm p _ (mk3 _ _)]
  exact hd trivial hv

lemma wide_of_width (hw : LaunchDepth.HasWidth f R) (hr : R ≤ 1) (hs : ‖w.r‖ ≤ R) : w.Wide f := by
  obtain ⟨_, hd⟩ := (w.avg_width hw hr).2
  exact fun p _ hv => (hd (mem_univ p) (hv.trans hs)).disc

/-- Saturated average via shifts (used when averaging below a wavelength). -/
lemma sat (h : Base G R) (slow : ∀ g, LaunchDepth.HasWidth g 1 → Sat G g)
    (hf : Sat G f) (shift : ∀ v : AsymptoticVector3, ‖v‖ ≤ ‖w.r‖ → Sat G (fun p => f (p + v))) :
    Sat G (w.avg f) := by
  obtain ⟨_, hb⟩ := hf.bound h
  refine h.shade.space (w := 0) (f := w.kernel f) ?_ (w.window.ni_integrand (hf.ni h) _ _)
    (w.bound hb) ⟨1, fun p _ => w.cut f p⟩
  intro x
  change Sat G _
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · refine (slow _ (w.slice x)).mul (shift (mk3 (w.r • x) w.s) ?_) h
    rw [norm_mk3, norm_smul]
    exact max_le (mul_le_of_le_one_right (norm_nonneg _) hx) w.side
  · exact (Sat.gen (h.const 0)).congr fun _ => (w.cut _ _ _ hx).symm

end Pane

end PressureFeedback.WaveMatch

end

end OAI.MathematicalPhysics.NavierStokes
