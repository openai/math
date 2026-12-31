module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Weaving.Circle
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.CalcSymTransition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLocalInv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthStd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI

/-!
# All-orders symbolism for circle iteration

Setup and estimates for defect iteration, in
particular Taylor bounds comparing two iterates. `Trial` packages a state
of the iteration with bounds on errors; `Start.trial` is our initial state.
`Bundle`: just the cloth with bounds and `Rich` loom, no error control.

First some symbol language. Here OK abstracts a slow size: bounds as
`Sym` through all orders with no derivative cost. We wrap some of that API
to keep the specialization (for brevity and dot notation through chains).
`OK.quadratic` is our two-point Taylor bound.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Weaving

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

set_option autoImplicit false

open Extensions
open scoped Dominance

open Set _root_.Filter
open scoped Topology

open Cyl ER Robust.Train
open Gauge (Drift)

open scoped Matrix.Norms.Elementwise

variable {K : Scale}
variable {E D F ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev OK (K : Scale) (f : ℋ (E → F)) (x : ℋ E) (w : ℋ ℝ) : Prop :=
  K.g.Sym ⊤ f x (fun _ => 1) w

variable {f g : ℋ (E → F)} {d : ℋ (E → D)} {x : ℋ E} {w r : ℋ ℝ}

omit [NormedSpace ℝ F] in
private lemma same {v : ℋ F} : K.g.Dom (v - v) w := by simp only [sub_self]; exact Gauge.Dom.zero

namespace OK
open scoped VDom

lemma congr (h : OK K f x w) (hg : Ev (g =ᶠ[𝓝 x] f)) : OK K g x w := Gauge.Sym.congr h hg

lemma add (h : OK K f x w) (hg : OK K g x w) : OK K (fun y => f y + g y) x w := Gauge.Sym.add h hg

lemma sub (h : OK K f x w) (hg : OK K g x w) : OK K (fun y => f y - g y) x w := Gauge.Sym.sub h hg

lemma neg (h : OK K f x w) : OK K (fun y => -f y) x w := Gauge.Sym.neg h

lemma prod (h : OK K f x w) (hd : OK K d x w) : OK K (fun y => (f y, d y)) x w :=
  Gauge.Sym.prodMk h hd

lemma pi [Fintype κ] {p : ℋ (E → κ → F)} (h : ∀ i, OK K (fun y => p y i) x w) : OK K p x w :=
  Gauge.Sym.pi h

lemma app [Fintype κ] {p : ℋ (E → κ → F)} (h : OK K p x w) (i : κ) : OK K (fun y => p y i) x w :=
  Gauge.Sym.apply h i

lemma clm (h : OK K f x w) (L : F →L[ℝ] D) : OK K (fun y => L (f y)) x w := Gauge.Sym.clm h L

lemma fst {p : ℋ (E → D × F)} (h : OK K p x w) : OK K (fun y => (p y).1) x w := Gauge.Sym.fst h

lemma snd {p : ℋ (E → D × F)} (h : OK K p x w) : OK K (fun y => (p y).2) x w := Gauge.Sym.snd h

lemma mono (h : OK K f x w) (hr : K.g.Dom w r) : OK K f x r :=
  Gauge.Sym.mono h hr

lemma compose [Axes D κ] [Fintype κ] {p : ℋ (D → F)} (hd : K.g.Drift ⊤ d x (fun _ => 1) 1)
    (h : OK K p (d x) w) : OK K (fun y => p (d y)) x w :=
  Gauge.Sym.comp h hd.fits_one

lemma identity (h : K.g.Dom x 1) : OK K (fun y => y) x 1 :=
  Drift.id.sym h

lemma cat (h : OK K f x w) (n : ℕ) : Ev (CAt n f x) := h.uc _ le_top

lemma diff (h : OK K f x w) : Ev (DifferentiableAt ℝ f x) := h.uc.diff le_top

lemma pd (h : OK K f x w) (i : ι) : OK K (pd i f) x w := by
  simpa only [mul_one] using Gauge.Sym.pd (l := ⊤) h i le_top

lemma deriv [Fintype ι] (h : OK K f x w) : OK K (fderiv ℝ f) x w :=
  h.drift.fderiv_one le_top

lemma zero : OK K (fun _ => (0:F)) x w := Gauge.Sym.zero

private lemma flat : OK K (f - f) x w := by simp only [sub_self]; exact zero

lemma const {v : ℋ F} (hv : K.g.Dom v w) : OK K (fun _ => v) x w := Gauge.Sym.const hv

lemma fixed (v : F) : OK K (fun _ => v) x 1 := Gauge.Sym.fixed v

lemma sum [Fintype κ] {p : ℋ (E → κ → F)} (h : ∀ i, OK K (fun y => p y i) x w) :
    OK K (fun y => ∑ i, p y i) x w :=
  Gauge.Sym.sum Finset.univ (f := fun i y => p y i) (fun i _ => h i)

variable {a b : ℋ (E → ℝ)}

lemma inv (h : OK K a x 1) (ha : K.g.Dom (1:ℋ ℝ) (a x)) : OK K (fun y => (a y)⁻¹) x 1 := by
  simpa only [inv_one] using Gauge.Sym.inv h (by vdom [ha]) (by vdom [ha])

lemma eval {p : ℋ (E → D →L[ℝ] F)} (h : OK K p x r) (hd : OK K d x w) :
    OK K (fun y => p y (d y)) x (r*w) := Gauge.Sym.eval h hd

lemma smul (ha : OK K a x r) (h : OK K f x w) :
    OK K (fun y => a y • f y) x (r*w) := Gauge.Sym.smul ha h

lemma smulL (ha : OK K a x 1) (h : OK K f x w) :
    OK K (fun y => a y • f y) x w := by simpa only [one_mul] using ha.smul h

lemma smulR (ha : OK K a x w) (h : OK K f x 1) :
    OK K (fun y => a y • f y) x w := by simpa only [mul_one] using ha.smul h

lemma mul (ha : OK K a x r) (h : OK K b x w) :
    OK K (fun y => a y * b y) x (r*w) := Gauge.Sym.mul ha h

lemma mulL (ha : OK K a x 1) (h : OK K b x w) :
    OK K (fun y => a y * b y) x w := by simpa only [one_mul] using ha.mul h

lemma mulR (ha : OK K a x w) (h : OK K b x 1) :
    OK K (fun y => a y * b y) x w := by simpa only [mul_one] using ha.mul h

lemma base (h : OK K (f - g) x w) (hg : OK K g x 1) (hw : K.g.Dom w 1) :
    OK K f x 1 := by
  simpa only [Pi.sub_apply, sub_add_cancel] using (h.mono hw).add hg

lemma pullL [Axes D κ] [Fintype ι] {z : ℋ (E × D)} (h : OK K f z.1 w) :
    OK K (fun y : E × D => f y.1) z w := compose Drift.id.fst h

lemma clock {t : ℋ ℝ} (ht : Ev (t ∈ Icc 0 1)) : OK K Prod.snd (x, t) 1 :=
  Drift.id.snd.sym (Gauge.Dom.of_le (by evt [ht]; simpa [abs_of_nonneg ht.1] using ht.2))

section Taylor

variable [Fintype ι] [Axes D κ] [Fintype κ]
variable {p a b : ℋ (E → D)} {H : ℋ (D → F)}

lemma lip_ball (ha : OK K (a - p) x r) (hb : OK K (b - p) x r)
    (h : OK K (a - b) x w) (hp : OK K p x 1) (hr : K.g.Dom r 1)
    (hH : ∀ y : ℋ D, K.g.Dom (y - p x) r → OK K H y 1) :
    OK K (fun y => H (a y) - H (b y)) x w := by
  exact Gauge.Sym.comp_sub_one h (ha.base hp hr).drift (hb.base hp hr).drift
    (fun y hy => (hH y (Gauge.Dom.on_segment hb.val ha.val hy)).drift)

/-- Two-point Taylor estimate in the slow symbol class, linear part at base. -/
lemma quadratic (ha : OK K (a - p) x r) (hb : OK K (b - p) x r)
    (h : OK K (a - b) x w) (hp : OK K p x 1) (hr : K.g.Dom r 1)
    (hH : ∀ y : ℋ D, K.g.Dom (y - p x) r → OK K H y 1) :
    OK K (fun y => H (a y) - H (b y) - fderiv ℝ H (p y) (a y - b y)) x (r*w) := by
  let q : ℋ (E × ℝ → D) := fun z => b z.1 + z.2 • (a z.1 - b z.1)
  let P : ℋ (E × ℝ → F) := fun z => H (q z) - z.2 • fderiv ℝ H (p z.1) (a z.1 - b z.1)
  have hqp (t : ℋ ℝ) (ht : Ev (t ∈ Icc 0 1)) :
      OK K (q - fun z => p z.1) (x, t) r := by
    refine (hb.pullL.add ((clock ht).smulL (ha.sub hb).pullL)).congr ?_
    evt []
    filter_upwards with y
    simp only [q, Pi.sub_apply, sub_sub_sub_cancel_right]
    abel
  have hq (t : ℋ ℝ) (ht : Ev (t ∈ Icc 0 1)) := (hqp t ht).base hp.pullL hr
  suffices OK K (fun y => P (y, 1) - P (y, 0)) x (r*w) by
    simpa [P, q, sub_right_comm] using this
  refine Gauge.sym_step P ?_ ?_
  · intro t ht
    have h1 := compose (hq t ht).drift (hH _ (hqp t ht).val)
    have h2 := (compose hp.drift (hH _ same).deriv).eval h
    have h3 := (clock ht).smul h2.pullL
    unfold P
    simp only [sub_eq_add_neg (G := F)]
    exact h1.uc.add h3.uc.neg
  intro t ht
  have h3 : OK K ((fun y => q (y, t)) - p) x r :=
    (compose (Drift.id.prodMk (.const t)) (hqp t ht) :)
  have h4 := h3.lip_ball flat h3 hp hr (fun y hy => (hH y hy).deriv)
  refine (h4.eval h).congr ?_
  evt [(hq t ht).diff, (hH _ (hqp t ht).val).cat 1] with hq hH
  filter_upwards [Tendsto.comp hq.continuousAt (continuousAt_id.prodMk_nhds continuousAt_const)
    |>.eventually (hH.eventually (by decide))] with y hy
  change CAt 1 H (q (y, t)) at hy
  have hdy : HasDerivAt (fun u => q (y, u)) (a y - b y) t := hasDerivAt_affine (b y) (a y - b y) t
  simpa only [Pi.sub_apply, sub_apply, one_smul] using!
    (((hy.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t hdy).sub
    ((hasDerivAt_id' t).smul_const (fderiv ℝ H (p y) (a y - b y)))).deriv

end Taylor

/-! Symbol bounds through construction of the circle operator `strike`. -/

variable {u : ℋ (E → Ten ℝ)} {j : ℋ (E → Inp ℝ)}
variable {A B : ℋ (E → Mat 4)} {p q : ℋ (E → X 4)}

lemma mm (ha : OK K A x 1) (hb : OK K B x 1) : OK K (fun y => (A y).mm (B y)) x 1 := by
  simpa only [one_mul] using Gauge.Sym.mm ha hb

lemma mv (ha : OK K A x 1) (hp : OK K p x w) : OK K (fun y => (A y).mv (p y)) x w := by
  simpa only [one_mul] using Gauge.Sym.mv ha hp

lemma bil (ha : OK K A x 1) (hp : OK K p x 1) (hq : OK K q x w) :
    OK K (fun y => (A y).bil (p y) (q y)) x w := by
  simpa only [one_mul] using Gauge.Sym.bil ha hp hq

lemma metric (h : OK K j x w) : OK K (fun y => (j y).g) x w := pi fun i => h.app (.g i)

lemma tensor (h : OK K u x w) : OK K (fun y => unpack (u y)) x w :=
  pi fun _ => pi fun _ => h.app _

lemma raised (h : OK K u x 1) (ht : K.g.Adm (unpack (u x))) : OK K (fun y => uu (u y)) x 1 :=
  h.tensor.mat_inv (ht.temporal.mono fun g => g.lorentz.det) ht.inv

lemma normer (h : OK K u x 1) (ht : K.g.Adm (unpack (u x))) :
    OK K (fun y => normalizer (u y)) x 1 :=
  (tw_norm h.twin ht ht).left

lemma localF (h : OK K j x 1) (ht : K.g.Adm (unpack (j x).g)) :
    OK K (fun y => (j y).localF) x 1 :=
  (Inp.F_twin h.twin ht ht).left

lemma inp {p : ℋ (E → Four (Ten ℝ))} {q : ℋ (E → Four (Four (Ten ℝ)))}
    {d : ℋ (E → Data ℝ)} (hu : OK K u x w) (hp : OK K p x w) (hq : OK K q x w)
    (hd : OK K d x w) :
    OK K (fun y => Inp.mk (u y) (p y) (q y) (d y)) x w := by
  apply pi
  rintro (i|i|i|i)
  · exact hu.app i
  · exact (hp.app _).app _
  · exact ((hq.app _).app _).app _
  · exact hd.app i

variable {z : ℋ (E → Rake)} {a : ℋ (E → PhaseJet)}

lemma kick {b : ℋ (E → Harm)} (ha : OK K a x 1) (hb : OK K b x w) :
    OK K (fun y => Rake.kick (a y) (b y)) x w := by
  refine inp zero (pi fun i => (ha.fst.app i).smulL hb.fst) (pi fun i => pi fun j => ?_) zero
  exact ((((ha.snd.app i).app j).smulL hb.fst).add
    ((ha.fst.app i).smulL (hb.snd.app j))).add ((ha.fst.app j).smulL (hb.snd.app i))

lemma reduced (h : OK K z x 1) : OK K (fun y => (z y).reduced) x 1 :=
  (h.fst.fst.add (h.snd.fst.smulL h.snd.snd.fst.fst)).add (h.fst.snd.kick h.snd.snd.fst.snd)

lemma strike (h : OK K z x 1) (ht : K.g.Adm (unpack (z x).1.1.g))
    (hs : K.g.Adm (unpack (z x).reduced.g)) : OK K (fun y => (z y).strike) x 1 := by
  have q := h.reduced.metric
  have v := h.fst.snd.fst
  have u := h.snd.snd.fst.fst.metric.tensor.mm (h.fst.fst.metric.raised ht)
  have t : OK K (fun y => (z y).tail) x 1 := (q.normer hs).mulL (((q.raised hs).mm u).bil v v)
  exact (h.reduced.localF hs).sub (t.smulL h.snd.snd.snd)

lemma optic (h : OK K j x 1) (ht : K.g.Adm (unpack (j x).g))
    (hg : Ev (∀ᶠ y in 𝓝 x, Temporal (unpack (j y).g))) :
    OK K (fun y => optic (j y)) x 1 := by
  refine ((h.metric.normer ht).smulL (h.metric.raised ht)).congr ?_
  evt [hg]; exact hg.mono fun _ => optic_eq

lemma weight (h : OK K j x 1) (ha : OK K a x 1) (ht : K.g.Adm (unpack (j x).g))
    (hg : Ev (∀ᶠ y in 𝓝 x, Temporal (unpack (j y).g))) :
    OK K (fun y => weight (j y) (a y)) x 1 := by
  have he : OK K (fun y => (j y).eCoeff) x 1 := (Inp.eCoeff_twin h.twin ht ht).left
  have hb (i) : OK K (fun y => (j y).eCoeff.b i) x 1 := he.snd.app (some i)
  refine sub (smulL (sum fun i => sum fun k => ?_) (fixed 1))
    (sum fun i => (ha.fst.app i).smulL (hb i))
  exact (((h.optic ht hg).app i).app k).mulL ((ha.snd.app i).app k)

lemma beat (h : OK K z x 1) (hs : K.g.Adm (unpack (z x).reduced.g)) :
    OK K (fun y => (z y).beat) x 1 :=
  (h.reduced.metric.normer hs).smulL h.snd.snd.snd

lemma input {s : ℋ Frozen} {b : ℋ TenF} {x : ℋ (X 4)}
    (h : OK K b x w) (hd : OK K s.data x w) : OK K (s.input b) x w :=
  Frozen.input_sym (h.lower le_top) hd

lemma grad {φ : ℋ ScalF} {x : ℋ (X 4)} (h : OK K φ x w) : OK K (grad4 φ) x w :=
  pi h.pd

lemma angle {φ : ℋ ScalF} {x : ℋ (X 4)} (h : OK K φ x w) : OK K (angleJet φ) x w :=
  h.grad.prod (pi fun i => pi fun j => (h.pd j).pd i)

lemma notes {V : ℋ Field.Air} {z : ℋ (X 4 × ℝ)} (h : OK K V z w) :
    OK K (notes V) z w :=
  ((inp h (pi fun _ => h.pd _) (pi fun _ => pi fun _ => (h.pd _).pd _) zero).prod
    ((h.pd _).prod (pi fun _ => (h.pd _).pd _))).prod ((h.pd _).pd _)

lemma bounds (h : OK K f x w) (v : List ι) : K.g.Dom (pds v f x) w := h.bound_one v le_top

lemma of_jets (h : ∀ n : ℕ, Ev (Jets n f x r)) (hd : K.g.Dom r w) : OK K f x w := by
  refine Gauge.Sym.of_one_cost (fun n _ => (h n).mono (·.smooth)) fun v _ _ => hd.mono_left ?_
  evt [h v.length] with h
  exact (h.bound v le_rfl).trans (le_abs_self _)

lemma jets [Finite ι] (h : OK K f x w) (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    Ev (Jets n f x (K.val^ε * |w|)) := by
  have : Ev (∀ v, v.length ≤ n → ‖pds v f x‖ ≤ K.val^ε * |w|) :=
    Ev.forall_words fun v _ => h.bounds v ε he
  evt [h.cat n, this] with hc hb
  exact ⟨hc, hb⟩

end OK

/-! ## All-orders problem -/

open Loom

def small (K : Scale) : ℋ ℝ := K.val ^ (-0.25:ℝ)

lemma small_dom (K : Scale) : K.g.Dom (small K) 1 := by
  unfold small; dominance

variable {l : ℋ Loom} {t : ℋ Tube} {c d : ℋ Cloth}

namespace Rich

variable (h : Rich l K)
include h

lemma std : Ev l.Standard := (h.ready 0).mono (·.toStandard)
lemma Hdom : K.g.Dom l.H 1 := by dominance only [h.subpower]

/-- Slow all-orders solve. Saturate to a finite contract of nonstandard
order with infinitesimal extra loss exponent on the forcing size. -/
lemma solve {f : ℋ TenF} (hs : Ev (l.Supported f)) (hf : ∀ x : ℋ (X 4), OK K f x w) :
    ∃ b : ℋ TenF, Ev (l.Supported b ∧ EqOn (l.law.linF l.g b) f l.ball) ∧
      ∀ x : ℋ (X 4), OK K b x w := by
  let p : ℋ (ℕ × ℝ → Prop) := fun z =>
    ∃ b, l.Supported b ∧ (∀ x, Jets z.1 b x (l.H * (K.val^z.2 * |w|))) ∧
      EqOn (l.law.linF l.g b) f l.ball
  have hp : ∀ᶠ z in atTop ×ˢ 𝓝[>] 0, Ev (p z) := by
    filter_upwards [prod_mem_prod (mem_atTop 2) self_mem_nhdsWithin] with ⟨n, ε⟩ hn
    have : Ev (∀ x, Jets (n+20) f x (K.val^ε * |w|)) :=
      Ev.forall_iff.mpr fun x => (hf x).jets _ hn.2
    evt [hs, h.ready n, this] with hs h hf
    have := K.pos
    exact h.solver _ hn.1 le_rfl f _ (by positivity) hs hf
  obtain ⟨z, hz, e⟩ := Spillover.extract _ p hp.frequently
  obtain ⟨b, hb⟩ := Ev.exists_iff.mp e
  have hc : Cv z.2 0 := hz.snd.mono_right nhdsWithin_le_nhds
  refine ⟨b, hb.mono fun h => ⟨h.1, h.2.2⟩, fun x =>
    OK.of_jets (r := l.H * (K.val^z.2 * |w|)) (fun n => ?_)
      (by dominance only [hc.mag_rpow K, h.Hdom])⟩
  evt [hb, hz.fst.eventually (eventually_ge_atTop n)] with hb hi
  exact jets_mono (hb.2.1 x) hi

end Rich

local instance rakeAxes : Axes Rake (Fin (Module.finrank ℝ Rake)) :=
  Axes.ofBasis (Module.finBasis ℝ Rake)

abbrev On (l : ℋ Loom) (x : ℋ (X 4)) := Ev (x ∈ l.ball)

structure Here (l : ℋ Loom) (t : ℋ Tube) (x : ℋ (X 4)) : Prop where
  tile : Ev (t ∈ l.tiles)
  image : Ev (x ∈ t.image)

abbrev AllOn (l : ℋ Loom) (K : Scale) (b : ℋ TenF) (w : ℋ ℝ) :=
  ∀ x : ℋ (X 4), On l x → OK K b x w

lemma AllOn.cont {b : ℋ TenF} (hb : AllOn l K b w) : Ev (ContinuousOn b l.ball) :=
  Ev.forall_imp.mpr fun x hx =>
    (hb x hx).diff.mono fun h => h.continuousAt.continuousWithinAt

variable {x : ℋ (X 4)} {z : ℋ (X 4 × ℝ)}

namespace Rich
variable (h : Rich l K)
include h

lemma tile (ht : Ev (t ∈ l.tiles)) : Ev (l.Tile t) := by
  evt [h.std, ht] with h ht; exact h.tile _ ht

lemma inside (hx : Here l t x) : Ev (rad x < l.R+l.d) := by
  evt [h.tile hx.tile, hx.image] with h hi; exact h.radius _ hi

lemma on (hx : Here l t x) : On l x := (h.inside hx).mono (·.le)

lemma wt_dom (hx : Here l t x) : K.g.Dom (wt t x) 1 := by
  refine Gauge.Dom.of_le ?_
  evt [h.tile hx.tile, hx.image] with h hi
  simpa [abs_of_pos (wt_pos ..)] using h.wt_le hi

lemma base : AllOn l K l.g 1 := by
  intro x hx
  refine OK.of_jets (fun n => ?_) h.Hdom
  evt [h.ready n, hx] with h hx; exact (h.base _ hx).1

lemma raw (hx : On l x) : OK K (l.raw l.g) x 1 := by
  refine (h.base x hx).input (OK.of_jets (fun n => ?_) h.Hdom)
  evt [h.ready n, hx] with h hx; exact (h.base _ hx).2

lemma param (ht : Ev (t ∈ l.tiles)) (hx : Ev (x ∈ t.box)) : OK K t.param x 1 := by
  refine OK.of_jets (fun n => ?_) h.Hdom
  evt [h.ready n, ht, hx] with h ht hx; exact h.param _ ht _ hx

lemma coord (hx : Here l t x) : OK K t.coord x 1 := by
  refine OK.of_jets (fun n => ?_) h.Hdom
  evt [h.ready n, hx.tile, hx.image] with h ht hx; exact h.coord _ ht _ hx

lemma lab (hx : Here l t x) (i) : OK K (t.lab i) x 1 := (h.coord hx).app _

lemma rawLin {b : ℋ TenF} (hb : AllOn l K b w) (hx : On l x) :
    OK K (l.rawLin b) x w := by
  obtain ⟨c, hc, he⟩ := Gauge.Dom.uniform (x := b) (p := fun x => x ∈ l.ball) (a := fun _ => w)
    (fun x hx => (hb x hx).val)
  refine (hb x hx).input (OK.of_jets (r := l.H*(c*|w|)) (fun n => ?_)
    (by dominance only [hc, h.Hdom]))
  evt [h.ready n, hx, hb.cont, he] with h hx hb he
  exact h.channel _ _ hb (mul_nonneg (zero_le_one.trans he.1) (abs_nonneg _)) he.2 _ hx

lemma safe {b : ℋ (Ten ℝ)} (hx : On l x) (hb : K.g.Dom (b - l.g x) (small K)) :
    K.g.Adm (unpack b) := by
  have hu : Ev (‖b - l.g x‖ ≤ l.H⁻¹) := by
    unfold small at hb
    have hp : Ev (0 < l.H) := h.std.mono (·.Hpos)
    have : Ev (‖b - l.g x‖ ≤ ‖l.H⁻¹‖) := by dominance only [hb, h.Hdom, hp]
    evt [this, hp]; simpa [abs_of_pos hp] using this
  have ht : Ev (Temporal (unpack b) ∧ temporalSize (unpack b) ≤ l.H) := by
    evt [hu, hx, h.std] with hu hx h; exact h.safe _ hx _ hu
  refine ⟨ht.mono (·.1), h.Hdom.mono_left ?_⟩
  evt [ht]
  have : 0 ≤ temporalSize (unpack b) := by
    unfold temporalSize Mat.lapse; positivity
  simpa [abs_of_nonneg this] using ht.2.trans (le_abs_self _)

lemma adm (hx : On l x) : K.g.Adm (tensor l.g x) := h.safe hx same

lemma temporal : Ev (∀ y ∈ l.ball, Temporal (tensor l.g y)) :=
  Ev.forall_imp.mpr fun _ hy => (h.adm hy).temporal

lemma localF_ball (hx : On l x) (j : ℋ (Inp ℝ))
    (hj : K.g.Dom (j - l.raw l.g x) (small K)) : OK K Inp.localF j 1 := by
  refine (OK.identity ?_).localF (h.safe hx ?_)
  · simpa using (hj.trans (small_dom K)).add (h.raw hx).val
  · exact (OK.const (x := x) hj).metric.val

lemma tuning (hx : Here l t x) : OK K (l.tuning t) x 1 :=
  ((h.raw (h.on hx)).prod (h.lab hx 0).angle).prod OK.zero

variable {p : ℋ Rake}

lemma safe_rake (hx : Here l t x)
    (hp : K.g.Dom (p - l.tuning t x) (small K)) :
    K.g.Dom p 1 ∧ K.g.Adm (unpack p.1.1.g) ∧ K.g.Adm (unpack p.reduced.g) := by
  have u := OK.const (x := x) hp
  have v : K.g.Dom p 1 := by
    simpa using (hp.trans (small_dom K)).add (h.tuning hx).val
  have hu : K.g.Dom (p.1.1.g - l.g x) (small K) := u.fst.fst.metric.val
  have hd : K.g.Dom p.2.1 (small K) := by
    simpa [Loom.tuning, Rake.mute] using u.snd.fst.val
  refine ⟨v, h.safe (h.on hx) hu, h.safe (h.on hx) ?_⟩
  simp only [Rake.reduced_g, add_sub_right_comm]
  exact hu.add ((OK.const hd).smulR (OK.const (x := x) v).snd.snd.fst.fst.metric).val

lemma strike_ball (hx : Here l t x) (p : ℋ Rake)
    (hp : K.g.Dom (p - l.tuning t x) (small K)) : OK K Rake.strike p 1 := by
  obtain ⟨hv, ha, hb⟩ := h.safe_rake hx hp
  exact (OK.identity hv).strike ha hb

lemma raw_eq {b d : ℋ TenF} (hb : AllOn l K b 1) (hd : AllOn l K d 1) (hx : On l x) :
    Ev ((l.raw b - l.raw d) =ᶠ[𝓝 x] l.rawLin (b-d)) := by
  evt [hb.cont, hd.cont, (hb x hx).cat 2, (hd x hx).cat 2, h.std] with hc hd cb cd h
  filter_upwards [cb.eventually (by decide), cd.eventually (by decide)] with y hb hdy
  exact h.raw_sub hc hd hb hdy

lemma raw_sub {b d : ℋ TenF} (hb : AllOn l K b 1) (hd : AllOn l K d 1)
    (hs : AllOn l K (b-d) w) (hx : On l x) : OK K (l.raw b - l.raw d) x w :=
  (h.rawLin hs hx).congr (h.raw_eq hb hd hx)

end Rich

/-- Iterates are small perturbations of the base. -/
structure Bundle (l : ℋ Loom) (K : Scale) (c : ℋ Cloth) : Prop extends Rich l K where
  neat : Ev (l.Neat c)
  slow : AllOn l K (c.b - l.g) (small K)
  phase : ∀ {t : ℋ Tube} {x : ℋ (X 4)}, Here l t x →
    OK K (c.φ t - t.lab 0) x (small K)
  weighted : ∀ {t : ℋ Tube} {z : ℋ (X 4 × ℝ)}, Here l t z.1 →
    OK K (c.V t) z (small K * wt t z.1)

structure Start (l : ℋ Loom) (K : Scale) (s : ℋ Cloth) : Prop extends Bundle l K s where
  seed (n : ℕ) : Ev (l.Seed K.val n s)

lemma start {s : ℋ Cloth} (h : Rich l K) (hs : ∀ n : ℕ, Ev (l.Seed K.val n s)) :
    Start l K s := by
  refine ⟨⟨h, (hs 0).mono (·.toNeat), ?_, ?_, ?_⟩, hs⟩
  · intro x hx
    refine OK.of_jets (r := l.H * small K) (fun n => ?_) (by dominance only [h.Hdom])
    evt [hs n, hx] with h hx; exact h.slow x hx
  · intro t x hx
    refine OK.of_jets (r := l.H * small K) (fun n => ?_) (by dominance only [h.Hdom])
    evt [hs n, hx.tile, hx.image] with h ht hx; exact h.phase _ ht _ hx
  · intro t z hx
    refine OK.of_jets (r := l.H * small K * wt t z.1) (fun n => ?_) (by dominance only [h.Hdom])
    evt [hs n, hx.tile, hx.image] with h ht hx; exact h.fast _ ht _ hx _

lemma OK.ang_sub {p q : ℋ ScalF} {x : ℋ (X 4)} (h : OK K (p - q) x w)
    (hp : OK K p x 1) (hq : OK K q x 1) : OK K (angleJet p - angleJet q) x w := by
  refine h.angle.congr ?_
  evt [hp.cat 2, hq.cat 2] with hp hq
  filter_upwards [hp.eventually (by decide), hq.eventually (by decide)] with y hp hq
  exact (angleJet_sub hp hq).symm

namespace Bundle

variable (h : Bundle l K c)
include h

lemma b : AllOn l K c.b 1 := fun x hx => (h.slow x hx).base (h.base x hx) (small_dom _)

lemma phi (hx : Here l t x) : OK K (c.φ t) x 1 :=
  (h.phase hx).base (h.lab hx 0) (small_dom _)

lemma fast (z : ℋ (X 4 × ℝ)) (hx : Here l t z.1) : OK K (c.V t) z (small K) :=
  (h.weighted hx).mono (by dominance only [h.wt_dom hx])

lemma rawDiff (hx : On l x) : OK K (l.raw c.b - l.raw l.g) x (small K) :=
  h.raw_sub h.b h.base h.slow hx

lemma admiss (hx : On l x) : K.g.Adm (tensor c.b x) :=
  h.safe hx (h.slow x hx).val

lemma rakeDiff (z : ℋ (X 4 × ℝ)) (hx : Here l t z.1) :
    OK K (l.rake K.val c t - fun y => l.tuning t y.1) z (small K) := by
  have h1 := (h.rawDiff (h.on hx)).prod
    ((h.phase hx).ang_sub (h.phi hx) (h.lab hx 0))
  have h2 : OK K (fun y => (K.val⁻¹, notes (c.V t) y) - 0) z (small K) :=
    ((OK.const (by unfold small; dominance)).prod (h.fast z hx).notes).sub OK.zero
  exact (OK.pullL (z := z) h1).prod h2

lemma fringe (z : ℋ (X 4 × ℝ)) (hx : Here l t z.1) :
    OK K (l.fringe K.val c t) z 1 :=
  ((h.rakeDiff z hx).base (OK.pullL (h.tuning hx)) (small_dom _)).beat
    (h.safe_rake hx (h.rakeDiff z hx).val).2.2

lemma safe_wave (hx : Here l t x) (δ : ℋ ℝ) :
    K.g.Adm (tensor ((c.packet t).wave K.val δ) x) := by
  refine h.safe (h.on hx) ?_
  have ha := (h.slow x (h.on hx)).val
  have hv := (h.fast (x, K.val*c.φ t x + δ) hx).val
  change K.g.Dom (c.b x + K.val⁻¹ • c.V t (x, K.val*c.φ t x+δ) - l.g x) _
  simp only [add_sub_right_comm]
  exact ha.add (by dominance only [hv])

lemma song_germ (z : ℋ (X 4 × ℝ)) (hx : Here l t z.1) :
    Ev (l.song K.val c =ᶠ[𝓝 z] fun y => (l.rake K.val c t y).strike) := by
  evt [h.neat, h.std, hx.tile, hx.image] with h a ht hx
  exact h.song_tile_germ a.toBoard ht hx _

lemma song_weight (z : ℋ (X 4 × ℝ)) (hx : Here l t z.1) :
    OK K (fun y => l.song K.val c y - l.law.F c.b y.1) z (small K * wt t z.1) := by
  let p : ℋ (X 4 × ℝ → Rake) := fun y => l.tuning t y.1
  let a : ℋ (X 4 × ℝ → Rake) := l.rake K.val c t
  let b : ℋ (X 4 × ℝ → Rake) := fun y => ((a y).1, (a y).2.1, 0)
  have ha : OK K (a - p) z (small K) := h.rakeDiff z hx
  have hd : OK K (a - b) z (small K * wt t z.1) := by
    simp only [b, Pi.sub_def, a, Loom.rake, Field.rake, Prod.mk_sub_mk, sub_self, sub_zero]
    exact OK.zero.prod (OK.zero.prod (h.weighted hx).notes)
  have hb : OK K (b - p) z (small K) := by
    simpa [sub_sub_sub_cancel_left] using! ha.sub (hd.mono (by dominance only [h.wt_dom hx]))
  refine (ha.lip_ball hb hd (OK.pullL (h.tuning hx)) (small_dom K) (h.strike_ball hx)).congr ?_
  evt [h.song_germ z hx] with h
  filter_upwards [h] with y hy
  rw [hy, (b y).strike_null rfl rfl]
  rfl

end Bundle

abbrev Inside (l : ℋ Loom) (x : ℋ (X 4)) := Ev (rad x < l.R+l.d)

lemma Inside.on (hi : Inside l x) : On l x := hi.mono (·.le)

lemma Inside.germ (hi : Inside l x) : Ev (∀ᶠ y in 𝓝 x, y ∈ l.ball) := by
  evt [hi]
  filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds hi)]
  exact fun _ hy => le_of_lt hy

lemma lit_case (l : ℋ Loom) (x : ℋ (X 4)) :
    Ev (x ∉ l.lit) ∨ ∃ t : ℋ Tube, ∃ m : ℋ ℤ, Here l t (l.echo m x) := by
  rw [Ev.not_iff]
  by_cases h : Ev (x ∈ l.lit)
  · right
    obtain ⟨p, hp⟩ := Ev.exists_iff.mp (show Ev (∃ p, l.HasTile x p) from h)
    exact ⟨p.1, p.2, hp.mono (·.1), hp.mono (·.2)⟩
  · exact .inl h

lemma OK.of_echo {f : ℋ (X 4 × ℝ → F)} (hp : Ev (Periodic (Function.curry f) l.L))
    (m : ℋ ℤ) (h : OK K f (l.echo m z.1, z.2) w) : OK K f z w :=
  (OK.compose ((Drift.id.fst.add (.const _)).prodMk Drift.id.snd) h).congr (by
    evt [hp]; filter_upwards with y; exact (congrFun (periodic_echo hp m y.1) y.2).symm)

namespace Bundle

variable (h : Bundle l K c)
include h

lemma force (hx : Inside l x) : OK K (l.law.F c.b) x (small K) := by
  have ha := h.rawDiff hx.on
  refine (ha.lip_ball OK.flat ha (h.raw hx.on) (small_dom K) (h.localF_ball hx.on)).congr ?_
  evt [h.std, hx.germ] with h hx
  filter_upwards [hx] with y hy
  change _ = l.law.F c.b y - l.law.F l.g y
  rw [h.solves y hy, sub_zero]

lemma song_periodic : Ev (Periodic (Function.curry (l.song K.val c)) l.L) := by
  evt [h.neat, h.std] with h a; exact h.song_per a _

lemma song_tile (z : ℋ (X 4 × ℝ)) (hx : Here l t z.1) :
    OK K (l.song K.val c) z (small K) := by
  have ha := (h.song_weight z hx).mono (r := small K) (by dominance only [h.wt_dom hx])
  simpa using ha.add (OK.pullL (h.force (h.inside hx)))

lemma song (z : ℋ (X 4 × ℝ)) (hx : Inside l z.1) :
    OK K (l.song K.val c) z (small K) := by
  rcases lit_case l z.1 with hn|⟨t, m, ht⟩
  · refine (OK.pullL (h.force hx)).congr ?_
    evt [hn, h.std] with hn h; exact song_dark h.toBoard hn _
  · exact OK.of_echo h.song_periodic m (h.song_tile _ ht)

end Bundle

/-! Taylor expansion for the phase equation. -/

abbrev Test := Ten ℝ × X 4

def Test.eik (p : Test) := (uu p.1).bil p.2 p.2

def Test.base (l : Loom) (t : Tube) (x : X 4) : Test :=
  (l.g x, grad4 (t.lab 0) x)

def Test.of (c : Cloth) (t : Tube) (x : X 4) : Test :=
  (c.b x, grad4 (c.φ t) x)

lemma Test.deriv (p : Test) (hd : DifferentiableAt ℝ Test.eik p) (v : X 4) :
    fderiv ℝ Test.eik p (0, v) = 2*(uu p.1).bil v p.2 := by
  have hs : (uu p.1).Symm := (unpack_symm p.1).inv
  rw [← (hd.along_line _).deriv]
  simp only [Test.eik, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero,
    add_zero, Mat.bil_add_left, Mat.bil_add_right, Mat.bil_smul_left, Mat.bil_smul_right,
    hs.bil p.2 v, smul_eq_mul]
  set a := (uu p.1).bil v p.2
  have h := hasDerivAt_id' (0:ℝ)
  simpa [two_mul] using! (((h.mul_const a).const_add ((uu p.1).bil p.2 p.2)).add
    (h.mul ((h.mul_const ((uu p.1).bil v v)).const_add a))).deriv

lemma Rich.test (h : Rich l K) (hx : Here l t x) : OK K (Test.base l t) x 1 :=
  (h.base x (h.on hx)).prod (h.lab hx 0).grad

lemma Rich.eik_ball (h : Rich l K) (hx : Here l t x) (y : ℋ Test)
    (hy : K.g.Dom (y - Test.base l t x) (small K)) : OK K Test.eik y 1 := by
  have a : K.g.Dom y 1 := by
    simpa using (hy.trans (small_dom K)).add (h.test hx).val
  have b := OK.identity a
  have c := h.safe (h.on hx) (OK.const (x := x) hy).fst.val
  exact (b.fst.raised c).bil b.snd b.snd

namespace Bundle
variable (h : Bundle l K c)
include h

lemma testDiff (hx : Here l t x) : OK K (Test.of c t - Test.base l t) x (small K) :=
  (h.slow x (h.on hx)).prod
    ((h.phase hx).ang_sub (h.phi hx) (h.lab hx 0)).fst

lemma stem (hx : Here l t x) : OK K (Loom.stem c t) x (small K) := by
  have u := h.testDiff hx
  refine (u.lip_ball OK.flat u (h.test hx) (small_dom K)
    (h.eik_ball hx)).congr ?_
  evt [h.tile hx.tile, hx.image] with ht hx
  filter_upwards [ht.null' x hx] with y hy
  have he : (Test.base l t y).eik = 0 := hy 0
  rw [he, sub_zero]; rfl

lemma stem_sub (hd : Bundle l K d) (hx : Here l t x)
    (hb : OK K (c.b-d.b) x w) (hp : OK K (c.φ t-d.φ t) x w) :
    OK K (Loom.stem c t - Loom.stem d t) x w :=
  (h.testDiff hx).lip_ball (hd.testDiff hx)
    (hb.prod (hp.ang_sub (h.phi hx) (hd.phi hx)).fst)
    (h.test hx) (small_dom K) (h.eik_ball hx)

lemma stem_rem (hd : Bundle l K d) (hx : Here l t x)
    (hb : Ev (c.b = d.b)) (hp : OK K (c.φ t-d.φ t) x w) :
    OK K (Loom.stem c t - Loom.stem d t - l.light t (c.φ t-d.φ t)) x (small K * w) := by
  have hb' : OK K (c.b-d.b) x w := OK.zero.congr (by evt [hb]; filter_upwards with y; simp [hb])
  refine ((h.testDiff hx).quadratic (hd.testDiff hx)
    (hb'.prod (hp.ang_sub (h.phi hx) (hd.phi hx)).fst)
    (h.test hx) (small_dom K) (h.eik_ball hx)).congr ?_
  evt [hb, (h.eik_ball hx _ same).cat 1,
    (h.test hx).diff, (h.phi hx).cat 2, (hd.phi hx).cat 2] with hb he ht hc hd
  filter_upwards [ht.continuousAt.eventually (he.eventually (by decide)),
    hc.eventually (by decide), hd.eventually (by decide)] with y he hc hd
  have eq : Test.of c t y - Test.of d t y = (0, grad4 (c.φ t-d.φ t) y) :=
    Prod.ext (by simp [Test.of, hb]) (congrArg Prod.fst (angleJet_sub hc hd).symm)
  rw [eq, Test.deriv _ (he.differentiableAt (by decide))]
  rfl

/-! Now the Taylor remainders for the song defect: off tiles simply equation rem;
on tiles also fast transport (the `carry` operator). -/

lemma force_rem (hd : Bundle l K d) (hb : AllOn l K (c.b-d.b) w) (hx : Inside l x) :
    OK K (l.law.F c.b - l.law.F d.b - l.law.linF l.g (c.b-d.b)) x (small K * w) := by
  refine ((h.rawDiff hx.on).quadratic (hd.rawDiff hx.on)
    (h.raw_sub h.b hd.b hb hx.on) (h.raw hx.on) (small_dom K) (h.localF_ball hx.on)).congr ?_
  evt [h.raw_eq h.b hd.b hx.on, h.temporal, hx.germ] with he ht hg
  filter_upwards [he, hg] with y he hy
  have hd : Inp.Good (l.raw l.g y) := Inp.good_of_temporal (ht _ hy)
  rw [Pi.sub_apply] at he
  rw [he, Inp.fderiv_localF hd]; rfl

lemma rake_eq (hd : Bundle l K d) (z : ℋ (X 4 × ℝ)) (hx : Here l t z.1) :
    Ev ((l.rake K.val c t - l.rake K.val d t) =ᶠ[𝓝 z]
      l.delta 0 (c.b-d.b) (c.φ t-d.φ t) (c.V t-d.V t)) := by
  have hx' := h.on hx
  evt [h.std, h.b.cont, hd.b.cont, (h.b _ hx').cat 2, (hd.b _ hx').cat 2,
    (h.phi hx).cat 2, (hd.phi hx).cat 2, (h.fast z hx).cat 2, (hd.fast z hx).cat 2]
    with a hc hd hb hg hp hq hf hu
  filter_upwards [
    continuousAt_fst.eventually (hb.eventually (by decide)),
    continuousAt_fst.eventually (hg.eventually (by decide)),
    continuousAt_fst.eventually (hp.eventually (by decide)),
    continuousAt_fst.eventually (hq.eventually (by decide)),
    hf.eventually (by decide), hu.eventually (by decide)]
    with y hb hg hp hq hf hu
  exact a.rake_sub hc hd hb hg hp hq hf hu _

lemma song_rem (hd : Bundle l K d) (z : ℋ (X 4 × ℝ)) (hx : Here l t z.1)
    (hb : AllOn l K (c.b-d.b) w)
    (hp : OK K (c.φ t-d.φ t) z.1 w) (hv : OK K (c.V t-d.V t) z w) :
    OK K (fun y => l.song K.val c y - l.song K.val d y -
      (l.law.linF l.g (c.b-d.b) y.1 + l.carry t (pd θword (c.V t-d.V t)) y)) z (small K * w) := by
  have he := h.rake_eq hd z hx
  have hf : OK K (l.rake K.val c t - l.rake K.val d t) z w :=
    OK.congr ((OK.pullL ((h.rawLin hb (h.on hx)).prod hp.angle)).prod
      (OK.zero.prod hv.notes)) he
  refine ((h.rakeDiff z hx).quadratic (hd.rakeDiff z hx) hf (OK.pullL (h.tuning hx))
    (small_dom K) (h.strike_ball hx)).congr ?_
  evt [he, h.song_germ z hx, hd.song_germ z hx, (h.tuning hx).diff,
    (h.strike_ball hx _ same).cat 1,
    h.temporal, Inside.germ (h.inside hx)] with he hc hd hu hs ht hx
  filter_upwards [he, hc, hd,
    continuousAt_fst.eventually (hu.continuousAt.eventually (hs.eventually (by decide))),
    continuousAt_fst.eventually hx] with y he hc hd hs hy
  rw [Pi.sub_apply] at he
  rw [hc, hd, he, l.diagonal _ _ _ _ _ _ (ht _ hy) (hs.differentiableAt (by decide))]

end Bundle

/-! Radial cutoffs and localized errors. -/

open Real (smoothTransition)

namespace Loom

def spot (l : Loom) (a : ℝ) := l.R + a*l.d

def rise (l : Loom) (a : ℝ) (x : X 4) :=
  smoothTransition (l.d⁻¹ * (20 * (rad x^2 - l.spot a ^ 2)))

def trim (l : Loom) (a : ℝ) (x : X 4) := 1 - l.rise a x

/-- Turns on within seed collar and reaches one by the stop radius. -/
def band (l : Loom) := l.rise (-0.25)

namespace Board

variable {l : Loom} {a : ℝ} {x : X 4} (h : l.Board)
include h

lemma rise_zero (hx : rad x ≤ l.spot a) : l.rise a x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr h.dpos).le
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (sub_nonpos.mpr (pow_le_pow_left₀ (rad_nonneg x) hx _))))

lemma rise_one (ha : -1 ≤ a) (hx : l.spot (a+0.05) ≤ rad x) : l.rise a x = 1 := by
  refine Real.smoothTransition.one_of_one_le ((le_inv_mul_iff₀ h.dpos).mpr ?_)
  have hu : 1 ≤ l.spot a := by
    unfold spot
    linarith [h.lo, mul_le_mul_of_nonneg_right ha h.dpos.le]
  have hv : 0.05*l.d ≤ rad x - l.spot a := by unfold spot at *; linarith
  have e : 1 ≤ rad x + l.spot a := by linarith [rad_nonneg x]
  linarith [mul_le_mul hv e zero_le_one (by linarith [h.dpos])]

lemma trim_on (hx : rad x ≤ l.spot a) : l.trim a x = 1 := by
  rw [trim, h.rise_zero hx, sub_zero]

lemma trim_off (ha : -1 ≤ a) (hx : l.spot (a+0.05) ≤ rad x) : l.trim a x = 0 := by
  rw [trim, h.rise_one ha hx, sub_self]

lemma band_stop (hx : l.stop < rad x) : l.band x = 1 :=
  h.rise_one (by norm_num) (by unfold spot; unfold stop at hx; linarith)

end Board

/-- Song error: defect relative to the target (localized seed defect). -/
def error (l : Loom) (k : ℝ) (s c : Cloth) (z : X 4 × ℝ) :=
  l.song k c z - l.band z.1 • l.song k s z

/-- Phase error: defect relative to the target. -/
def split (l : Loom) (s c : Cloth) (t : Tube) (x : X 4) :=
  stem c t x - l.band x * stem s t x

variable {l : Loom} {k : ℝ} {s c : Cloth} {x : X 4} {t : Tube}

lemma error_periodic (a : l.Standard) (hc : l.Neat c) (hs : l.Neat s) :
    Periodic (Function.curry (l.error k s c)) l.L := by
  intro x
  funext z
  have u := congrFun (hc.song_per a k x) z
  have v := congrFun (hs.song_per a k x) z
  simp only [Function.curry, error] at *
  rw [u, v]; simp [band, rise, rad]

lemma error_loops (hc : l.Neat c) (hs : l.Neat s) : Loops (l.error k s c) := by
  intro x z
  simp only [error, hc.song_loops x z, hs.song_loops x z]

lemma Fixed.error (h : l.Fixed c s) (a : l.Standard) (hx : l.stop < rad x) (z : ℝ) :
    l.error k s c (x, z) = 0 := by
  rw [Loom.error, h.songs a hx, a.band_stop hx, one_smul, sub_self]

lemma Fixed.split (h : l.Fixed c s) (a : l.Board) (ht : t ∈ l.tiles) (hx : x ∈ t.image)
    (hr : l.stop < rad x) : l.split s c t =ᶠ[𝓝 x] 0 := by
  filter_upwards [h.stems ht hx hr, continuous_rad.continuousAt.eventually (lt_mem_nhds hr)]
    with y he hy
  rw [Loom.split, he, a.band_stop hy, one_mul, sub_self]; rfl

end Loom

namespace Rich

variable (h : Rich l K)
include h

lemma dinv : K.g.Dom l.d⁻¹ 1 := by
  refine h.Hdom.mono_left ?_
  evt [h.std] with h
  simpa [abs_of_pos h.dpos, abs_of_pos h.Hpos] using (inv_le_of_inv_le₀ h.Hpos h.width)

lemma rad_sq (hx : On l x) : OK K (fun y => rad y ^ 2) x 1 := by
  have ht : OK K X.tail x 1 := by
    refine (Drift.pi (f := X.tail) (fun i => Drift.id.apply i.succ)).sym ?_
    refine (Gauge.Dom.const (2:ℝ)).mono_left ?_
    evt [hx, h.std] with hx h
    exact (norm_le_len (X.tail x)).trans ((show rad x ≤ _ from hx).trans
      (h.hi.trans (le_abs_self _)))
  simp only [rad, len_sq_dot, dotProduct]
  exact OK.sum fun i => (ht.app i).mulL (ht.app i)

lemma rise (hx : On l x) (a : ℋ ℝ) : OK K (l.rise a) x 1 :=
  Drift.smoothTransition
    ((((h.rad_sq hx).drift.sub (.const _)).smul_const (Gauge.Dom.const (20:ℝ))).smul_const h.dinv)

lemma trim (hx : On l x) (a : ℋ ℝ) : OK K (l.trim a) x 1 :=
  (OK.fixed 1).sub (h.rise hx a)

lemma band (hx : On l x) : OK K l.band x 1 := h.rise hx _

end Rich

/-- Current cloth `c` at accuracy `w` in both errors (iteration from seed `s`). -/
structure Trial (l : ℋ Loom) (K : Scale) (s c : ℋ Cloth) (w : ℋ ℝ) : Prop
    extends Bundle l K c where
  initial : Start l K s
  fixed : Ev (l.Fixed c s)
  split : ∀ {t : ℋ Tube} {x : ℋ (X 4)}, Here l t x → OK K (l.split s c t) x w
  localErr : ∀ z : ℋ (X 4 × ℝ), Inside l z.1 → OK K (l.error K.val s c) z w

lemma Start.trial (h : Start l K c) : Trial l K c c (small K) where
  toBundle := h.toBundle
  initial := h
  fixed := by evt []; exact .refl _ _
  split hx := (h.stem hx).sub ((h.band (h.on hx)).mulL (h.stem hx))
  localErr z hx := (h.song z hx).sub ((OK.pullL (h.band hx.on)).smulL (h.song z hx))

lemma Trial.error {s : ℋ Cloth} (h : Trial l K s c w) (z : ℋ (X 4 × ℝ)) :
    OK K (l.error K.val s c) z w := by
  by_cases hx : Inside l z.1
  · exact h.localErr z hx
  refine OK.zero.congr ?_
  rw [Inside, ← Ev.not_iff] at hx
  evt [hx, h.std, h.fixed] with hx ha h
  have hr : l.stop < rad z.1 := by unfold stop; linarith [ha.dpos]
  filter_upwards [continuousAt_fst.eventually
    (continuous_rad.continuousAt.eventually (lt_mem_nhds hr))] with y hy
  exact h.error ha hy _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Weaving
