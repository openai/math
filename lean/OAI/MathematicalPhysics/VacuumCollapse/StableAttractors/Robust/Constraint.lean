module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.SecondEGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.RayDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Coeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Contraction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEWaveAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAuxBlockAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsLaw -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.PersistRim -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Geometry -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Ports -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

-- internal

/-!
# Passing stability of the constraint system through node perturbations

`dies_constraint` below is the C-wave stability step of [V] N5.2.
It's used in Second.Exterior.Contrast, on the full interior cylinder
after gluing. It's proved _without_ assuming new horizons or new geometric
rate bounds; indeed we use it before completing the restoration of
the geometric properties.

Hypothesis: a perturbed metric with contrast control; no singular loss
at the spatial boundary. Keep settings fixed. We can already conclude
stability of the perturbed C-wave, in the form `Dies` (pointwise decay
for classical chains):

1. Transfer contrast to the wave coefficients, just using first derivatives
   (plus a cruder check of polynomial growth of some higher derivatives).
2. Verify convergence of constraint feedback channels in the norm needed
   for energy-level robustness. No separation of supports from singular
   regions is needed.
3. Thus robustness applies: cylinder decay test (rays) and power stability
   of the cylinder monodromy (at energy level) pass from the base to the
   perturbation.
4. Convert to `Dies` with the `Compiled` dictionary (Second.E.Piece).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust

open scoped Accelerate FastAdditive

noncomputable section
set_option autoImplicit false

open Cyl ER

-- begin internal

namespace CBridge
open StableAttractors.Extensions
open scoped Dominance

open Set
open Wave hiding tube

/-! ## Weighted power comparison through the constraint coefficients

With the gradient carrying singular cost, it's essential that it enters
the low-order coefficients at most linearly. We track the loss explicitly
through each formula. Read

* `Pair K x x'` — bounded and differing by power small;
* `R K 1 x x'` — same;
* `R K w x x'` — allowing loss: the bound holds on multiplying both
  quantities by weight `w` (a soft distance from the spine).

No division by `w` is needed. At each product (`sl`, `sr`) only the left
resp. right factor is allowed loss. -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Pair (K : Scale) (x y : ℋ E) : Prop where
  diff : Pw K (x - y)
  bd : ordinary.Dom y 1

def R (K : Scale) (w : ℋ ℝ) (x y : ℋ E) : Prop := Pair K (w • x) (w • y)

variable {K : Scale} {w a b : ℋ ℝ} {x y z u : ℋ E}

omit [NormedSpace ℝ E] in
lemma Pair.left (g : Pair K x y) : ordinary.Dom x 1 := by
  simpa only [sub_add_cancel] using g.diff.dom.add g.bd

lemma Pair.smul (h : Pair K a b) (g : Pair K x y) : Pair K (a • x) (b • y) := by
  refine ⟨?_, by dominance only [h.bd, g.bd]⟩
  have e : Pw K ((a - b) • x + b • (x - y)) := by dominance only [g.left, h.diff, h.bd, g.diff]
  simpa only [sub_smul, smul_sub, sub_add_sub_cancel] using e

namespace R

lemma one : R K 1 x y ↔ Pair K x y := by simp only [R, one_smul]

lemma refl (h : ordinary.Dom x 1) : R K 1 x x :=
  one.mpr ⟨by simp only [sub_self]; exact Pw.zero, h⟩

lemma cst (c : E) : R K 1 c c := refl (by dominance)

lemma add (h : R K w x y) (g : R K w z u) : R K w (x + z) (y + u) := by
  simp only [R, smul_add]
  exact ⟨by simpa only [add_sub_add_comm] using h.diff.add g.diff, h.bd.add g.bd⟩

lemma neg (h : R K w x y) : R K w (-x) (-y) := by
  simp only [R, smul_neg]
  exact ⟨by simpa only [neg_sub_neg, neg_sub] using h.diff.neg, h.bd.neg⟩

lemma sub (h : R K w x y) (g : R K w z u) : R K w (x - z) (y - u) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

lemma sl (h : R K w a b) (g : R K 1 x y) : R K w (a • x) (b • y) := by
  simpa only [R, smul_assoc] using Pair.smul h (one.mp g)

lemma sr (h : R K 1 a b) (g : R K w x y) : R K w (a • x) (b • y) := by
  simpa only [R, ← mul_smul, mul_comm] using Pair.smul (one.mp h) g

lemma weaken (h : R K 1 x y) (hw : ordinary.Dom w 1) : R K w x y :=
  (one.mp (refl hw)).smul (one.mp h)

lemma pass (hr : R K w x y) : Pw K (w • (x - y)) := by simpa only [smul_sub] using hr.diff

variable {ι : Type} [Fintype ι] {x y : ℋ (ι → E)}

lemma pi (h : ∀ i, R K w (x i) (y i)) : R K w x y :=
  ⟨Pw.pi (fun i => (h i).diff), .pi (fun i => (h i).bd)⟩

lemma ap (h : R K w x y) (i : ι) : R K w (x i) (y i) :=
  ⟨h.diff.eval i, h.bd.mono_left (Ev.all (norm_le_pi_norm (w • y) i))⟩

lemma sum (h : ∀ i, R K w (x i) (y i)) : R K w (∑ i, x i) (∑ i, y i) := by
  simp only [R, Finset.smul_sum]
  refine ⟨?_, .sum _ fun i _ => (h i).bd⟩
  simp only [← Finset.sum_sub_distrib]
  exact seq_sum_induction (fun x => Pw K x) Pw.add Pw.zero fun i _ => (h i).diff

variable {g g' u u' : ℋ (Ten ℝ)} {v v' : ℋ (Four ℝ)}
  {p p' : ℋ (Four (Ten ℝ))} {a a' : ℋ (Aux ℝ)}

lemma un (h : R K w g g') (i j) : R K w (unpack g i j) (unpack g' i j) :=
  h.ap _

lemma pk {f f' : ℋ (Mat 4)} (h : ∀ i j, R K w (f i j) (f' i j)) :
    R K w (pack f) (pack f') := by
  refine pi fun i => ?_
  induction i using Sym2.ind with
  | _ i j => exact (cst half).sr ((h i j).add (h j i))

lemma mv (h : R K 1 u u') (m : R K w v v') : R K w (Raw.mv u v) (Raw.mv u' v') :=
  pi fun i => sum fun j => (h.un i j).sr (m.ap j)

lemma mvl (h : R K w u u') (m : R K 1 v v') : R K w (Raw.mv u v) (Raw.mv u' v') :=
  pi fun i => sum fun j => (h.un i j).sl (m.ap j)

lemma tr (h : R K 1 u u') (m : R K w g g') : R K w (Raw.tr u g) (Raw.tr u' g') :=
  sum fun i => sum fun j => (h.un i j).sr (m.un i j)

lemma gamma (h : R K 1 u u') (m : R K w p p') :
    R K w (Raw.gamma u p) (Raw.gamma u' p') :=
  pi fun k => pk fun i j => sum fun l =>
    (h.un k l).sr (((m.ap i).un j l).sub ((cst half).sr ((m.ap l).un i j)))

lemma lorenz (h : R K 1 u u') (m : R K w p p') :
    R K w (Raw.lorenz u p) (Raw.lorenz u' p') :=
  pi fun i => sum fun j => sum fun k =>
    (h.un j k).sr (((m.ap j).un k i).sub ((cst half).sr ((m.ap i).un j k)))

lemma div {c c' : ℋ (Four (Ten ℝ))} (hu : R K 1 u u') (hc : R K w c c')
    (hg : R K 1 g g') (hp : R K w p p') :
    R K w (Raw.div u c g p) (Raw.div u' c' g' p') :=
  pi fun j => sum fun i => sum fun k => (hu.un i k).sr (((hp.ap i).un k j).sub
    (sum fun m => (((hc.ap m).un i k).sl (hg.un m j)).add
      (((hc.ap m).un i j).sl (hg.un k m))))

lemma T (h : R K w a a') : R K w (Raw.T a) (Raw.T a') :=
  pi fun i => h.ap (.T i)

lemma bcomp (h : R K w a a') : R K w (Raw.b a) (Raw.b a') :=
  pi fun i => h.ap (.b i)

lemma conn (h : R K w a a') (i) : R K w (Raw.conn a i) (Raw.conn a' i) :=
  pi fun j => h.ap (.conn i j)

lemma connAct (h : R K 1 a a') (c) : R K 1 (Raw.connAct a c) (Raw.connAct a' c) :=
  sum fun k => (cst (c k)).sl (h.conn k)

lemma symMul (h : R K w v v') (c) : R K w (Raw.symMul v c) (Raw.symMul v' c) :=
  pk fun i j => (h.ap i).sl (cst (c j))

variable (hg : R K 1 g g') (hu : R K 1 u u') (hp : R K w p p')
  (ha : R K 1 a a') (hw : ordinary.Dom w 1)

include hu ha in
lemma source : R K 1 (Raw.gSourceUpper u a) (Raw.gSourceUpper u' a') :=
  pi fun k => (hu.tr (ha.conn k)).add (ha.T.ap k)

include hg hp ha hw in
lemma physD : R K w (Raw.physD g p (Raw.z a)) (Raw.physD g' p' (Raw.z a')) :=
  pi fun i => (hp.ap i).add ((((cst 2).sr (ha.ap (.z i))).sl hg).weaken hw)

include hg hu hp ha hw

lemma C : R K w (Raw.C g u p a) (Raw.C g' u' p' a') :=
  (hu.lorenz (hg.physD hp ha hw)).add ((ha.bcomp.sub (hg.mv (hu.source ha))).weaken hw)

lemma first (dc) :
    R K w (Raw.cFirst g u a (Raw.C g u p a) dc)
      (Raw.cFirst g' u' a' (Raw.C g' u' p' a') dc) := by
  unfold Raw.cFirst Raw.trConn
  refine sub (sub ((cst _).sr (add ((cst (pack dc)).mv ?_) ?_)) ?_) ?_
  · exact ((hu.source ha).weaken hw).add (hu.mv ((hg.C hu hp ha hw).sub (ha.bcomp.weaken hw)))
  · exact (hu.lorenz (pi fun i => ha.connAct (dc i))).weaken hw
  · exact (sum fun i => (ha.T.ap i).sl (cst (dc i))).weaken hw
  · exact ((hu.tr (cst (pack dc))).sl (hg.mv ha.T)).weaken hw

lemma pot {d d' : ℋ (Four (Aux ℝ))} (hd : R K 1 d d') (c) :
    R K w (Raw.cPot g u p a d c) (Raw.cPot g' u' p' a' d' c) := by
  have hG := hu.gamma (hg.physD hp ha hw)
  unfold Raw.cPot
  refine (cst _).sr (add (sub ?_ ?_) (hu.div hG ((hg.mv ha.T).symMul c) ?_))
  · exact (hu.lorenz (pi fun i => (hd.ap i).connAct c)).weaken hw
  · exact (ha.connAct c).mv (pi fun k => hu.tr (hG.ap k))
  · exact pi fun i => (((hp.ap i).mvl ha.T).add ((hg.mv (hd.ap i).T).weaken hw)).symMul c

end R

/-! ### Apply to the actual local coefficients

Twin assumptions of `Robust.Coeff` on the metric value and gradient;
auxiliary values/gradients cost no weight. We get power gain (with
one weight) on

* **all** low-order coefficients (including the potential); and
* the divergence that occurs as a constraint channel actuator.

The principal part and its derivative are covered by `Twin.p` and
`Twin.dp`.
-/

section

variable {g g' : ℋ TenF} {x : ℋ (X 4)} (h : Twin K g g' x w)
  (hw : ordinary.Dom w 1)
  {s s' : ℋ Frozen} (ha : R K 1 (s.a x) (s'.a x))

include h

lemma val : R K 1 (g x) (g' x) :=
  R.one.mpr ⟨h.close, h.cv.choose_spec.1.dom⟩

lemma grad : R K w (grad4 g x) (grad4 g' x) :=
  ⟨h.diff, h.grad⟩

lemma post {f : Ten ℝ → E} (hf : ∀ y, Temporal (unpack y) → CAt ⊤ f y) :
    R K 1 (f (g x)) (f (g' x)) := by
  obtain ⟨_, hc, t⟩ := h.cv
  exact R.one.mpr ⟨h.close.post hc ((hf _ t).lower le_top),
    (hc.post (hf _ t).continuousAt).dom⟩

lemma inv : R K 1 (invTen (g x)) (invTen (g' x)) :=
  post h fun _ t => invTen_cAt t.lorentz.det

lemma normal : R K 1 (normalizer (g x)) (normalizer (g' x)) :=
  post h fun _ t => normalizer_cAt t.lorentz.det (by simpa [normalizer] using normalizer_ne t)

include hw ha

lemma low (hd : R K 1 (grad4 s.a x) (grad4 s'.a x)) :
    Pw K (w • ((s.cWave g x).low - (s'.cWave g' x).low)) := by
  refine R.pass (R.pi fun i => R.pi fun j => R.pi fun k => ?_)
  cases i with
  | none =>
    exact ((normal h).neg.sr ((val h).pot (inv h) (grad h) ha hw hd (Pi.single k 1))).ap j
  | some i =>
    exact ((normal h).neg.sr ((val h).first (inv h) (grad h) ha hw
      (Pi.single i (Pi.single k 1)))).ap j

lemma act {f : TenF} (hx : ordinary.Dom (f x) 1) (hd : ordinary.Dom (grad4 f x) 1) :
    Pw K (w • (s.cAct g f x - s'.cAct g' f x)) :=
  R.pass (((R.cst 2).sl (normal h)).sr ((inv h).div
    ((inv h).gamma ((val h).physD (grad h) ha hw))
    (R.refl hx) ((R.refl hd).weaken hw)))

end

/-! The separate, crude moderate-growth bound. Feed in a first jet with
irrelevant slots (e.g., second derivatives) set to zero. -/

lemma c_mod {g : ℋ TenF} {s : ℋ Frozen} {x : ℋ (X 4)} {p : Ten ℝ}
    (hg : CMod K 6 g x) (ha : CMod K 6 s.a x)
    (hc : Cv (g x) p) (ht : Temporal (unpack p)) :
    CMod K 5 (s.cWave g) x := by
  refine CMod.mk_sym fun G h => ?_
  let s' : ℋ Frozen := ⟨s.a, 0, 0⟩
  have hd : G.Sym 5 s'.data x 1 1 := Frozen.data_sym (ha.sym h) .zero .zero
  let j : ℋ (X 4 → Inp ℝ) := fun y => Inp.mk (g y) (grad4 g y) 0 (s'.data y)
  have hg : G.Sym (5+1) g x 1 1 := hg.sym h
  have hj : G.Sym 5 j x 1 1 := .pi fun
    | .g i => (hg.lower le_self_add).apply i
    | .p k i => ((Frozen.sym_grad hg).apply k).apply i
    | .q .. => .zero
    | .data i => hd.apply i
  obtain ⟨he, hd⟩ := temp_cv hc ht
  have adm : G.Adm (tensor g x) := ⟨he, .of_ordinary hd⟩
  exact (Inp.cCoeff_twin hj.twin adm adm).left

/-! ## Comparing pieces

`Data`: the hypotheses, stripped down to one comparison piece and the
perturbation assumptions. Show contrast of repeated coefficients on
the full tube and convergence of the (single-block) channels.
-/

abbrev box (L : ℝ) := cyl (ball 1) 0 L
abbrev P (L : ℝ) (s : Settings) (g : TenF) := Piece 202 .out 1 0 L L s g

-- single-block settings (frozen)

abbrev one (s : Settings) (g : TenF) := s.law.freeze g

-- repeated C-system: wave coefficients (local part)

abbrev wv (L : ℝ) (s : Settings) (g : TenF) := ((s.repeated 0 L).freeze g).cWave g

structure Data (K : Scale) (L : ℝ) (s : Settings) (g : ℋ TenF) (b : TenF) : Prop where
  base : P L s b
  reg : Ev (COn 202 g (tube 1))
  per : Ev (Periodic g L)
  poly : ∀ x : ℋ (X 4), Ev (x ∈ tube 1) → ∀ w : List (Fin 4), w.length ≤ 6 →
    K.Modt (pds w g x)
  contrast : MetricContrast K (tube 1) (tensor g) (tensor b)
  boundary : ∀ x : ℋ (X 4), Ev (x ∈ tube 1) → Cv (rad x) 1 →
    Pw K (grad4 g x - grad4 b x)

variable {L : ℝ} {s : Settings} {p : X 4} {x : ℋ (X 4)}

lemma compact : IsCompact (box L) := E5.compact_cyl (ball_compact 1) ..

lemma mem (hm : Ev (x ∈ tube 1)) (hc : Cv x p) : p ∈ tube 1 :=
  hc.mem_closed (tube_closed _) hm

lemma pw_ten {x : ℋ (Ten ℝ)} (h : Pw K (unpack x)) : Pw K x :=
  h.mono (Ev.all (norm_unpack x).ge)

namespace Data
variable {g : ℋ TenF} {b : TenF} (h : Data K L s g b)
include h

lemma pw (hm : Ev (x ∈ tube 1)) (hc : Cv x p) : Pw K (g x - b x) :=
  pw_ten (h.contrast.power p x hm hc)

lemma cvb (hm : Ev (x ∈ tube 1)) (hc : Cv x p) : Cv (b x) (b p) :=
  hc.post (h.base.field p (mem hm hc)).continuousAt

lemma cvg (hm : Ev (x ∈ tube 1)) (hc : Cv x p) : Cv (g x) (b p) :=
  (h.pw hm hc).cv (h.cvb hm hc)

lemma piece : Ev (P L s g) := by
  have ht := E5.temporal_persists h.base.temporal h.base.pos h.per (fun _ hm _ _ => h.cvg hm)
  have hr := h.base.rim.persists h.base.pos h.per (fun _ hm _ _ => h.cvg hm)
  evt [ht, hr, h.reg, h.per] with ht hr hc hp
  exact { h.base with rim := hr, field := hc, temporal := ht, periodic_g := hp }

/-! ### Auxiliary channel readings

Only the a-slots (and derivatives) enter the C-system. They stay bounded
with power-close errors since they depend on metric values, not gradients.
First work over the fundamental block. -/

lemma sup_pw : ∃ f : ℋ ℝ, Pw K f ∧ Ev (∀ x ∈ box L, ‖g x - b x‖ ≤ f) := by
  have hnon : (box L).Nonempty := ⟨0, ⟨le_rfl, h.base.pos.le⟩, by
    change rad 0 ≤ 1; simp [rad]⟩
  have hm : Ev (∃ x ∈ box L, IsMaxOn (fun y => ‖g y - b y‖) (box L) x) := by
    evt [h.reg] with hr
    exact compact.exists_isMaxOn hnon
      ((hr.continuousOn.sub h.base.field.continuousOn).norm.mono fun _ hx => hx.2)
  obtain ⟨x, hx⟩ := Ev.exists_iff.mp hm
  obtain ⟨hx, hmax⟩ := Ev.and_iff.mp hx
  obtain ⟨p, -, hc⟩ := exists_cv_mem compact hx
  exact ⟨_, (h.pw (hx.mono fun h => h.2) hc).norm, hmax.mono fun h _ hx => h hx⟩

lemma read_pw {c : Channel IdS (Aux ℝ)} (hc : c ∈ s.auxCh) :
    Pw K (c.read g - c.read b) := by
  obtain ⟨f, hf, hmax⟩ := h.sup_pw
  obtain ⟨_, _, hc'⟩ := h.base.channels
  have hcd := (hc'.auxCh_on.sensorCD _ hc).continuous
  have hcs := hc'.auxCh_on.sensorCompact _ hc
  have hs : tsupport c.sensor ⊆ box L :=
    (hc'.auxCh_on.sensorSupp _ hc).trans interior_subset
  refine hf.of_dom (.of_const (C := c.mass) ?_)
  have hs' : tsupport c.sensor ⊆ tube 1 := fun _ hx => (hs hx).2
  evt [h.reg, hmax] with hr hm
  rw [← c.read_sub (c.integrable_test hcd hcs (hr.continuousOn.mono hs'))
    (c.integrable_test hcd hcs (h.base.field.continuousOn.mono hs'))]
  exact c.norm_read_le hcd hcs fun x hx => (hm x (hs hx)).trans (le_abs_self _)

lemma one_a (v) {x : X 4} (hx : x ∈ tube 1) : CAt 202 (one s v).a x := by
  obtain ⟨_, _, hc⟩ := h.base.channels
  exact (Ports.base_a h.base.base hx).add
    (CAt.lower (k := ⊤) (hc.auxCh_on.cd v).contDiffAt le_top)

lemma aux (hm : Ev (x ∈ tube 1)) (hx : Cv x p)
    (w : List (Fin 4)) (hw : w.length ≤ 202) :
    R K 1 (pds w (one s g).a x) (pds w (one s b).a x) := by
  obtain ⟨_, _, hc⟩ := h.base.channels
  have hc := hc.auxCh_on
  have hr :
      R K 1 (pds w (response s.auxCh g) x) (pds w (response s.auxCh b) x) := by
    simp only [pds_response hc _ _ le_top]
    refine R.sum fun i => R.sl (R.one.mpr ⟨h.read_pw (List.get_mem _ i), by dominance⟩)
      (R.refl ?_)
    have ha : CAt ⊤ (s.auxCh.get i).act p := (hc.actCD _ (List.get_mem _ i)).contDiffAt
    exact (hx.post (ha.pds w (l := 0) le_top).continuousAt).dom
  have hw' : (w.length : ℕ∞) ≤ 202 := by exact_mod_cast hw
  refine R.one.mpr ⟨(R.one.mp hr).diff.congr ?_,
    (hx.post ((h.one_a b (mem hm hx)).pds w (l := 0)
      (by rw [zero_add]; exact hw')).continuousAt).dom⟩
  evt [hm] with hm
  have e (v) : pds w (one s v).a x =
      pds w s.base.a x + pds w (response s.auxCh v) x :=
    pds_add w ((Ports.base_a h.base.base hm).lower hw')
      (CAt.lower (k := ⊤) (hc.cd v).contDiffAt le_top)
  rw [e, e, add_sub_add_left_eq_sub]

lemma aux_val (hm : Ev (x ∈ tube 1)) (hx : Cv x p) :
    R K 1 ((one s g).a x) ((one s b).a x) :=
  h.aux hm hx [] (by decide)

lemma aux_grad (hm : Ev (x ∈ tube 1)) (hx : Cv x p) :
    R K 1 (grad4 (one s g).a x) (grad4 (one s b).a x) :=
  R.pi fun i => h.aux hm hx [i] (by simp)

lemma mod_one (hm : Ev (x ∈ tube 1)) (hx : Cv x p) :
    CMod K 5 ((one s g).cWave g) x := by
  refine c_mod ⟨?_, h.poly x hm⟩ ⟨hm.mono fun hx => (h.one_a g hx).lower (by decide),
    fun w hw => ?_⟩ (h.cvg hm hx) (h.base.temporal _ (mem hm hx))
  · evt [h.reg, hm] with hr hm
    exact (hr _ hm).lower (by decide)
  · have r := R.one.mp (h.aux hm hx w (hw.trans (by decide)))
    dominance only [r.left]

end Data

namespace P
variable {g : TenF} (h : P L s g)
include h

lemma compiled : Compiled 200 .out 1 0 L (s.cBlock g) (wv L s g) ((s.repeated 0 L).cF g) :=
  h.c (by decide)

lemma linked : Linked .out (ball 1) L (s.cBlock g) (wv L s g) where
  valid := h.compiled.valid
  int := h.block.c_internal (by decide)
  eqn := h.compiled.eqn
  reg := h.compiled.reg
  periodic := by simpa only [sub_zero] using! h.compiled.periodic

lemma to_box {x y} (ht : E5.Fold L x y) (hy : y ∈ box L) w :
    pds w (wv L s g) x = pds w ((one s g).cWave g) y := by
  rw [ht.eq (Function.Periodic.pds h.linked.periodic w)]
  apply pds_congr
  exact (((h.single.freeze (.refl g)).input (.refl g)).map Inp.cCoeff).at0 hy.1

end P

namespace Data

variable {g : ℋ TenF} {b : TenF} (h : Data K L s g b)
include h

lemma mod_rep (hm : Ev (x ∈ tube 1)) (w : List (Fin 4)) (hw : w.length ≤ 5) :
    K.Modt (pds w (wv L s g) x) := by
  obtain ⟨y, hy, ht, q, -, hc⟩ := E5.fold_cv h.base.pos hm
  refine ((h.mod_one (hy.mono fun h => h.2) hc).bound w hw).congr ?_
  evt [ht, hy, h.piece] with ht hy hg
  exact (hg.to_box ht hy w).symm

/-! ### Contrast of the repeated system -/

lemma mk_twin (hm : Ev (x ∈ tube 1)) (hc : Cv x p)
    (hw : ordinary.Dom w 1) (hd : Pw K (w • (grad4 g x - grad4 b x))) :
    Twin K g b x w := by
  refine ⟨⟨_, h.cvb hm hc, h.base.temporal _ (mem hm hc)⟩, ?_, h.pw hm hc,
    by simpa only [smul_sub] using hd⟩
  have hb : CAt (0 + 1) b p := (h.base.field _ (mem hm hc)).lower (by decide)
  have hh := (hc.post (grad4_cAt hb).continuousAt).dom
  simpa only [mul_one] using hw.smul hh

lemma low_rep (hm : Ev (x ∈ tube 1)) (hw : ordinary.Dom w 1) (hd : Twin K g b x w) :
    Pw K (w • ((wv L s g x).low - (wv L s b x).low)) := by
  obtain ⟨y, yb, ht, q, -, hc⟩ := E5.fold_cv h.base.pos hm
  have hy : Ev (y ∈ tube 1) := yb.mono fun h => h.2
  have hd' : Twin K g b y w := by
    refine h.mk_twin hy hc hw (hd.diff.congr ?_)
    evt [ht, h.per] with ht hp
    have eq {f : TenF} (p : Periodic f L) : grad4 f x = grad4 f y :=
      funext fun i => ht.eq (p.pd i)
    rw [eq hp, eq h.base.periodic_g, smul_sub]
  refine (low hd' hw (h.aux_val hy hc) (h.aux_grad hy hc)).congr ?_
  evt [ht, yb, h.piece] with ht yb hg
  have e (v : TenF) (hv : P L s v) :
      wv L s v x = (one s v).cWave v y :=
    hv.to_box ht yb []
  rw [e g hg, e b h.base]

lemma dp (hm : Ev (x ∈ tube 1)) (hd : Twin K g b x w) :
    Pw K (w • (fderiv ℝ (wv L s g).wp x - fderiv ℝ (wv L s b).wp x)) := by
  refine hd.dp ?_ (hm.mono fun hx => (h.base.field _ hx).diff (by decide))
  evt [h.reg, hm] with hr hm
  exact (hr _ hm).diff (by decide)

lemma nodes (p : X 4) :
    ∃ z : ℋ (ℝ → X 3), Spine p (-(tensor b p).shift) z ∧
    ∀ x : ℋ (X 4), Ev (x ∈ tube 1) → Cv x p →
      ordinary.Dom (wrad K.val z x) 1 ∧ Twin K g b x (wrad K.val z x) := by
  obtain ⟨z, hz, hd⟩ := h.contrast.node p
  refine ⟨z, hz, fun x hm hc => ?_⟩
  have hw := hz.bounded hc K
  refine ⟨hw, h.mk_twin hm hc hw (Pw.pi fun i => ?_)⟩
  let A := ContinuousLinearMap.apply ℝ (Mat 4) (axis (X 4) i : X 4)
  refine pw_ten ((Pw.map (hd x hm hc) A).congr (Ev.all ?_))
  intro
  change wrad K.val z x • (pd i (tensor g) x - pd i (tensor b) x) = _
  rw [pd_tensor, pd_tensor]
  rfl

lemma wv_contrast : Contrast K (tube 1) (wv L s g) (wv L s b) where
  wp p x hm hc := by
    obtain ⟨_, _, hz⟩ := h.nodes p
    exact (hz x hm hc).2.p
  node p := by
    obtain ⟨z, hz, hd⟩ := h.nodes p
    refine ⟨z, hz, fun x hm hc => ?_⟩
    obtain ⟨hw, ht⟩ := hd x hm hc
    exact (h.dp hm ht).prodMk (h.low_rep hm hw ht)

lemma wv_rim (hm : Ev (x ∈ tube 1)) (hc : Cv x p) (hp : rad p = 1) :
    Pw K (wv L s g x - wv L s b x,
      fderiv ℝ (wv L s g).wp x - fderiv ℝ (wv L s b).wp x) := by
  have hw : ordinary.Dom (1 : ℋ ℝ) 1 := by dominance
  have ht := h.mk_twin hm hc hw (by
    simpa only [one_smul] using h.boundary x hm (hp ▸ hc.post continuous_rad.continuousAt))
  have hd := h.dp hm ht
  have hl := h.low_rep hm hw ht
  simp only [one_smul] at hd hl
  exact (ht.p.prodMk hl).prodMk hd

/-! ### Channel convergence

Sensors are fixed, but actuators see the perturbed gradient. Node-bound
control is enough for convergence in the slice norm. -/

lemma channel {c} (hc : c ∈ s.constraint) :
    LFConv (ball 1) 0 L ((one s g).cLF g c) ((one s b).cLF b c) := by
  have valid (v) (hv : P L s v) : ((one s v).cLF v c).Valid 200 (box L) :=
    hv.compiled.valid.channels _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  refine ⟨fun _ hx => hx.post (valid b h.base).sensorCD.continuous.continuousAt,
    fun r hr => ?_⟩
  have hn : NodeBound K (box L) (fun p => -(tensor b p).shift)
      (((one s g).cLF g c).act - ((one s b).cLF b c).act) := by
    intro p
    obtain ⟨z, hz, hd⟩ := h.nodes p
    obtain ⟨_, _, hh⟩ := h.base.channels
    have hv : CAt ⊤ c.act p := (hh.constraint _ hc).actCD.contDiffAt
    refine ⟨z, hz, fun x hm hx => ?_⟩
    have hm' : Ev (x ∈ tube 1) := hm.mono fun h => h.2
    obtain ⟨hw, ht⟩ := hd x hm' hx
    exact act ht hw (h.aux_val hm' hx)
      (hx.post hv.continuousAt).dom (hx.post (grad4_cAt (k := ⊤) hv).continuousAt).dom
  refine Pw.cv_zero (hn.norm2 (ball_compact _) hr ?_)
  evt [h.piece, hr] with hg hr
  have hf := ((valid g hg).actCD.continuousOn.sub (valid b h.base).actCD.continuousOn)
  have hc : Continuous (@X.cons 3 r) := by fun_prop
  exact hf.comp hc.continuousOn (fun _ hx => ⟨hr, by simpa⟩)

lemma channels :
    CvList (LFConv (ball 1) 0 L) (s.cBlock g).channels (s.cBlock b).channels := by
  let R (a : ℋ _) c := LFConv (ball 1) 0 L ((one s g).cLF g a) ((one s b).cLF b c)
  exact (CvList.const (R := R) s.constraint (fun _ => h.channel)).map_mem _ _ (fun _ _ h _ _ => h)

/-! ### Apply robustness -/

lemma harness : Harness K .out (ball 1) L (s.cBlock g) (s.cBlock b) (wv L s g) (wv L s b) where
  base := h.base.linked
  trial := h.piece.mono fun hg => hg.linked
  poly _ := h.mod_rep
  contrast := h.wv_contrast
  boundary p hp _ hc hm := by
    rw [(ball_compact 1).isClosed.frontier_eq, ball_interior] at hp
    exact h.wv_rim hm hc (le_antisymm hp.1 (le_of_not_gt hp.2))

lemma dies (hd : ∀ j, 1/2 < j → (s.cBlock b).CylDecay 100 (ball 1) 0 L j)
    (hs : (s.cBlock b).Stable 1 .out (ball 1) 0 L) :
    Ev (Dies ((s.repeated 0 L).cF g) 30 .out (ball 1) 0 L) := by
  have hd1 := hd 1 (by norm_num)
  have st := h.harness.stable h.channels hd1 hs
  evt [h.piece, st, h.harness.decay hd1, h.harness.decay (hd 10 (by norm_num))]
    with hg hs h1 h10
  exact (Compiled.stable_iff (k := 200) hg.compiled le_rfl h1 h10).mp hs

end Data

end CBridge

-- end internal

/-- Assumptions: metric contrast, with full power C¹ agreement at
points infinitesimally close to the spatial boundary. No assumption
on second derivatives beyond polynomial growth. -/
public theorem dies_constraint (K : Scale) {c : Source.Config} [c.EReady]
    {b : Background} (hb : b.Good c) (g : ℋ TenF)
    (reg : Ev (COn 250 g (tube 1))) (per : Ev (Periodic g b.L))
    (poly : ∀ x : ℋ (X 4), Ev (x ∈ tube 1) → ∀ w : List (Fin 4), w.length ≤ 6 →
      K.Modt (pds w g x))
    (contrast : MetricContrast K (tube 1) (tensor g) (b.G .inner))
    (boundary : ∀ x : ℋ (X 4), Ev (x ∈ tube 1) → Cv (rad x) 1 →
      ¬ K.Lo 0 (grad4 g x - grad4 (b.g .inner) x)) :
    Ev (Wave.Dies ((b.law .inner).cF g) 30 .out (ball 1) 0 b.L) := /-impl-/ by
  have h : CBridge.Data K b.L (b.par .inner) g (b.g .inner) :=
    ⟨(hb.piece .inner).lower Background.size_200,
      reg.mono fun hg => hg.lower (by decide), per, poly, contrast, boundary⟩
  exact h.dies (fun _ => hb.c_decay) hb.c_stable

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust
