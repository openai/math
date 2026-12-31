module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailBandpass
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafe
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Frozen.WaveEinsteinSuperposition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.CalcSafeQuad
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSecondProduct
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# High-order cancellation test for wave pencils

In the cusp region estimate actual plotted fields (then their Taylor
coefficients) without rescaling the pencil. One derivative can cost
inverse depth, but **linear** wave terms can be treated by the sharp
tail estimates. For fast waves this includes a phase commutator.
Nonlinear interactions of at least two high-order fields need no
sharp estimate.

For the mean we must use the equation with the clearing weight
removed, in order to propagate a regular + high-order splitting.
The linear-in-amplitude terms then drop out on averaging.

* Set `Pedal` for the regular metric and frozen settings. It gives
  the regular force `F` (frozen expression applied on this plot)
  and linearization `L`.
* `Ribbon` adds high-order terms; for the resulting plotted pencil
  we identify the key linear terms `B.L high` and `linear`.
  `Ready.diff` extracts the commutator. `avg_linear` cancels
  `linear` in discrete mean.
* `Test` sets basic size assumptions. We expand to second-order
  accuracy in `expansion` (suffices even when targeting a deeper
  order in the mean). Results `Test.mean` and `Test.fast` await
  specific estimates of the linear terms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Band

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance ER.PolyRel.Tactic
open ER Gauge Set Filter Topology
open scoped Accelerate
open Veil

local notation "𝔓" => ℝ × ℝ
local notation "𝕊" => Lane (Ten ℝ)

/-- A sustained background; in application this is a regular field
supporting a whole regular force, not just the coefficient at zero. -/
structure Pedal where
  g : 𝕊
  ice : (𝔓) → Frozen

namespace Pedal
variable (B : Pedal)

def jet (p : 𝔓) := (B.ice p).input (B.g p)
def F (p : 𝔓) := (B.ice p).F (B.g p)
def L (f : 𝕊) (p : 𝔓) := (B.ice p).linF (B.g p) (f p)
def weight (p : 𝔓) (x : Pt) := Raw.det (B.g p x) * (B.jet p x).den
def wave (p : 𝔓) (x : Pt) := B.weight p x • B.F p x
end Pedal

/-- Wave chart: a regular base, high-order metric correction, and fast waves. -/
structure Ribbon where
  B : Pedal
  high : 𝕊
  phase : Lane ℝ
  amp : ℕ → ℝ → 𝕊

namespace Ribbon
variable (r : Ribbon) (θ : ℝ)

def plot : Plot :=
  { metric := r.B.g + r.high,
    ink := fun p x => Ports.mk ((r.B.ice p).data x) 0,
    phase := r.phase,
    amp := r.amp }

def mixed : 𝕊 := fun p x => r.phase p x • r.amp 1 θ p x

/-- Linear fast terms from the regular wave operator. -/
def linear : 𝕊 := fun p x =>
  period p • r.B.L (r.amp 0 θ) p x + r.B.L (r.mixed θ) p x -
    r.phase p x • r.B.L (r.amp 1 θ) p x

def jet (p : 𝔓) (x : Pt) := (r.plot.pen θ p x).regular

def weight (p : 𝔓) (x : Pt) := Band.weight (r.plot.pen θ p x)

abbrev J (f : 𝕊) (p : 𝔓) := (0 : Frozen).input (f p)

end Ribbon

/-! ### Domains -/

abbrev Temp (v : Ten ℝ) := Temporal (unpack v)
abbrev jetDom : Set (Inp ℝ) := {v | Temp v.g}

def bothMet : Set (Ten ℝ × Ten ℝ) := {v | Temp v} ×ˢ {v | Temp v}

/-- Clearing weight in terms of the two metric slots. -/
def wt (v : Ten ℝ × Ten ℝ) := Raw.det v.1 * (Inp.mk v.2 0 0 0).den

lemma wt_smooth : COn ⊤ wt bothMet := by
  intro x _
  unfold wt
  polysmooth

lemma wt_nonzero {v} (hv : v ∈ bothMet) : wt v ≠ 0 :=
  have h' := Inp.den_ne_zero (j := Inp.mk v.1 0 0 0) hv.1
  mul_ne_zero (left_ne_zero_of_mul h') (Inp.den_ne_zero hv.2)

lemma wt_inv : COn ⊤ (fun v => (wt v)⁻¹) bothMet :=
  fun _ hv => (wt_smooth _ hv).inv (wt_nonzero hv)

lemma open_temp : IsOpen {v | Temp v} :=
  isOpen_iff_mem_nhds.mpr fun _ h => temporal_eventually h

lemma open_both : IsOpen bothMet := open_temp.prod open_temp

lemma cont_g : Continuous (Inp.g (R := ℝ)) :=
  continuous_iff_continuousAt.mpr fun _ => (Inp.smooth_g _).continuousAt

lemma open_jet : IsOpen jetDom := open_temp.preimage cont_g

lemma localF_smooth : COn ⊤ Inp.localF jetDom :=
  fun _ hj => Inp.localF_cAt (Inp.good_of_temporal hj)

/-! ### The linear terms -/

def Ribbon.pair (r : Ribbon) (θ : ℝ) (p : 𝔓) (x : Pt) : Ten ℝ × Ten ℝ :=
  (r.plot.metric p x, (r.jet θ p x).g)

namespace Ribbon

structure Ready (r : Ribbon) (θ : ℝ) (p : 𝔓) (x : Pt) : Prop where
  temp : r.B.jet p x ∈ jetDom
  base : CAt 2 (r.B.g p) x
  high : CAt 2 (r.high p) x
  phase : CAt 2 (r.phase p) x
  amp : CAt 2 (r.amp 0 θ p) x
  dot : CAt 2 (r.amp 1 θ p) x

variable {r : Ribbon} {θ : ℝ} {p : 𝔓} {x : Pt}

/-- The formal derivatives inside the pencil are represented by
literal jets: use the commutator with phase times the angular
derivative. -/
lemma Ready.diff (h : Ready r θ p x) :
    r.jet θ p x - r.B.jet p x =
      J r.high p x + period p • J (r.amp 0 θ) p x + J (r.mixed θ) p x -
        r.phase p x • J (r.amp 1 θ) p x := by
  let P := r.plot.pen θ p x
  have slow : P.slow = r.B.jet p x + J r.high p x :=
    Frozen.input_add _ h.base h.high
  have hf := h.phase
  have hd := h.dot
  have ph (s) : grad4 (r.mixed θ p) x s =
      P.q s • P.dot + r.phase p x • P.dot1 s :=
    pd_smul s (hf.diff (by decide)) (hd.diff (by decide))
  have qh (s t) : hes4 (r.mixed θ p) x s t =
      P.q1 s t • P.dot + P.q s • P.dot1 t +
      P.q t • P.dot1 s + r.phase p x • hes4 (r.amp 1 θ p) x s t := by
    refine (pd_pd_smul s t hf hd).trans ?_
    rw [add_right_comm (P.q1 s t • P.dot)]
    rfl
  rw [sub_eq_iff_eq_add']
  rw [← add_sub_assoc, ← add_assoc, ← add_assoc, ← slow]
  apply eq_sub_of_add_eq
  change P.regular + _ = _
  funext i
  cases i
  all_goals simp only [Pencil.regular, Pencil.slow, Inp.mk, J, Frozen.input, Frozen.data_zero,
    Pi.add_apply, Pi.smul_apply, ph, qh, ← add_assoc]
  · rfl
  · rfl
  · rfl
  · simp

lemma Ready.derivative (h : Ready r θ p x) :
    fderiv ℝ Inp.localF (r.B.jet p x) (r.jet θ p x - r.B.jet p x) =
      r.B.L r.high p x + r.linear θ p x := by
  have hl (u) :
      fderiv ℝ Inp.localF (r.B.jet p x) (J u p x) = r.B.L u p x :=
    Inp.fderiv_localF (Inp.good_of_temporal h.temp) _
  simp only [h.diff, map_add, map_sub, map_smul, hl, linear, ← add_sub_assoc, ← add_assoc]

end Ribbon

/-- Term with two amplitude factors (one of them the angular
second derivative), left over after extracting `jet`. -/
def spin (P : Pencil ℝ) : Ten ℝ :=
  (Raw.det P.g * Raw.bil P.A (Raw.mv (Raw.adj P.G) P.q)
      (Raw.mv (Raw.adj P.g) P.q)) • P.ddot

lemma wave_eq {P : Pencil ℝ} (h : Temp P.g) (hd : P.drive = 0) :
    P.wave = weight P • P.regular.localF - spin P := by
  rw [Pencil.wave, hd, smul_zero, sub_zero, Inp.num_eq (j := P.regular) h, smul_smul]
  rfl

namespace Ribbon

variable {r : Ribbon} {θ : ℝ} {p : 𝔓} {x : Pt}

lemma nonzero (h : r.pair θ p x ∈ bothMet) : r.weight θ p x ≠ 0 :=
  wt_nonzero (v := r.pair θ p x) h

lemma divided (h : r.pair θ p x ∈ bothMet) :
    r.plot.divided θ p x =
      (r.jet θ p x).localF - (r.weight θ p x)⁻¹ • spin (r.plot.pen θ p x) := by
  let P := r.plot.pen θ p x
  change (Band.weight P)⁻¹ • P.wave = _
  rw [wave_eq (show Temp P.g from h.2) rfl, smul_sub, inv_smul_smul₀]
  · rfl
  · exact nonzero h

/-- No corrections, hence recovery of the pedal force. -/
lemma rest
    (h : Temp (r.B.g p x))
    (hh : r.high p =ᶠ[𝓝 x] 0) (ha : ∀ n, r.amp n θ p =ᶠ[𝓝 x] 0) :
    r.plot.divided θ p x = r.B.F p x := by
  let P := r.plot.pen θ p x
  have hm : r.plot.metric p =ᶠ[𝓝 x] r.B.g p :=
    hh.mono fun y hy => show r.B.g p y + r.high p y = _ by rw [hy]; simp
  have z (n w) : pds w (r.amp n θ p) x = 0 := (pds_congr w (ha n)).trans (pds_zero _)
  have hq : P.Quiet :=
    ⟨z 0 [], funext fun i => z 0 [i], funext fun i => funext fun j => z 0 [i, j],
     z 1 [], funext fun i => z 1 [i], z 2 []⟩
  have hj : r.jet θ p x = r.B.jet p x :=
    hq.regular.trans (Frozen.input_congr_at hm rfl)
  have hp : r.pair θ p x ∈ bothMet := by
    rw [pair, hm.self_of_nhds, hj]
    exact ⟨h, h⟩
  rw [divided hp, hj, spin, hq.ddot, smul_zero, smul_zero, sub_zero]
  rfl

end Ribbon

/-! ### Averaging the linear terms -/

namespace Pedal
variable (B : Pedal) {p : 𝔓} {x : Pt}

lemma avg_L
    {k : Tick} {a : ℝ → 𝕊} (ha : ∀ i ∈ Finset.range (samples k), CAt 2 (a (angle k i) p) x)
    (hz : ∀ y, avg k (fun θ => a θ p y) = 0) :
    avg k (fun θ => B.L (a θ) p x) = 0 := by
  let s := Finset.range (samples k)
  let f i := a (angle k i) p
  let L u := (B.ice p).linF (B.g p) u x
  have zero : L 0 = 0 := congrFun (Frozen.linF_zero ..) x
  -- The graph of L on regular inputs is closed under finite sums.
  have commute : L (∑ i ∈ s, f i) = ∑ i ∈ s, L (f i) := by
    rw [← s.sum_attach f, ← s.sum_attach (fun i => L (f i))]
    refine (Finset.sum_hom_rel (r := fun u v => CAt 2 u x ∧ L u = v)
      ⟨contDiffAt_const, zero⟩ ?_).2
    rintro i _ _ ⟨h, rfl⟩
    exact ⟨(ha i i.2).add h, Frozen.linF_apply_add _ _ (ha i i.2) h⟩
  have sf : ∑ i ∈ s, f i = 0 := by
    have ne : (samples k : ℝ)⁻¹ ≠ 0 := by unfold samples; positivity
    funext y; rw [Finset.sum_apply]
    exact (smul_eq_zero.mp (hz y)).resolve_left ne
  exact smul_eq_zero_of_right _ (commute.symm.trans (by rw [sf, zero]))

end Pedal

lemma avg_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : Tick) (a b : ℝ → E) :
    avg k (fun θ => a θ + b θ) = avg k a + avg k b := by
  simp only [avg, Finset.sum_add_distrib, smul_add]

lemma Ribbon.avg_linear {r : Ribbon} {p : 𝔓} {x : Pt}
    {k : Tick} (h : ∀ i ∈ Finset.range (samples k), Ready r (angle k i) p x)
    (hz : ∀ n y, avg k (fun θ => r.amp n θ p y) = 0) :
    avg k (fun θ => r.linear θ p x) = 0 := by
  have ha := r.B.avg_L (fun i hi => (h i hi).amp) (hz 0)
  have hd := r.B.avg_L (fun i hi => (h i hi).dot) (hz 1)
  have hm := r.B.avg_L (k := k) (a := r.mixed) (fun i hi => (h i hi).phase.smul (h i hi).dot)
    (fun y => by simp only [mixed, avg_smul, hz, smul_zero])
  unfold linear
  rw [avg_sub, avg_add, hm, avg_smul, avg_smul, ha, hd, smul_zero, smul_zero, add_zero, sub_self]

/-! ### Expansion with symbol bounds -/

/-- Microscope on a tail shell. Cost `c` for spacetime derivatives,
unit cost in the two plotting parameters. `d` is depth, `m` is
leading cusp order. -/
structure Lens where
  G : Gauge
  x : ℋ Pt
  c : ℋ (Fin 4 → ℝ)
  d : ℋ ℝ
  m : ℝ

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev Lens.Hit (T : Lens) (f : ℋ (Lane E)) (s : ℋ ℝ) : Prop :=
  T.G.Sym ⊤ (fun z => f z.1 z.2) (0, T.x) (Sum.elim 1 T.c) s

/-- Through the lens, a bounded symbol safe in its target. This is
how we feed fixed smooth operations into the estimates. -/
structure Lens.Steady (T : Lens) (U : Set E) (f : ℋ (Lane E)) : Prop where
  hit : T.Hit f 1
  safe : T.G.Safe U (f 0 T.x)

structure Clear (T : Lens) : Prop where
  pos : Ev (0 < T.d)
  deep : ¬ T.G.Dom (1 : ℋ ℝ) T.d
  cost (i) : T.G.Dom (T.c i) T.d⁻¹
  amp : 2 < T.m

/-- Inputs bounded as needed for the expansion. Later we add
sharper bounds on particular linear terms depending on whether
the target is fast or mean. -/
structure Test (T : Lens) (r : ℋ Ribbon) : Prop extends Clear T where
  base : T.Steady jetDom r.B.jet
  high : T.Hit r.high (T.d ^ T.m)
  ampSym (n θ) : T.Hit (r.amp n θ) (T.d ^ T.m)
  phase : T.Hit r.phase 1

variable {T : Lens} {r : ℋ Ribbon} {f : ℋ (Lane E)} {s : ℋ ℝ}

local notation "d" => T.d
local notation "m" => T.m

lemma Lens.Hit.of_diff {g : ℋ (Lane E)} (hd : T.Hit (f - g) s) (hg : T.Hit g s) :
    T.Hit f s := by simpa using hd.add hg

lemma Lens.Hit.slice (h : T.Hit f s) :
    Ev (∀ᶠ z in 𝓝 (0, T.x), CAt 2 (f z.1) z.2) := by
  exact (h.uc 2 le_top).mono fun hc => hc.ev_nat.mono fun _ hp => hp.right

lemma Lens.Hit.partial (h : T.Hit f s) (j : Fin 4) :
    T.Hit (fun p => pd j (f p)) (s * T.c j) :=
  Sym.pd_fiber (M := ⊤) h j le_top

lemma Clear.jet (h : Clear T) {u : ℋ (𝕊)} (hu : T.Hit u (d^m)) :
    T.Hit (Ribbon.J u) (d^(m-2)) := by
  refine Sym.pi ?_
  intro i
  cases i with
  | g i =>
    refine (hu.apply i).mono ?_
    dominance only [h.pos, h.deep]
  | p j i =>
    refine ((hu.partial j).apply i).mono ?_
    dominance only [h.pos, h.deep, h.cost j]
  | q j k i =>
    refine (((hu.partial k).partial j).apply i).mono ?_
    dominance only [h.pos, h.deep, h.cost k, h.cost j]
  | data i =>
    change T.Hit (fun _ x => (0 : Frozen).data x i) _
    rw [Frozen.data_zero]
    exact Sym.zero

lemma periodSym : T.Hit (fun p _ => period p) 1 := by
  have h : T.G.Safe univ (fun [Cur] => (0 : 𝔓)) := .const (mem_univ _)
  have smooth : COn ⊤ period univ := fun _ _ => contDiffAt_id.fst.pow _
  exact Sym.comp (f := Prod.fst) (x := (0, T.x)) (h.sym smooth) Gauge.Fits.fst_proj

namespace Lens.Steady
variable {U : Set E} (hf : T.Steady U f)
include hf

lemma post [FiniteDimensional ℝ E] {u : E → F} (hu : COn ⊤ u U) :
    T.Hit (fun p x => u (f p x)) 1 :=
  hf.hit.smooth hu hf.safe

lemma germ (hu : IsOpen U) :
    Ev (∀ᶠ z in 𝓝 (0, T.x), f z.1 z.2 ∈ U) := by
  evt [hf.hit.uc.continuous, hf.safe.mem] with hc hm
  exact hc.eventually (hu.mem_nhds hm)

lemma pass {a : ℝ} {g : ℋ (Lane E)} [FiniteDimensional ℝ E]
    (h : Clear T) (hu : IsOpen U) (ha : 0 < a) (hd : T.Hit (g - f) (d^a)) :
    T.Steady U g := by
  constructor
  · exact .of_diff (hd.mono (by dominance only [ha, h.pos, h.deep])) hf.hit
  · apply hf.safe.perturb hu
    have b : T.G.Dom (dist (g 0 T.x) (f 0 T.x)) (d^a) := by
      simp only [dist_eq_norm]
      exact hd.val.norm
    dominance only [h.pos, h.deep, ha, b]

end Lens.Steady

namespace Lens.Hit
variable {a : ℋ (𝕊)} {q v : ℋ (Lane (Four ℝ))} {b c : ℋ ℝ}

lemma mv (ha : T.Hit a s) (hq : T.Hit q b) :
    T.Hit (fun p x => Raw.mv (a p x) (q p x)) (s*b) := by
  refine Sym.pi ?_
  intro i
  unfold Raw.mv unpack
  refine Sym.sum _ ?_
  intro j _
  exact (ha.apply _).mul (hq.apply j)

lemma bil (ha : T.Hit a s) (hq : T.Hit q b) (hv : T.Hit v c) :
    T.Hit (fun p x => Raw.bil (a p x) (q p x) (v p x)) (s*b*c) := by
  unfold Hit Raw.bil unpack
  refine Sym.sum _ ?_
  intro i _
  refine Sym.sum _ ?_
  intro j _
  exact ((ha.apply _).mul (hq.apply i)).mul (hv.apply j)

end Lens.Hit

namespace Test

variable (h : Test T r) (θ : ℝ)
include h

lemma g : T.Steady {v | Temp v} r.B.g :=
  ⟨h.base.post (fun _ _ => Inp.smooth_g _),
   h.base.safe.map cont_g.continuousOn (fun _ hj => hj)⟩

lemma ready : Ev (∀ᶠ z in 𝓝 (0, T.x), r.Ready θ z.1 z.2) := by
  evt [h.base.germ open_jet, h.g.hit.slice, h.high.slice, h.phase.slice,
    (h.ampSym 0 θ).slice, (h.ampSym 1 θ).slice] with ht hg hh hf ha hd
  filter_upwards [ht, hg, hh, hf, ha, hd] with _ ht hg hh hf ha hd
  exact ⟨ht, hg, hh, hf, ha, hd⟩

lemma jet_diff :
    T.Hit (r.jet θ - r.B.jet) (d^(m-2)) := by
  have high := h.toClear.jet h.high
  have mixed : T.Hit (r.mixed θ) (d^m) := h.phase.prefixed (h.ampSym 1 θ)
  have fast := periodSym.prefixed (h.toClear.jet (h.ampSym 0 θ))
  have comm := h.phase.prefixed (h.toClear.jet (h.ampSym 1 θ))
  refine (((high.add fast).add (h.toClear.jet mixed)).sub comm).congr ?_
  evt [h.ready θ] with hr
  exact hr.mono fun _ h => h.diff

lemma jets : T.Steady jetDom (r.jet θ) :=
  h.base.pass h.toClear open_jet (sub_pos.mpr h.amp) (h.jet_diff θ)

lemma twin : T.Steady bothMet (fun p x => (r.B.g p x, r.B.g p x)) :=
  ⟨h.g.hit.prodMk h.g.hit, h.g.safe.prod h.g.safe⟩

lemma pair_diff :
    T.Hit (fun p x => r.pair θ p x - (r.B.g p x, r.B.g p x)) (d^m) := by
  have z := periodSym.prefixed (h.ampSym 0 θ)
  refine (h.high.prodMk (h.high.add z)).congr ?_
  apply Ev.all
  refine Eventually.of_forall fun z => Prod.ext ?_ ?_
  · exact add_sub_cancel_left _ _
  · change r.B.g z.1 z.2 + r.high z.1 z.2 + period z.1 • r.amp 0 θ z.1 z.2 - r.B.g z.1 z.2 = _
    rw [add_assoc, add_sub_cancel_left]

lemma both : T.Steady bothMet (r.pair θ) :=
  h.twin.pass h.toClear open_both (lt_trans (by norm_num) h.amp) (h.pair_diff θ)

lemma weight_high : T.Hit (r.weight θ - r.B.weight) (d^m) :=
  Sym.diff_post (x := (0, T.x)) (f := wt) (s := d^m) (u := fun z => r.pair θ z.1 z.2)
    (v := fun z => (r.B.g z.1 z.2, r.B.g z.1 z.2))
    (h.pair_diff θ) (h.both θ).hit h.twin.hit (h.both θ).safe h.twin.safe open_both wt_smooth

lemma q :
    T.Hit (fun p x => (r.plot.pen θ p x).q) d⁻¹ := by
  refine Sym.pi ?_
  intro i
  exact (h.phase.partial i).mono (by simpa only [one_mul] using h.cost i)

lemma spin_hit :
    T.Hit (fun p x => spin (r.plot.pen θ p x)) ((d^(m-2))^2) := by
  have hp := h.both θ
  let P := fun [Cur] => r.plot.pen θ
  have a : COn ⊤ (fun v => Raw.adj v.1) bothMet := by intro x _; polysmooth
  have b : COn ⊤ (fun v => Raw.adj v.2) bothMet := by intro x _; polysmooth
  have c : COn ⊤ (fun v => Raw.det v.2) bothMet := by intro x _; polysmooth
  have la : T.Hit (fun p x => Raw.adj (P p x).G) 1 := hp.post a
  have lb : T.Hit (fun p x => Raw.adj (P p x).g) 1 := hp.post b
  have lc : T.Hit (fun p x => Raw.det (P p x).g) 1 := hp.post c
  refine ((lc.mul ((h.ampSym 0 θ).bil (la.mv (h.q θ)) (lb.mv (h.q θ)))).smul
    (h.ampSym 2 θ)).mono ?_
  dominance only [h.pos, h.deep]

/-- Divided equation, to second order in the jet perturbation valuation. -/
lemma expansion :
    T.Hit (r.plot.divided θ - r.B.F - r.linear θ - r.B.L r.high) ((d^(m-2))^2) := by
  have q := Sym.quad_post (x := (0, T.x)) (f := Inp.localF) (s := d^(m-2))
    (u := fun z => r.jet θ z.1 z.2) (v := fun z => r.B.jet z.1 z.2)
    (h.jet_diff θ) (h.jets θ).hit h.base.hit (h.jets θ).safe h.base.safe open_jet localF_smooth
  have inv : T.Hit (fun p x => (r.weight θ p x)⁻¹) 1 := (h.both θ).post wt_inv
  refine (q.sub (inv.prefixed (h.spin_hit θ))).congr ?_
  evt [h.ready θ, (h.both θ).germ open_both] with hr hd
  filter_upwards [hr, hd] with z hr hd
  have F : r.B.F z.1 z.2 = (r.B.jet z.1 z.2).localF := rfl
  rw [hr.derivative]
  simp only [Pi.sub_apply, Ribbon.divided hd, F]
  abel

lemma divided_high {b : ℝ} (hb : b ≤ 2*(m-2)) (hl : T.Hit (r.B.L r.high) (d^b)) :
    T.Hit (r.plot.divided θ - r.B.F - r.linear θ) (d^b) :=
  .of_diff ((h.expansion θ).mono (by dominance only [h.pos, h.deep, hb])) hl

/-- If linear terms pay, recover the undivided wave relative to the pedal.
Used on nonzero harmonics: the pedal will drop out. -/
lemma fast {b : ℝ} (hb : b ≤ 2*(m-2)) (hm : b ≤ m)
    (hl : T.Hit (r.B.L r.high) (d^b)) (hf : T.Hit (r.linear θ) (d^b)) :
    T.Hit (r.plot.wave θ - r.B.wave) (d^b) := by
  have dz : T.Hit (r.plot.divided θ - r.B.F) (d^b) := by
    exact .of_diff (h.divided_high θ hb hl) hf
  have wt' : T.Hit (r.weight θ) 1 := (h.both θ).post wt_smooth
  have force : T.Hit r.B.F 1 := h.base.post localF_smooth
  refine ((wt'.prefixed dz).add (((h.weight_high θ).smul force).mono ?_)).congr ?_
  · dominance only [h.pos, h.deep, hm]
  evt [(h.both θ).germ open_both] with hc
  filter_upwards [hc] with z hz
  have e : r.weight θ z.1 z.2 • r.plot.divided θ z.1 z.2 = r.plot.wave θ z.1 z.2 :=
    smul_inv_smul₀ (Ribbon.nonzero hz) _
  simp only [Pi.sub_apply, smul_sub, e, sub_smul, Pedal.wave]
  abel

end Test

/-- Divided estimate on the mean, using only the linear estimate on
the slow correction; no sharp bounds needed on the fast linear terms. -/
theorem Test.mean (h : Test T r) {b : ℝ}
    (hb : b ≤ 2*(m-2)) (hl : T.Hit (r.B.L r.high) (d^b))
    {k : Tick}
    (hz : Ev (∀ n p x, avg k (fun θ => r.amp n θ p x) = 0)) :
    T.Hit (fun p x => avg k (fun θ => r.plot.divided θ p x - r.B.F p x)) (d^b) := by
  refine (avg_sym k (x := (0, T.x)) (G := T.G) (c := Sum.elim 1 T.c) (s := d^b)
    (a := fun θ z => (r.plot.divided θ - r.B.F - r.linear θ) z.1 z.2)
    (fun θ => h.divided_high θ hb hl)).congr ?_
  have all : Ev (∀ i ∈ Finset.range (samples k), ∀ᶠ z in 𝓝 (0, T.x),
      r.Ready (angle k i) z.1 z.2) := (eventually_all_finset _).mpr fun _ _ => h.ready _
  evt [hz, all]
  filter_upwards [(eventually_all_finset _).mpr all] with z hr
  simp only [Pi.sub_apply]
  symm
  rw [avg_sub, Ribbon.avg_linear hr (fun n => hz n _), sub_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Band
