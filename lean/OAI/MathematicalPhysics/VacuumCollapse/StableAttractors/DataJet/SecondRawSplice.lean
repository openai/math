module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondRawPlays
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Jump -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveEvolutionState -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EO -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice

-- internal

/-!
# Splicing: raw spatial regularity from snapshot data

Here all estimates are pointwise. At a lab event x we look at `Spatial`
bounds: symbol estimates just along the spatial slice, but for **both** the
field and its time derivative (the `pair`). We can extract these from
augmented snapshot data in the domain interior, modulo analogous bounds on
the cusp. This starts spacetime recovery by the wave equation.

* `Warm.rupture`: spatial estimates on rupture at higher cost L,
  if we have corresponding estimates on the cusp and its gradient.
* `Warm.splice`: Sobolev data at a single time yield spatial estimates
  at cost 1 for the field minus rupture, i.e., for the tail composed
  with ψ. Tail in aligned coordinates is controlled by the data. We
  need to assume spacetime C¹, available after the rupture estimate.
* `LinWarm`: rupture for the linearization. Similar, but
  the linear rupture is not just the linear cusp composed with ψ:
  also a displacement term from chart variation, differentiating the
  base field. Bound it assuming higher regularity of the base field;
  in particular, this fits the wedge application order ("nonlinear
  first, then linear").

We start by developing composition rules at this regularity. `First`
estimates the full gradient spatially too (note: all components at the
**same** order and cost). A typical `First` application: evaluating
a joint model C on a graph y ↦ (d(y₀),y), we need only first-order
regularity of d even for many spatial derivatives (`first_graph`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DataJet

set_option autoImplicit false
noncomputable section

open scoped EO Est PD
open Filter Topology
open scoped Accelerate FastAdditive

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Gauge} {k : ℕ∞} {x : ℋ (X 4)} {L w : ℋ ℝ}
  {f : ℋ (X 4 → E)} {g : ℋ (X 4 → F)}

/-! ## Spatial estimates on first jets -/

public theorem pass (x : X 4) :
    Tendsto (X.cons (x 0)) (𝓝 (X.tail x)) (𝓝 x) := /-impl-/ by
  simpa using (show ContinuousAt (X.cons (x 0)) (X.tail x) by fun_prop).tendsto

public abbrev Slice (G : Gauge) (k : ℕ∞) (f : ℋ (X 4 → E)) (x : ℋ (X 4)) (L w : ℋ ℝ) :=
  G.Sym k (fun y => f (X.cons (x 0) y)) (X.tail x) (fun _ => L) w

public theorem slice_congr {h : ℋ (X 4 → E)} (hf : Slice G k f x L w)
    (eq : Ev (h =ᶠ[𝓝 x] f)) :
    Slice G k h x L w := /-impl-/
  hf.congr (by evt [eq]; exact (pass x).eventually eq)

public theorem slice_sym (hf : G.Sym k f x (fun _ => L) w) : Slice G k f x L w := /-impl-/ by
  refine ⟨fun n hn => ?_, fun l hl _ => ?_⟩
  · evt [hf.uc n hn] with h
    have h' : CAt n f (X.cons (x 0) (X.tail x)) := by simpa using h
    est
  · have b := hf.bound (l.map Fin.succ) (by simpa)
    simp only [List.map_map, Function.comp_def] at b
    apply b.congr
    evt [hf.uc l.length hl] with h
    symm; simpa using! Wave.pds_slice (u := f) (t := x 0) (x := X.tail x) l (by simpa using h)

-- begin internal

theorem First.spatial (hf : First G k f x L w) : Spatial G k f x L w :=
  hf.value.prodMk (hf.pd 0)

theorem First.difference {t : ℋ (X 4 → E)} (d : First G k (f - t) x L w)
    (rf : Ev (CAt 1 f x)) (rt : Ev (CAt 1 t x)) :
    G.Sym k (pair f (x 0) - pair t (x 0)) (X.tail x) (fun _ => L) w := by
  apply Gauge.Sym.congr d.spatial
  evt [rf, rt]
  filter_upwards [(pass x).eventually (rf.ev_nat.and rt.ev_nat)] with y h
  exact Prod.ext rfl (pd_sub _ h.1.diff1 h.2.diff1).symm

theorem Spatial.first (hf : Spatial G (k+1) f x 1 w)
    (hr : Ev (CAt 1 f x)) : First G k f x 1 w := by
  unfold Spatial at hf
  have h := hf.lower (show k ≤ k+1 from le_self_add)
  refine ⟨h.fst, fun i => Fin.cases h.snd (fun j => ?_) i, hr⟩
  have b : Slice G (k+1) f x 1 w := hf.fst
  have d := b.pd j le_rfl
  simp only [mul_one] at d
  apply d.congr
  evt [hr]
  filter_upwards [(pass x).eventually hr.ev_nat] with y hy
  exact (Wave.pd_slice _ hy.diff1).symm

-- end internal

namespace First

public theorem congr {h : ℋ (X 4 → E)} (hf : First G k f x L w) (eq : Ev (h =ᶠ[𝓝 x] f)) :
    First G k h x L w := /-impl-/ by
  refine ⟨slice_congr hf.value eq, fun i => slice_congr (hf.pd i) ?_, ?_⟩
  · exact eq.mono (fun h => pd_congr_ev i h)
  · evt [eq, hf.reg] with e d; exact d.congr_of_eventuallyEq e

-- begin internal

theorem zero : First G k (fun _ => (0 : E)) x L w := by
  refine ⟨.zero, fun i => ?_, by evt []; est⟩
  simpa using (Gauge.Sym.zero : Slice G k (fun _ => (0 : E)) x L w)

theorem pair (hf : First G k f x L w) (hg : First G k g x L w) :
    First G k (fun y => (f y, g y)) x L w := by
  refine ⟨hf.value.prodMk hg.value, fun i => ?_, ?_⟩
  · apply slice_congr (f := fun y => (StableAttractors.pd i f y, StableAttractors.pd i g y)) ((hf.pd i).prodMk (hg.pd i))
    evt [hf.reg, hg.reg] with a b
    filter_upwards [a.ev_nat, b.ev_nat] with y hy hy'
    pdiff
    rfl
  · evt [hf.reg, hg.reg]; est

theorem clm (hf : First G k f x L w) (A : E →L[ℝ] F) :
    First G k (fun y => A (f y)) x L w := by
  refine ⟨hf.value.clm _, fun i => ?_, ?_⟩
  · apply slice_congr (f := fun y => A (StableAttractors.pd i f y)) ((hf.pd i).clm _)
    evt [hf.reg] with a
    filter_upwards [a.ev_nat] with y hy
    exact pd_clm _ _ hy.diff1
  · evt [hf.reg]; est

theorem sub {h : ℋ (X 4 → E)} (hf : First G k f x L w) (hh : First G k h x L w) :
    First G k (fun y => f y - h y) x L w :=
  (hf.pair hh).clm (ContinuousLinearMap.fst ℝ E E - .snd ℝ E E)

-- end internal

public theorem add {h : ℋ (X 4 → E)} (hf : First G k f x L w) (hh : First G k h x L w) :
    First G k (fun y => f y + h y) x L w := /-impl-/
  (hf.pair hh).clm (ContinuousLinearMap.fst ℝ E E + .snd ℝ E E)

public theorem eval {T : ℋ (X 4 → F →L[ℝ] E)} {w' : ℋ ℝ}
    (h : First G k T x L w) (hg : First G k g x L w') :
    First G k (fun y => T y (g y)) x L (w*w') := /-impl-/ by
  refine ⟨h.value.eval hg.value, fun i => ?_, ?_⟩
  · apply slice_congr (f := fun y => StableAttractors.pd i T y (g y) + T y (StableAttractors.pd i g y))
      (((h.pd i).eval hg.value).add (h.value.eval (hg.pd i)))
    evt [h.reg, hg.reg] with a b
    filter_upwards [a.ev_nat, b.ev_nat] with y hy hy'
    exact pd_eval _ hy.diff1 hy'.diff1
  · evt [h.reg, hg.reg]; est

public theorem time {d : ℋ (ℝ → E)} (hd : G.Sym 1 d (x 0) 1 w) :
    First G k (fun y => d (y 0)) x L w := /-impl-/ by
  have r := hd.uc.ev_one le_rfl
  refine ⟨Gauge.Sym.const hd.val, fun i => ?_, by evt [r]; est⟩
  have v : G.Dom (StableAttractors.pd () d (x 0)) w := by simpa using hd.drift.p1 le_rfl ()
  have vi : G.Dom ((if (0 : Fin 4) = i then 1 else 0 : ℝ) • StableAttractors.pd () d (x 0)) w := by
    split
    · simpa using v
    · simpa using (Gauge.Dom.zero (G := G) (E := E) (a := w))
  apply (Gauge.Sym.const vi).congr
  evt [r]
  apply Eventually.of_forall
  intro y
  have d' : CAt 1 d (X.cons (x 0) y 0) := r
  pdiff
  simp

end First

-- begin internal

namespace First

theorem of_sym (hf : G.Sym (k+1) f x 1 w) : First G k f x 1 w :=
  ⟨slice_sym (hf.lower le_self_add), fun i => slice_sym (by simpa using! hf.pd i le_rfl),
    hf.uc.ev_one le_add_self⟩

theorem eval_one {T : ℋ (X 4 → F →L[ℝ] E)}
    (h : First G k T x L 1) (hg : First G k g x L w) :
    First G k (fun y => T y (g y)) x L w := by
  simpa using h.eval hg

section
variable {ι : Type} [Axes E ι] [Fintype ι]

theorem chain {g : ℋ (E → F)}
    (rf : Ev (CAt 1 f x)) (rg : Ev (CAt 1 g (f x)))
    (df : ∀ i, Slice G k (StableAttractors.pd i f) x L 1)
    (v : Slice G k (g ∘ f) x L w)
    (d : ∀ j, Slice G k (StableAttractors.pd j g ∘ f) x L w) :
    First G k (g ∘ f) x L w := by
  refine ⟨v, fun i => ?_, by evt [rf, rg]; est⟩
  have der : Slice G k (fderiv ℝ g ∘ f) x L w :=
    Gauge.Sym.of_columns d
  refine slice_congr (f := fun y => fderiv ℝ g (f y) (StableAttractors.pd i f y)) ?_ ?_
  · simpa only [mul_one] using! der.eval (df i)
  evt [rf, rg]
  filter_upwards [rf.ev_nat, rf.continuousAt.eventually rg.ev_nat] with y a b
  exact pd_chain _ b.diff1 a.diff1

theorem post (hf : First G k f x L 1) {g : ℋ (E → F)}
    (hg : G.Sym (k+1) g (f x) 1 w) :
    First G k (g ∘ f) x L w := by
  have fit := hf.value.drift.fits_one
  refine chain hf.reg (hg.uc.ev_one le_add_self) hf.pd (.comp ?_ fit) (fun j => .comp ?_ fit)
  · simpa using! hg.lower le_self_add
  · simpa using! hg.pd j le_rfl

include ι in
theorem smooth (hf : First G k f x L 1) {z : E} (cv : Cv (f x) z)
    {s : E → F} (hs : CAt ⊤ s z) :
    First G k (fun y => s (f y)) x L 1 :=
  hf.post (CvJet.fixed (hs.lower le_top) cv).sym.of_ordinary

theorem of_columns {T : ℋ (X 4 → E →L[ℝ] F)} (r : Ev (CAt 1 T x))
    (h : ∀ j, First G k (fun y => T y (axis E j)) x L w) :
    First G k T x L w := by
  refine ⟨.of_columns (fun j => (h j).value), fun i => .of_columns fun j => ?_, r⟩
  refine slice_congr (h := fun y => StableAttractors.pd i T y (axis E j)) ((h j).pd i) ?_
  evt [r]
  exact r.ev_nat.mono fun _ a => (pd_clm i (.apply ℝ F _) a.diff1).symm

end

theorem cost {M : ℋ ℝ} (hf : First G k f x L w) (le : G.Dom L M) :
    First G k f x M w :=
  ⟨hf.value.cost (fun _ => le), fun i => (hf.pd i).cost (fun _ => le), hf.reg⟩

theorem tail (lim : ordinary.Dom (X.tail x) 1) :
    First G k X.tail x 1 1 :=
  .of_sym ((Gauge.Drift.id.clm (X.tailL 3)).sym lim.of_ordinary)

/-! Composition with a unit-cost time-preserving chart. For values along
a slice, we are just composing spatial estimates with the spatial part R.
For spacetime partials, we then apply the chain rule, thus also needing
spatial estimates of spacetime partials of the chart. -/

def mount (R : X 4 → X 3) (y : X 4) := X.cons (y 0) (R y)

variable {R : ℋ (X 4 → X 3)}

theorem slice_mount (l : G.Dom (1 : ℋ ℝ) L) (h : First G k R x 1 1)
    (hf : Slice G k f (mount R x) L w) :
    Slice G k (fun y => f (mount R y)) x L w := by
  unfold Slice mount at hf
  simp only [X.cons_zero, X.tail_cons] at hf
  refine Gauge.Sym.comp (f := fun z => R (X.cons (x 0) z)) (g := fun z => f (X.cons (x 0) z))
    (d := fun _ => L) ?_ ?_
  · simpa
  exact (h.value.drift.raise_unit l).fits_inv

theorem mount_pd (l : G.Dom (1 : ℋ ℝ) L) (h : First G k R x 1 1) (i : Fin 4) :
    Slice G k (StableAttractors.pd i (mount R)) x L 1 := by
  let e := (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap
  refine slice_congr (f := fun y => X.cons (axis (X 4) i 0) (StableAttractors.pd i R y))
    (((Gauge.Sym.const (.const _)).prodMk ((h.cost l).pd i)).clm e) ?_
  evt [h.reg] with r
  filter_upwards [r.ev_nat] with y hy
  unfold mount
  pdiff
  rfl

theorem compose (l : G.Dom (1 : ℋ ℝ) L) (h : First G k R x 1 1)
    (hf : First G k f (mount R x) L w) :
    First G k (fun y => f (mount R y)) x L w := by
  have r : Ev (CAt 1 (mount R) x) := by evt [h.reg]; unfold mount; est
  exact chain r hf.reg (mount_pd l h) (slice_mount l h hf.value)
    (fun j => slice_mount l h (hf.pd j))

end First

/-- Substitute time data into a regular joint model. -/
theorem first_graph {ι : Type} [Axes E ι] [Fintype ι]
    {d : ℋ (ℝ → E)} (hd : G.Sym 1 d (x 0) 1 1)
    {C : ℋ (E × X 4 → F)} (hc : G.Sym (k+1) C (d (x 0), x) 1 w) :
    First G k (fun y => C (d (y 0), y)) x 1 w := by
  -- Center the unbounded time coordinate.
  have h : First G k (fun y => y-x) x 1 1 := .of_sym Gauge.Drift.id.center
  have m : G.Sym (k+1) (fun z => C (z + (0, x))) (d (x 0), x-x) 1 w :=
    .translate (by simpa using hc)
  simpa [Function.comp_def] using ((First.time hd).pair h).post m

-- end internal

/-! ## Tail from the data -/

open Aug
open Source (Config)

variable {c : Config} {n : ℕ} {p : ℋ (Play c)}

-- begin internal

theorem syn {r : ℋ ℝ} (b : G.Dom r w) {s : ℝ} {m : ℕ} (hm : m + 2 ≤ s)
    {u : ℋ (Torus.D 3)} (hu : Ev ((Torus.tor 3).Bd s u r)) (y : ℋ (X 3)) :
    G.Sym m (fun z => (Torus.syn u z).re) y 1 w := by
  obtain ⟨C, -, h⟩ := Torus.cBd_syn_of_bd 3 m (s := s) (by push_cast; linarith only [hm])
  have mul : G.Dom (C*r) w := by simpa using (Gauge.Dom.const C).mul_real b
  exact ((Gauge.Sym.of_cb (hu.mono fun hx => h hx) y).mono mul).clm Complex.reCLM

-- end internal

/-- Interior spatial estimates from Sobolev data. -/
public theorem Dated.spatial {z : ℋ (ℝ → Source.Slots c)} {f : ℋ ER.TenF}
    (hd : Dated G n p (x 0) (Snap.fromPair z f (x 0)) w)
    (inside : Ev (x ∈ interior p.D)) (hk : k+4 ≤ n) :
    Spatial G k f x 1 w := /-impl-/ by
  obtain ⟨v, a, b⟩ := hd
  have d : G.Sym (n-4 : ℕ) v.decode.re.pair (X.tail x) 1 w := by
    have h : (n-4 : ℕ) + 3 ≤ (n : ℝ) := by
      exact_mod_cast (show (n-4 : ℕ) + 3 ≤ (n : ℕ∞) by enat_omega)
    exact Gauge.Sym.prodMk
      (Gauge.Sym.pi (f := fun y i => (Torus.syn (v.wave.1 i) y).re)
        (fun i => syn b (s := n) (by linarith only [h])
          (by evt [a]; exact a.2.bd.snd.y1 i) _))
      (Gauge.Sym.pi (f := fun y i => (Torus.syn (v.wave.2 i) y).re)
        (fun i => syn b (s := n-1) (by linarith only [h])
          (by evt [a]; exact a.2.bd.snd.y2 i) _))
  unfold Spatial
  apply (d.lower (show k ≤ (n-4 : ℕ) by enat_omega)).congr
  evt [inside, a]
  filter_upwards [(pass x).eventually (mem_interior_iff_mem_nhds.mp inside)] with y hy
  exact congrArg (fun b : Wave.Pair ER.IdS ℂ => (Complex.re ∘ b.1, Complex.re ∘ b.2)) (a.1.2 hy)

-- begin internal

/-! ### Nonlinear estimates -/

/-- Low base hypotheses at one lab point. No equation needed. For
convenience ask for C² where C¹ might already do. -/
structure Warm (G : Gauge) (p : ℋ (Play c)) (x : ℋ (X 4)) : Prop where
  slots : G.Sym 1 p.slots (x 0) 1 1
  limited : ordinary.Dom (X.tail x) 1
  safe : ∃ z : Source.Slots c, Cv (p.slots (x 0)) z ∧ z.pose.Valid
  charts : Ev (p.Charts 1)
  reg : Ev (CAt 2 p.g x)

structure LinWarm (G : Gauge) (p : ℋ (Play c)) (x : ℋ (X 4))
    (v : ℋ (Run c ℝ)) (w : ℋ ℝ) : Prop extends Warm G p x where
  dslots : G.Sym 1 v.slots (x 0) 1 w
  dreg : Ev (CAt 2 v.g x)

lemma phi_interior {p : Play c} {n : ℕ∞} (hc : p.Charts n) (s : Set (X 4)) (z : X 4) :
    z ∈ interior (p.phi '' s) ↔ p.psi z ∈ interior s := by
  change z ∈ interior (hc.homeo '' s) ↔ _
  rw [← hc.homeo.image_interior, hc.homeo.image_eq_preimage_symm]
  rfl

namespace Warm

variable (hw : Warm G p x)
include hw

theorem pose_sym : G.Sym 1 p.pose (x 0) 1 1 :=
  hw.slots.fst.fst

theorem pose_cv : ∃ z : Source.Pose c, Cv (p.pose (x 0)) z ∧ z.Valid := by
  obtain ⟨_, h, g⟩ := hw.safe
  exact ⟨_, (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp h, g⟩

theorem compose (l : G.Dom (1 : ℋ ℝ) L) (hf : First G k f (p.psi x) L w) :
    First G k (f ∘ p.psi) x L w := by
  obtain ⟨z, cz, vz⟩ := hw.pose_cv
  obtain ⟨y, cy⟩ := hw.limited.exists_cv
  exact First.compose l
    (((First.time hw.pose_sym).pair (First.tail hw.limited)).smooth (cz.prodMk_nhds cy)
      (vz.smooth_back y))
    hf

/-- The lab remainder, field minus rupture. Estimates from
a single slice of data. -/
theorem splice {r : ℋ ER.TenF} {z : ℋ (ℝ → Source.Slots c)}
    (hd : Dated G n p (x 0) (Snap.fromPair z r (x 0)) w)
    (inside : Ev (x ∈ interior p.domain))
    (hk : k+10 ≤ n)
    {g : ℋ ER.TenF} (gg : Ev (CAt 2 g x))
    (singular : Ev (CAt 1 (g - r ∘ p.psi) x)) :
    First G k (g - (g - r ∘ p.psi)) x 1 w := by
  simp only [sub_sub_cancel]
  have hx : Ev (p.psi x ∈ interior p.D) := by
    evt [inside, hw.charts] with hx c
    exact (phi_interior c _ _).mp hx
  apply hw.compose .refl
  refine (hd.spatial (x := p.psi x) hx (by enat_omega)).first ?_
  evt [gg, singular, hw.charts] with b a c
  have reg : CAt 1 (r ∘ p.psi) x := by
    simpa using! (b.lower (by decide)).sub a
  rw [← c.phi_psi x] at reg
  exact (reg.chain (c.phi_reg _)).congr
    (Eventually.of_forall fun _ => congrArg _ (c.psi_phi _).symm)

theorem rupture (large : G.Dom (1 : ℋ ℝ) L) (singular : First G k p.cusp (p.psi x) L 1) :
    First G k p.rupture x L 1 := by
  apply (hw.compose large singular).congr
  evt [hw.charts] with ch
  refine Eventually.of_forall fun y => ?_
  simp only [Play.rupture, Play.tail, Play.G, Pi.sub_apply, Function.comp_apply,
    ch.phi_psi, sub_sub_cancel]

end Warm

/-! ### Linearization -/

namespace LinWarm

variable {u : ℋ (Feed ℝ)} {v : ℋ (Run c ℝ)}
variable (hw : LinWarm G p x v w)
include hw

theorem psi_cv : ∃ y, Cv (X.tail (p.psi x)) y := by
  obtain ⟨z, cz, vz⟩ := hw.toWarm.pose_cv
  obtain ⟨y, cy⟩ := hw.limited.exists_cv
  have h := (vz.smooth_back y).continuousAt.tendsto.comp (cz.prodMk_nhds cy)
  exact ⟨_, h⟩

theorem displacement : First G k (p.displace v) (p.psi x) 1 w := by
  obtain ⟨z, cz, vz⟩ := hw.toWarm.pose_cv
  obtain ⟨y, cy⟩ := hw.psi_cv
  have a := (First.time (x := p.psi x) hw.toWarm.pose_sym).pair
    (First.tail (G := G) (k := k) (x := p.psi x) cy.dom)
  have df := a.smooth (cz.prodMk_nhds cy)
    (s := fderiv ℝ (Function.uncurry Source.Pose.fwd)) (by est [vz.smooth_fwd y])
  have dp := (First.time (k := k) (L := 1) (x := p.psi x)
    hw.dslots.fst.fst).pair (First.zero (E := X 3))
  exact ((First.zero (E := ℝ)).pair (df.eval_one dp)).clm
    (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap

theorem G_germ :
    Ev (p.linG v =ᶠ[𝓝 (p.psi x)]
      fun y => v.g (p.phi y) + fderiv ℝ p.g (p.phi y) (p.displace v y)) := by
  evt [hw.charts, hw.reg, hw.dreg] with ch reg dreg
  rw [← ch.phi_psi x] at reg dreg
  have hc := (ch.phi_reg (p.psi x)).continuousAt
  filter_upwards [hc.eventually reg.ev_nat, hc.eventually dreg.ev_nat] with y a b
  exact Play.linG_eq (ch.pose_valid _) (a.diff (by decide)) (b.diff (by decide))

theorem rupture
    (large : G.Dom (1 : ℋ ℝ) L)
    (singular : First G k (p.linCusp u v) (p.psi x) L w)
    (base : ∀ i : Fin 4, First G k (pd i p.g) x L 1) :
    First G k (p.linRupture u v) x L w := by
  have d := hw.toWarm.compose large ((hw.displacement (k := k)).cost large)
  have grad : First G k (fderiv ℝ p.g) x L 1 :=
    .of_columns (by evt [hw.reg]; est) base
  apply ((hw.compose large singular).sub (grad.eval_one d)).congr
  evt [hw.G_germ, hw.charts] with eq charts
  filter_upwards [(charts.psi_reg x).continuousAt.eventually eq] with y e
  simp only [Play.linRupture, Play.linTail, Pi.sub_apply, Function.comp_apply, e, charts.phi_psi]
  abel

end LinWarm

-- end internal

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DataJet
