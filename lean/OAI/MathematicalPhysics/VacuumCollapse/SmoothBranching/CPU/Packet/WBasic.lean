module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Packet.Neumann
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketGreenAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Playback
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.LocalTools

/-!
# Wave estimates in logarithmic windows

Preparations for combining the retarded operators on different
windows. In particular, proves path regularity in a background-dependent
window problem. See Ch2.

The key point is a Picard estimate in a time-weighted norm.
With the weight, the retarded solves lose a fixed cost.
Varying the linearized operator throughout all valid backgrounds
is a much smaller perturbation, costing two derivatives but preserving
the symbol class. We capitalize on this by iterating the solution
using a fixed reference solver. The iterates preserve regular paths,
and the error decays by the weighted estimate. The decay holds also for
derivatives, by the sharpening rule for typed fields.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Packet

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Ultra.Grow Ultra.LocalTactic Ultra.LocalTools Ultra.ShowStd Ultra.UPar

open Param Ultra Ch
open Filter Topology Set
open scoped ContDiff
open EAlg WJ
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

variable [Scale]
variable {l s t r d a p q : Hy ℝ} {x y : Hy (V 4)} {f g : Hy CFld} {n : Hy Fld}

lemma hall_mic (hx : InHall l r x) (m : Mic p x y) : InHall l r y :=
  ⟨hx.inner.mic m.sp, hx.halo.move (by ugrow [m.time.1])⟩

section
omit [Scale]

lemma halo_time (ht : Halo l r t) : Ev (l ≤ t + 1 ∧ t ≤ r + 1) := by
  have j : Ev (max (l-t) 0 ≤ 1 ∧ max (t-r) 0 ≤ 1) := by ugrow [ht.1, ht.2]
  filter_upwards [j] with _ j
  constructor
  · exact sub_le_iff_le_add'.mp ((le_max_left ..).trans j.1)
  · exact sub_le_iff_le_add'.mp ((le_max_left ..).trans j.2)

lemma src_cd (h : Src l r f) (hx : InHall l r x) :
    Ev (ContDiffAt ℝ ∞ f x) :=
  (h hx).mono And.left

lemma src_zero (h : Src l r f) (hx : InHall l r x) (le : Ev (x 0 ≤ l)) :
    Ev (f x = 0) := by
  filter_upwards [h hx, le] with _ h le
  exact h.2 le

structure Bowl (d : Hy ℝ) : Prop where
  std : Std YY d
  edges : Ev (0.12 ≤ d ∧ d < Rcpu)

def barrel (l r d : ℝ) : Set (V 4) :=
  {z | z 0 ∈ Icc l r ∧ rad (sp z) ≤ d}

lemma Bowl.inner (b : Bowl d) (hx : Ev (rad (sp x) ≤ d)) :
    Inner x := ⟨_, b.std, ev_and.mpr ⟨b.edges.mono And.right, hx⟩⟩

lemma Bowl.hall (b : Bowl d) (hx : Ev (x ∈ barrel l r d)) :
    InHall l r x :=
  ⟨b.inner (hx.mono fun h => h.2), Halo.of_mem (hx.mono fun h => h.1)⟩

lemma bowl (hx : Inner x) :
    ∃ d : Hy ℝ, Bowl d ∧ Ev (rad (sp x) ≤ d) := by
  obtain ⟨d, sd, j⟩ := hx
  refine ⟨_, ⟨sd.map (max 0.12), ?_⟩, j.mono fun h => h.2.trans (le_max_right ..)⟩
  exact j.mono fun h => ⟨le_max_left .., max_lt (by norm_num [Rcpu]) h.1⟩

end

section
variable [Clock] [Drum] [Green] [Act1]
variable (o : Showing n l r)
include o

lemma barrel_congr (b : Bowl d) (hf : Src l r f) (hg : Src l r g)
    (h : ∀ x : Hy (V 4), Ev (x ∈ barrel l r d) → Ev (f x = g x)) :
    ∀ x : Hy (V 4), Ev (x ∈ barrel l r d) → Ev (w n l f x = w n l g x) :=
  eq_w o (src_w o hf) hg b.std b.edges (fun _ hx => by
    filter_upwards [linWave_w o hf (b.hall hx), h _ hx] with _ v j
    exact v.trans j)

variable [ClockOK] (hs : Ev (s ∈ Icc l r)) (hf : Src l r f)
  (van : ∀ y : Hy (V 4), InHall l r y → Ev (y 0 ≤ s) → Ev (f y = 0))
include hs hf van

lemma w_vanish (hx : InHall l r x) (le : Ev (x 0 ≤ s)) :
    Ev (w n l f x = 0) := by
  rcases ev_or.mp (.of_forall (le_total (x 0) l)) with left | after
  · exact src_zero (src_w o hf) hx left
  obtain ⟨d, b, in_d⟩ := bowl hx.inner
  have j := Halo.of_mem hs
  have eq := barrel_congr
    (o.narrow o.halo_left j (hs.mono fun h => h.1)) b
    (hf.narrow o.halo_left j) Src.zero
    (fun _ hy => van _ ((b.hall hy).trans o.halo_left j) (hy.mono fun h => h.1.2))
    x (ev_and.mpr ⟨ev_and.mpr ⟨after, le⟩, in_d⟩)
  simpa only [map_zero, Pi.zero_apply] using eq

lemma w_shrink (hx : InHall s r x) (le : Ev (x 0 ≤ r)) :
    Ev (w n l f x = w n s f x) := by
  have j := Halo.of_mem hs
  have shrink {u : Hy CFld} (v : Src l r u)
      (zero : ∀ y : Hy (V 4), InHall l r y → Ev (y 0 ≤ s) → Ev (u y = 0)) :
      Src s r u :=
    fun _ hy => let h := hy.trans j o.halo_right
                ev_and.mpr ⟨src_cd v h, ev_imp.mpr (zero _ h)⟩
  have F := shrink hf van
  have U := shrink (src_w o hf) (fun _ => w_vanish o hs hf van)
  have o' := o.narrow j o.halo_right (hs.mono fun h => h.2)
  rcases ev_or.mp (.of_forall (le_total (x 0) s)) with left | after
  · filter_upwards [src_zero U hx left, src_zero (src_w o' F) hx left] with _ v u
    exact v.trans u.symm
  obtain ⟨_, b, in_d⟩ := bowl hx.inner
  exact eq_w o' U F b.std b.edges
    (fun _ hy => linWave_w o hf ((b.hall hy).trans j o.halo_right))
    x (ev_and.mpr ⟨ev_and.mpr ⟨after, le⟩, in_d⟩)

end

/-! ## Cost, with or without time weights -/

def BoundedHall (l r p : Hy ℝ) (f : Hy CFld) :=
  ∃ d : Hy ℝ, Std YY d ∧ Cost l r p d f

structure Source (l r d : Hy ℝ) (f : Hy CFld) : Prop where
  src : Src l r f
  cost : Cost l r 1 d f

lemma Source.mono [Fact Scale.Ok] (h : Source l r d f) (le : Ev (a ≤ d)) :
    Source l r a f := ⟨h.src, fun _ hx => (h.cost hx).mono_cost le⟩

protected lemma Source.minus [Fact Scale.Ok] (h : Source l r d f) (j : Source l r d g) :
    Source l r d (f-g) := ⟨h.src.sub j.src, fun _ hx => (h.cost hx).sub (j.cost hx)⟩

lemma Source.zero [Fact Scale.Ok] : Source l r d 0 :=
  ⟨Src.zero, fun _ _ => Typed.zero⟩

section
variable [Clock] [Green] [Volume] [Act2]

lemma toWeighted (h : Cost l r p d f) (ok : Scale.Ok) :
    Weighted l r d f := by
  intro x hx
  have v : factor l (x 0) ≲[sub] factor l l :=
    factor_bound ((halo_time hx.halo).mono And.left)
  simp only [factor, sub_self, mul_zero, Real.exp_zero] at v
  have := ok.fact
  ugrow [v, (h hx).val]

lemma Amount.typed (c : Amount l (x 0) a) (h : BoundedHall l r p f)
    (hp : Ev (0 ≤ p)) (sd : Std YY d)
    (v : Weighted l r d f) (ok : Scale.Ok) (hx : InHall l r x) :
    Typed p (d-a) f x := by
  obtain ⟨_, se, h⟩ := h
  have := ok.fact
  exact typed_sharpen se (sd.map₂ c.std (· - ·)) hp
    (fun _ m => h (hall_mic hx m))
    (fun _ m => (c.mic m.time).value ok v (hall_mic hx m))

/-- Upper bound on the time-weight loss throughout a window. -/
structure Overhead (l r a : Hy ℝ) : Prop where
  std : Std YY a
  bound : hh ^ a ≲[sub] factor l r

lemma overhead (o : Showing n l r) :
    ∃ a : Hy ℝ, Overhead l r a := by
  obtain ⟨_, c⟩ := amount o.ok o.right
  exact ⟨_, c.std, c.same.2⟩

lemma Overhead.value (c : Overhead l r a)
    (v : Weighted l r d f) (ok : Scale.Ok) (hx : InHall l r x) :
    ‖f x‖ ≲[sub] hh ^ (d-a) := by
  have z := c.bound.trans (factor_bound ((halo_time hx.halo).mono And.right))
  unfold factor at z
  ugrow [v hx, z, ok.pos]

lemma Overhead.cost (c : Overhead l r a) (h : BoundedHall l r p f)
    (hp : Ev (0 ≤ p)) (sd : Std YY d) (v : Weighted l r d f) (ok : Scale.Ok) :
    Cost l r p (d-a) f := by
  obtain ⟨_, se, h⟩ := h
  have := ok.fact
  exact fun _ hx => typed_sharpen se (sd.map₂ c.std (· - ·)) hp
    (fun _ m => h (hall_mic hx m)) (fun _ m => c.value v ok (hall_mic hx m))

lemma weight (o : Showing n l r) (sd : Std YY d) (h : Source l r d f)
    (sa : Std YY a) (v : Weighted l r a f) :
    Weighted l r (a-10) (w n l f) :=
  weighted_w o h.src h.cost (.const _) (.of_forall (by norm_num)) sd sa v

variable [Latency] [Gait] [Graphite] [Act3]

lemma Source.solve_cost (h : Source l r d f) (o : Showing n l r)
    (c : Overhead l r a) (sd : Std YY d) :
    Cost l r 1 (d-10-a) (w n l f) :=
  c.cost (cost_w o h.src h.cost (.const _) (.of_forall (by norm_num)) sd)
    (.of_forall zero_le_one) (sd.map (· - 10))
    (weight o sd h sd (toWeighted h.cost o.ok)) o.ok

lemma Source.solve [Drum] [Act1] (h : Source l r d f)
    (o : Showing n l r) (c : Overhead l r a) (sd : Std YY d) :
    Source l r (d-10-a) (w n l f) :=
  ⟨src_w o h.src, h.solve_cost o c sd⟩

end

/-! ## Linear differential operator -/

omit [Scale] in
lemma front_zero {l : ℝ} {x : V 4} {f : CFld}
    (c : ContDiffAt ℝ ∞ f x) (h : ∀ᶠ y in 𝓝 x, y 0 ≤ l → f y = 0)
    (le : x 0 ≤ l) : j2 f x = 0 := by
  by_contra bad
  have c' := (j2_cd (m := ∞) c le_rfl).continuousAt.eventually_ne bad
  have hx : x ∈ closure (Function.eval 0 ⁻¹' Iio l) := by
    rw [← (isOpenMap_eval _).preimage_closure_eq_closure_preimage (continuous_apply _),
        closure_Iio]
    exact le
  obtain ⟨y, lt, ne, germ⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually
    (c'.and h.eventually_nhds)).exists
  have e : f =ᶠ[𝓝 y] 0 := by
    have : ∀ᶠ z in 𝓝 y, z 0 < l :=
      (continuous_apply 0).continuousAt.eventually (gt_mem_nhds lt)
    filter_upwards [germ, this] with _ hz lt
    exact hz lt.le
  apply ne
  rw [j2_congr e]
  have z : ContDiffAt ℝ 2 (0 : CFld) y := contDiffAt_const
  simpa only [sub_self, Pi.zero_apply] using (j2_sub_germ z z).eq_of_nhds

def complexLC : LC SymIx ℝ →L[ℝ] LC SymIx ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := LC.toComplex
    map_add' := by
      intro x y
      refine Prod.ext rfl (Prod.ext (funext fun i => ?_) ?_) <;>
        exact Matrix.ext fun _ _ => Complex.ofReal_add _ _
    map_smul' := by
      intro x y
      refine Prod.ext rfl (Prod.ext (funext fun i => ?_) ?_) <;>
        exact Matrix.ext fun _ _ => Complex.ofReal_mul _ _
  }

def slateB : LC SymIx ℝ →L[ℝ] Jet2 (Ten ℂ) →L[ℝ] Ten ℂ :=
  (LC.residL SymIx ℂ).comp complexLC

section
omit [Scale]
variable {u v : CFld} {z : V 4}

lemma slate_cd {c : Coeff} (hc : ContDiffAt ℝ ∞ c z) (hu : ContDiffAt ℝ ∞ u z) :
    ContDiffAt ℝ ∞ (slate c u) z :=
  (slateB.contDiff.contDiffAt.comp z hc).clm_apply (j2_cd hu le_rfl)

lemma slate_sub (c : Coeff)
    (hu : ContDiffAt ℝ ∞ u z) (hv : ContDiffAt ℝ ∞ v z) :
    slate c (u-v) z = slate c u z - slate c v z := by
  unfold slate
  rw [(j2_sub_germ (hu.of_le (by decide)) (hv.of_le (by decide))).eq_of_nhds]
  exact map_sub (slateB (c z)) _ _

lemma slate_congr (c : Coeff) (e : u =ᶠ[𝓝 z] v) : slate c u z = slate c v z := by
  rw [slate, slate, j2_congr e]

lemma sub_slate (c c' : Coeff) (u : CFld) :
    slate (c-c') u = slate c u - slate c' u := by
  funext z
  change slateB (c z - c' z) _ = _
  rw [map_sub]
  rfl

end

variable {c : Hy Coeff}

lemma src_slate [Fact Scale.Ok]
    (hc : ∀ x : Hy (V 4), InHall l r x → Ev (ContDiffAt ℝ ∞ c x))
    (h : Src l r f) : Src l r (slate c f) := by
  intro x hx
  have v : Ev (∀ᶠ y in 𝓝 x, y 0 ≤ l → f y = 0) :=
    Mic.eventually (p := 0) (fun _ m => (h (hall_mic hx m)).mono And.right)
  filter_upwards [hc x hx, src_cd h hx, v] with _ hc hf van
  refine ⟨slate_cd hc hf, fun le => ?_⟩
  rw [slate, front_zero hf van le]
  exact map_zero (slateB (c x))

lemma typed_slate [Fact Scale.Ok] (hc : Typed b0 a c x) (hf : Typed 1 d f x) :
    Typed 1 (d+a-2) (slate c f) x :=
  ((hc.mono (by upar) (.of_forall le_rfl)).bilinear slateB
    (hf.j2 (.of_forall zero_le_one))).mono_cost
    (.of_forall (by intro; rw [mul_one, add_comm d, add_sub_assoc]))

section
variable [Clock] [Drum] [ClockOK] [DrumOK] [CbLow]

lemma typed_lin (hn : ValidN n) (hx : InCh x) (hf : Typed 1 d f x) :
    Typed 1 (d-2) (linWave n f) x := by
  have := hx.ok.fact
  simpa only [add_zero, linWave] using! typed_slate (hn.ch_lc.2 hh x hx) hf

lemma window_lin (hn : ValidN n) (hf : WindowCh t d f) :
    WindowCh t (d-2) (linWave n f) := by
  intro x hx nt
  obtain ⟨j,u⟩ := hf x hx nt
  exact ⟨typed_lin hn hx j,
    (hn.ch_lc.1.and u).mono fun v => slate_cd v.1.contDiffAt v.2⟩

lemma wave_lin (hn : ValidN n) (hf : WaveWindow t f) :
    WaveWindow t (linWave n f) := by
  obtain ⟨_, sd, hf⟩ := hf
  exact ⟨_, sd.map (· - 2), window_lin hn hf⟩

lemma Source.lin (h : Source l r d f) (o : Showing n l r) :
    Source l r (d-2) (linWave n f) := by
  have := o.ok.fact
  exact ⟨src_slate (fun _ _ => o.valid.ch_lc.1.mono fun v => v.contDiffAt) h.src,
    fun _ hx => typed_lin o.valid (o.inCh hx) (h.cost hx)⟩

end

/-! ## Path regularity -/

section
variable [Clock] [Drum] [Green]

def delta : Hy (Fld → CFld → CFld) := fun n => slate (lc n - lc 0)

def picard : Hy (ℝ → Fld → CFld → CFld → CFld) :=
  fun l n f u => w 0 l (f - delta n u)

variable [ClockOK] [DrumOK] [CbLow]

omit [Green] in
lemma typed_delta (hn : ValidN n) (hx : InCh x) (j : Typed 1 d f x) :
    Typed 1 (d+20) (delta n f) x := by
  have := hx.ok.fact
  apply (typed_slate ((hn.atZ hx).lc_sub_typed (ValidN.zero.atZ hx)) j).mono_cost
  have b : Ev (22 ≤ nCost) := by upar
  exact b.mono fun h => by linarith only [h]

omit [Green] in
lemma Source.delta_op (h : Source l r d f) (o : Showing n l r) :
    Source l r (d+20) (delta n f) := by
  have := o.ok.fact
  exact ⟨src_slate (fun _ _ => ((o.valid.ch_lc.sub ValidN.zero.ch_lc).1).mono
    fun v => v.contDiffAt) h.src,
    fun _ hx => typed_delta o.valid (o.inCh hx) (h.cost hx)⟩

omit [Green] [Drum] [DrumOK] [ClockOK] [CbLow] in
lemma base_show (o : Showing n l r) : Showing 0 l r :=
  ⟨.zero, o.left, o.right, o.le⟩

variable [Volume] [Act1] [Act2]
variable {e : Hy ℝ}

lemma improve (o : Showing n l r)
    (sd : Std YY d)
    (hf : Source l r d f) (hw : Source l r d (w n l f)) (hg : Source l r d g)
    (se : Std YY e) (err : Weighted l r e (w n l f - g)) :
    Weighted l r (e+10) (w n l f - picard l n f g) := by
  have := o.ok.fact
  let residual : Hy CFld := f - delta n g - linWave 0 (w n l f)
  have src : Source l r (d-2) residual :=
    ((hf.minus ((hg.delta_op o).mono (.of_forall (by intro; linarith))))
      |>.mono (.of_forall (by intro; linarith))).minus (hw.lin (base_show o))
  have low : Weighted l r (e+20) residual := by
    intro x hx
    have eq : Ev (residual x = delta n (w n l f - g) x) := by
      filter_upwards [linWave_w o hf.src hx, src_cd hw.src hx, src_cd hg.src hx]
        with _ solve cw cg
      rw [delta, slate_sub _ cw cg, sub_slate, Pi.sub_apply]
      unfold residual
      rw [Pi.sub_apply, Pi.sub_apply, ← solve]
      unfold delta linWave
      abel
    obtain ⟨_, c⟩ := amount o.ok (o.near hx.halo)
    have v := (typed_delta o.valid (o.inCh hx) (c.typed ⟨_,sd,(hw.minus hg).cost⟩
      (.of_forall zero_le_one) se err o.ok hx)).val
    have norm := eq.mono (congrArg norm)
    change factor l (x 0) * ‖residual x‖ ≲[sub] _
    ugrow [norm, v, c.same, o.ok.pos]
  have gain := weight (base_show o) (sd.map (· - 2)) src (se.map (· + 20)) low
  intro x hx
  have eq : Ev (‖(w n l f - picard l n f g) x‖ = ‖w 0 l residual x‖) := by
    filter_upwards [w_linWave (base_show o) hw.src hx] with _ h
    unfold residual
    rw [picard, map_sub (w 0 l) (f - _), Pi.sub_apply, Pi.sub_apply, h, norm_sub_rev]
  have add : ∀ z : ℝ, z+20-10=z+10 := by intro; ring
  simp only [add] at gain
  ugrow [gain hx, eq]

end

def Flowing (l r d : Hy ℝ) (F : Hy (ℝ → CFld)) : Prop :=
  Std YY d ∧
  (∀ t : Hy ℝ, Lim t → Source l r d (F t)) ∧
  (∀ x : Hy (V 4), InHall l r x → Regular (fun t => F t x))

namespace Flowing

variable {F J : Hy (ℝ → CFld)} {N : Hy (ℝ → Fld)}

lemma lease (h : Flowing l r d F) (hx : InHall l r x) :
    PathLease 1 d F x :=
  ⟨.const _, h.1, .of_forall zero_le_one,
    fun _ m _ ht => (h.2.1 _ ht).cost (hall_mic hx m),
    fun _ m => h.2.2 _ (hall_mic hx m)⟩

section
variable [Fact Scale.Ok]

lemma mono (h : Flowing l r d F) (sa : Std YY a) (le : Ev (a ≤ d)) :
    Flowing l r a F :=
  ⟨sa, fun _ ht => (h.2.1 _ ht).mono le, h.2.2⟩

lemma minus (h : Flowing l r d F) (j : Flowing l r d J) :
    Flowing l r d (fun t => F t - J t) :=
  ⟨h.1, fun _ ht => (h.2.1 _ ht).minus (j.2.1 _ ht),
    fun _ hx => (h.2.2 _ hx).sub (j.2.2 _ hx)⟩

lemma zero (sd : Std YY d) : Flowing l r d (fun _ => 0) :=
  ⟨sd, fun _ _ => .zero, fun _ _ => .zero⟩

lemma test (h : Flowing l r d F) {q : Hy FDTest} (hq : FDTest.OK q) :
    Source l r (d+q.cost) (q.onPath F) := by
  refine ⟨?_, fun _ hx => (h.lease hx).test hq⟩
  intro x hx
  let prop : Hy (CFld → Prop) :=
    fun u => ContDiffAt ℝ ∞ u x ∧ (x 0 ≤ l → u x = 0)
  have grid := hq.grid (p := fun t => prop (F t)) (fun _ ht => (h.2.1 _ ht).src hx)
  exact grid.mono fun j =>
    q.property (p := prop) (fun _ _ v w => ⟨v.1.sub w.1,
      fun e => sub_eq_zero.mpr ((v.2 e).trans (w.2 e).symm)⟩) j

end

variable [Clock] [Drum]

def FlowBackground (l r : Hy ℝ) (N : Hy (ℝ → Fld)) : Prop :=
  (∀ t : Hy ℝ, Lim t → Showing (N t) l r) ∧
  (∀ x : Hy (V 4), InHall l r x → Regular (fun t => lc (N t) x))

lemma base (j : FlowBackground l r N) : Showing 0 l r :=
  base_show (j.1 0 (by unfold Lim; ugrow []))

lemma shift [ClockOK] [DrumOK] [CbLow] (h : Flowing l r d F) (j : FlowBackground l r N) :
    Flowing l r d (fun t => delta (N t) (F t)) := by
  have := (base j).ok.fact
  refine ⟨h.1, fun _ ht => ((h.2.1 _ ht).delta_op (j.1 _ ht)).mono
    (.of_forall (by intro; linarith)), fun x hx => ?_⟩
  have z : Regular (fun _ => lc 0 x) :=
    ⟨0,.const _, .const (ValidN.zero.ch_lc.2 hh x ((base j).inCh hx)).val⟩
  exact ((j.2 x hx).sub z).bilinear slateB (h.lease hx).j2

variable [Green] [Volume] [Act1] [Act2]
variable [Latency] [Gait] [Graphite] [Act3]

lemma fixed (h : Flowing l r d F) (o : Showing n l r) (c : Overhead l r a) :
    Flowing l r (d-10-a) (fun t => w n l (F t)) := by
  have := o.ok.fact
  have s := h.1.map₂ c.std (fun d a => d-10-a)
  refine ⟨s, fun _ ht => (h.2.1 _ ht).solve o c h.1, fun x hx => ⟨_,s,.of_test ?_⟩⟩
  intro q hq
  have v := ((h.test hq).solve_cost o c (h.1.map₂ hq.cost (· + ·)) hx).val
  simp only [sub_add_eq_add_sub]
  exact Budget.Bound.trans (.of_ev_eq (.of_forall (by
    intro; rw [← q.map (w n l) F, FDTest.apply]))) v

end Flowing

def Approximable [Volume] (l r : Hy ℝ) (W : Hy (ℝ → CFld)) (e : Hy ℝ) : Prop :=
  ∃ (G : Hy (ℝ → CFld)) (q : Hy ℝ), Flowing l r q G ∧
    ∀ t : Hy ℝ, Lim t → Weighted l r e (W t - G t)

lemma approx_local [Volume] {W : Hy (ℝ → CFld)} :
    Local YY (Approximable l r W) := by
  unfold Approximable Flowing
  show_local
  local_fields
  show_local

lemma regularly [Volume] [Green] [Clock] [Act2] {W : Hy (ℝ → CFld)}
    (ok : Scale.Ok) (c : Overhead l r a) (sd : Std YY d)
    (cost : ∀ t : Hy ℝ, Lim t → Cost l r 1 d (W t))
    (lift : ∀ e : Hy ℝ, Std YY e → Approximable l r W e → Approximable l r W (e+10))
    (hx : InHall l r x) :
    Regular (fun t => W t x) := by
  have := ok.fact
  refine Regular.of_approx sd (fun _ ht => (cost _ ht hx).val) ?_
  intro e se
  obtain ⟨n,sn,lt⟩ := far_nat (a := e+a-d) (by show_std [se,c.std,sd])
    (.const 10) (.of_forall (by norm_num))
  have loc : Local YY (fun n : Hy ℕ => Approximable l r W (d+n*10)) := by
    show_local [approx_local (l := l) (r := r) (W := W)]
  have apx : Approximable l r W (d+n*10) := by
    refine loc.induction ?_ ?_ n sn
    · simp only [Nat.cast_zero, zero_mul, add_zero]
      exact ⟨_,_,Flowing.zero sd, fun t ht => by
        simpa only [sub_zero] using toWeighted (cost t ht) ok⟩
    · intro k sk j
      simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc]
      exact lift _ (by show_std [sd,sk]) j
  obtain ⟨G,_,h,err⟩ := apx
  refine ⟨fun t => G t x, h.2.2 x hx, fun t ht => ?_⟩
  apply (c.value (err t ht) ok hx).trans
  have le : Ev (e ≤ d+n*10-a) := lt.mono fun h => by linarith only [h]
  exact (ok.rpow_le_rpow (by show_std [sd,sn,c.std]) se).mpr le

section
variable [Clock] [Drum] [Green]
variable [ClockOK] [DrumOK] [CbLow]
variable [Volume] [Act1] [Act2]
variable [Latency] [Gait] [Graphite] [Act3]

open Flowing
variable {F : Hy (ℝ → CFld)} {N : Hy (ℝ → Fld)}

/-- For paths of sources and wave coefficients regular in the window,
solution paths are regular there too. -/
lemma Flowing.regular (h : Flowing l r d F) (j : FlowBackground l r N)
    (hx : InHall l r x) : Regular (fun t => w (N t) l (F t) x) := by
  have o := base j
  obtain ⟨a,c⟩ := overhead o
  have := o.ok.fact
  have solve := fun (t : Hy ℝ) (ht : Lim t) =>
    (h.2.1 t ht).solve (j.1 t ht) c h.1
  have sw := h.1.map₂ c.std (fun d a => d-10-a)
  refine regularly o.ok c sw (fun t ht => (solve t ht).cost) ?_ hx
  rintro e se ⟨_,_,g,err⟩
  have s := sw.map₂ (h.1.map₂ g.1 min) min
  have g' := g.mono s (.of_forall ((min_le_right ..).trans (min_le_right ..)))
  have h' := h.mono s (.of_forall ((min_le_right ..).trans (min_le_left ..)))
  refine ⟨_,_,(h'.minus (g'.shift j)).fixed o c, fun t ht => ?_⟩
  exact improve (j.1 t ht) s (h'.2.1 t ht)
    ((solve t ht).mono (.of_forall (min_le_left ..))) (g'.2.1 t ht) se (err t ht)

end

/-! ## Canonical windows -/

def fade (l : ℝ) (x : V 4) := Real.smoothTransition (x 0 - (l+4))

def cut (l : ℝ) : CFld →ₗ[ℂ] CFld where
  toFun f := fun x => fade l x • f x
  map_add' _ _ := funext fun _ => smul_add _ _ _
  map_smul' c f := funext fun x => smul_comm (fade l x) c (f x)

section
omit [Scale]

lemma fade_cd (l : ℝ) : ContDiff ℝ ∞ (fade l) :=
  Real.smoothTransition.contDiff.comp ((by fun_prop : ContDiff ℝ ∞ (fun x : V 4 => x 0)).sub contDiff_const)

lemma cut_star (l : ℝ) (u : CFld) :
    star (cut l u) = cut l (star u) := by
  funext x
  change star (fade l x • u x) = _
  rw [star_smul, star_trivial]
  rfl

lemma cut_vanish {l : ℝ} {x : V 4} (u : CFld) (le : x 0 ≤ l+4) :
    cut l u x = 0 := by
  change fade l x • u x = 0
  rw [fade, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr le), zero_smul]

lemma cut_eq (le : Ev (l+5 ≤ x 0)) : Ev (cut l f x = f x) := by
  filter_upwards [le] with _ le
  change fade l x • f x = _
  rw [fade, Real.smoothTransition.one_of_one_le (by linarith only [le]), one_smul]

end

section
variable [Fact Scale.Ok]

private lemma soft (z : Hy ℝ) : Typed 0 0 Real.smoothTransition z := by
  rcases ev_or.mp (.of_forall (lt_or_ge z 0)) with lo | lo
  · exact Typed.zero.congr (lo.mono fun h => (gt_mem_nhds h).mono fun _ j =>
      Real.smoothTransition.zero_of_nonpos j.le)
  rcases ev_or.mp (.of_forall (lt_or_ge 1 z)) with hi | hi
  · refine (Typed.const (c := 1) (by simp only [norm_one, Real.rpow_zero]; exact .rfl)).congr ?_
    exact hi.mono fun h => (lt_mem_nhds h).mono fun _ j =>
      Real.smoothTransition.one_of_one_le j.le
  have hz : Ev (z ∈ Icc 0 1) := ev_and.mpr ⟨lo,hi⟩
  exact (Warm.of_compact (.const _) (.of_forall (fun h => isCompact_Icc h)) hz).typed (.const _)
    (.of_forall fun _ _ => Real.smoothTransition.contDiff.contDiffAt)

lemma fade_zero : Typed 0 0 (fade l) x := by
  unfold fade
  refine Typed.comp_centered (soft _) ?_
  simp only [sub_sub_sub_cancel_right]
  exact Typed.id_sub.apply 0

lemma fade_typed (hp : Ev (0 ≤ p)) : Typed p 0 (fade l) x :=
  fade_zero.mono hp (.of_forall le_rfl)

lemma cut_typed (j : Typed 1 d f x) : Typed 1 d (cut l f) x := by
  simpa only [zero_add] using! (fade_typed (l := l) (.of_forall zero_le_one)).smul j

lemma cut_reg {F : Hy (ℝ → CFld)} (reg : Regular (fun t => F t x)) :
    Regular (fun t => cut l (F t) x) := by
  have c : Regular (fun _ => fade l x) :=
    ⟨_,.const 0,.const fade_zero.val⟩
  exact c.smul reg

end

variable [Clock]

lemma cut_window (h : WindowCh t d f) : WindowCh t d (cut l f) := by
  intro x hx nt
  have := hx.ok.fact
  obtain ⟨j,v⟩ := h x hx nt
  exact ⟨cut_typed j, v.mono fun z => (fade_cd _).contDiffAt.smul z⟩

lemma toSource [ClockOK] (h : WindowCh t d f)
    (o : Showing n l r) (nt : NearTime t l)
    (van : ∀ x : Hy (V 4), InHall l r x → Ev (x 0 ≤ l → f x = 0)) :
    Source l r d f := by
  have j := fun (x : Hy (V 4)) (hx : InHall l r x) =>
    h x (o.inCh hx) (nt.trans (o.near hx.halo))
  exact ⟨fun _ hx => ev_and.mpr ⟨(j _ hx).2,van _ hx⟩, fun _ hx => (j _ hx).1⟩

lemma cut_source [ClockOK] (h : WindowCh t d f) (o : Showing n l r)
    (nt : NearTime t l) : Source l r d (cut l f) :=
  toSource (cut_window h) o nt (fun _ _ =>
    .of_forall fun le => cut_vanish _ (le.trans (by linarith)))

variable [ClockOK]

lemma clock_log (h : Alive t) :
    Ev (L ≤ -2 * Real.log (hc t) ∧ -Real.log (hc t) ≤ 2*L) := by
  have diff : hh * hh ≺[Budget.level YY] hh := by
    ugrow [h.ok.huge.one_strict_level, h.ok.pos]
  have sandwich : Ev (hh*hh ≤ hc t ∧ hc t * hc t ≤ hh) := by
    ugrow [diff,h.same,hc_pos t,h.ok.pos]
  filter_upwards [h.ok.pos, hc_pos t, sandwich] with _ hp tp b
  have g := Real.log_le_log (mul_pos hp hp) b.1
  have g' := Real.log_le_log (mul_pos tp tp) b.2
  rw [Real.log_mul hp.ne' hp.ne'] at g
  rw [Real.log_mul tp.ne' tp.ne'] at g'
  rw [L, Real.log_inv]
  constructor <;> linarith only [g,g']

variable [Latency]

def start : Hy (ℝ → ℝ) :=
  fun t => t - (wait+4) * (-2 * Real.log (hc t))

variable [Green] [Gait] [Graphite] [Act3]

lemma start_far (h : Alive t) :
    Ev (start t + (wait+4)*L ≤ t) := by
  filter_upwards [wait_ge, clock_log h] with _ pos log
  exact (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left log.1 (by linarith only [pos]))).trans_eq
    (sub_add_cancel ..)

omit [Clock] [ClockOK] [Latency] [Green] [Gait] [Graphite] [Act3] in
lemma L_big (ok : Scale.Ok) : Ev (20 ≤ L) := by
  ugrow [ok.one_strict_L, ok.L_pos]

lemma start_margin (h : Alive t) :
    Ev (start t + 10 ≤ t) := by
  filter_upwards [wait_ge, L_big h.ok, start_far h] with _ pos big lt
  apply le_trans _ lt
  gcongr
  nlinarith only [pos,big]

lemma duration (h : Alive t) :
    Ev (0 ≤ t+8-start t ∧ t+8-start t ≤ (4*(wait+4)+1)*L) := by
  filter_upwards [wait_ge, L_big h.ok, start_margin h, clock_log h]
    with _ pos big margin log
  refine ⟨by linarith only [margin], ?_⟩
  rw [start]
  have z := mul_le_mul_of_nonneg_left log.2
    (show 0 ≤ wait+4 from by linarith only [pos])
  linarith only [z,big]

omit [Clock] [ClockOK] [Latency] [Green] [Gait] [Graphite] [Act3] in
lemma near_eight (ok : Scale.Ok) : NearTime t (t+8) :=
  .of_lim ok (by simp only [Lim, add_sub_cancel_left]; ugrow [])

lemma start_near (h : Alive t) : NearTime t (start t) := by
  refine (near_eight h.ok).trans (.symm ?_)
  unfold NearTime
  ugrow [duration h, wait_std.level_bound]

lemma start_show (v : ValidN n) (h : Alive t) :
    Showing n (start t) (t+8) :=
  ⟨v,(start_near h).alive h, (start_near h).symm.trans (near_eight h.ok),
   (duration h).mono fun d => sub_nonneg.mp d.1⟩

lemma start_row (hx : InCh x) :
    Row (start (x 0)) (x 0 + 8) x :=
  ⟨hx,(start_margin hx.alive).mono fun m => by constructor <;> linarith only [m]⟩

lemma start_zone (h : Alive t) (hs : Halo (start t) (t+8) s) : Zone t s := by
  have near := (start_near h).trans ((start_show .zero h).near hs)
  have bound : Ev (0 ≤ max (t-s) 0 ∧ max (t-s) 0 ≤ |s-t| ∧
      0 ≤ max (s-t) 0 ∧ max (s-t) 0 ≤ 9) :=
    (halo_time hs).mono fun j =>
      ⟨le_max_right .., max_le ((le_abs_self _).trans_eq (abs_sub_comm ..)) (abs_nonneg _),
        le_max_right .., max_le (by linarith only [j.2]) (by norm_num)⟩
  unfold NearTime at near
  unfold Zone
  ugrow [bound,near,h.ok.one_strict_L]

variable [Volume] [Act2]

def runtime : Hy ℝ := gain * (4*(wait+4)+1)

omit [ClockOK] [Scale] in
lemma runtime_std : Std YY runtime := by
  unfold runtime
  show_std [gain_std,wait_std]

lemma runtime_cost (h : Alive t) :
    Overhead (start t) (t+8) runtime := by
  have le : Ev (hh ^ runtime ≤ factor (start t) (t+8)) := by
    filter_upwards [gain_ge, h.ok.pos, duration h] with _ g p d
    rw [Real.rpow_def_of_pos p, factor, Real.exp_le_exp, runtime]
    rw [L, Real.log_inv] at d
    linarith only [mul_le_mul_of_nonneg_left d.2 (zero_le_one.trans g)]
  exact ⟨runtime_std, by ugrow [le,h.ok.pos]⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Packet
