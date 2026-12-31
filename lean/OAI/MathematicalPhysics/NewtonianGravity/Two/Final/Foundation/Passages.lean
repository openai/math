module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Trace
public import OAI.MathematicalPhysics.NewtonianGravity.FastCoord
import OAI.MathematicalPhysics.NewtonianGravity.Slice
import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Perm
import OAI.MathematicalPhysics.NewtonianGravity.Triple.Scale.TripleScale
import OAI.MathematicalPhysics.NewtonianGravity.NC.At
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Hamilton
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

/-!
# Passages between epoch cuts

For root placement (§Column) and propagation (§Predict). We prove the
properties in `Predict.Trace`. The main calculation accounting simultaneously
for the time and yaw gauges uses the dilation variation in the Hop
symplectic pullback identity (`gauge`).

Technical lemma `continue_family` extends a continuous family of
passages at one parameter (open set of starting points, e.g. near
all the machine-edge sources at once) to joint parameters nearby,
to get local branches with NC and hence analyticity.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Foundation

open Triple NC Set Filter Symp
open scoped FastNormed FastBox FastCoord Topology ContDiff

variable {d : ℕ} (ep : EpochCut.API d) (dim : d = 2 ∨ d = 3)
  {c k : EpochCut} {x : Loc d} {f : Loc d → PC d} {e : Loc d → Pair}

/-- A family of genuine passages in the neighborhood, with "fee" `e`:
physical time and angle increment (time may be signed, angle a local
lift). See `Predict.Trace` for the yaw convention; it specifies the final state
as a rotation of the meridian endpoint. No requirement on how any angle
of a configuration evolves along the passage. -/
public structure Branch (c k : EpochCut) (f : Loc d → PC d) (e : Loc d → Pair)
    (x : Loc d) : Prop where
  nc : NCAt f x
  fee : NCAt e x
  passes : ∀ᶠ z in 𝓝 x, OnOrbit c k z (z.1, f z) (e z).1 (e z).2

public theorem Branch.here (b : Branch c k f e x) :
    OnOrbit c k x (x.1, f x) (e x).1 (e x).2 :=
  b.passes.self_of_nhds

public theorem Branch.eventually (b : Branch c k f e x) :
    ∀ᶠ z in 𝓝 x, Branch c k f e z := by
  filter_upwards [b.nc.eventually, b.fee.eventually, b.passes.eventually_nhds]
    with _ hf he hp using ⟨hf, he, hp⟩

public theorem Branch.congr {f' : Loc d → PC d} (b : Branch c k f e x) (h : f =ᶠ[𝓝 x] f') :
    Branch c k f' e x :=
  ⟨b.nc.congr h, b.fee, (b.passes.and h).mono fun _ ⟨ho, eq⟩ => eq ▸ ho⟩

/-! ### Continuation -/
-- Keep definitional equality checks from reducing the explicit physical formulas.
attribute [local irreducible] EpochCut.decode Split.change mapR mapPt

private theorem station (hx : c.At x) :
    c.station x = Split.A.ord x.1.mass (c.here x) :=
  (Split.ord_A hx.param.2 _).symm

private theorem nc_mass : NCAt (fun z : Loc d => z.1.mass) x := by
  have ha : NCAt (fun z : Loc d => z.1.2) x := NCAt.id.fst.snd
  apply NCAt.pi
  exact Fin.forall_fin_succ.mpr ⟨ha.fst, Fin.forall_fin_two.mpr
    ⟨ha.snd, (NCAt.one.sub ha.fst).sub ha.snd⟩⟩

private def target (k : EpochCut) (x : Loc d) (z : ℝ × PC d) : RPt d :=
  k.station ((z.1, x.1.2), z.2)

include ep

private theorem aim {y : PC d} (h : k.At (x.1, y)) :
    AimAt ω (fun z : Loc d => z.1.mass) (fun _ => -1 / 2) (fun z => z.1.1) (target k) x y :=
  (ep.slice h).aim (p := x) (AnalyticAt.cAt nc_mass.analyticAt) .const cAt_fst.fst

include dim

public theorem iff_hop {y : Loc d} {t l : ℝ}
    (hx : c.At x) (hy : k.At y) (hp : y.1 = x.1) :
    OnOrbit c k x y t l ↔ Hop x.1.mass (-1 / 2) (c.station x) (k.station y) (t, l) := by
  have h : k.here y ∈ Split.A.dom x.1.mass := hp ▸ (ep.facts hy).dom
  rw [station hx, station hy, hp,
    hop_ord_iff (x := c.here x) hx.param.2 dim (ep.facts hx).dom h (ep.facts hx).H]
  exact ⟨fun h => h.pass, fun h => ⟨hp, hx, hy, h⟩⟩

private theorem hop {y : Loc d} {δ : Pair} (h : OnOrbit c k x y δ.1 δ.2) :
    Hop x.1.mass (-1 / 2) (c.station x) (k.station y) δ :=
  (iff_hop ep dim h.start h.finish h.params).mp h

private theorem reverse {y : Loc d} {t l : ℝ} (h : OnOrbit c k x y t l) :
    OnOrbit k c y x (-t) (-l) := by
  apply (iff_hop ep dim h.finish h.start h.params.symm).mpr
  rw [h.params]
  exact (hop ep dim (δ := (t, l)) h).symm h.start.param.2 dim

private theorem branch (hf : ContinuousAt f x) (he : ContinuousAt e x)
    (h : ∀ᶠ z in 𝓝 x, OnOrbit c k z (z.1, f z) (e z).1 (e z).2) :
    Branch c k f e x := by
  have h₀ := h.self_of_nhds
  have nc : NCAt (fun p : Loc d × PC d => (p.1.1, p.2)) (x, f x) :=
    NCAt.id.fst.fst.pair NCAt.id.snd
  have nc' : NCAt (fun p : Loc d × PC d => k.station (p.1.1, p.2)) (x, f x) :=
    (ep.ncStation h₀.finish).comp (x := (x, f x)) (g := k.station) (f := fun p => (p.1.1, p.2)) nc
  have r := (aim ep (x := x) h₀.finish).ncAt (ep.ncStation h₀.start) hf he
    (h.mono fun _ => hop ep dim) nc_mass (by nc) nc'
  exact ⟨r.1, r.2, h⟩

public theorem Branch.preserves (b : Branch c k f e x) :
    Preserves (std d) (std d) (fderiv ℝ (fun z => f (x.1, z)) x.2) := by
  have i : Tendsto (fun z => (x.1, z)) (𝓝 x.2) (𝓝 x) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (ep.slice b.here.start).slice.preserves (e := fun z => e (x.1, z))
    (y := fun z => f (x.1, z)) (b.nc.continuousAt.tendsto.comp i)
    (ep.slice b.here.finish).slice (b.fee.continuousAt.tendsto.comp i)
    ((i.eventually b.passes).mono fun _ => hop ep dim)

/-- Seed-based simultaneous continuation; covers all points where
the seed already gives a solution and is continuous. -/
public theorem continue_family (c k : EpochCut) (s : Loc d → PC d × Pair) :
    ∃ (f : Loc d → PC d) (e : Loc d → Pair), ∀ x, ContinuousAt s x →
      OnOrbit c k x (x.1, (s x).1) (s x).2.1 (s x).2.2 →
      f x = (s x).1 ∧ e x = (s x).2 ∧ Branch c k f e x := by
  let a (x : Loc d) := Hop.solve x.1.mass (-1 / 2) x.1.1 (c.station x) (target k x) (s x)
  refine ⟨fun x => (a x).1, fun x => (a x).2, fun x hs h => ?_⟩
  have ho : ∀ᶠ z in 𝓝 x, c.At z := (ep.open_at c).eventually_mem h.start
  obtain ⟨eq, hc, hp⟩ := (aim ep (x := x) h.finish).solve hs
    (AnalyticAt.cAt (ep.ncStation h.start).analyticAt)
    (ho.mono fun z hz => ⟨(ep.slice hz).slice.good, (ep.slice hz).slice.regJ_eq⟩)
    (hop ep dim h)
  change a x = s x at eq
  have ca : ContinuousAt a x := hc.continuousAt
  refine ⟨congrArg Prod.fst eq, congrArg Prod.snd eq, branch ep dim ca.fst ca.snd ?_⟩
  have hk := (continuousAt_fst.prodMk_nhds ca.fst).eventually
    ((ep.open_at k).eventually_mem (show k.At (x.1, (a x).1) from eq.symm ▸ h.finish))
  filter_upwards [ho, hk, hp] with z hz hy hpz using (iff_hop ep dim hz hy rfl).mpr hpz

private theorem branch_exists {y : PC d} {δ : Pair}
    (h : OnOrbit c k x (x.1, y) δ.1 δ.2) :
    ∃ f e, f x = y ∧ e x = δ ∧ Branch c k f e x := by
  obtain ⟨f, e, b⟩ := continue_family ep dim c k (fun _ => (y, δ))
  exact ⟨f, e, b _ continuousAt_const h⟩

private theorem Branch.unique {ι : Type} {l : Filter ι} (b : Branch c k f e x)
    {X : ι → Loc d} {Y : ι → PC d} {δ : ι → Pair}
    (hx : Tendsto X l (𝓝 x))
    (hy : Tendsto Y l (𝓝 (f x)))
    (he : Tendsto δ l (𝓝 (e x)))
    (h : ∀ᶠ i in l, OnOrbit c k (X i) ((X i).1, Y i) (δ i).1 (δ i).2) :
    ∀ᶠ i in l, f (X i) = Y i ∧ e (X i) = δ i := by
  have zero : Tendsto (fun i => e (X i) - δ i) l (𝓝 0) :=
    sub_self (e x) ▸ (b.fee.continuousAt.tendsto.comp hx).sub he
  have u := (aim ep (x := x) b.here.finish).unique (x := fun i => c.station (X i))
    hx (b.nc.continuousAt.tendsto.comp hx) hy (e := e ∘ X) zero
    ((hx.eventually b.passes).mono fun _ => hop ep dim)
    (h.mono fun _ => hop ep dim)
  exact u.1.and u.2

private theorem Branch.inverse_left {g : Loc d → PC d} {δ : Loc d → Pair}
    (b : Branch c k f e x) (h : Branch k c g δ (x.1, f x))
    (hg : g (x.1, f x) = x.2) (hδ : δ (x.1, f x) = -e x) :
    ∀ᶠ z in 𝓝 x, g (z.1, f z) = z.2 := by
  have u := h.unique ep dim (continuousAt_fst.prodMk_nhds b.nc.continuousAt)
    (Y := Prod.snd) (δ := fun z => -e z) (by rw [hg]; exact continuousAt_snd)
    (by rw [hδ]; exact b.fee.continuousAt.neg)
    (b.passes.mono fun _ => reverse ep dim)
  exact u.mono fun _ => And.left

private theorem Branch.inverse (b : Branch c k f e x) :
    ∃ g, NCAt g (x.1, f x) ∧
      (∀ᶠ z in 𝓝 x, g (z.1, f z) = z.2) ∧
      (∀ᶠ z in 𝓝 (x.1, f x), f (z.1, g z) = z.2) := by
  obtain ⟨g, δ, hg, hδ, h⟩ := branch_exists ep dim (x := (x.1, f x)) (y := x.2)
    (δ := -e x) (reverse ep dim b.here)
  refine ⟨g, h.nc, b.inverse_left ep dim h hg hδ, h.inverse_left ep dim (e := δ)
    (δ := e) ?_ ?_ ?_⟩
  · rw [hg]; exact b
  · rw [hg]
  · rw [hg, hδ, neg_neg]

public theorem Branch.inv_nc {r : Param → Equiv.Perm (PC d)}
    (b : Branch c k (fun z => r z.1 z.2) e x) :
    NCAt (fun z : Loc d => (r z.1).symm z.2) (x.1, r x.1 x.2) := by
  obtain ⟨_, n, _, h⟩ := b.inverse ep dim
  exact n.congr (h.mono fun z => (r z.1).eq_symm_apply.mpr)

open Metric in
omit ep dim in
private theorem perm_family {E : Type} [FastBox E] {f g : Param × E → E} {x : Param × E}
    (hc : ContinuousAt f x) (h : ∀ᶠ z in 𝓝 x, g (z.1, f z) = z.2) :
    ∃ r : Param → Equiv.Perm E, f =ᶠ[𝓝 x] fun z => r z.1 z.2 := by
  let S (p : Param) := {y | g (p, f (p, y)) = y ∧ y ∈ ball x.2 1 ∧ f (p, y) ∈ ball (f x) 1}
  have ex (p : Param) : ∃ r : Equiv.Perm E, EqOn r (fun y => f (p, y)) (S p) :=
    Renewal.exists_equiv_eqOn (isBounded_ball.subset fun _ hy => hy.2.1)
      (LeftInvOn.injOn (show LeftInvOn (fun y => g (p, y)) _ (S p) from fun _ hy => hy.1))
      (isBounded_ball.subset <| image_subset_iff.mpr fun _ hy => hy.2.2)
  choose r hr using ex
  refine ⟨r, ?_⟩
  filter_upwards [h, continuousAt_snd (ball_mem_nhds x.2 one_pos),
    hc (ball_mem_nhds (f x) one_pos)]
    with z hz small small' using (hr z.1 (show z.2 ∈ S z.1 from ⟨hz, small, small'⟩)).symm

/-! ### Clock and yaw gauge

Use a family with parameters `a : E`, at fixed masses and energy -1 / 2.
Apply similarity by a new first parameter σ. In space-time pullback,
pair the dilation variation with an ordinary variation. At each cut
this reads as minus the homogeneous primitive. Energy varies by +1
in the dilation direction, so we read off the total differential of
the physical elapsed time.

Compare "Varying the energy" (§Column), "Lifting the charts" (§Predict).
Here, because of the choice of cuts (apocenter) and primitive
(minus the contraction of the symplectic form with the generator of
dilation), we can do the calculation without any time shifts: on each
meridian cut the primitive already has a simple expression in reduced
coordinates, even when testing on spin variations. We get
`dt = G*β - F*β + j dL`
(`gauge_aux`) for the elapsed time `t`, yaw increment `L` and endpoint maps
`F, G`. Thus `K := t - j L` furnishes the desired scalar lift, and
physical time and yaw are recovered by exactly the rules of scalar lifts.
-/

section Gauge

variable {E : Type} [FastBox E] {a : E}
omit ep dim

private def energy (p : ℝ × E) := (-1 / 2 : ℝ) / p.1 ^ 2
private def time (t : E → ℝ) (p : ℝ × E) := p.1 ^ 3 * t p.2
private def spin (j : E → ℝ) (p : ℝ × E) := p.1 * j p.2

private theorem time_wedge {t : E → ℝ} (ht : DifferentiableAt ℝ t a) (u : E) :
    wedge1 (fderiv ℝ (time t) (1, a)) (fderiv ℝ energy (1, a)) (1, 0) (0, u)
      = -fderiv ℝ t a u := by
  rw [wedge1_apply]
  unfold time energy
  fd [ht]
  · vector
  all_goals exact pow_ne_zero _ one_ne_zero

private theorem yaw_wedge {j l : E → ℝ}
    (hj : DifferentiableAt ℝ j a) (hl : DifferentiableAt ℝ l a) (u : E) :
    wedge1 (fderiv ℝ (fun p : ℝ × E => l p.2) (1, a)) (fderiv ℝ (spin j) (1, a)) (1, 0) (0, u)
      = -(j a * fderiv ℝ l a u) := by
  rw [wedge1_apply]
  unfold spin
  fd [hj, hl]
  vector

private def dil {F : Type} [FastBox F] (z : E → F × F) (p : ℝ × E) :=
  (p.1 ^ 2 • (z p.2).1, p.1⁻¹ • (z p.2).2)

private theorem dil_calc {F : Type} [FastBox F] {z : E → F × F}
    (hz : DifferentiableAt ℝ z a) (u : E) :
    dil z (1, a) = z a ∧ DifferentiableAt ℝ (dil z) (1, a) ∧
    fderiv ℝ (dil z) (1, a) (1, 0) = ((2 : ℝ) • (z a).1, -(z a).2) ∧
    fderiv ℝ (dil z) (1, a) (0, u) = fderiv ℝ z a u := by
  unfold dil
  refine ⟨by dsimp only; vector, ?_, ?_, ?_⟩
  · cd [hz]; exact one_ne_zero
  all_goals
    fd lhs [hz]
    · vector
    · exact one_ne_zero

private theorem form_hom (z v : Pt d) :
    form d ((2 : ℝ) • z.1, -z.2) v = -homPrim z v := by
  rw [homPrim, Triple.form_apply, Triple.pairing_comm z.2 v.1]
  dsimp only
  rw [map_neg, map_smul, smul_apply, smul_eq_mul]
  ring

variable {m : M}

private theorem pull_dil {z : E → Pt d} (hm : m.Pos)
    (ha : z a ∈ Split.A.dom m) (hz : DifferentiableAt ℝ z a) (u : E) :
    DifferentiableAt ℝ (Split.A.ord m ∘ dil z) (1, a) ∧
    pull2 (regForm d) (Split.A.ord m ∘ dil z) (1, a) (1, 0) (0, u)
      = -homPrim (z a) (fderiv ℝ z a u) := by
  obtain ⟨eqn, hd, hσ, hu⟩ := dil_calc hz u
  rw [← eqn] at ha
  have h := (Split.A.analyticAt_ord hm ha).differentiableAt
  refine ⟨h.comp _ hd, ?_⟩
  rw [pull2_comp _ h hd, pull2_apply, Split.A.pull2_ord hm ha, hσ, hu, form_hom]

private def scaled (m : M) (c : EpochCut) (X : E → Loc d) :=
  Split.A.ord m ∘ dil (c.here ∘ X)

omit [FastBox E] in
private theorem scaled_eq {X : E → Loc d} {p : ℝ × E}
    (hp : 0 < p.1) (hx : c.At (X p.2)) (hm : (X p.2).1.mass = m) :
    scaled m c X p = (dilation p.1).rpt m (c.station (X p.2)) := by
  rw [← hm, station hx, Scale.rpt_ord hx.param.2 (pos_dilation hp),
    dilation_mass, one_smul, Scale.pt_apply, dilation_pos, dilation_vel]
  rfl

private def loc (r : ℝ × ℝ) (j : E → ℝ) (F : E → PC d) (a : E) : Loc d :=
  ((j a, r), F a)

private def mass (r : ℝ × ℝ) := Param.mass (0, r)

variable {r : ℝ × ℝ} {j : E → ℝ} {F G : E → PC d}
include ep
attribute [local irreducible] pull2 homPrim Prim.beta

private theorem pull_scaled (hc : c.At (loc r j F a))
    (hj : DifferentiableAt ℝ j a) (hf : DifferentiableAt ℝ F a) (u : E) :
    DifferentiableAt ℝ (scaled (mass r) c (loc r j F)) (1, a) ∧
    pull2 (regForm d) (scaled (mass r) c (loc r j F)) (1, a) (1, 0) (0, u)
      = -(epochPrim d).beta (loc r j F a) (fderiv ℝ F a u) := by
  have fact := ep.facts hc
  let X (b : E) : EpochLoc d := (-1 / 2, loc r j F b)
  have hX : DifferentiableAt ℝ X a := by unfold X loc; cd [hj, hf]
  have dX : fderiv ℝ X a u = (0, (fderiv ℝ j a u, 0), fderiv ℝ F a u) := by
    unfold X loc
    fd lhs [hj, hf]
  have hz : DifferentiableAt ℝ c.state (X a) := fact.nc.analyticAt.differentiableAt
  obtain ⟨h, eq⟩ := pull_dil (z := c.state ∘ X) hc.param.2 fact.dom (hz.comp _ hX) u
  rw [fderiv_comp a hz hX, ContinuousLinearMap.comp_apply, dX] at eq
  exact ⟨h, eq.trans (congrArg Neg.neg (fact.hom _ rfl))⟩

omit [FastBox E] in
private theorem scaled_J {p : ℝ × E}
    (hp : 0 < p.1) (hc : c.At (loc r j F p.2)) :
    regJ (scaled (mass r) c (loc r j F) p) = spin j p • north d := by
  have g : (sys (mass r) d).Good (-1 / 2) (c.station (loc r j F p.2)) :=
    (ep.slice hc).slice.good
  have J : regJ (c.station (loc r j F p.2)) = j p.2 • north d :=
    (ep.slice hc).slice.regJ_eq
  rw [scaled_eq (m := mass r) hp hc rfl,
    Scale.regJ_rpt (m := mass r) hc.param.2 (pos_dilation hp) g,
    dilation_action, J, smul_smul, spin]

variable {t l : E → ℝ}
include dim

omit [FastBox E] in
private theorem scaled_hop {p : ℝ × E} (hp : 0 < p.1)
    (h : OnOrbit c k (loc r j F p.2) (loc r j G p.2) (t p.2) (l p.2)) :
    Hop (mass r) (energy p) (scaled (mass r) c (loc r j F) p)
      (scaled (mass r) k (loc r j G) p) (time t p, l p.2) := by
  rw [scaled_eq (m := mass r) hp h.start rfl, scaled_eq (m := mass r) hp h.finish rfl]
  exact (hop_dilation_iff (δ := (t p.2, l p.2)) h.start.param.2 hp).mpr (hop ep dim h)

private theorem gauge_aux (hj : DifferentiableAt ℝ j a)
    (hf : DifferentiableAt ℝ F a) (hg : DifferentiableAt ℝ G a)
    (ht : DifferentiableAt ℝ t a) (hl : DifferentiableAt ℝ l a)
    (h : ∀ᶠ b in 𝓝 a, OnOrbit c k (loc r j F b) (loc r j G b) (t b) (l b))
    (u : E) :
    fderiv ℝ t a u =
      (epochPrim d).beta (loc r j G a) (fderiv ℝ G a u) -
      (epochPrim d).beta (loc r j F a) (fderiv ℝ F a u) +
      j a * fderiv ℝ l a u := by
  have pos : ∀ᶠ p in 𝓝 ((1 : ℝ), a), 0 < p.1 := continuousAt_fst.eventually (lt_mem_nhds one_pos)
  have both := pos.and (continuousAt_snd.eventually h)
  have h₀ := h.self_of_nhds
  obtain ⟨dx, px⟩ := pull_scaled ep h₀.start hj hf u
  obtain ⟨dy, py⟩ := pull_scaled ep h₀.finish hj hg u
  have he : DifferentiableAt ℝ (fun p => (time t p, l p.2)) (1, a) := by
    unfold time; cd [ht, hl]
  have dh : DifferentiableAt ℝ energy (1, a) := by
    unfold energy; cd; exact pow_ne_zero _ one_ne_zero
  have pull := Hop.pull2 (m := mass r) (j := spin j)
    h₀.start.param.2 dim dx dy he dh
    (both.mono fun _ ⟨hp, b⟩ => scaled_J ep hp b.finish)
    (both.mono fun _ ⟨hp, b⟩ => scaled_hop ep dim hp b)
  have eval := congrArg (fun B : Bil (ℝ × E) => B (1, 0) (0, u)) pull
  simp only [add_apply] at eval
  rw [px, py, time_wedge ht, yaw_wedge hj hl] at eval
  linear_combination eval

end Gauge

private theorem gauge {t l : Loc d → ℝ}
    (hf : DifferentiableAt ℝ f x) (ht : DifferentiableAt ℝ t x)
    (hl : DifferentiableAt ℝ l x)
    (h : ∀ᶠ z in 𝓝 x, OnOrbit c k z (z.1, f z) (t z) (l z))
    (v : Loc d) (hv : v.1.2 = 0) :
    fderiv ℝ t x v =
      (epochPrim d).beta (x.1, f x) (fderiv ℝ f x v) -
      (epochPrim d).beta x v.2 +
      x.1.1 * fderiv ℝ l x v := by
  -- Restrict parameters to fixed masses.
  let X := loc x.1.2 (fun z : Loc d => z.1.1) Prod.snd
  have dX : DifferentiableAt ℝ X x := by unfold X loc; cd
  have dXv : fderiv ℝ X x v = v := by
    unfold X loc
    fd
    rw [← hv]
  change DifferentiableAt ℝ f (X x) at hf
  change DifferentiableAt ℝ t (X x) at ht
  change DifferentiableAt ℝ l (X x) at hl
  have eq := gauge_aux ep dim (c := c) (k := k) (r := x.1.2)
    differentiableAt_fst.fst differentiableAt_snd
    (hf.comp x dX) (ht.comp x dX) (hl.comp x dX)
    (dX.continuousAt.eventually h) v
  rw [fderiv_comp _ hf dX, fderiv_comp _ ht dX, fderiv_comp _ hl dX, fderiv_snd] at eq
  simp only [ContinuousLinearMap.comp_apply, dXv] at eq
  exact eq

/-! ### Lifts and atoms -/

variable {A : Arr d} {t l : Loc d → ℝ}

private theorem gauge_lift (b : Branch c k A.f (fun z => (t z, l z)) x)
    (eq : A.K =ᶠ[𝓝 x] fun z => t z - z.1.1 * l z) :
    A.Exact (epochPrim d) (epochPrim d) x ∧
    A.clock (epochPrim d) x = t x ∧ A.yaw (epochPrim d) x = l x := by
  have ht : DifferentiableAt ℝ t x := b.fee.fst.analyticAt.differentiableAt
  have hl : DifferentiableAt ℝ l x := b.fee.snd.analyticAt.differentiableAt
  have h (v : Loc d) (hv : v.1.2 = 0) :
      fderiv ℝ A.K x v =
        (epochPrim d).beta (x.1, A.f x) (fderiv ℝ A.f x v) -
        (epochPrim d).beta x v.2 - v.1.1 * l x := by
    rw [eq.fderiv_eq]
    fd lhs [ht, hl]
    rw [gauge ep dim b.nc.analyticAt.differentiableAt ht hl b.passes v hv]
    ring
  have hy : A.yaw (epochPrim d) x = l x := by
    rw [Arr.yaw, h _ rfl, Arr.eval]
    dsimp only [ej]
    rw [map_zero, one_mul, sub_zero, sub_sub_cancel]
  refine ⟨fun v => ?_, ?_, hy⟩
  · rw [h _ rfl]
    change _ - 0 * _ = _
    rw [zero_mul, sub_zero]
    rfl
  · rw [Arr.clock, hy, eq.eq_of_nhds]
    exact sub_add_cancel _ _

private theorem lift (b : Branch c k A.f e x)
    (eq : A.K =ᶠ[𝓝 x] fun z => (e z).1 - z.1.1 * (e z).2) :
    A.Reg (epochPrim d) (epochPrim d) x ∧ A.NCAt x ∧
      ∀ᶠ z in 𝓝 x, A.clock (epochPrim d) z = (e z).1 ∧ A.yaw (epochPrim d) z = (e z).2 := by
  have nk : NCAt A.K x :=
    (b.fee.fst.sub (NCAt.id.fst.fst.mul b.fee.snd)).congr eq.symm
  have good : (epochPrim d).Good x.1 := ⟨one_pos, analyticAt_const⟩
  have ev := (b.eventually.and eq.eventually_nhds).mono fun _ p =>
    gauge_lift ep dim (t := fun z => (e z).1) (l := fun z => (e z).2) p.1 p.2
  exact ⟨⟨good, good, b.nc.analyticAt, nk.analyticAt, ev.mono fun _ => And.left⟩,
    b.nc.pair nk, ev.mono fun _ => And.right⟩

@[expose] public def atom (c k : EpochCut) (r : Param → Equiv.Perm (PC d))
    (e : Loc d → Pair) (S : Set (Loc d)) : Atom d :=
  ⟨c, k, ⟨r, fun z => (e z).1 - z.1.1 * (e z).2⟩, S⟩

public theorem legit {r : Param → Equiv.Perm (PC d)} {S : Set (Loc d)}
    (cs : IsCompact S)
    (h : ∀ z ∈ S, Branch c k (fun p => r p.1 p.2) e z ∧ 0 < (e z).1) :
    (atom c k r e S).Legit := by
  have lifts := fun z hz => lift ep dim (A := (atom c k r e S).map) (h z hz).1 .rfl
  refine ⟨⟨cs, fun z hz => (lifts z hz).1⟩, fun z hz => (lifts z hz).2.1,
    fun z hz => ?_, fun z hz => ?_⟩
  · rw [Atom.duration, (lifts z hz).2.2.self_of_nhds.1]
    exact (h z hz).2
  · filter_upwards [(h z hz).1.passes, (lifts z hz).2.2] with y hy eq
    rw [Atom.duration, Atom.yaw, eq.1, eq.2]
    exact hy

private theorem near_branch (b : Branch c k f e x) :
    ∀ᶠ z in 𝓝 (x, (x.1, f x), e x), OnOrbit c k z.1 z.2.1 z.2.2.1 z.2.2.2 →
      (z.1.1, f z.1) = z.2.1 ∧ e z.1 = z.2.2 := by
  let s : Set (Loc d × Loc d × Pair) :=
    {z | OnOrbit c k z.1 z.2.1 z.2.2.1 z.2.2.2}
  let p := (x, (x.1, f x), e x)
  have h : ∀ᶠ z in 𝓝[s] p, OnOrbit c k z.1 z.2.1 z.2.2.1 z.2.2.2 :=
    self_mem_nhdsWithin
  have t : Tendsto id (𝓝[s] p) (𝓝 p) := tendsto_id.mono_left nhdsWithin_le_nhds
  have u := b.unique ep dim t.fst_nhds t.snd_nhds.fst_nhds.snd_nhds t.snd_nhds.snd_nhds <|
    h.mono fun z hz => by
      change OnOrbit c k z.1 (z.1.1, z.2.1.2) z.2.2.1 z.2.2.2
      rw [← hz.params]
      exact hz
  exact (eventually_nhdsWithin_iff (s := s)).mp <| (h.and u).mono fun z ⟨hz, ey, ee⟩ =>
    ⟨Prod.ext hz.params.symm ey, ee⟩

private theorem exists_atom' {δ : Pair} {y : PC d}
    (h : OnOrbit c k x (x.1, y) δ.1 δ.2) (pos : 0 < δ.1) :
    ∃ a : Atom d, a.Legit ∧ a.src = c ∧ a.dst = k ∧ x ∈ interior a.core ∧
      ∀ᶠ z in 𝓝 (x, (x.1, y), δ), OnOrbit c k z.1 z.2.1 z.2.2.1 z.2.2.2 →
        a.map.eval z.1 = z.2.1 ∧ a.duration z.1 = z.2.2.1 ∧ a.yaw z.1 = z.2.2.2 := by
  obtain ⟨f, e, rfl, rfl, b⟩ := branch_exists ep dim (δ := δ) h
  obtain ⟨_, _, left, _⟩ := b.inverse ep dim
  obtain ⟨r, eq⟩ := perm_family b.nc.continuousAt left
  have b' := b.congr eq
  have ev := b'.eventually.and (b'.fee.continuousAt.fst.eventually (lt_mem_nhds pos))
  obtain ⟨S, cs, hx, sub⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr ev)
  refine ⟨atom c k r e S, legit ep dim cs (fun _ hz => (sub.trans interior_subset) hz),
    rfl, rfl, hx, ?_⟩
  rw [eq.eq_of_nhds]
  have pay := (lift ep dim (A := (atom c k r e S).map) b' .rfl).2.2
  filter_upwards [near_branch ep dim b', continuousAt_fst.eventually pay] with z hz p ho
  rw [Atom.duration, Atom.yaw, p.1, p.2, (hz ho).2]
  exact ⟨(hz ho).1, rfl, rfl⟩

public theorem passageAPI : PassageAPI d where
  iff_hop := iff_hop ep dim
  reverse := reverse ep dim
  atom := by
    rintro c k x ⟨p, y⟩ t l h ht
    obtain rfl : p = x.1 := h.params
    exact exists_atom' ep dim (δ := (t, l)) h ht
  lift hc ht hl h := lift ep dim (branch ep dim hc (ht.prodMk_nhds hl)
    (h.mono fun _ => And.left)) (h.mono fun _ => And.right)
  perm _ _ hi hs hf := Renewal.exists_equiv_eqOn hs hi hf

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Foundation
