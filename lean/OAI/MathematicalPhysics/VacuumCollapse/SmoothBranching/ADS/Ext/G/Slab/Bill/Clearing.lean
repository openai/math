module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill.Prices
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill.Arrears

/-!
# Energy forms, constraints and forcing

Collecting shell prices (`Bank`) on the Hilbert spaces by the usual density
argument. Defines `office`, the supplier of `Ops`, and verifies the pricing
of parameter derivatives. Gives exact identities on test fields.
We provide exact identities for use in recovery: test with phase script
on compact support (`owe`); test on pure exterior gauge (`pay_ship`);
recover spacetime equation (`pay_residual`). Use given Hilbert-level
solution `y` satisfying the exterior constraints exactly, over an interval.
`press` gives its finite projection (and a spatial representative is available
on all of the ball); our test identities are for that projected solution.
The residuals in the phase equation and exterior constraint are represented by
`debt` (pair of `shortfall`, the phase residual, and `debit`, a corrected
constraint residual which agrees with the actual on exterior tests,
and a small quantity controlled everywhere by the projection error).
After Galerkin projection we *do* account for the time derivative
of this latter error in the pure gauge identity.

Then, using this and the spanning criterion, bound residuals against
arbitrary tests. Get spacetime recovery `office_receipt` with estimates
via the test identity against a script encoding a given spacetime test.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Calculator Ultra.Grow

open Ultra Filter MeasureTheory Topology
open Cal (SmoothNear)
open scoped ContDiff InnerProductSpace Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-!
## Smooth Galerkin representatives in recovery

Delivery of phase space values as compactly supported spatial fields by
a fixed finite-rank map (`Cast`). Contraction, arbitrary accuracy on
compacts; the point-evaluation maps themselves need not be uniformly
bounded. The slot jets are estimated in L² by using just the finitely
many components of each parameter derivative. Also builds the varying
spacetime metric on the whole closed shell.
-/

section
variable {α : Type} [AddCommGroup α] [Module ℝ α]
variable {c : Core α}

structure Palette (c : Core α) where
  n : ℕ
  color : Fin n → α
  coeff : Fin n → c.Space →L[ℝ] ℝ

def Palette.put (p : Palette c) (w : c.Space) : α :=
  ∑ i, p.coeff i w • p.color i

structure Usable (p : Palette c) : Prop where
  valid : c.Valid
  colors : ∀ i, c.ok (p.color i)
  bound : ∀ w, ‖c.ι (p.put w)‖ ≤ ‖w‖

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Palette.lamp (p : Palette c) (g : α → E) : c.Space →L[ℝ] E :=
  ∑ i, (p.coeff i).smulRight (g (p.color i))

theorem Palette.test {p : Palette c} (v : c.Valid) (e : ∀ i, c.ok (p.color i))
    {g : α → E} (h : Line c.ok g) (w) :
    c.ok (p.put w) ∧ g (p.put w) = p.lamp g w := by
  let a : Fin p.n → v.submodule := fun i => ⟨_, e i⟩
  let x : v.submodule := ∑ i, p.coeff i w • a i
  have r : p.put w = (x : α) := by simp [put, x, a]
  rw [r]
  refine ⟨x.property, ?_⟩
  change h.linear _ x = _
  simp only [x, map_sum, map_smul, lamp, sum_apply]
  rfl

theorem Usable.ok {p : Palette c} (h : Usable p) (w) : c.ok (p.put w) :=
  (p.test h.valid h.colors h.valid.lin _).1

theorem Usable.lamp {p : Palette c} (h : Usable p) {g : α → E} (l : Line c.ok g) (w) :
    p.lamp g w = g (p.put w) := (p.test h.valid h.colors l _).2.symm

theorem palette (h : c.Valid) {K : Set c.Space} (k : IsCompact K) {ε : ℝ} (e : 0 < ε) :
    ∃ p : Palette c, Usable p ∧ ∀ w ∈ K, ‖c.ι (p.put w) - w‖ ≤ ε := by
  let l := h.lin.linear h.toLinearDomain
  obtain ⟨s, sub, finite, cover⟩ := k.elim_finite_subcover_image
    (b := l.range) (c := fun u => Metric.ball u ε) (fun _ _ => Metric.isOpen_ball)
    (fun w _ => by
      obtain ⟨x, ok, close⟩ := h.approx w e
      exact Set.mem_biUnion (show c.ι x ∈ l.range from ⟨⟨x, ok⟩, rfl⟩)
        (by rwa [Metric.mem_ball, dist_comm, dist_eq_norm]))
  let S := Submodule.span ℝ s
  have : Module.Finite ℝ S := .span_of_finite ℝ finite
  let b := Module.finBasis ℝ S
  have incl : S ≤ l.range := Submodule.span_le.mpr sub
  choose a ha using fun i => LinearMap.mem_range.mp (incl (b i).property)
  let p : Palette c := ⟨_, fun i => a i,
    fun i => (b.coord i).toContinuousLinearMap.comp S.orthogonalProjectionOnto⟩
  have colors (i) : c.ok (p.color i) := (a i).property
  have eq (w) : c.ι (p.put w) = S.starProjection w := by
    rw [(p.test h colors h.lin w).2, Palette.lamp, sum_apply, S.starProjection_apply]
    change ∑ i, (b.repr (S.orthogonalProjectionOnto w)) i • l (a i) = _
    simp only [ha]
    simpa only [map_sum, map_smul] using!
      congrArg S.subtype (b.sum_repr (S.orthogonalProjectionOnto w))
  refine ⟨p, ⟨h, colors, fun w => ?_⟩, fun w hw => ?_⟩
  · rw [eq]
    simpa using S.starProjection.le_of_opNorm_le S.starProjection_norm_le w
  · obtain ⟨v, hv, near⟩ := Set.mem_iUnion₂.mp (cover hw)
    rw [eq, norm_sub_rev, Submodule.starProjection_minimal]
    apply ciInf_le_of_le (by exact ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩)
      (⟨v, Submodule.subset_span hv⟩ : S)
    exact le_of_lt (by rwa [Metric.mem_ball, dist_eq_norm] at near)
end

namespace Palette

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : Core (X3 → E)}
  (p : Palette c)

theorem smooth (h : ∀ i, ContDiff ℝ ∞ (p.color i)) :
    ContDiff ℝ ∞ (fun w : c.Space × X3 => p.put w.1 w.2) := by
  simp only [put, Finset.sum_apply, Pi.smul_apply]
  exact ContDiff.sum fun i _ =>
    ((p.coeff i).contDiff.comp contDiff_fst).smul ((h i).comp contDiff_snd)

theorem blank {x : X3} (h : ∀ i, x ∉ tsupport (p.color i)) :
    ∀ᶠ y in 𝓝 x, ∀ w, p.put w y = 0 := by
  filter_upwards [eventually_all.mpr (fun i =>
    notMem_tsupport_iff_eventuallyEq.mp (h i))] with y hy w
  simp [put, hy]

end Palette

abbrev Train := FieldPair × Smearing

def location (v : Train) (x : X3) : Duo := (v.1 x, v.2 x)

def parcel (m : ℝ) (v : Train) (x : X3) : Net := (yval m v.1 x, hval m v.2 x)

def board (m : ℝ) (v : Train) : Load m := ((yCore m).ι v.1, (hCore m).ι v.2)

structure Ride (U : Set X3) (v : Train) : Prop where
  pair : PairTest U v.1
  test : Test U v.2

structure Cast (m : ℝ) where
  phase : Palette (yCore m)
  smear : Palette (hCore m)

instance (m) : Nonempty (Cast m) :=
  ⟨⟨⟨0, Fin.elim0, Fin.elim0⟩, ⟨0, Fin.elim0, Fin.elim0⟩⟩⟩

/-- Velocity w.r.t. physical time. -/
def Data.speed (d : Data) : Params := d.δ⁻¹ • (1, 0)

def run {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : Data) (y : Params → E) (p : Params) : E :=
  fderiv ℝ y p d.speed

namespace Cast
variable {m : ℝ} (c : Cast m)

def draw (w : Load m) : Train := (c.phase.put w.1, c.smear.put w.2)

def token (x : X3) : Load m →L[ℝ] Duo :=
  (c.phase.lamp fun f => f x).prodMap (c.smear.lamp fun f => f x)

def haul (x : X3) : Load m →L[ℝ] Net :=
  (c.phase.lamp fun f => yval m f x).prodMap (c.smear.lamp fun f => hval m f x)

def press : Load m →L[ℝ] Load m :=
  (c.phase.lamp (yCore m).ι).prodMap (c.smear.lamp (hCore m).ι)

structure Ready (c : Cast m) : Prop where
  one : Usable c.phase
  two : Usable c.smear
  yline : ∀ x, Line (yCore m).ok (fun f => yval m f x)
  hline : ∀ x, Line (hCore m).ok (fun f => hval m f x)

namespace Ready
variable {c} (h : c.Ready)
include h

theorem ride (w) : Ride (ball m) (c.draw w) := ⟨h.one.ok _, h.two.ok _⟩

theorem token (x w) : c.token x w = location (c.draw w) x :=
  Prod.ext (h.one.lamp (fun _ _ _ _ _ => rfl) _) (h.two.lamp (fun _ _ _ _ _ => rfl) _)

theorem haul (x w) : c.haul x w = parcel m (c.draw w) x :=
  Prod.ext (h.one.lamp (h.yline x) _) (h.two.lamp (h.hline x) _)

theorem press (w) : c.press w = board m (c.draw w) :=
  Prod.ext (h.one.lamp h.one.valid.lin _) (h.two.lamp h.two.valid.lin _)

theorem bound (w) : ‖board m (c.draw w)‖ ≤ ‖w‖ :=
  max_le_max (h.one.bound _) (h.two.bound _)

private theorem pair (i) : PairTest (ball m) (c.phase.color i) := h.one.colors i
private theorem smear (i) : Test (ball m) (c.smear.color i) := h.two.colors i

theorem location_smooth :
    ContDiff ℝ ∞ (fun z : Load m × X3 => location (c.draw z.1) z.2) :=
  ((c.phase.smooth (fun i => (h.pair i).smooth)).comp
    (contDiff_fst.fst.prodMk contDiff_snd)).prodMk
    ((c.smear.smooth (fun i => (h.smear i).smooth)).comp
      (contDiff_fst.snd.prodMk contDiff_snd))

theorem blank {x} (e : x ∉ ball m) : ∀ᶠ y in 𝓝 x, ∀ w, location (c.draw w) y = 0 :=
  ((c.phase.blank (fun i k => e ((h.pair i).sub k))).and
    (c.smear.blank (fun i k => e ((h.smear i).sub k)))).mono
    fun _ a _ => Prod.ext (a.1 _) (a.2 _)

theorem parcel_blank {x} (e : x ∉ ball m) :
    ∀ᶠ y in 𝓝 x, ∀ w, parcel m (c.draw w) y = 0 := by
  filter_upwards [eventually_eventually_nhds.mpr (h.blank e)] with y g w
  have a : (fun z => ((c.draw w).1 z).1) =ᶠ[𝓝 y] 0 :=
    g.mono fun _ k => congrArg (fun d => d.1.1) (k w)
  have b : (c.draw w).2 =ᶠ[𝓝 y] 0 := g.mono fun _ k => congrArg Prod.snd (k w)
  have p : (c.draw w).1 y = 0 := congrArg Prod.fst (g.self_of_nhds w)
  unfold parcel yval hval D
  simp [p, b.self_of_nhds, a.fderiv_eq, b.fderiv_eq]
  exact ⟨rfl, rfl⟩

theorem parcel_smooth (z : Load m × X3) :
    SmoothNear (fun r => parcel m (c.draw r.1) r.2) z := by
  by_cases e : z.2 ∈ ball m
  · let f := fun (r : Load m × X3) => location (c.draw r.1) r.2
    have g : ∀ y, SmoothNear f y := fun _ => .of_contDiff h.location_smooth
    change SmoothNear (fun r =>
      (((ℓ m r.2)⁻¹ • (f r).1.1,
        (fun i => fderiv ℝ (fun x => (f (r.1, x)).1.1) r.2 (Pi.single i 1)), (f r).1.2),
      (ℓ m r.2)⁻¹ • (f r).2,
        fun i => fderiv ℝ (fun x => (f (r.1, x)).2) r.2 (Pi.single i 1))) _
    have pos : ℓ m z.2 ≠ 0 := (mul_pos (r_pos _) e).ne'
    bill_track [smooth_partial]
    exact pos
  · exact (Cal.SmoothNear.of_contDiff contDiff_const).congr
      ((continuousAt_snd.eventually (h.parcel_blank e)).mono fun _ g => (g _).symm)

end Ready
end Cast

/-- Minimal palette inputs. -/
structure Supplies (m : ℝ) : Prop where
  phase : (yCore m).Valid
  smear : (hCore m).Valid
  yline : ∀ x, Line (yCore m).ok (fun f => yval m f x)
  hline : ∀ x, Line (hCore m).ok (fun f => hval m f x)

/-- Cast approximates values and physical time derivatives. -/
structure Scripted (d : Data) (P : Set Params) (ε : ℝ) (y : Params → Load d.m)
    (c : Cast d.m) : Prop where
  ready : c.Ready
  today : ∀ p ∈ P, ‖c.press (y p) - y p‖ ≤ ε
  rate : ∀ p ∈ P, ‖c.press (run d y p) - run d y p‖ ≤ ε

open Classical in
def hire (d : Data) (P : Set Params) (ε : ℝ) (y : Params → Load d.m) : Cast d.m :=
  if h : ∃ c, Scripted d P ε y c then h.choose else Classical.ofNonempty

theorem scripted {d : Data} (s : Supplies d.m)
    {P : Set Params} (k : IsCompact P) {ε} (e : 0 < ε)
    {y : Params → Load d.m} (h : ∀ p ∈ P, SmoothNear y p) :
    Scripted d P ε y (hire d P ε y) := by
  suffices g : ∃ c, Scripted d P ε y c by rw [hire, dite_eq_left g]; exact g.choose_spec
  let K := y '' P ∪ run d y '' P
  have hk : IsCompact K :=
    (k.image_of_continuousOn fun _ hp =>
      (h _ hp).continuousAt.continuousWithinAt).union
        (k.image_of_continuousOn fun _ hp =>
          ((h _ hp).fderiv_right.continuousAt.clm_apply continuousAt_const).continuousWithinAt)
  obtain ⟨p, one, a⟩ := palette s.phase (hk.image continuous_fst) e
  obtain ⟨q, two, b⟩ := palette s.smear (hk.image continuous_snd) e
  let c : Cast d.m := ⟨p, q⟩
  have r : c.Ready := ⟨one, two, s.yline, s.hline⟩
  have close (w) (hw : w ∈ K) : ‖c.press w - w‖ ≤ ε := by
    rw [r.press]
    exact max_le (a _ ⟨_, hw, rfl⟩) (b _ ⟨_, hw, rfl⟩)
  exact ⟨c, r, fun _ hp => close _ (.inl ⟨_, hp, rfl⟩), fun _ hp => close _ (.inr ⟨_, hp, rfl⟩)⟩

/-! ### Spatial fields and scripts -/

def sceneAt (u : Script) (t : ℝ) : Train :=
  (fun x => (u (tx t x)).1, fun x => (u (tx t x)).2)

section
variable {s : Scene} {d : Data} {u : Script} {t : ℝ} {x : X3}

theorem pack_parcel (h : SmoothNear u (tx t x)) :
    s.pack u (tx t x) = parcel s.m (sceneAt u t) x := by
  have g (i : I3) : Track (tx t) x (Pi.single i 1) (tx t x) (axis i.succ) :=
    (track_tx Track.const Track.id).change rfl (by ext j; cases j using Fin.cases <;>
      simp [axis, Pi.single_apply])
  have k (i) := (g i).thenApply (h.track _)
  unfold Scene.pack Scene.L
  rw [sp_tx]
  exact Prod.ext (Prod.ext rfl (Prod.ext
    (funext fun i => (k i).fst.fst.slope.symm) rfl)) (Prod.ext rfl
      (funext fun i => (k i).snd.slope.symm))

theorem Data.track_par (d : Data) (θ : X4) (t) :
    Track (d.par θ) t 1 (d.par θ t) d.speed := by
  unfold par speed
  bill_track
  ext <;> simp

theorem track_space_time {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X4 → E} (h : SmoothNear u (tx t x)) :
    fderiv ℝ (fun r => u (tx r x)) t 1 = tick u (tx t x) :=
  (((track_tx Track.id Track.const).change rfl (show tx 1 0 = axis 0 by
    ext i; cases i using Fin.cases <;> simp [axis])).thenApply (h.track _)).slope

namespace Data
variable (d)

def shoot (c : Cast d.m) (y : Params → Load d.m) (θ : X4) : Script :=
  fun v => location (c.draw (y (d.par θ (v 0)))) (sp v)

variable {d} {c : Cast d.m} {θ : X4} {y : Params → Load d.m}
variable (h : c.Ready) (f : SmoothNear y (d.par θ t))

theorem scene_shoot : sceneAt (d.shoot c y θ) t = c.draw (y (d.par θ t)) := by
  simp [sceneAt, shoot, location]

include h f

theorem actor : Scene.Actor (d.shoot c y θ) (tx t x) := by
  refine ⟨?_, .of_forall (fun v => (h.ride (y (d.par θ (v 0)))).pair.sym _)⟩
  refine (Cal.SmoothNear.of_contDiff h.location_smooth).comp
    (x := tx t x) (g := fun v => (y (d.par θ (v 0)), sp v)) ?_
  have g := (d.track_par θ t).smooth
  bill_track
  · rwa [tx_zero]
  · rwa [tx_zero]

theorem velocity : sceneAt (tick (d.shoot c y θ)) t =
    c.draw (run d y (d.par θ t)) := by
  have eq (x : X3) : tick (d.shoot c y θ) (tx t x) =
      location (c.draw (run d y (d.par θ t))) x := by
    rw [← track_space_time (actor h f).smooth]
    simp only [shoot, sp_tx, tx_zero, ← h.token]
    exact (((d.track_par θ t).thenApply (f.track _)).clm (c.token x)).slope
  simp only [sceneAt, eq]
  rfl

theorem pack_shoot :
    (d.scene θ).pack (d.shoot c y θ) (tx t x) = c.haul x (y (d.par θ t)) := by
  rw [pack_parcel (actor h f).smooth, scene_shoot, h.haul]
  rfl

end Data

/-! ### The emitted metric and its prices -/

def evenPart : M4 →L[ℝ] M4 :=
  (2:ℝ)⁻¹ • (ContinuousLinearMap.id ℝ M4 +
    (Matrix.transposeLinearEquiv ..).toLinearMap.toContinuousLinearMap)

private theorem even_sym (A : M4) : (evenPart A).IsSymm := by
  change ((2:ℝ)⁻¹ • (A + A.transpose)).IsSymm
  simp [Matrix.IsSymm, add_comm]

private theorem even_fix {A : M4} (h : A.IsSymm) : evenPart A = A := by
  change (2:ℝ)⁻¹ • (A + A.transpose) = _
  rw [h.eq, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

namespace Data

def deliver (d : Data) (c : Cast d.m) (y : Params → Load d.m) : TensorField :=
  fun p x => evenPart (R x • stamp (d.tab p x).2 (c.haul x (y p)))

variable {c : Cast d.m} {y : Params → Load d.m} {p : Params}

theorem deliver_zero (g : y p = 0) : d.deliver c y p = 0 := by
  funext; simp [deliver, g]

theorem Ready.regular_delivery (k : d.Ready p) (h : c.Ready) (f : SmoothNear y p) :
    Regular (d.deliver c y) p (shell d.m) := by
  intro x hx
  refine ⟨?_, .of_forall (fun _ => even_sym _)⟩
  have a := k.tab_joint hx
  let v := fun z : Load d.m × X3 => c.haul z.2 z.1
  have b : SmoothNear v (y p, x) := by
    simp only [v, h.haul]
    exact h.parcel_smooth _
  change SmoothNear (fun z =>
    evenPart (R z.2 • stamp (Function.uncurry d.tab z).2 (v (y z.1, z.2)))) _
  bill_track
  exact k.tabOK hx

theorem pt_par_tx (k : d.δ ≠ 0) (θ : X4) (t : ℝ) (x : X3) :
    d.pt (d.par θ t) x = tx t x := by simpa using pt_par k θ (tx t x)

theorem Ready.change_eq {θ} (k : d.Ready (d.par θ t))
    (h : c.Ready) (f : SmoothNear y (d.par θ t)) (hx : x ∈ exterior d.m) :
    (d.scene θ).change (d.shoot c y θ) (tx t x) =
      d.atAngle (d.deliver c y) θ (tx t x) := by
  have a := actor (x := x) h f
  have o : (d.scene θ).OpenAt (tx t x) := by
    rw [← pt_par_tx k.time.ne' θ]; exact k.at_point hx
  rw [atAngle, tx_zero, sp_tx, ← even_fix (o.test_change a).sym.self_of_nhds,
    o.change_eq a.smooth, pack_shoot h f, deliver, tab, pt_par_tx k.time.ne', sp_tx]
  rfl
end Data
end

section
open ContinuousLinearMap

theorem pool_many {ι : Type} [Fintype ι] {X : Type} [MeasureSpace X]
    {P : ι → Hy X → Hy ℝ → Prop}
    (h : ∀ i, Pool (P i)) : Pool fun x t => ∀ i, P i x t := by
  classical
  suffices g : ∀ S : Finset ι, Pool fun x t => ∀ i ∈ S, P i x t from
    (g Finset.univ).mono fun _ _ p i => p i (Finset.mem_univ _)
  intro S
  induction S using Finset.induction_on with
  | empty => exact .of_forall fun _ _ => by simp
  | @insert i s _ ih =>
    exact ((h i).and ih).mono fun _ _ p => by simpa using p

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {V : Hy Type} [∀ [UIdx], NormedAddCommGroup V] [∀ [UIdx], NormedSpace ℝ V]
variable {b : Budget} {A : Hy ℝ} {p : Hy E}
variable {X : Type} [MeasureSpace X]

/-- Jets under a spatial family of linear maps bounded in just L². -/
theorem pool_jets {L : Family (X → V →L[ℝ] F)}
    (h : ∀ v : Family V, (‖v‖ ≲[b] A) → Pool fun (x : Hy X) t => ‖L x v‖ ≲[b] A*t)
    {y : Family (E → V)} (n : ℕ) (k : VJet b n A y p) :
    Pool fun (x : Hy X) t => JetAt b n (A*t) (fun q => L x (y q)) p := by
  induction n generalizing y with
  | zero =>
    refine (h _ k.val).mono fun x t e => ⟨?_, ?_⟩
    · exact k.cd.mono fun g => (L x).contDiff.comp_contDiffAt _ g
    · simpa only [jnorm_zero] using e
  | succ n ih =>
    let a := Module.finBasis ℝ E
    let arm (i) := smulRightL ℝ E F (a.coord i).toContinuousLinearMap
    have j (i) : VJet b n A (fun q => fderiv ℝ y q (a i)) p := by
      simpa only [one_mul] using k.fderiv.clm_apply_const (c := a i) (.const _)
    refine ((h _ k.val).and (pool_many fun i => ih (j i))).mono ?_
    rintro x t ⟨v, r⟩
    refine (JetAt.sum (s := Finset.univ) (fun i _ => (r i).map (arm i))).of_hasFDerivAt v ?_
    filter_upwards [k.cd] with _ g
    filter_upwards [g.eventually (by simp)] with q z
    let l := (L x).comp (fderiv ℝ y q)
    have e : ∑ i, arm i (L x (fderiv ℝ y q (a i))) = l := by
      apply ContinuousLinearMap.ext
      intro w
      rw [sum_apply]
      change ∑ i, (a.repr w) i • l (a i) = _
      simp only [← map_smul, ← map_sum, a.sum_repr]
    rw [e]
    exact (L x).hasFDerivAt.comp q (z.differentiableAt (by simp)).hasFDerivAt
end

def ParcelPool (m : Hy ℝ) (b : Budget) :=
  ∀ (v : Hy Train) (A : Hy ℝ), Ev (Ride (ball m) v) → (‖board m v‖ ≲[b] A) →
    Pool fun (x : Hy X3) t => ‖parcel m v x‖ ≲[b] A * t

structure Footing (m : Hy ℝ) (b : Budget) : Prop where
  supply : Ev (Supplies m)
  parcel : ParcelPool m b
  size : Pool fun (x : Hy X3) t => Ev (x ∈ exterior m) → 1 ≲[b] t
  meas : Ev (MeasurableSet (exterior m))
  sub : Ev (exterior m ⊆ shell m)

section
variable {o : Ops} {d : Hy Data} {p : Hy Params} {b : Budget} {F A : Hy ℝ}
  (h : Offer o d p b F) (r : Ev (d.Ready p)) (s : Footing d.m b)
include s

theorem haul_pool {c : Family (Cast d.m)} (k : Ev c.Ready)
    (v : Family (Load d.m)) (a : ‖v‖ ≲[b] A) :
    Pool fun (x : Hy X3) t => ‖c.haul x v‖ ≲[b] A * t :=
  (s.parcel (c.draw v) A (k.mono fun g => g.ride _)
    (by ugrow [k.mono fun g => g.bound v, a])).mono
    fun x _ z => by ugrow [k.mono fun g => congrArg norm (g.haul x v), z]

include h r

open Classical in
theorem deliver_price {c : Family (Cast d.m)} (k : Ev c.Ready)
    {y : Family (Params → Load d.m)} (n : ℕ) (j : VJet b n A y p) :
    (∫ x in exterior d.m, jnorm n (fun q => d.deliver c y q x) p) ≲[b] A := by
  let g := fun [UIdx] x => jnorm n (fun q => d.deliver c y q x) p
  suffices z : (∫ x, (exterior d.m).indicator g x) ≲[b] A by
    change (∫ x in exterior d.m, g x) ≲[b] A
    ugrow [s.meas.mono fun m => integral_indicator (μ := volume) (f := g) m, z]
  apply Pool.integral_budget
  refine ((pool_jets (haul_pool s k) n j).and s.size).mono ?_
  rintro x t ⟨a, w⟩
  by_cases e : Ev (x ∈ exterior d.m)
  · have hx := (s.sub.and e).mono fun q => q.1 q.2
    have m := (h.action r hx (f := stamp) (fun _ => smooth_stamp) n).clm_apply a (.const n)
    have v := ((m.const_smul (h.radius r hx)).map evenPart).bound
    change g x ≲[b] 1 * (1 * (A*t)) at v
    ugrow [w e, v, e.mono fun hx => Set.indicator_of_mem hx g]
  · ugrow [(ev_not.mpr e).mono fun hx => Set.indicator_of_notMem hx g]
end

/-! ## Collecting -/

/-- A bounded shell coefficient. -/
structure Low {E : Type} [Norm E] (m : ℝ) (g : X3 → E) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  val : ∀ x ∈ exterior m, ‖g x‖ ≤ r

def Cheap {E : Type} [Norm E] (m : ℝ) (g : X3 → E) : Prop :=
  ∃ r, Low m g r

theorem Cheap.mk {E : Type} [NormedAddCommGroup E] {m : ℝ} (p : 0 < m)
    {g : X3 → E} (h : ContinuousOn g (booth m)) : Cheap m g := by
  obtain ⟨r, e⟩ := (compact_booth m).exists_bound_of_continuousOn h
  exact ⟨max 0 r, le_max_left .., fun x hx =>
    (e _ (shell_booth p (exterior_shell hx))).trans (le_max_right ..)⟩

section
variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
def pockets (v : X3 → T) : Prop :=
  ∃ g : X3 → ℝ, Integrable g ∧ (∫ x, g x) ≤ 1 ∧ ∀ x, ‖v x‖ ^ 2 ≤ g x

/-- Factor used in forcing prices. -/
def overhead (m : ℝ) : ℝ := 1 + volume.real (booth m)

section
variable {m r : ℝ}

private theorem two_inputs {f g h : X3 → ℝ} {b : ℝ}
    (r0 : 0 ≤ r) (i : Integrable g) (j : Integrable h)
    (k : (∫ x, g x) + (∫ x, h x) ≤ b)
    (pos : ∀ x, 0 ≤ g x + h x)
    (le : ∀ x ∈ exterior m, |f x| ≤ r * (g x + h x)) :
    |book (exterior m) f| ≤ b*r := by
  classical
  rw [book_cut]
  refine (book_abs ((i.add j).const_mul r) (.of_forall (fun x => ?_))).trans ?_
  · by_cases hx : x ∈ exterior m
    · rw [Set.indicator_of_mem hx]
      exact le x hx
    · rw [Set.indicator_of_notMem hx, abs_zero]
      exact mul_nonneg r0 (pos x)
  · rw [integral_const_mul, integral_add' i j, mul_comm b]
    exact mul_le_mul_of_nonneg_left k r0

def posting (m) (b : X3 → (T →L[ℝ] T →L[ℝ] ℝ)) (u v : X3 → T) :=
  book (exterior m) (fun x => b x (u x) (v x))

def tip (m) (b : X3 → (T →L[ℝ] ℝ)) (u : X3 → T) :=
  book (exterior m) (fun x => b x (u x))

theorem posting_bound {b : X3 → (T →L[ℝ] T →L[ℝ] ℝ)} (a : Low m b r)
    {u v} (p : pockets u) (q : pockets v) : |posting m b u v| ≤ 2*r := by
  obtain ⟨g, i, k, e⟩ := p
  obtain ⟨h, j, l, f⟩ := q
  refine two_inputs a.nonneg i j (by linarith only [k, l])
    (fun x => add_nonneg ((sq_nonneg _).trans (e x)) ((sq_nonneg _).trans (f x))) ?_
  intro x hx
  rw [← Real.norm_eq_abs]
  apply ((b x).le_opNorm₂ ..).trans
  rw [mul_assoc]
  refine mul_le_mul (a.val x hx) ?_ (by positivity) a.nonneg
  linarith only [sq_nonneg (‖u x‖ - ‖v x‖), sq_nonneg ‖u x‖, sq_nonneg ‖v x‖, e x, f x]

theorem tip_bound (m0 : 0 < m) {b : X3 → (T →L[ℝ] ℝ)} (a : Low m b r)
    {u} (p : pockets u) : |tip m b u| ≤ overhead m * r := by
  classical
  obtain ⟨g, i, k, e⟩ := p
  have c := compact_booth m
  have j : Integrable ((booth m).indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff c.measurableSet).mpr (integrableOn_const c.measure_lt_top.ne)
  refine two_inputs a.nonneg i j ?_ (fun x => add_nonneg ((sq_nonneg _).trans (e x))
    (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) ?_
  · rw [integral_indicator c.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
    exact add_le_add_left k _
  · intro x hx
    rw [← Real.norm_eq_abs, Set.indicator_of_mem (shell_booth m0 (exterior_shell hx))]
    exact ((b x).le_opNorm _).trans (mul_le_mul (a.val x hx)
      (by linarith only [e x, sq_nonneg (‖u x‖ - 1/2)]) (norm_nonneg _) a.nonneg)
end

section
variable {α β : Type} [AddCommGroup α] [Module ℝ α] [AddCommGroup β] [Module ℝ β]

structure Counter (m : ℝ) (c : Core α) (s : α → X3 → T) : Prop where
  mass : 0 < m
  valid : c.Valid
  linear (x) : Line c.ok (fun u => s u x)
  unit {u} : c.ok u → ‖c.ι u‖ ≤ 1 → pockets (s u)

def tally (m : ℝ) (c : Core α) (d : Core β) (s : α → X3 → T) (t : β → X3 → T)
    (f : X3 → (T →L[ℝ] T →L[ℝ] ℝ)) : c.Space →L[ℝ] d.Space :=
  c.form d (fun u v => posting m f (s u) (t v))

def cash (m : ℝ) (c : Core α) (s : α → X3 → T) (f : X3 → (T →L[ℝ] ℝ)) : c.Space :=
  (InnerProductSpace.toDual ℝ _).symm (c.map (fun u => tip m f (s u)))

namespace Counter

variable {m : ℝ} {c : Core α} {d : Core β} {s : α → X3 → T} {t : β → X3 → T}
variable (i : Counter m c s) (j : Counter m d t)
include i

theorem cash_bound {f r} (a : Low m f r) :
    (∀ ⦃u⦄, c.ok u → ⟪cash m c s f, c.ι u⟫_ℝ = tip m f (s u)) ∧
    ‖cash m c s f‖ ≤ overhead m * r := by
  have l : Line c.ok (fun u => tip m f (s u)) := by
    intro b u v p q
    simp only [tip, smul_eq_mul, book_mul, book_add]
    exact book_eq fun x _ => by simp [i.linear x b p q]
  obtain ⟨e, k⟩ := i.valid.map_unit l (fun _ p q => tip_bound i.mass a (i.unit p q))
  rw [cash, LinearIsometryEquiv.norm_map]
  exact ⟨fun _ p => InnerProductSpace.toDual_symm_apply.trans (e p), k⟩

theorem pay {f} (a : Cheap m f) {u} (p : c.ok u) :
    ⟪cash m c s f, c.ι u⟫_ℝ = tip m f (s u) :=
  (i.cash_bound a.choose_spec).1 p

theorem cash_bank : Bank m (cash m c s) (overhead m) where
  linear b {f g} h k := i.valid.inner_ext fun _ p => by
    have a : ContinuousOn (b • f + g) (booth m) := (continuousOn_const.smul h).add k
    rw [i.pay (.mk i.mass a) p, inner_add_left, real_inner_smul_left,
      i.pay (.mk i.mass h) p, i.pay (.mk i.mass k) p]
    simp only [tip, book_mul, book_add]
    rfl
  norm _ r e := (i.cash_bound ⟨r, fun _ hx => e _ (shell_booth i.mass (exterior_shell hx))⟩).2
  nonneg := by unfold overhead; positivity

include j

theorem tally_bound {f r} (a : Low m f r) :
    c.HasForm d (fun u v => posting m f (s u) (t v)) (tally m c d s t f) ∧
    ‖tally m c d s t f‖ ≤ 2*r := by
  refine i.valid.form_unit j.valid ⟨?_, ?_⟩
    (fun _ p h _ q k => posting_bound a (i.unit p h) (j.unit q k))
  · intro _ _ b _ _ p q
    simp only [posting, smul_eq_mul, book_mul, book_add]
    exact book_eq fun x _ => by simp [i.linear x b p q]
  · intro _ _ b _ _ p q
    simp only [posting, smul_eq_mul, book_mul, book_add]
    exact book_eq fun x _ => by simp [j.linear x b p q]

theorem writeDown {f} (a : Cheap m f) {u v} (p : c.ok u) (q : d.ok v) :
    ⟪tally m c d s t f (c.ι u), d.ι v⟫_ℝ = posting m f (s u) (t v) :=
  (i.tally_bound j a.choose_spec).1 p q

omit i j in
private theorem cheap_mix {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : 0 < m) (b : ℝ) {f g : X3 → E}
    (h : ContinuousOn f (booth m)) (k : ContinuousOn g (booth m)) :
    Cheap m (b • f + g) ∧ Cheap m f ∧ Cheap m g :=
  ⟨.mk p ((continuousOn_const.smul h).add k), .mk p h, .mk p k⟩

theorem tally_bank : Bank m (tally m c d s t) 2 where
  linear b {f g} h k := i.valid.ext fun _ p => j.valid.inner_ext fun _ q => by
    obtain ⟨a, h', k'⟩ := cheap_mix i.mass b h k
    rw [i.writeDown j a p q, add_apply,
      smul_apply, inner_add_left, real_inner_smul_left,
      i.writeDown j h' p q, i.writeDown j k' p q]
    simp only [posting, book_mul, book_add]
    rfl
  norm _ r e := (i.tally_bound j ⟨r, fun _ hx => e _ (shell_booth i.mass (exterior_shell hx))⟩).2
  nonneg := by norm_num

end Counter
end
end

def sunset (m : ℝ) (u : FieldPair) (x : X3) : Net := (yval m u x, 0)
def sunrise (m : ℝ) (ξ : Smearing) (x : X3) : Net := (0, hval m ξ x)

structure Desk (m : ℝ) : Prop where
  dusk : Counter m (yCore m) (sunset m)
  dawn : Counter m (hCore m) (sunrise m)

def chargeAt (m : ℝ) (f : X3 → Price) : Forms m :=
  (tally m (yCore m) (yCore m) (sunset m) (sunset m) f,
   tally m (yCore m) (hCore m) (sunset m) (sunrise m) f)

def issue (m : ℝ) (f : X3 → Fee) : Load m :=
  (cash m (yCore m) (sunset m) f, cash m (hCore m) (sunrise m) f)

/-- Split a symmetric bilinear form into phase and constraint parts. -/
def opening {m : ℝ} (a : Forms m) (w : Load m) : Load m :=
  (a.1 w.1 + adj a.2 w.2, a.2 w.1)

def contrast {m : ℝ} (u v : Load m) : ℝ := ⟪u.1, v.1⟫_ℝ + ⟪u.2, v.2⟫_ℝ

structure SplitPrice (g : Price) : Prop where
  symm (u v) : g u v = g v u
  zero (u v) : g (0, u) (0, v) = 0

structure Menu (m : ℝ) (f : X3 → Price) : Prop where
  cheap : Cheap m f
  split (x) : x ∈ exterior m → SplitPrice (f x)

theorem Bank.prod {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {m K} {S : (X3 → E) → F} {T : (X3 → E) → G}
    (h : Bank m S K) (k : Bank m T K) : Bank m (fun f => (S f, T f)) K where
  linear b _ _ p q := Prod.ext (h.linear b p q) (k.linear b p q)
  norm p q r := max_le (h.norm p q r) (k.norm p q r)
  nonneg := h.nonneg

theorem parcel_split (m : ℝ) (u : Train) (x) :
    parcel m u x = sunset m u.1 x + sunrise m u.2 x := by
  simp [sunset, sunrise, parcel]

namespace Desk
variable {m} (d : Desk m)
include d

theorem supplies : Supplies m where
  phase := d.dusk.valid
  smear := d.dawn.valid
  yline x b _ _ p q := congrArg Prod.fst (d.dusk.linear x b p q)
  hline x b _ _ p q := congrArg Prod.snd (d.dawn.linear x b p q)

theorem charge_bank : Bank m (chargeAt m) 2 :=
  (d.dusk.tally_bank d.dusk).prod (d.dusk.tally_bank d.dawn)

theorem load_bank : Bank m (issue m) (overhead m) :=
  d.dusk.cash_bank.prod d.dawn.cash_bank

theorem cash_test {g} (a : Cheap m g) {u} (p : Ride (ball m) u) :
    contrast (issue m g) (board m u) = tip m g (parcel m u) := by
  unfold contrast issue board
  rw [d.dusk.pay a p.pair, d.dawn.pay a p.test, tip, tip, book_add]
  exact book_eq fun _ _ => by rw [parcel_split, map_add]

theorem issue_zero {g : X3 → Fee} (h : ∀ x ∈ exterior m, g x = 0) :
    issue m g = 0 := by
  have a : Low m g 0 := ⟨le_rfl, fun x hx => by simp [h x hx]⟩
  have b : ‖issue m g‖ ≤ overhead m * 0 :=
    max_le (d.dusk.cash_bound a).2 (d.dawn.cash_bound a).2
  simpa using b

theorem norm_charge {f : X3 → Price} {r} (h : Low m f r) :
    ‖chargeAt m f‖ ≤ 2*r :=
  max_le (d.dusk.tally_bound d.dusk h).2 (d.dusk.tally_bound d.dawn h).2

variable {f} (a : Menu m f)
include a

theorem q_form {u v} (p : PairTest (ball m) u) (q : PairTest (ball m) v) :
    ⟪(chargeAt m f).1 ((yCore m).ι u), (yCore m).ι v⟫_ℝ =
      posting m f (sunset m u) (sunset m v) :=
  d.dusk.writeDown d.dusk a.cheap p q

theorem c_form {u v} (p : PairTest (ball m) u) (q : Test (ball m) v) :
    ⟪(chargeAt m f).2 ((yCore m).ι u), (hCore m).ι v⟫_ℝ =
      posting m f (sunset m u) (sunrise m v) :=
  d.dusk.writeDown d.dawn a.cheap p q

theorem symm : adj (chargeAt m f).1 = (chargeAt m f).1 :=
  d.dusk.valid.adj_eq_of_inner d.dusk.valid fun _ p _ q => by
    rw [d.q_form a p q, d.q_form a q p]
    exact book_eq fun _ e => (a.split _ e).symm _ _

theorem both {u v} (p : Ride (ball m) u) (q : Ride (ball m) v) :
    contrast (opening (chargeAt m f) (board m u)) (board m v) =
      posting m f (parcel m u) (parcel m v) := by
  simp only [opening, contrast, board]
  rw [inner_add_left, adj, ContinuousLinearMap.adjoint_inner_left,
    real_inner_comm _ ((hCore m).ι _), d.q_form a p.pair q.pair,
    d.c_form a p.pair q.test, d.c_form a q.pair p.test]
  simp only [posting, book_add]
  apply book_eq
  intro x hx
  have z := a.split x hx
  rw [parcel_split, parcel_split, map_add, map_add, add_apply, add_apply,
    show f x (sunrise m u.2 x) (sunrise m v.2 x) = 0 from z.zero .., add_zero,
    z.symm (sunrise m u.2 x)]
end Desk

/-! ## Menus of geometric prices -/

theorem rate_split {t : Ticket} (h : t.OK) : SplitPrice (rate t) where
  symm := rate_symm h
  zero u v := by
    rw [rate, pull_apply]
    have e (w) : wire t.2 (0, w) = (0, (wire t.2 (0, w)).2) := by
      rw [wire_apply]
      simp [dress]
      rfl
    rw [e u, e v]
    have k : Nice t.2.1 := h
    exact form_smearing (j := socket (prolong full t.2)) _ k.full.ne _ _

theorem velo_split {t} (h : Quite t) : SplitPrice (veloPrice t) := by
  have a : ∀ᶠ p in 𝓝 (tagTicket t), SplitPrice (rate p) :=
    ((continuousAt_snd (p := tagTicket t)).fst.eventually (Nice.near h)).mono fun _ => rate_split
  let w := ((0:ℝ), t.2.2)
  have b := (smooth_rate (q := tagTicket t) h).track w
  have e (u v : Net) : Track (fun p => rate p u v) (tagTicket t) w
      (rate (tagTicket t) u v) (veloPrice t u v) := by
    unfold veloPrice
    bill_track
    simp [w]
  refine ⟨fun u v => ?_, fun u v => ?_⟩
  · exact (e u v).slope.symm.trans ((step_congr (a.mono fun _ g => g.symm u v)).trans (e v u).slope)
  · exact (e ..).slope.symm.trans ((step_congr (a.mono fun _ g => g.zero u v)).trans
      (Track.const (y := (0:ℝ))).slope)

namespace Data

def velo (d : Data) (p : Params) (x : X3) : Price :=
  veloPrice ((d.scene p.2).tag d.m (d.pt p x))

private theorem menu_cost : ∃ K, ∀ d : Data, ∀ p, d.Ready p →
    Low d.m (d.price p) K ∧ Low d.m (d.velo p) K := by
  obtain ⟨r, e⟩ := rack_compact.exists_bound_of_continuousOn
    (f := fun t => (rate (tagTicket t), veloPrice t)) (fun t ht =>
      let h := rack_quite ht
      (((smooth_rate (q := tagTicket t) h).comp (smooth_tagTicket t)).continuousAt.prodMk
        (smooth_veloPrice h).continuousAt).continuousWithinAt)
  refine ⟨max 0 r, fun d p h => ?_⟩
  have a (x) (hx : x ∈ exterior d.m) :
      max ‖d.price p x‖ ‖d.velo p x‖ ≤ max 0 r :=
    (e _ (h.compact x (exterior_shell hx))).trans (le_max_right ..)
  exact ⟨⟨le_max_left .., fun x hx => (max_le_iff.mp (a x hx)).1⟩,
    ⟨le_max_left .., fun x hx => (max_le_iff.mp (a x hx)).2⟩⟩

theorem Ready.menu {d p} (h : Ready d p) : Menu d.m (d.price p) :=
  ⟨⟨_, (menu_cost.choose_spec d p h).1⟩, fun _ hx => rate_split (h.tabOK (exterior_shell hx))⟩

theorem Ready.velo {d p} (h : Ready d p) : Menu d.m (d.velo p) :=
  ⟨⟨_, (menu_cost.choose_spec d p h).2⟩, fun _ hx =>
    velo_split (rack_quite (h.compact _ (exterior_shell hx)))⟩

theorem Ready.fee {d p} (h : Ready d p) (f : Regular d.f p (shell d.m)) :
    Cheap d.m (d.fee p) :=
  .mk h.mass fun _ hx =>
    ((h.fee_joint hx.1 f).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
end Data

/-! ## The office -/

def Data.ship (d : Data) (p : Params) (ξ : Smearing) : Train :=
  sceneAt ((d.scene p.2).send ξ) (d.δ * p.1)

def office : Ops where
  form d p := chargeAt d.m (d.price p)
  load d p := issue d.m (d.fee p)
  gauge d p ξ := (d.ship p ξ).1
  neat := Data.Ready
  emit d P ε y := d.deliver (hire d P ε y) y

namespace Data.Ready
variable {d p} (h : Ready d p) (k : Desk d.m)
include h k

theorem smooth_form : SmoothNear (office.form d) p := k.charge_bank.smooth h.prices

theorem smooth_load (f : Regular d.f p (shell d.m)) : SmoothNear (office.load d) p :=
  k.load_bank.smooth (h.fees f)

theorem velocity :
    office.velocity d p = chargeAt d.m (d.velo p) := by
  rw [Ops.velocity, ← map_smul]
  exact (k.charge_bank.track h.prices _ _ (fun _ hx => h.price_velo hx.1)).slope

end Data.Ready

section
variable {d : Hy Data} {p : Hy Params}
variable (h : Ev (d.Ready p)) (k : Ev (Desk d.m))

include h k in
theorem office_forms :
    (‖office.form d p‖ ≲ 1) ∧ (‖office.velocity d p‖ ≲ 1) ∧
    Ev (adj (office.form d p).1 = (office.form d p).1) ∧
    Ev (adj (office.velocity d p).1 = (office.velocity d p).1) := by
  obtain ⟨C, e⟩ := Data.menu_cost
  have a : Ev (‖office.form d p‖ ≤ 2*C ∧ ‖office.velocity d p‖ ≤ 2*C) := by
    filter_upwards [h, k] with _ f g
    rw [f.velocity g]
    exact ⟨g.norm_charge (e d p f).1, g.norm_charge (e d p f).2⟩
  refine ⟨by ugrow [a], by ugrow [a], (h.and k).mono fun z => z.2.symm z.1.menu, ?_⟩
  filter_upwards [h, k] with _ f g
  rw [f.velocity g]
  exact g.symm f.velo

variable {b : Budget}

theorem booth_volume {m : Hy ℝ} (pos : Ev (0 < m)) (c : m⁻¹ ≲[b] 1) :
    volume.real (booth m) ≲[b] 1 := by
  have e : Ev (0 ≤ volume.real (booth m) ∧ volume.real (booth m) ≤
      (2/m)^3 * volume.real (Metric.ball (0 : X3) 1)) := by
    filter_upwards [pos] with _ g
    refine ⟨measureReal_nonneg, (measureReal_mono (s₂ := Metric.closedBall 0 (2/m))
      Set.inter_subset_right (isCompact_closedBall ..).measure_lt_top.ne).trans ?_⟩
    rw [volume.addHaar_real_closedBall 0 (by positivity), show Module.finrank ℝ X3 = 3 by simp]
  ugrow [e, c]

include k in
theorem office_cost {F} (w : Offer office d p b F) : Cost office d p b F := by
  have h' : Ev (d.Ready p) := w.neat
  have h'' := h'.and w.regular
  have c : overhead d.m ≲[b] 1 := by
    unfold overhead
    ugrow [booth_volume (h'.mono Data.Ready.mass) w.mass]
  refine ⟨(h'.and k).mono fun z => z.1.smooth_form z.2,
    (h''.and k).mono fun z => z.1.1.smooth_load z.2 z.1.2,
    collect_centered (k.mono Desk.charge_bank) (.const _)
      (h'.mono Data.Ready.prices) (fun _ => w.price h'),
    collect (k.mono Desk.load_bank) c (h''.mono fun z => z.1.fees z.2)
      (fun _ => w.fee h'), ?_⟩
  filter_upwards [k] with _ g e
  exact g.issue_zero fun x hx => by simp [Data.fee, e x hx]

end

/-! ## On the recovery interval -/

/-- Three exterior test identities needed from the spatial spaces. -/
structure Audit (m : ℝ) : Prop extends Desk m where
  spatial : IsOpen (exterior m)
  omega {u v} : PairTest (ball m) u → PairTest (exterior m) v →
    ⟪symp m ((yCore m).ι u), (yCore m).ι v⟫_ℝ =
      book (exterior m) (fun x => mdot (u x).2 (v x).1 - mdot (u x).1 (v x).2)
  zero {u v} : PairTest (ball m) u → PairTest (exterior m) v →
    ⟪penalty m ((yCore m).ι u), (yCore m).ι v⟫_ℝ = 0
  incl {ξ} : Test (exterior m) ξ → incl m ((eCore m).ι ξ) = (hCore m).ι ξ

theorem Ride.mono {U V} {v} (h : Ride U v) (e : U ⊆ V) : Ride V v :=
  ⟨{h.pair with sub := h.pair.sub.trans e}, {h.test with sub := h.test.sub.trans e}⟩

/-- A compact exterior test script on one slice. -/
structure Fly (U : Set X3) (v : Script) (t : ℝ) : Prop extends Ride U (sceneAt v t) where
  at_slice : ∀ x ∈ U, SmoothNear v (tx t x)

section
variable {U : Set X3} {t : ℝ} {v : Script}

/-- Actor supported in slice. -/
theorem fly {K : Set X3} (k : IsCompact K) (sub : K ⊆ U)
    (a : ∀ x ∈ U, Scene.Actor v (tx t x))
    (z : ∀ x, x ∉ K → v (tx t x) = 0) : Fly U v t := by
  have b : ContDiff ℝ ∞ (fun x => v (tx t x)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases e : x ∈ K
    · exact ((a x (sub e)).smooth.comp (g := fun y => tx t y) (by bill_track)).contDiffAt
    · exact contDiffAt_const.congr_of_eventuallyEq
        ((k.isClosed.isOpen_compl.eventually_mem e).mono z)
  have l : tsupport (sceneAt v t).1 ⊆ K := by
    apply closure_minimal _ k.isClosed
    exact fun x hx => by_contra fun e => hx (congrArg Prod.fst (z x e))
  have r : tsupport (sceneAt v t).2 ⊆ K := by
    apply closure_minimal _ k.isClosed
    exact fun x hx => by_contra fun e => hx (congrArg Prod.snd (z x e))
  refine ⟨⟨⟨⟨b.fst, k.of_isClosed_subset (isClosed_tsupport _) l, l.trans sub⟩, ?_⟩,
    b.snd, k.of_isClosed_subset (isClosed_tsupport _) r, r.trans sub⟩, fun x hx => (a x hx).smooth⟩
  intro x
  by_cases e : x ∈ K
  · exact (a x (sub e)).sym.self_of_nhds
  · simp [sceneAt, z x e]

variable {s : Scene} {ξ : Smearing}

theorem fly_send (h : ∀ x ∈ U, s.OpenAt (tx t x)) (r : Test U ξ) :
    Fly U (s.send ξ) t :=
  fly r.cpt r.sub (fun x hx => (h x hx).send_actor (.of_contDiff r.smooth)) fun x e =>
    (s.send_blank (by simpa using notMem_tsupport_iff_eventuallyEq.mp e)).self_of_nhds

theorem Exam.fly_code {I Z} (e : Exam U I Z)
    (h : ∀ x ∈ U, s.OpenAt (tx t x)) : Fly U (s.encode (halve Z)) t :=
  fly (e.compact.image (continuous_iff_continuousAt.mpr fun y =>
      (track_sp y 0).smooth.continuousAt))
    (Set.image_subset_iff.mpr fun _ hx => (e.sub hx).2)
    (fun x hx => (h x hx).encode_actor (e.test _)) fun x f =>
      (encode_halt s (notMem_tsupport_iff_eventuallyEq.mp
        (fun d => f ⟨_, d, sp_tx t x⟩))).self_of_nhds

open Scene in
theorem fly_announce (r : Test U ξ) : Fly U (announce ξ) t :=
  fly r.cpt r.sub (fun _ _ =>
    ⟨smooth_announce (.of_contDiff r.smooth), .of_forall (fun _ => by simp [announce])⟩) fun _ e =>
      by simp [announce, (notMem_tsupport_iff_eventuallyEq.mp e).self_of_nhds]
end

theorem Data.Ready.ride_ship {d p} (k : Ready d p) {ξ} (r : Test (exterior d.m) ξ) :
    Ride (exterior d.m) (d.ship p ξ) :=
  (fly_send (fun _ => k.at_point) r).toRide

namespace Data
variable (d : Data) (c : Cast d.m) (y : Params → Load d.m) (pun : ℝ)

/-- Phase defect, using the realized phase. -/
def shortfall (p : Params) : Y d.m :=
  defect pun (office.form d p) (office.load d p) (c.press (y p)).1
    (c.press (run d y p)).1 (c.press (y p)).2

def gap (p : Params) := (c.press (y p) - y p).1

/-- Exterior constraint error representative. -/
def debit (p : Params) : H d.m := (office.form d p).2 (gap d c y p)

def debt (p : Params) : Load d.m := (shortfall d c y pun p, debit d c y p)

def debitRate (p : Params) : H d.m :=
  (d.m • office.velocity d p).2 (gap d c y p) +
    (office.form d p).2 (c.press (run d y p) - run d y p).1

abbrev src (θ : X4) := d.atAngle d.f θ

structure Paying (d : Data) (c : Cast d.m) (y : Params → Load d.m) (p : Params) : Prop where
  audit : Audit d.m
  ready : d.Ready p
  reg : Regular d.f p (shell d.m)
  cast_ok : c.Ready
  smooth : SmoothNear y p
  zero : office.constraint d y p = 0

namespace Paying
variable {d c y}
variable {θ : X4} {t : ℝ} (h : Paying d c y (d.par θ t))
include h

theorem pt (x) : d.pt (d.par θ t) x = tx t x := pt_par_tx h.ready.time.ne' ..

theorem openAt {x} (e : x ∈ exterior d.m) : (d.scene θ).OpenAt (tx t x) :=
  h.pt x ▸ h.ready.at_point e

theorem stage :
    (d.scene θ).Stage (exterior d.m) (d.src θ) (d.shoot c y θ) t where
  op := h.audit.spatial
  here _ := h.openAt
  src x hx := h.pt x ▸ atAngle_test h.ready.time.ne' h.reg (exterior_shell hx)
  act _ _ := actor h.cast_ok h.smooth

theorem rate :
    Track (fun v => debit d c y (d.par θ v)) t 1
      (debit d c y (d.par θ t)) (debitRate d c y (d.par θ t)) := by
  have a := d.track_par θ t
  have z : Track (office.form d) (d.par θ t) d.speed
      (office.form d (d.par θ t)) (d.m • office.velocity d (d.par θ t)) := by
    refine ((h.ready.smooth_form h.audit.toDesk).track _).change rfl ?_
    rw [Ops.velocity, speed, map_smul, smul_smul, _root_.mul_inv,
      ← mul_assoc, mul_inv_cancel₀ h.ready.mass.ne', one_mul]
  have b : Track y (d.par θ t) d.speed (y (d.par θ t)) (run d y (d.par θ t)) :=
    h.smooth.track _
  unfold debit debitRate gap
  bill_track

theorem zero_test {ξ} (r : Test (exterior d.m) ξ) :
    ⟪(office.form d (d.par θ t)).2 (y (d.par θ t)).1, (hCore d.m).ι ξ⟫_ℝ =
      ⟪(office.load d (d.par θ t)).2, (hCore d.m).ι ξ⟫_ℝ := by
  rw [← sub_eq_zero, ← inner_sub_left, ← h.audit.incl r,
    ← ContinuousLinearMap.adjoint_inner_left]
  change ⟪office.constraint d y (d.par θ t), _⟫_ℝ = _
  rw [h.zero, inner_zero_left]

theorem contrast_debt {w} (r : Ride (exterior d.m) w) :
    let p := d.par θ t
    contrast (debt d c y pun p) (board d.m w) =
      ⟪symp d.m (c.press (run d y p)).1, (board d.m w).1⟫_ℝ +
      contrast (opening (office.form d p) (c.press (y p))) (board d.m w) -
      contrast (office.load d p) (board d.m w) := by
  have z : ⟪penalty d.m (c.press (y (d.par θ t))).1, (yCore d.m).ι w.1⟫_ℝ = 0 := by
    rw [h.cast_ok.press]
    exact h.audit.zero (h.cast_ok.ride _).pair r.pair
  simp only [contrast, debt, shortfall, debit, gap, defect, opening, board, inner_add_left,
    inner_sub_left, real_inner_smul_left, Prod.fst_sub, map_sub, h.zero_test r.test, z]
  ring

variable {v : Script}

theorem pay_pairing (a : Fly (exterior d.m) v t) :
    contrast (opening (office.form d (d.par θ t)) (c.press (y (d.par θ t))))
      (board d.m (sceneAt v t)) =
    book (exterior d.m) (fun x => (d.scene θ).pairing (d.shoot c y θ) v (tx t x)) := by
  rw [h.cast_ok.press]
  refine (h.audit.both h.ready.menu (h.cast_ok.ride _) (a.toRide.mono Set.sdiff_subset)).trans
    (book_eq (fun x hx => ?_))
  rw [Scene.pairing, ← (h.openAt hx).rate_pack (h.stage.act x hx).smooth (a.at_slice x hx),
    pack_shoot h.cast_ok h.smooth, pack_parcel (a.at_slice x hx), h.cast_ok.haul,
    price, tab, h.pt x]
  rfl

omit h in
private theorem fee_cell (p : Plate) (ρ : ℝ) (f : M4) (z : Net) :
    (ρ • Bill.toll p f) z = EE.pair f (ρ • stamp p z) / 2 := by
  change ρ * halfPair f (stamp p z) = _
  rw [halfPair_apply]
  simp only [EE.pair, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, Matrix.smul_apply,
    smul_eq_mul]
  congr 1; funext; congr 1; funext; ring

theorem pay_fee (a : Fly (exterior d.m) v t) :
    contrast (office.load d (d.par θ t)) (board d.m (sceneAt v t)) =
    book (exterior d.m) (fun x => (d.scene θ).forceCost (d.src θ) v (tx t x)) := by
  refine (h.audit.cash_test (h.ready.fee h.reg) (a.toRide.mono Set.sdiff_subset)).trans
    (book_eq (fun x hx => ?_))
  rw [Scene.forceCost, (h.openAt hx).change_eq (a.at_slice x hx), pack_parcel (a.at_slice x hx),
    fee, fee_cell, tab, h.pt x, src, atAngle, sp_tx, tx_zero]
  rfl

theorem owe (a : Fly (exterior d.m) v t) :
    (d.scene θ).obligation (exterior d.m) (d.src θ) (d.shoot c y θ) v t =
      contrast (debt d c y pun (d.par θ t)) (board d.m (sceneAt v t)) := by
  rw [h.contrast_debt pun a.toRide, h.pay_pairing a, h.pay_fee a, h.cast_ok.press]
  simp only [board, h.audit.omega (h.cast_ok.ride _).pair a.pair, book_add, book_sub]
  exact book_eq fun x _ => by
    rw [Scene.debt, ← velocity h.cast_ok h.smooth]; rfl

open Scene

theorem owe_announce {ξ} (r : Test (exterior d.m) ξ) :
    (d.scene θ).obligation (exterior d.m) (d.src θ) (d.shoot c y θ) (announce ξ) t =
      ⟪debit d c y (d.par θ t), (hCore d.m).ι ξ⟫_ℝ := by
  have e : sceneAt (announce ξ) t = (0, ξ) := by
    simp [sceneAt, announce]
    rfl
  rw [h.owe 0 (fly_announce r), contrast, e, board, h.audit.dusk.valid.map_zero,
    inner_zero_right, zero_add]
  rfl

theorem send {ξ} (r : Test (exterior d.m) ξ) :
    Fly (exterior d.m) ((d.scene θ).send ξ) t :=
  fly_send (fun _ => h.openAt) r

theorem send_ship (ξ) : sceneAt ((d.scene θ).send ξ) t = d.ship (d.par θ t) ξ := by
  simp [ship, par, mul_div_cancel₀ _ h.ready.time.ne']

end Paying

variable {d c y} {θ : X4} {t : ℝ}

def arrears (d : Data) (c : Cast d.m) (y : Params → Load d.m)
    (θ : X4) (ξ) (v : X4) :=
  let s := d.scene θ
  let u := d.shoot c y θ
  s.toll u ξ v + s.fine (d.src θ) ξ v - tick (s.escrow u ξ) v

theorem pay_ship [EE.Theory] (k : ∀ᶠ t in 𝓝 t, Paying d c y (d.par θ t))
    {ξ} (r : Test (exterior d.m) ξ) :
    contrast (debt d c y pun (d.par θ t)) (board d.m (d.ship (d.par θ t) ξ)) =
      ⟪debitRate d c y (d.par θ t), (hCore d.m).ι ξ⟫_ℝ +
      book (exterior d.m) (fun x => arrears d c y θ ξ (tx t x)) := by
  have h := k.self_of_nhds
  rw [← h.send_ship, ← h.owe pun (h.send r),
    Scene.settle (k.mono fun _ z => z.stage) r]
  let l := innerSL ℝ ((hCore d.m).ι ξ)
  have e : (d.scene θ).obligation (exterior d.m) (d.src θ) (d.shoot c y θ) (Scene.announce ξ)
        =ᶠ[𝓝 t] fun v => l (debit d c y (d.par θ v)) :=
    k.mono fun _ z => (z.owe_announce r).trans (real_inner_comm ..)
  rw [e.deriv_eq, ← fderiv_apply_one_eq_deriv, (h.rate.clm l).slope, real_inner_comm _ (debitRate ..)]
  rfl

abbrev spy (d : Data) (θ : X4) (Z) := (d.scene θ).encode (halve Z)

theorem Paying.spy (h : Paying d c y (d.par θ t)) {Z I} (e : Exam (exterior d.m) I Z) :
    Fly (exterior d.m) (spy d θ Z) t :=
  e.fly_code (fun _ => h.openAt)

theorem pay_residual {Z I} (e : Exam (exterior d.m) I Z) (o : IsOpen I)
    (k : ∀ t ∈ I, Paying d c y (d.par θ t)) :
    (∫ v, EE.pair (d.residual (d.deliver c y) θ v) (Z v)) =
    2 * book I (fun t =>
      contrast (debt d c y pun (d.par θ t)) (board d.m (sceneAt (spy d θ Z) t)) -
      book (exterior d.m) (fun x =>
        (d.scene θ).curve (d.shoot c y θ) (spy d θ Z) (tx t x))) := by
  have v : (d.scene θ).Venue (exterior d.m) I (d.src θ) (d.atAngle (d.deliver c y) θ)
      (d.shoot c y θ) := by
    have s : IsOpen (exterior d.m) :=
      (isOpen_lt continuous_const (continuous_iff_continuousAt.mpr
        (fun _ => (smooth_z d.m _).continuousAt))).sdiff (isClosed_le rad_cont continuous_const)
    refine ⟨s, o, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
    · simpa using (k _ hw.1).openAt hw.2
    · simpa using (k _ hw.1).stage.act _ hw.2
    · simpa using (k _ hw.1).stage.src _ hw.2
    · have h := k _ hw.1
      simpa using h.ready.change_eq h.cast_ok h.smooth hw.2
  refine (v.receipt e).trans (congrArg (2 * ·) (book_eq (fun t ht => ?_)))
  exact congrArg₂ (· - ·) ((k _ ht).owe pun ((k _ ht).spy e)) rfl
end Data

/-! ## Recovery estimates

The decisive step `full` pays for phase error on *all* tests using `Spans`
and pure gauge identity (`pay_ship`); the small error on pure gauges in
turn uses small smearing error *and its time derivative*.
-/

section
variable {m : ℝ}

theorem desk (h : 0 < m) : Desk m := by
  refine ⟨⟨h, yValid m, ?_, ?_⟩, ⟨h, hValid m, ?_, ?_⟩⟩
  · intro x r u v a b
    change PairTest _ _ at a b
    exact Prod.ext (congrFun (line_yval _ _ r a.toTest b.toTest) x) (by simp [sunset])
  · intro u a le
    change PairTest _ _ at a
    have t := test_yval a.toTest
    refine ⟨_, (dotY.test t t).integrable, ?_, fun x => ?_⟩
    · change (yCore m).dot u u ≤ _
      rw [← (yValid m).inner a a, real_inner_self_eq_norm_sq]
      exact pow_le_one₀ (norm_nonneg _) le
    · simpa [sunset] using dotY.lower (yval m u x)
  · intro x r u v a b
    exact Prod.ext (by simp [sunrise]) (congrFun (line_hval m _ r a b) x)
  · intro u a le
    have t := test_hval a
    refine ⟨_, (dotH.test t t).integrable, ?_, fun x => ?_⟩
    · change (hCore m).dot u u ≤ _
      rw [← (hValid m).inner a a, real_inner_self_eq_norm_sq]
      exact pow_le_one₀ (norm_nonneg _) le
    · simpa [sunrise] using dotH.lower (hval m u x)

theorem audit (h : 0 < m) : Audit m where
  toDesk := desk h
  spatial := exterior_open m
  incl := incl_rule
  zero _ b := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    rw [show ContinuousLinearMap.adjoint (penalty m) = _ from adj_penalty m, penalty_zero b, inner_zero_right]
  omega a b := by
    rw [symp_rule h a b.full, omegaRaw, ← book_full]
    · apply book_narrow (Set.subset_univ _)
      intro x _ hx
      simp [(b.off hx).self_of_nhds, dotM.zero_right]
    · exact (dotM.test a.snd b.full.fst).integrable.sub
        (dotM.test a.fst b.full.snd).integrable

variable {U : Set X3} {v : Train} {x : X3}

theorem Ride.full (h : Ride (exterior m) v) : Ride (ball m) v := h.mono (exterior_sub _)

theorem Ride.test_parcel (h : Ride U v) (s : U ⊆ ball m) :
    Test U (parcel m v) :=
  (test_yval_sub s h.pair.toTest).prod (test_hval_sub s h.test)

end

section
variable {b : Budget} {m : Hy ℝ}

theorem unit_pool {X : Type} [MeasureSpace X] {U : Hy (Set X)}
    (e : Ev (MeasurableSet U)) (f : Ev (volume U ≠ ⊤))
    (h : volume.real U ≲[b] 1) :
    Pool fun (x : Hy X) t => Ev (x ∈ U) → 1 ≲[b] t := by
  classical
  let g : Hy (X → ℝ) := U.indicator (fun _ => (1:ℝ))
  have a : Ev (Integrable g) := by
    filter_upwards [e,f] with _ u k
    exact (integrable_indicator_iff u).mpr (integrableOn_const k)
  have i : Ev ((∫ x, g x) = volume.real U) :=
    e.mono (by intro _ u; simp [g,integral_indicator u])
  refine (Pool.of_lone a (.of_forall (Set.indicator_nonneg (fun _ _ => zero_le_one)))).mono ?_
  intro x t hx u
  ugrow [hx, i, h, show Ev (g x = 1) from u.mono (fun h => Set.indicator_of_mem h _)]

theorem parcel_pool (m : Hy ℝ) (b) : ParcelPool m b := by
  intro v A h k
  unfold board at k
  pool_with [y_pool (h.mono Ride.pair), h_pool (h.mono Ride.test)]
  intro x t h₁ h₂
  unfold parcel
  vgrow [k,h₁,h₂]

theorem footing (p : Ev (0 < m)) (k : m⁻¹ ≲[b] 1) : Footing m b where
  parcel := parcel_pool _ _
  supply := p.mono fun a => (desk a).supplies
  meas := .of_forall ((exterior_open _).measurableSet)
  sub := .of_forall (exterior_shell)
  size :=
    (unit_pool (.of_forall (compact_booth _).measurableSet)
      (.of_forall (compact_booth _).measure_ne_top)
      (booth_volume p k)).mono fun _ _ h e =>
        h ((p.and e).mono fun ⟨a,c⟩ => shell_booth a (exterior_shell c))

variable {U : Hy (Set X3)} {v : Hy Train} {A : Hy ℝ}

theorem board_pool (sub : Ev (U ⊆ ball m)) (h : Ev (Ride U v))
    (k : Pool fun (x : Hy X3) t => Ev (x ∈ U) → Owes b (A*t) (parcel m v x)) :
    ‖board m v‖ ≲[b] A := by
  have h₁ := (h.and sub).mono fun ⟨i,j⟩ => i.mono j
  have k₁ : Pool fun (x : Hy X3) t => Owes b (A*t) (parcel m v x) := by
    refine k.mono fun x t a => ?_
    rcases caseEv (x ∈ U) with e | e
    · exact a e
    · refine Owes.zero.via ?_
      filter_upwards [h,sub,e] with _ i j d
      exact ((i.test_parcel j).off d).self_of_nhds.symm
  have k₂ : ltwo (yval m v.1) ≲[b] A := Pool.ltwo_budget (k₁.mono fun _ _ a => a.fst.bound)
  have k₃ : ltwo (hval m v.2) ≲[b] A := Pool.ltwo_budget (k₁.mono fun _ _ a => a.snd.bound)
  unfold board
  vgrow [k₂,k₃,y_size (h₁.mono Ride.pair),h_size (h₁.mono Ride.test)]

variable {ξ : Hy Smearing}

theorem antenna_pool (h : Ev (Test (ball m) ξ)) :
    Pool fun (x : Hy X3) t => Ev (x ∈ ball m) →
      ‖antenna m ξ x‖ ≲ cost m ξ * t / R x := by
  refine (cost_pool h).mono fun x t a e => ?_
  have k := e.mono fun d => antenna_le m ξ (Slab.ℓ_pos d).le
  ugrow [k,a,show Ev (0 < R x) from .of_forall (Slab.R_pos _)]

end
theorem ship_parcel {d : Data} {p : Params} (g : d.Ready p) {ξ} (h : Test (exterior d.m) ξ)
    {x} (hx : x ∈ exterior d.m) :
    parcel d.m (d.ship p ξ) x =
      recordTag ((d.scene p.2).tag d.m (d.pt p x)) (antenna d.m ξ x) := by
  have o := g.at_point hx
  have a : SmoothNear ξ (sp (d.pt p x)) := Eventually.of_forall (fun _ => h.smooth.contDiffAt)
  have f := o.send_actor a
  have e := o.record a d.m
  rw [show sp (d.pt p x) = x from sp_tx ..] at e
  refine Eq.trans ?_ e
  exact (pack_parcel (s := d.scene p.2) f.smooth).symm

section
variable {d : Hy Data} {p : Hy Params} (g : Ev (d.Ready p))
    {ξ : Hy Smearing} (h : Ev (Test (exterior d.m) ξ))
include g h

theorem ship_price {x : Hy X3} (hx : Ev (x ∈ exterior d.m)) :
    ‖parcel d.m (d.ship p ξ) x‖ ≲ ‖antenna d.m ξ x‖ := by
  refine Owes.big (((rated g hx).tag (fun _ => smooth_recordTag)).apply
    (show Owes _ _ (antenna d.m ξ x) from Budget.Bound.refl ..) |>.via ?_)
  filter_upwards [g,h,hx] with _ k r e using (ship_parcel k r e).symm

theorem ship_bound : ‖board d.m (d.ship p ξ)‖ ≲ cost d.m ξ := by
  refine Budget.bound_base.mp (board_pool (.of_forall (fun e => exterior_sub _ e))
    ((g.and h).mono (fun ⟨k,r⟩ => k.ride_ship r)) ?_)
  refine (antenna_pool (h.mono Test.full)).mono fun x t a e => ?_
  exact Budget.base.of_bound (by
    ugrow [ship_price g h e,a (e.mono And.left),
      show Ev (1 ≤ R x) from .of_forall (one_le_R _) ])

end

section
variable {E F : Hy Type} [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedAddCommGroup F]

/-- Variant for varying spaces. -/
def Pays (b : Budget) (r : Hy ℝ) (x : Family E) : Prop := ‖x‖ ≲[b] r

namespace Pays
variable {b : Budget} {r s : Hy ℝ} {x y : Family E}

theorem bound (h : Pays b r x) : ‖x‖ ≲[b] r := h

theorem via (h : Pays b r x) (e : Ev (x = y)) : Pays b r y := by
  unfold Pays; vgrow [h.bound,e]

theorem «to» (h : Pays b r x) (k : r ≲[b] s) : Pays b s x := h.bound.trans k

theorem add (h : Pays b r x) (k : Pays b r y) : Pays b r (x+y) := by
  unfold Pays; vgrow [h.bound,k.bound]

theorem prod (h : Pays b r x) {z : Family F} (k : Pays b r z) : Pays b r (x,z) := by
  unfold Pays; vgrow [h.bound,k.bound]

theorem fst {v : Family (E × F)} (h : Pays b r v) : Pays b r v.1 := by
  unfold Pays; vgrow [h.bound]

theorem snd {v : Family (E × F)} (h : Pays b r v) : Pays b r v.2 := by
  unfold Pays; vgrow [h.bound]

section
variable [∀ [UIdx], NormedSpace ℝ E] [∀ [UIdx], NormedSpace ℝ F]

theorem app {a : Family (E →L[ℝ] F)} (h : Pays b 1 a) (k : Pays b r x) : Pays b r (a x) := by
  unfold Pays; vgrow [h.bound,k.bound]

theorem scale (h : Pays b r x) {a : Hy ℝ} (k : a ≲[b] 1) : Pays b r (a • x) := by
  unfold Pays; vgrow [h.bound,k]

end

variable [∀ [UIdx], InnerProductSpace ℝ E] [∀ [UIdx], InnerProductSpace ℝ F]

theorem inner (h : Pays b r x) (k : Pays b s y) : ⟪x,y⟫_ℝ ≲[b] r*s := by
  ugrow [h.bound,k.bound,
    show Ev (|⟪x,y⟫_ℝ| ≤ ‖x‖ * ‖y‖) from .of_forall (abs_real_inner_le_norm x y)]

theorem adjoint [∀ [UIdx], CompleteSpace E] [∀ [UIdx], CompleteSpace F]
    {a : Family (E →L[ℝ] F)} (h : Pays b r a) : Pays b r (adj a) := by
  unfold Pays
  ugrow [h.bound,show Ev (‖adj a‖ = ‖a‖) from .of_forall (ContinuousLinearMap.adjoint.norm_map _)]

end Pays
end

theorem pay_spans {m K r : Hy ℝ} {g : Hy (Smearing → FieldPair)} {b : Budget}
    (p : Ev (0 < m)) (a : m⁻¹ ≲[b] 1) (k : K ≲[b] 1)
    (h : Ev (Spans m K g))
    {v : Family (Y m)} (proj : Pays b r (adj (project m) v))
    (gau : ∀ ξ : Hy Smearing, Ev (Test (exterior m) ξ) →
      ⟪v,(yCore m).ι (g ξ)⟫_ℝ ≲[b] r * cost m ξ) :
    Pays b r v := by
  obtain ⟨C,c,pos,hC⟩ := b.uniform (Test (exterior m)) (fun ξ => ⟪v,(yCore m).ι (g ξ)⟫_ℝ)
    (fun ξ => r * cost m ξ) gau
  let η : Hy ℝ := ‖adj (project m) v‖ + (C*|r|)
  have i : Ev (m * ‖v‖ ≤ K * η) := by
    filter_upwards [pos,h,hC] with _ cpos s u
    refine s v _ (le_add_of_nonneg_right (mul_nonneg cpos.le (abs_nonneg _))) fun ξ hξ => (u ξ hξ).trans ?_
    have zz : 0 ≤ cost m ξ := Real.sqrt_nonneg _
    rw [abs_mul,abs_of_nonneg zz,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) zz
  have j : η ≲[b] r := by
    unfold η; ugrow [proj.bound,b.bound_one.mpr c]
  unfold Pays
  ugrow [p,a,k,i,j]

namespace Terms
variable {d : Hy Data} {P : Hy (Set Params)} {b : Budget} {F A ε τ pun K : Hy ℝ}
variable {y : Family (Params → Load d.m)}
variable (h : Terms office d P b F A ε τ pun K y)

local notation "crew" => hire d P ε y
local notation "due" => (ε + |τ * A / d.δ|)

include h
theorem part : (ε ≲[b] due) ∧ (τ * (A/d.δ) ≲[b] due) := by
  constructor <;> ugrow [h.accuracy]

section
variable {p : Hy Params} (e : Ev (p ∈ P))
include e

theorem ready : Ev (d.Ready p) := (h.offer p e).neat

theorem pos : Ev (0 < d.m) := (h.ready e).mono Data.Ready.mass

theorem time : Ev (0 < d.δ) := (h.ready e).mono Data.Ready.time

theorem inv : d.m⁻¹ ≲[b] 1 := (h.offer p e).mass

theorem small : d.m ≲ 1 := by
  ugrow [h.pos e,(h.ready e).mono Data.Ready.small]

theorem scale : A ≲[b] A / d.δ := by
  ugrow [(h.offer p e).scale,h.time e]

theorem floor : Footing d.m b := footing (h.pos e) (h.inv e)

theorem crew_OK : Ev (Scripted d P ε y crew) := by
  filter_upwards [(h.floor e).supply,h.compact,h.accuracy,h.smooth] with _ u v w z
  exact scripted u v w z

theorem paying : Ev (d.Paying crew y p) := by
  filter_upwards [e,h.ready e,(h.offer p e).regular,h.crew_OK e,h.smooth,h.constraint] with
    _ i a f k u z
  exact ⟨audit a.mass,a,f,k.ready,u _ i,z _ i⟩

theorem stableAt : Ev (Stable pun K (office.form d p)
    (office.velocity d p) (office.gauge d p)) := (e.and h.stable).mono fun ⟨u,v⟩ => v _ u

theorem jet (n : ℕ) : VJet b n A y p := by
  refine ⟨(h.paying e).mono fun j => j.smooth.self_of_nhds.of_le ?_, h.jets p n e⟩
  exact_mod_cast le_top

theorem value : Pays b (A/d.δ) (y p) :=
  ((h.jet e 1).val).trans (h.scale e)

theorem value_tick : Pays b (A/d.δ) (run d y p) := by
  unfold run Data.speed Pays
  vgrow [(VJet.fderiv (k:=0) (h.jet e 1)).val]

theorem today : Pays b ε ((crew).press (y p) - y p) := by
  unfold Pays; ugrow [((h.crew_OK e).and e).mono (fun ⟨c,k⟩ => c.today _ k)]

theorem rate : Pays b ε ((crew).press (run d y p) - run d y p) := by
  unfold Pays; ugrow [((h.crew_OK e).and e).mono (fun ⟨c,k⟩ => c.rate _ k)]

theorem form : Pays b 1 (office.form d p) := by
  unfold Pays; ugrow [(h.stableAt e).mono Stable.norm_forms,h.limited]

theorem debit : Pays b due (d.debit crew y p) :=
  ((h.form e).snd.app (h.today e).fst).to h.part.1

theorem debitRate : Pays b due (d.debitRate crew y p) := by
  have a : Pays b 1 (office.velocity d p) := by
    unfold Pays; ugrow [(h.stableAt e).mono Stable.norm_velocity,h.limited]
  exact (((a.scale (b.of_bound (h.small e))).snd.app (h.today e).fst).add
    ((h.form e).snd.app (h.rate e).fst)).to h.part.1

theorem projected : Pays b due (adj (project d.m) (d.shortfall crew y pun p)) := by
  have a : Pays b 1 (symp d.m) := by
    unfold Pays; ugrow [(h.stableAt e).mono Stable.norm_symp,h.limited,h.pos e,h.inv e]
  have c : Pays b 1 (Slab.penalty d.m) := by
    unfold Pays; ugrow [(h.stableAt e).mono Stable.norm_penalty]
  have i : Pays b 1 (project d.m) := by
    unfold Pays; ugrow [(h.stableAt e).mono Stable.norm_project]
  have z := (a.app (h.rate e).fst).add ((h.form e).fst.app (h.today e).fst)
  have z := (z.add ((h.form e).snd.adjoint.app (h.today e).snd)).add
    ((c.app (h.today e).fst).scale h.penalty)
  have err : Pays b ε (office.error d pun y p) := h.error p e
  refine (((i.adjoint.app z).add err).to h.part.1).via (.of_forall ?_)
  intro
  unfold Data.shortfall Ops.error defect
  rw [← map_add]
  congr 1
  have q : (run d y p).1 = d.δ⁻¹ • (fderiv ℝ y p (1,0)).1 := by
    rw [run,Data.speed,map_smul]
    rfl
  rw [← q]
  simp only [Prod.fst_sub,Prod.snd_sub,map_sub,smul_sub]
  abel

end

theorem paying_all : Ev (∀ p ∈ P, d.Paying crew y p) := by
  exact ev_forall.mpr fun p => ev_imp.mpr (h.paying)

variable {θ : Hy X4} {t : Hy ℝ}
local notation "sliceP" => d.par θ t
local notation "bg" => d.scene θ
local notation "showU" => d.shoot crew y θ

section
variable (e : Ev (d.par θ t ∈ P))
include e

theorem pack_pool :
    Pool fun (x : Hy X3) w =>
      Owes b (A / d.δ * w) ((bg).pack showU (d.pt sliceP x)) ∧
      Owes b (A / d.δ * w) ((bg).pack (tick showU) (d.pt sliceP x)) := by
  have c := (h.paying e).mono Data.Paying.cast_ok
  pool_with [haul_pool (h.floor e) c _ (h.value e), haul_pool (h.floor e) c _ (h.value_tick e)]
  intro x w u v
  constructor
  · refine Owes.via u ?_
    filter_upwards [h.paying e] with _ k
    rw [k.pt,Data.pack_shoot k.cast_ok k.smooth]
  · refine Owes.via v ?_
    filter_upwards [h.paying e] with _ k
    rw [k.pt, pack_parcel (Scene.smooth_tick (Data.actor k.cast_ok k.smooth).smooth),
      Data.velocity k.cast_ok k.smooth, k.cast_ok.haul]
    rfl

variable {x : Hy X3} (hx : Ev (x ∈ exterior d.m))
include hx
local notation "spot" => d.pt sliceP x

theorem bgRated : Rated bg d.m spot := rated (h.ready e) hx

theorem bgSoil : Soil b bg spot τ :=
  soil (h.ready e) hx (h.density _ _ e hx) (h.density_deriv _ _ e hx)

theorem spotR : R (sp spot) ≲[b] 1 := by
  simpa [Data.pt] using show R x ≲[b] 1 by
    ugrow [h.pos e,h.inv e,(local_bound (h.small e) (hx.mono And.left)).1]

omit hx in theorem u_ok : Ev (SmoothNear showU spot) := by
  filter_upwards [h.paying e] with _ k
  rw [k.pt]
  exact (Data.actor k.cast_ok k.smooth).smooth

end

theorem arrears (e : Ev (sliceP ∈ P)) {ξ : Hy Smearing} (r : Ev (Test (exterior d.m) ξ)) :
    book (exterior d.m) (fun x => d.arrears crew y θ ξ (tx t x)) ≲[b] due * cost d.m ξ := by
  refine book_bound (((h.pack_pool e).and (h.floor e).size).and (antenna_pool (r.mono Test.full))) ?_
  rintro x w ⟨⟨⟨p,q⟩,i⟩,a⟩ hx
  have k := h.bgRated e hx
  have s := h.bgSoil e hx
  have u := h.u_ok (x:=x) e
  let spot : Hy X4 := d.pt sliceP x
  have v : Ev (SmoothNear ξ (sp spot)) := r.mono fun c => .of_forall fun _ => c.smooth.contDiffAt
  have g : Owes b (cost d.m ξ * w) (antenna d.m ξ (sp spot)) := by
    simp only [spot,Data.pt,sp_tx]
    unfold Owes
    ugrow [a (hx.mono And.left),show Ev (1 ≤ R x) from .of_forall (one_le_R _)]
  have loss : R (sp spot)^3 * τ * (cost d.m ξ * w) * (A / d.δ * w)
      ≲[b] due * cost d.m ξ * w^2 := by ugrow [h.part.2,h.spotR e hx]
  have adiv : Owes b ε (EE.Spot.divDen (bg).g (d.src θ) spot) := h.divergence _ _ e hx
  have loss' : R (sp spot)^2 * ε * (cost d.m ξ * w)
      ≲[b] due * cost d.m ξ * w^2 := by ugrow [i hx,h.part.1,h.spotR e hx]
  refine Owes.real (((((k.toll s u v p g).to loss).add
    ((k.fine v g adiv).to loss')).sub ((k.escrow s u v p q g).to loss)).via ?_)
  filter_upwards [h.paying e] with _ j
  rw [← j.pt]
  rfl

theorem full [EE.Theory] (w : Ev (∀ᶠ v in 𝓝 t, d.par θ v ∈ P)) :
    Pays b due (d.debt crew y pun sliceP) := by
  have e := w.mono (fun j => j.self_of_nhds)
  refine Pays.prod (pay_spans (h.pos e) (h.inv e) h.limited
    ((h.stableAt e).mono Stable.spans) (h.projected e) ?_) (h.debit e)
  intro ξ r
  have c := (h.debitRate e).inner (show Pays b _ ((hCore d.m).ι ξ) from
    b.of_bound (h_cost (r.mono Test.full)))
  have g : Pays b (cost d.m ξ) (board d.m (d.ship sliceP ξ)) :=
    b.of_bound (ship_bound (h.ready e) r)
  refine Owes.real ((((Owes.of c).add (.of (h.arrears e r))).sub
    (.of ((h.debit e).inner g.snd))).via ?_)
  filter_upwards [w,h.paying_all,r] with _ j k v
  rw [← Data.pay_ship pun (j.mono fun _ => k _) v, contrast]
  exact add_sub_cancel_right _ _

variable {I : Hy (Set ℝ)} {Z : Hy (X4 → M4)} {J : Hy ℝ} (T : Testing d P b θ I Z J)
include T
local notation "spy" => d.spy θ Z

omit h in
theorem exam : Ev (Exam (exterior d.m) I Z) := by
  filter_upwards [T.smooth,T.compact,T.sub] with _ i j k using ⟨i,j,k⟩

section
variable (ht : Ev (t ∈ I))
include ht

omit h in
theorem testing_near : Ev (∀ᶠ v in 𝓝 t, d.par θ v ∈ P) := by
  filter_upwards [T.times,ht] with _ a c
  exact (a.1.eventually_mem c).mono a.2

omit h in
theorem testing_p : Ev (sliceP ∈ P) := (testing_near T ht).mono fun j => j.self_of_nhds

theorem fly_spy : Ev (Fly (exterior d.m) spy t) :=
  ((h.paying (testing_p T ht)).and (exam T)).mono (fun ⟨u,v⟩ => u.spy v)

theorem spyOK {x : Hy X3} (hx : Ev (x ∈ exterior d.m)) :
    Ev (SmoothNear spy (d.pt sliceP x)) ∧ Owes b J ((bg).pack spy (d.pt sliceP x)) := by
  have e := testing_p T ht
  constructor
  · filter_upwards [h.fly_spy T ht,h.paying e,hx] with _ f k u
    rw [k.pt]
    exact f.at_slice _ u
  · refine (h.bgRated e hx).encode (T.smooth.mono (fun c => .of_forall fun _ => c.contDiffAt))
      (T.bound _ ?_)
    filter_upwards [ht,h.paying e,hx] with _ g k u
    rw [k.pt]
    exact ⟨by simpa using g, by simpa using u⟩

theorem pay_spy : Pays b J (board d.m (sceneAt spy t)) := by
  have e := testing_p T ht
  refine board_pool (.of_forall (fun a => exterior_sub _ a)) ((h.fly_spy T ht).mono Fly.toRide)
    ((h.floor e).size.mono ?_)
  intro x w i hx
  refine (((h.spyOK T ht hx).2).to (by ugrow [i hx])).via ?_
  filter_upwards [h.paying e,h.fly_spy T ht,hx] with _ k f u
  rw [k.pt,pack_parcel (f.at_slice _ u)]
  rfl

theorem curve : book (exterior d.m) (fun x => (bg).curve showU spy (tx t x)) ≲[b] due * J := by
  have e := testing_p T ht
  refine book_bound ((h.pack_pool e).and (h.floor e).size) ?_
  rintro x w ⟨⟨p,-⟩,i⟩ hx
  obtain ⟨c,q⟩ := h.spyOK T ht hx
  refine Owes.real ((((h.bgRated e hx).curve (h.bgSoil e hx) (h.u_ok e) c p q).to
    (by ugrow [i hx,h.spotR e hx,h.part.2])).via ?_)
  filter_upwards [h.paying e] with _ k
  rw [k.pt]

end
theorem weak [EE.Theory] :
    (∫ x, EE.pair (d.residual (office.emit d P ε y) θ x) (Z x)) ≲[b] due * J := by
  let pay : Hy (ℝ → ℝ) := fun v =>
    contrast (d.debt crew y pun (d.par θ v)) (board d.m (sceneAt spy v)) -
    book (exterior d.m) (fun x => (bg).curve showU spy (tx v x))
  have eq : Ev ((∫ x, EE.pair (d.residual (office.emit d P ε y) θ x) (Z x)) =
      2 * book I pay) := by
    filter_upwards [exam T,T.times,h.paying_all] with _ a u k
    exact Data.pay_residual pun a u.1 (fun _ e => k _ (u.2 _ e))
  suffices z : book I pay ≲[b] due * J by ugrow [z,eq]
  refine book_bound (unit_pool (T.times.mono fun u => u.1.measurableSet) T.finite T.length) ?_
  intro v w i e
  have a := h.full (testing_near T e)
  have k := h.pay_spy T e
  exact ((Owes.of (a.fst.inner k.fst)).add (.of (a.snd.inner k.snd)) |>.sub
    (.of (h.curve T e))).real.trans (by ugrow [i e])

end Terms

theorem office_receipt [EE.Theory] {d : Hy Data} {P : Hy (Set Params)} {b : Budget}
    {F A ε τ pun K : Hy ℝ} {y : Family (Params → Load d.m)}
    (h : Terms office d P b F A ε τ pun K y) :
    Receipt d P b A ε τ y (office.emit d P ε y) where
  regular := h.paying_all.mono fun k _ e =>
    (k _ e).ready.regular_delivery (k _ e).cast_ok (k _ e).smooth
  zero := .of_forall (fun _ _ => Data.deliver_zero)
  jets p n e := deliver_price (h.offer p e) (h.ready e) (h.floor e)
    ((h.paying e).mono Data.Paying.cast_ok) n (h.jet e n)
  weak _ _ _ _ T := h.weak T

theorem costs {d : Hy Data} {p : Hy Params} {b : Budget} {F : Hy ℝ}
    (h : Offer office d p b F) : Cost office d p b F :=
  office_cost ((show Ev (d.Ready p) from h.neat).mono fun k => desk k.mass) h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill
