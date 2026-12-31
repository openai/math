module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.WingsSpec
public import OAI.MathematicalPhysics.NewtonianGravity.FastBox
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.ArrReg
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
import OAI.MathematicalPhysics.NewtonianGravity.Superpose
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Hop
import OAI.MathematicalPhysics.NewtonianGravity.Two.KickBasic

/-!
# Crossings between columns and joint sensitivity

Transverse matches via a compact passage are graphs over the wide variables
and parameters, with invertible off-diagonal derivative blocks. We also give
a converse criterion: if one has found a family of genuine passages admitting
all pairs of wide inputs (even at fixed parameters), with differentiable
results, one gets such a transverse crossing.

Then, for families of such return graphs, we show how to realize
the joint rank with a small number of returns.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Detect

open Filter Set Metric
open scoped Topology ContDiff FastNormed FastBox

set_option maxSynthPendingDepth 3

variable {d : ℕ}

section

/-- Square invertibility via zero kernel. -/
theorem invertible {E : Type} [FastBox E] {L : E →L[ℝ] E}
    (h : ∀ v, L v = 0 → v = 0) : L.IsInvertible :=
  Symp.isInvertible_of_injective ((injective_iff_map_eq_zero _).2 h) rfl

-- The key linear algebra. A graph of matched positions under local
-- diffeomorphisms implies twist, and transversality of matching in narrows.
private theorem jacobian {E : Type} [FastBox E]
    {s r X : E × E → E × E}
    (hs : Match.Regular s (0, (X (0, 0)).1))
    (hr : Match.Regular r (0, (X (0, 0)).2))
    (hX : DifferentiableAt ℝ X (0, 0))
    (hm : (fun y => s (y.1, (X y).1)) =ᶠ[𝓝 (0, 0)] fun y => r (y.2, (X y).2)) :
    ((fderiv ℝ (fun v => (X (0, v)).1) 0).IsInvertible ∧
      (fderiv ℝ (fun u => (X (u, 0)).2) 0).IsInvertible) ∧
    (fderiv ℝ (fun x : E × E => s (0, x.1) - r (0, x.2)) (X (0, 0))).IsInvertible := by
  let A := fderiv ℝ s (0, (X (0, 0)).1)
  let B := fderiv ℝ r (0, (X (0, 0)).2)
  let D := fderiv ℝ X (0, 0)
  have J (u v : E) : A (u, (D (u, v)).1) = B (v, (D (u, v)).2) := by
    have H := AutoDiff.diffEq ℝ hm (u, v)
    fd [hs.1, hr.1, hX] at H
    exact H
  have T : (fderiv ℝ (fun v => (X (0, v)).1) 0).IsInvertible := by
    apply invertible
    intro v hv
    fd [hX] at hv
    change (D (0, v)).1 = 0 at hv
    have h := J 0 v
    rw [hv, Prod.mk_zero_zero, map_zero, ← map_zero B] at h
    exact congrArg Prod.fst (hr.2.injective h.symm)
  refine ⟨⟨T, invertible fun u hu => ?_⟩, invertible fun x hx => ?_⟩
  · fd [hX] at hu
    change (D (u, 0)).2 = 0 at hu
    have h := J u 0
    rw [hu, Prod.mk_zero_zero, map_zero, ← map_zero A] at h
    exact congrArg Prod.fst (hs.2.injective h)
  · obtain ⟨v, hv⟩ := T.surjective x.1
    fd [hX] at hv
    change (D (0, v)).1 = x.1 at hv
    fd [hs.1, hr.1] at hx
    have hh : B (0, x.2) = B (v, (D (0, v)).2) := by
      rw [← J, hv]
      exact (sub_eq_zero.mp hx).symm
    obtain ⟨h0, h2⟩ := Prod.mk.inj (hr.2.injective hh)
    subst v
    rw [Prod.mk_zero_zero, map_zero] at hv h2
    exact Prod.ext hv.symm h2

variable {P : Plant d} {k : ℕ} {a : Atom d}

theorem side_bound (b : Bool) (x : PC d) : ‖side b x‖ ≤ ‖x‖ :=
  match b with
  | false => le_max_left _ _
  | true => le_max_right _ _

theorem endpoint_mem (b : Bool) {z : Loc d} {x : PC d}
    (hp : z.1 ∈ P.patch) (hy : ‖z.2‖ < P.R) (hx : ‖x‖ < P.R) :
    endpoint b z x ∈ P.patch ×ˢ P.box :=
  ⟨hp, mem_closedBall_zero_iff.mpr
    (max_le ((side_bound b _).trans hy.le) ((side_bound b _).trans hx.le))⟩

private theorem regular_comp {E F G : Type} [FastBox E] [FastBox F] [FastBox G]
    {f : E → F} {g : F → G} {x : E}
    (hf : Match.Regular f x) (hg : Match.Regular g (f x)) :
    Match.Regular (g ∘ f) x := by
  refine ⟨hg.1.comp x hf.1, ?_⟩
  rw [fderiv_comp x hg.1 hf.1]
  exact hg.2.comp hf.2

private theorem plaque_jac {p : Param} (h : Match.Roots P k) {X : PC d → PC d}
    (ha : a.Legit) (hp : p ∈ P.patch) (hx : ‖X 0‖ < P.R)
    (hcore : Match.root P false (endpoint false (p, 0) (X 0)) ∈ a.core)
    (hX : DifferentiableAt ℝ X 0)
    (hm : ∀ᶠ y in 𝓝 0, residual P a (p, y) (X y) = 0) :
    Twist (fun z => X z.2) (p, 0) ∧
    (fderiv ℝ (residual P a (p, 0)) (X 0)).IsInvertible := by
  let R (b : Bool) (z : PC d) := (Match.root P b (p, z)).2
  have hr (b : Bool) : Match.Regular (R b) (0, side b (X 0)) :=
    h.jac b p hp _ ((side_bound b _).trans hx.le)
  have hreg := ha.valid.2 _ hcore
  have hs : Match.Regular ((a.map.red p) ∘ R false) (0, (X 0).1) :=
    regular_comp (hr false) ⟨hreg.analytic_red.differentiableAt, hreg.invertible_red⟩
  exact (jacobian (X := X) hs (hr true) hX (hm.mono fun _ he => sub_eq_zero.mp he) :)

-- Open persistence helpers.

theorem persists {E F G : Type} [FastBox E] [FastBox F] [FastBox G]
    {f : E → F →L[ℝ] G} {x : E} {n : ℕ∞ω} (hf : ContDiffAt ℝ n f x)
    (h : (f x).IsInvertible) : ∀ᶠ y in 𝓝 x, (f y).IsInvertible :=
  hf.continuousAt (ContinuousLinearEquiv.isOpen.mem_nhds h)

private theorem twist_persists {X : Loc d → PC d} {z : Loc d}
    (hX : ContDiffAt ℝ (k+1) X z) (h : Twist X z) :
    ∀ᶠ w in 𝓝 z, Twist X w := by
  unfold Twist
  refine Eventually.and ?_ ?_
  · refine persists (n := k) ?_ h.1
    cd [hX]
  · refine persists (n := k) ?_ h.2
    cd [hX]

private theorem endpoint_cd (h : Match.Roots P k)
    {z : Loc d} {x : PC d} (b : Bool)
    (hp : z.1 ∈ P.patch) (hy : ‖z.2‖ < P.R) (hx : ‖x‖ < P.R) :
    ContDiffAt ℝ (k+1)
      (fun w : Loc d × PC d => Match.root P b (endpoint b w.1 w.2)) (z, x) := by
  have hf : ContDiffAt ℝ (k+1) (Match.root P b) (endpoint b z x) :=
    h.smooth b _ (endpoint_mem b hp hy hx)
  exact hf.comp (z, x) (f := fun w => endpoint b w.1 w.2) (by unfold endpoint; cd)

theorem Crossing.cd {z : Loc d} {x : PC d}
    (hc : Crossing P a z x) (h : Match.Roots P k) :
    ContDiffAt ℝ (k+1) (Function.uncurry (residual P a)) (z, x) := by
  have he := fun b => endpoint_cd h b (interior_subset hc.params) hc.wide hc.narrow
  have hr := hc.legit.valid.2 _ (interior_subset hc.core)
  unfold residual
  cd [hr.analytic_f, he]

private theorem open_crossing {z : Loc d} {x : PC d}
    (h : Match.Roots P k) (hc : Crossing P a z x) :
    ∀ᶠ w in 𝓝 (z, x), residual P a w.1 w.2 = 0 → Crossing P a w.1 w.2 := by
  have he := endpoint_cd h false (interior_subset hc.params) hc.wide hc.narrow
  have tr : ∀ᶠ w in 𝓝 (z, x), (fderiv ℝ (residual P a w.1) w.2).IsInvertible := by
    refine persists (n := k) ?_ hc.transverse
    cd [hc.cd h]
  have ct := continuousAt_id (x := (z, x))
  filter_upwards [tr,
    ct.fst.fst.eventually (isOpen_interior.eventually_mem hc.params),
    ct.fst.snd.norm.eventually (gt_mem_nhds hc.wide),
    ct.snd.norm.eventually (gt_mem_nhds hc.narrow),
    he.continuousAt.eventually (isOpen_interior.eventually_mem hc.core)]
    with w hw hp hy hx heq eqn
  exact ⟨hc.legit, hc.src, hc.dst, hp, hy, hx, heq, eqn, hw⟩

theorem graphs (h : Match.Roots P k) : Graphs P k := by
  intro a p x hc
  obtain ⟨X, rfl, hX, hsol, hu⟩ :=
    exists_implicit (hc.cd h) (by simp) hc.solve hc.transverse
  have ht : Twist X (p, 0) := by
    have hy : ContinuousAt (fun y : PC d => (p, y)) 0 :=
      continuousAt_const.prodMk continuousAt_id
    exact (plaque_jac (X := fun y => X (p, y)) h hc.legit
      (interior_subset hc.params) hc.narrow (interior_subset hc.core)
      (by cd [hX]) (hy.eventually hsol)).1
  refine ⟨⟨a, X⟩, ⟨hX, Eventually.and ?_ (twist_persists hX ht), ?_⟩, rfl, rfl⟩
  · exact hsol.mp ((continuousAt_id.prodMk hX.continuousAt).eventually
      (open_crossing h hc))
  · exact hu.mono fun _ huw he => (huw.mp he).symm

/-! ## Criterion via actual passages -/

/-- Facts we will use to construct sensitive joins. -/
structure BaseOK (P : Plant d) (k : ℕ) : Prop where
  order : 12 ≤ k
  dim : d = 2 ∨ d = 3
  passage : PassageAPI d
  roots : Match.Roots P k
  center : P.p ∈ interior P.patch
  positive : 0 < P.χ P.p
  analytic : AnalyticAt ℝ P.χ P.p

theorem BaseOK.params (h : BaseOK P k) : P.p.Valid :=
  h.roots.base.params

/-- Input to the port readings on a prospective join. -/
private def slot {E : Type} (p : E → Param) (X : E × PC d → PC d) (b : Bool)
    (z : E × PC d) : Loc d :=
  endpoint b (p z.1, z.2) (X z)

-- Allow varying on a submanifold of parameter space (typically only spin).
variable {E : Type} [FastBox E] {p : E → Param} {e : E} {X : E × PC d → PC d}

private theorem of_passage
    (h : BaseOK P k) (hp : p e = P.p) (cp : ContinuousAt p e)
    (hX : DifferentiableAt ℝ X (e, 0)) (hx : ‖X (e, 0)‖ < P.R)
    {fee : E × PC d → Pair} (cont : ContinuousAt fee (e, 0)) (pos : 0 < (fee (e, 0)).1)
    (horb : ∀ᶠ z in 𝓝 (e, 0),
      OnOrbit P.cut P.cut
        (Match.root P false (slot p X false z)) (Match.root P true (slot p X true z))
        (fee z).1 (fee z).2) :
    ∃ J : Join d, J.At P k P.p ∧ X =ᶠ[𝓝 (e, 0)] fun z => J.X (p z.1, z.2) := by
  have hcen : p e ∈ interior P.patch := hp.symm ▸ h.center
  have hy : ‖(0 : PC d)‖ < P.R := norm_zero.trans_lt ((norm_nonneg _).trans_lt hx)
  have cw : ContinuousAt (fun z : E × PC d => ((p z.1, z.2), X z)) (e, 0) :=
    ((cp.comp (g := p) continuousAt_fst).prodMk continuousAt_snd).prodMk hX.continuousAt
  have cr (b : Bool) : ContinuousAt (fun z => Match.root P b (slot p X b z)) (e, 0) :=
    have he := endpoint_cd (z := (p e, 0)) h.roots b (interior_subset hcen) hy hx
    (he.continuousAt.tendsto.comp cw :)

  -- Recognize all these orbital passes as coming from a single atom.
  obtain ⟨a, ha, hs, hd, hcore, hag⟩ := h.passage.atom horb.self_of_nhds pos
  have sol : ∀ᶠ z in 𝓝 (e, 0), residual P a (p z.1, z.2) (X z) = 0 := by
    filter_upwards [horb, ((cr false).prodMk ((cr true).prodMk cont)).eventually hag] with z ho hf
    exact sub_eq_zero.mpr (congrArg Prod.snd (hf ho).1)

  -- This gives a transverse crossing.
  have cross : Crossing P a (p e, 0) (X (e, 0)) := by
    have cx : ContinuousAt (fun y : PC d => (e, y)) 0 := continuousAt_const.prodMk continuousAt_id
    exact ⟨ha, hs, hd, hcen, hy, hx, hcore, sol.self_of_nhds,
      (plaque_jac (X := fun y => X (e, y)) h.roots ha (interior_subset hcen) hx
        (interior_subset hcore) (by cd [hX]) (cx.eventually sol)).2⟩

  -- Extend to a join.
  obtain ⟨J, hJ, rfl, h0⟩ := graphs h.roots _ _ _ cross
  refine ⟨J, hp ▸ hJ, ?_⟩
  exact sol.mp (cw.eventually (h0 ▸ hJ.unique))

/-- The part we need for getting physical joins. -/
structure Works (P : Plant d) (b : Bool) (H : Harbor)
    (f : Loc d → Port d) (x : Rn d) : Prop where
  narrow : ‖x‖ < P.R
  runs : ∃ fee : Loc d → Pair, ∀ᶠ y in 𝓝 (P.p, 0, x),
    ContinuousAt f y ∧ ContinuousAt fee y ∧
      Match.Reaches P.cut b H (Match.root P b y) (f y) (fee y)

/-- Germ obtained from a match branch on a plaque. -/
structure Arm (P : Plant d) (k : ℕ) (b : Bool) (H : Harbor)
    (f : Loc d → Port d) (x : Rn d) : Prop extends Works P b H f x where
  cd : ContDiffAt ℝ (k+1) f (P.p, 0, x)
  jac : Match.Regular (fun z => f (P.p, z)) (0, x)
  preserves : ∀ᶠ y in 𝓝 (P.p, x),
    Symp.Preserves (P.χ y.1 • std d) (portForm d)
      (fderiv ℝ (fun z => f (y.1, z)) (0, y.2))

variable {b : Bool} {H : Harbor} {x : Rn d}
  {f g : Loc d → Port d}

theorem Works.eventually (h : Works P b H f x) :
    ∀ᶠ y in 𝓝 x, Works P b H f y := by
  obtain ⟨hx, fee, h⟩ := h
  have c : ContinuousAt (fun y => (P.p, (0 : Rn d), y)) x :=
    continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)
  filter_upwards [c.eventually h.eventually_nhds, continuousAt_id.norm.eventually (gt_mem_nhds hx)]
    with y hy hxy using ⟨hxy, fee, hy⟩

theorem BaseOK.arm (h : BaseOK P k) {A : Match.Branch d}
    (ha : A.OnPlaque P b H x) :
    Arm P k b H (A.limit P b) x := by
  obtain ⟨hc, hj, hp, hr⟩ := h.roots.branch ha
  refine ⟨⟨ha.1, fun y => A.fee (Match.root P b y), ?_⟩, hc, hj, hp⟩
  have cost : ContDiffAt ℝ 1 A.fee (Match.root P b (P.p, 0, x)) :=
    ha.2.cost.of_le (by decide)
  have fee := cost.comp _ (h.roots.base.smooth b ha.1)
  filter_upwards [hr,
    (hc.of_le (m := 1) le_add_self).eventually (by decide),
    fee.eventually (by decide)] with y hy hc' hf
  exact ⟨hc'.continuousAt, hf.continuousAt, hy⟩

section

variable {T : Type} [TopologicalSpace T]

/-- Link between the shores at ports U and V over a parameter family. -/
def Link (H : Harbor) (l : Filter T) (q : T → Param) (U V : T → Port d) : Prop :=
  (∀ᶠ z in l, ContinuousAt q z ∧ (q z).mass.Pos) →
  (∀ᶠ z in l, ContinuousAt U z ∧ Match.safe H (q z) (U z)) →
  (∀ᶠ z in l, ContinuousAt V z ∧ Match.safe H (q z) (V z)) →
  FlowsAlong l (fun z => (q z).mass) (fun _ => -1/2)
    (fun z => Match.shore false H (q z) (U z))
    (fun z => Match.shore true H (q z) (V z))

end

private theorem compose_legs (h : BaseOK P k) {q : Param} {s r : PC d}
    {U V : Port d} {α β γ : Pair}
    (hq : q.mass.Pos)
    (hs : Match.Reaches P.cut false H (q, s) U α)
    (hm : Hop q.mass (-1/2) (Match.shore false H q U) (Match.shore true H q V) β)
    (hpos : 0 < β.1)
    (hr : Match.Reaches P.cut true H (q, r) V γ) :
    let fee := α + β + -γ
    0 < fee.1 ∧ OnOrbit P.cut P.cut (q, s) (q, r) fee.1 fee.2 :=
  ⟨add_pos (add_pos hs.strict hpos) hr.strict,
    (h.passage.iff_hop hs.src hr.src rfl).2
      ((hs.hop.trans hm hq h.dim).trans (hr.hop.symm hq h.dim) hq h.dim)⟩

private theorem legs (hp : p e = P.p) (cp : ContDiffAt ℝ 1 p e)
    (hX : ContDiffAt ℝ 1 X (e, 0))
    (hw : Works P b H f (side b (X (e, 0)))) :
    let U z := f (slot p X b z)
    (∀ᶠ z in 𝓝 (e, 0), ContinuousAt U z ∧ Match.safe H (p z.1) (U z)) ∧
    ∃ fee, ContinuousAt fee (e, 0) ∧ ∀ᶠ z in 𝓝 (e, 0),
      Match.Reaches P.cut b H (Match.root P b (slot p X b z)) (U z) (fee z) := by
  obtain ⟨fee, hr⟩ := hw.runs
  have cs : ContDiffAt ℝ 1 (slot p X b) (e, 0) := by
    unfold slot endpoint; cd [cp, hX]
  rw [← hp, ← map_zero (side (d := d) b)] at hr
  have hh := cs.continuousAt.eventually hr
  refine ⟨?_, (fun z => fee (slot p X b z)),
    hh.self_of_nhds.2.1.comp cs.continuousAt, hh.mono fun _ hz => hz.2.2⟩
  filter_upwards [hh, cs.eventually (by decide)] with z hz hc
  exact ⟨hz.1.comp hc.continuousAt, hz.2.2.dst⟩

/-- A family X of solved narrows, with link guaranteed on port readings,
gives a join or the restriction of one. -/
theorem BaseOK.solve (h : BaseOK P k)
    (hp : p e = P.p) (cp : ContDiffAt ℝ 1 p e)
    (hX : ContDiffAt ℝ 1 X (e, 0))
    (hs : Works P false H f (X (e, 0)).1)
    (hr : Works P true H g (X (e, 0)).2)
    (link : Link H (𝓝 (e, 0)) (fun z => p z.1)
      (fun z => f (p z.1, z.2.1, (X z).1))
      (fun z => g (p z.1, z.2.2, (X z).2))) :
    ∃ J : Join d, J.At P k P.p ∧ X =ᶠ[𝓝 (e, 0)] fun z => J.X (p z.1, z.2) := by
  obtain ⟨hU, α, cα, hα⟩ := legs hp cp hX hs
  obtain ⟨hV, γ, cγ, hγ⟩ := legs hp cp hX hr
  have c : ContDiffAt ℝ 1 (fun z : E × PC d => p z.1) (e, 0) := by cd [cp]
  have pe : (p e).Valid := hp.symm ▸ h.params
  have hm := c.continuousAt.eventually (Param.isOpen_valid.eventually_mem pe)
  obtain ⟨β, hβ⟩ := link
    (((c.eventually (by decide)).and hm).mono fun _ hz => ⟨hz.1.continuousAt, hz.2.2⟩)
    hU hV
  let fee z := α z + β z + -γ z
  have horb : ∀ᶠ z in 𝓝 (e, 0),
      0 < (fee z).1 ∧ OnOrbit P.cut P.cut
        (Match.root P false (slot p X false z)) (Match.root P true (slot p X true z))
        (fee z).1 (fee z).2 := by
    filter_upwards [hm, hα, hβ, hγ] with z hz hx hy hw
    exact compose_legs h hz.2 hx hy.2.1 hy.2.2 hw
  exact of_passage h hp cp.continuousAt (hX.differentiableAt one_ne_zero)
    (max_lt hs.narrow hr.narrow) (fee := fee)
    ((cα.add hβ.self_of_nhds.1).add cγ.neg)
    horb.self_of_nhds.1 (horb.mono fun _ ho => ho.2)

end

/-!
## Rank

* A selection lemma (also used later for finite-depth measurements)
  and the reservation of test grids.
* Putting together a set of three joins with joint sensitivity from
  one join detecting spin and the knowledge that there is no invisible
  tangent with mass component.
* Persistence of rank.
-/

open scoped FastBoxCLM
open Module (finrank)

/-- Pick one test per role when tests distinguish and there are enough roles. -/
theorem greedy {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} {A : Fin m → Type*} (hne : ∀ i, Nonempty (A i))
    (S : ∀ i, A i → Submodule ℝ E)
    (W : Submodule ℝ E) (hd : finrank ℝ W ≤ m)
    (sep : ∀ i, ∀ v ∈ W, (∀ a, v ∈ S i a) → v = 0) :
    ∃ a : ∀ i, A i, ∀ v ∈ W, (∀ i, v ∈ S i (a i)) → v = 0 := by
  induction m generalizing W with
  | zero =>
    rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hd)]
    exact ⟨fun i => Fin.elim0 i, fun _ h _ => h⟩
  | succ m ih =>
    rcases eq_or_ne W ⊥ with rfl | h
    · exact ⟨fun i => (hne i).some, fun _ hv _ => hv⟩
    obtain ⟨v, hv, hne'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    obtain ⟨a, ha⟩ := not_forall.mp (mt (sep 0 v hv) hne')
    have hlt : W ⊓ S 0 a < W := lt_of_le_not_ge inf_le_left fun g => ha (g hv).2
    have d := Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨b, hb⟩ := ih (fun i => hne i.succ) (fun i => S i.succ) (W ⊓ S 0 a)
      (Nat.le_of_lt_succ (d.trans_le hd)) (fun i u hu => sep i.succ u hu.1)
    exact ⟨Fin.cons a b, fun u hu g => hb u ⟨hu, g 0⟩ fun i => g i.succ⟩

theorem reserve : Reservation := by
  intro d U h
  let A (i : Node d) := {z : PC d // z ∈ interior (U i) ∧ DyadPoint z}
  have hne (i) : Nonempty (A i) := by
    obtain ⟨z, hz⟩ := DyadPoint.dense.inter_open_nonempty _ isOpen_interior (h i)
    exact ⟨⟨z, hz⟩⟩
  let S (i) (z : A i) : Submodule ℝ (ℝ × (PC d →L[ℝ] ℝ)) :=
    LinearMap.ker (LinearMap.fst .. + (ContinuousLinearMap.apply ℝ ℝ z.val).toLinearMap.comp
      (LinearMap.snd ..))
  have hd : finrank ℝ (ℝ × (PC d →L[ℝ] ℝ)) ≤ 2*d+1 := by
    rw [Module.finrank_prod, Symp.finrank_dual, Module.finrank_prod,
      Module.finrank_fintype_fun_eq_card, Module.finrank_self, Fintype.card_fin]
    omega
  have sep (i) (v) (hv : ∀ a, v ∈ S i a) : v = 0 := by
    rcases v with ⟨r, f⟩
    obtain ⟨z, hz⟩ := h i
    have he : EqOn (fun y => r + f y) (fun _ => 0)
        (interior (U i) ∩ {y | DyadPoint y}) :=
      fun y hy => hv ⟨y, hy⟩
    have hc := he.closure (continuous_const.add f.continuous) continuous_const
    have hev : (fun y => r + f y) =ᶠ[𝓝 z] fun _ => 0 :=
      (isOpen_interior.eventually_mem hz).mono fun y hy =>
        hc (isOpen_interior.inter_closure ⟨hy, DyadPoint.dense y⟩)
    have hf : f = 0 := by
      simpa only [fderiv_const_add, f.fderiv, fderiv_fun_const, Pi.zero_apply] using
        hev.fderiv_eq (𝕜 := ℝ)
    subst f
    exact Prod.ext ((add_zero r).symm.trans hev.self_of_nhds) rfl
  obtain ⟨a, ha⟩ := greedy hne S ⊤ (Submodule.finrank_le _ |>.trans hd)
    (fun i v _ => sep i v)
  exact ⟨fun i => (a i).val,
    fun r f h0 => Prod.mk.inj (ha (r, f) trivial h0),
    fun i => interior_subset (a i).property.1,
    fun i j => ⟨(a i).property.2.1 j, (a i).property.2.2 j⟩⟩

/-! ### Invisible vectors -/

section

variable {F : Type} [FastBox F]
  {X Y : Loc d → F} {p v : Param}

/-- Joint value-and-wide-derivative measurement, as a linear map.
See `jet_apply`. -/
def jetMap (X : Loc d → F) (p : Param) : Param →L[ℝ] F × (PC d →L[ℝ] F) :=
  let J := fderiv ℝ X (p, 0)
  let H := fderiv ℝ (fderiv ℝ X) (p, 0)
  let G := (H.comp (.inr ℝ _ _)).flip
  (J.prod G).comp (.inl ℝ _ _)

theorem jet_apply (hX : ContDiffAt ℝ 2 X (p, 0)) (v : Param) :
    jetMap X p v =
      (fderiv ℝ X (p, 0) (v, 0), fderiv ℝ (fun y => fderiv ℝ X (p, y) (v, 0)) 0) := by
  refine Prod.ext rfl (ContinuousLinearMap.ext fun u => ?_)
  fd rhs [hX]
  rfl

theorem invisible_iff (hX : ContDiffAt ℝ 2 X (p, 0)) :
    Invisible X p v ↔ jetMap X p v = 0 := by
  rw [jet_apply hX]
  symm
  exact Prod.ext_iff

theorem Invisible.smul (h : Invisible X p v) (hX : ContDiffAt ℝ 2 X (p, 0)) (t : ℝ) :
    Invisible X p (t • v) :=
  (invisible_iff hX).mpr ((jetMap X p).ker.smul_mem t ((invisible_iff hX).mp h))

theorem Invisible.congr (h : Invisible X p v) (e : X =ᶠ[𝓝 (p, 0)] Y) :
    Invisible Y p v := by
  have hy : ContinuousAt (fun y : PC d => (p, y)) 0 :=
    continuousAt_const.prodMk continuousAt_id
  have hev : (fun y => fderiv ℝ Y (p, y) (v, 0)) =ᶠ[𝓝 0]
      fun y => fderiv ℝ X (p, y) (v, 0) := by
    filter_upwards [hy.eventually e.eventually_nhds] with y ey
    change X =ᶠ[𝓝 (p, y)] Y at ey
    rw [ey.fderiv_eq]
  exact ⟨hev.self_of_nhds.trans h.1, hev.fderiv_eq.trans h.2⟩

theorem Invisible.clm {G : Type} [FastBox G]
    (h : Invisible X p v) (hX : ContDiffAt ℝ 2 X (p, 0)) (L : F →L[ℝ] G) :
    Invisible (fun z => L (X z)) p v := by
  have hy : ContinuousAt (fun y : PC d => (p, y)) 0 :=
    continuousAt_const.prodMk continuousAt_id
  let S (y : PC d) := fderiv ℝ X (p, y) (v, 0)
  have hev : (fun y => fderiv ℝ (fun z => L (X z)) (p, y) (v, 0)) =ᶠ[𝓝 0] L ∘ S := by
    filter_upwards [hy.eventually (hX.eventually (by decide))] with y ey
    dsimp only [Function.comp_apply, S]
    fd lhs [ey]
  have hs : DifferentiableAt ℝ S 0 := by unfold S; cd [hX]
  refine ⟨?_, hev.fderiv_eq.trans ?_⟩
  · fd [hX]
    rw [h.1, map_zero]
  · have hs' : fderiv ℝ S 0 = 0 := h.2
    rw [fderiv_comp _ L.differentiableAt hs, hs', ContinuousLinearMap.comp_zero]

theorem visible_eventually (h : ¬ Invisible X p v)
    (hX : ContDiffAt ℝ 2 X (p, 0)) :
    ∀ᶠ z in 𝓝 (p, v), ¬ Invisible X z.1 z.2 := by
  let f (z : Param × Param) :=
    (fderiv ℝ X (z.1, 0) (z.2, 0),
      fderiv ℝ (fun y => fderiv ℝ X (z.1, y) (z.2, 0)) 0)
  have hc : ContDiffAt ℝ 0 f (p, v) := by unfold f; cd [hX]
  have iff (z) : f z ≠ 0 ↔ ¬ Invisible X z.1 z.2 := not_congr Prod.ext_iff
  exact (hc.continuousAt.eventually_ne ((iff (p, v)).mpr h)).mono fun z => (iff z).mp

theorem visible_near (h : ¬ Invisible X p v) (hX : ContDiffAt ℝ 2 X (p, 0)) :
    ∀ᶠ q in 𝓝 p, ¬ Invisible X q v :=
  (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (visible_eventually h hX)

end

variable {P : Plant d} {k : ℕ} {J : Join d} {p : Param}

theorem Join.At.eventually (h : J.At P k p) :
    ∀ᶠ q in 𝓝 p, J.At P k q := by
  have hk : (k : ℕ∞ω) + 1 ≠ ∞ := by
    rw [← Nat.cast_add_one]
    exact (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _)).ne
  have hp : Tendsto (fun q => (q, (0 : PC d))) (𝓝 p) (𝓝 (p, 0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [hp.eventually (h.cd.eventually hk),
    hp.eventually h.graph.eventually_nhds,
    (hp.prodMk_nhds (h.cd.continuousAt.tendsto.comp hp)).eventually h.unique.eventually_nhds]
    with q hc hg hu using ⟨hc, hg, hu⟩

theorem Join.At.cross (h : J.At P k p) :
    Crossing P J.atom (p, 0) (J.X (p, 0)) :=
  h.graph.self_of_nhds.1

theorem Join.At.twist (h : J.At P k p) : Twist J.X (p, 0) :=
  h.graph.self_of_nhds.2

theorem Join.At.two (h : J.At P k p) (hk : 12 ≤ k) :
    ContDiffAt ℝ 2 J.X (p, 0) :=
  h.cd.of_le (by exact_mod_cast (show 2 ≤ k + 1 by omega))

theorem Rank.eventually {J : Fin 3 → Join d} (h : Rank P J p) (hk : 12 ≤ k)
    (hJ : ∀ j, (J j).At P k p) (hc : AnalyticAt ℝ P.χ p) :
    ∀ᶠ q in 𝓝 p, (∀ j, (J j).At P k q) ∧ Rank P J q := by
  have hs : ∀ᶠ q in 𝓝 p, ∀ v ∈ sphere 0 1, ∃ j, ¬ Invisible (J j).X q v := by
    apply (isCompact_sphere ..).eventually_forall_of_forall_eventually
    intro v hv
    have hne : v ≠ 0 := by rintro rfl; simp at hv
    obtain ⟨j, hj⟩ := not_forall.mp (mt (h.joint v) hne)
    exact (visible_eventually hj ((hJ j).two hk)).mono fun _ he => ⟨j, he⟩
  have hf := ((hJ 0).two hk).fst
  have hw := (hc.contDiffAt.comp (p, 0) contDiffAt_fst).smul hf
  filter_upwards [eventually_all.mpr (fun j => (hJ j).eventually),
    visible_near h.spin hf, visible_near h.weighted hw, hs] with q hj h1 h2 h3
  refine ⟨hj, ?_, h1, h2⟩
  intro v hv
  by_contra hne
  obtain ⟨j, hnot⟩ := h3 (‖v‖⁻¹ • v) (by
    simp [norm_smul, norm_ne_zero_iff.mpr hne])
  exact hnot ((hv j).smul ((hj j).two hk) _)

/-- The mass part of parameter detection. -/
def MassRank (P : Plant d) (k : ℕ) : Prop :=
  ∀ v, (∀ J : Join d, J.At P k P.p → Invisible J.X P.p v) → v.2 = 0

/-- The spin part of parameter detection. -/
def SpinRank (P : Plant d) (k : ℕ) : Prop :=
  ∃ J : Join d, J.At P k P.p ∧ ¬ Invisible (fun z => (J.X z).1) P.p ej ∧
    ¬ Invisible (fun z => P.χ z.1 • (J.X z).1) P.p ej

theorem rank (hk : 12 ≤ k) (hm : MassRank P k) (hs : SpinRank P k)
    (hc : AnalyticAt ℝ P.χ P.p) :
    ∃ J : Fin 3 → Join d, ∀ᶠ p in 𝓝 P.p, (∀ j, (J j).At P k p) ∧ Rank P J p := by
  obtain ⟨J, hj, h1, h2⟩ := hs
  let W := (jetMap J.X P.p).ker
  have hj2 := hj.two hk
  have hn : ej ∉ W := by
    intro he
    exact h1 (((invisible_iff hj2).mpr he).clm hj2 (ContinuousLinearMap.fst ℝ _ _))
  have hd : finrank ℝ W ≤ 2 := by
    have hw : W ≠ ⊤ := fun h => hn (h.symm ▸ trivial)
    have hlt := Submodule.finrank_lt hw
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at hlt
    exact Nat.le_of_lt_succ hlt
  let A := {J : Join d // J.At P k P.p}
  let S (a : A) := (jetMap a.val.X P.p).ker
  have iff (a : A) (v) : Invisible a.val.X P.p v ↔ v ∈ S a :=
    invisible_iff (a.property.two hk)
  have sep (v) (hv : v ∈ W) (h : ∀ a, v ∈ S a) : v = 0 := by
    have he : v.2 = 0 := hm v fun K hK => (iff ⟨K, hK⟩ v).mpr (h _)
    refine Prod.ext ?_ he
    change v.1 = 0
    by_contra hne
    have eqn : v.1⁻¹ • v = ej :=
      Prod.ext (inv_mul_cancel₀ hne) (by change v.1⁻¹ • v.2 = 0; rw [he, smul_zero])
    exact hn (eqn ▸ W.smul_mem _ hv)
  have hne : Nonempty A := ⟨⟨J, hj⟩⟩
  obtain ⟨a, ha⟩ := greedy (fun _ => hne) (fun _ => S) W hd (fun _ => sep)
  let K : Fin 3 → A := Fin.cons ⟨J, hj⟩ a
  have hr : Rank P (fun j => (K j).val) P.p := by
    refine ⟨?_, h1, h2⟩
    intro v hv
    exact ha v ((invisible_iff hj2).mp (hv 0)) fun i => (iff (a i) v).mp (hv i.succ)
  exact ⟨_, hr.eventually hk (fun j => (K j).property) hc⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Detect
