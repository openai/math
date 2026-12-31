module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Far.RInfinityDeck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRInfinityVisibility
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalGlobalDef
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.RInfinityVariation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicTransport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalNormal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGlueLemmas

/-!
# Causal compactification and first arrivals (V.R2.5–6)

Use the collar and generators of `Deck`. `Coast` gives control
of the transition from spacetime to collar, including access.

* `Coast.signal`: every event visible.
* `Coast.earliest`: on any accessible generator the first arrival
  exists and is realized by a light ray.
* `Coast.final`: from late emissions only late arrivals.
* `Coast.noTrap`: no weakly trapped surfaces; apply `Variation`
  after finding arrivals minimizing retarded time.

Application to bridge hypotheses (`Sea`) is in `Result`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Far

set_option autoImplicit false

noncomputable section

open Set Filter Topology

open scoped Accelerate

section

open Cyl (rad)
open Opt

variable {S : ST} {F : Far} {d k : ℝ} {x y : X 4} {a b l u : ℝ} {place : X 4 → S}
  {p q : S}

/-!
## Causality in the rectangular collar
-/

namespace Room
variable (h : F.Room d k)
include h

lemma to_shore : (F.collar k).ConeEmb (F.shore d) id :=
  (ST.pieceCoordIncl (k := 1) h.thick h.thick_domain h.dom).coneEmb h.reg_conformal h.shore_reg

lemma to_deck : (F.core k).ConeEmb (F.collar k) id := by
  have piece : (ST.coord (F.strip k) F.h τ).Piece (F.collar k) 1 id :=
    ST.pieceCoordIncl thick_strip h.thick strip_deck
  have emb := piece.emb.of_le (show 1 ≤ _ from by decide)
  refine ⟨emb, fun x hx => ?_⟩
  have e : (F.core k).diff (F.collar k).toAtlas id x = Mat.one 4 :=
    (Atlas.diff_euclid hx (strip_deck hx)).trans (eJac_id thick_strip hx)
  have f := h.future_g (h.dom_strip hx) hx.1.2
  refine ⟨⟨emb.toMap.mapAt hx, by rw [e]; simp, ?_⟩, ?_⟩
  · intro v hv; rw [e, Mat.one_mv]; exact (f v).mp hv
  · intro v hv; rw [e, Mat.one_mv] at hv; exact (f v).mpr hv

lemma shore (xy : (F.collar k).Le x y) : (F.shore d).Le x y :=
  h.to_shore.le h.reg_conformal h.shore_reg xy

lemma head_le (xy : (F.collar k).Le x y) : x 0 ≤ y 0 := h.shore_time (h.shore xy)
lemma ret_le (xy : (F.collar k).Le x y) : ret x ≤ ret y := h.shore_ret (h.shore xy)

lemma strip_past (xy : (F.collar k).Le x y) (hy : y ∈ F.strip k) : x ∈ F.strip k :=
  ⟨⟨xy.left.1, (h.head_le xy).trans_lt hy.1.2⟩, xy.left.2.2⟩

lemma strip_convex : (F.collar k).CausalConvex (F.strip k) :=
  fun _ _ _ _ hz _ yz => h.strip_past yz hz

lemma to_core (xy : (F.collar k).Le x y) (hy : y ∈ F.strip k) : (F.core k).Le x y := by
  have hx := h.strip_past xy hy
  apply (h.to_deck.leIn h.core_one h.reg_conformal Subset.rfl hx hy).mp
  rw [image_id]
  exact h.strip_convex.leIn hx hy xy

lemma tempo (hx : x ∈ F.deck k) : (F.collar k).TempoAt clock x :=
  (h.shore_tempo _ (h.dom hx)).comp (S := F.collar k) (T := F.shore d) (f := id)
    h.reg_conformal h.shore_reg hx (h.to_shore.coneMapAt hx)

end Room

/-! Compact blocks and sections. -/

def block (a b l u : ℝ) :=
  {x : X 4 | x 0 ∈ Icc a b ∧ ret x ∈ Icc l u}

lemma closed_block : IsClosed (block a b l u) :=
  (isClosed_Icc.preimage (continuous_apply 0)).inter (isClosed_Icc.preimage continuous_ret)

lemma block_deck (ha : -F.gate < a) (hb : b ≤ 0) (hu : u < -1+k) :
    block a b l u ⊆ F.deck k :=
  fun _ hx => ⟨ha.trans_le hx.1.1, hx.1.2.trans hb, ret_lt.mp (hx.2.2.trans_lt hu)⟩

lemma block_strip (ha : -F.gate < a) (hb : b < 0) (hu : u < -1+k) :
    block a b l u ⊆ F.strip k :=
  fun _ hx => ⟨⟨ha.trans_le hx.1.1, hx.1.2.trans_lt hb⟩, ret_lt.mp (hx.2.2.trans_lt hu)⟩

namespace Room
variable (h : F.Room d k)
include h

lemma compact_block (sub : block a b l u ⊆ F.deck k) : IsCompact (block a b l u) :=
  (F.compact_trunc d l).of_isClosed_subset closed_block
    (fun _ hx => ⟨h.dom (sub hx), hx.2.1⟩)

lemma convex_block : (F.collar k).CausalConvex (block a b l u) :=
  fun _ _ _ hx hz xy yz => ⟨⟨hx.1.1.trans (h.head_le xy), (h.head_le yz).trans hz.1.2⟩,
    hx.2.1.trans (h.ret_le xy), (h.ret_le yz).trans hz.2.2⟩

lemma compact_le (sub : block a b l u ⊆ F.deck k) :
    IsCompact {z : X 4 × X 4 | (F.collar k).LeIn (block a b l u) z.1 z.2} :=
  ST.compact_leIn h.reg_conformal sub (h.compact_block sub)
    (fun _ hx => h.tempo (sub hx))

lemma lc (hx : x ∈ F.deck k) : (F.collar k).LCAt x := by
  have basis := (Metric.nhds_basis_closedBall (x := x)).inf_principal (F.domain d)
  obtain ⟨r, pos, sub⟩ := basis.mem_iff.mp (h.rel.2 x hx)
  exact ⟨_, nhdsWithin_mono x h.dom (basis.mem_of_mem pos), sub,
    (isCompact_closedBall x r).inter_right (F.closed_domain d)⟩

omit h in
lemma interior_strip (hx : x ∈ F.strip k) : (F.collar k).Interior x :=
  Atlas.interior_euclid.mpr (interior_maximal strip_deck open_strip hx)

lemma gated : (F.collar k).Gated := by
  intro x hx
  refine .inr ⟨h.lc hx, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy z zy
  rcases hy.2.1.lt_or_eq with neg | zero
  · exact interior_strip ⟨⟨hy.1, neg⟩, hy.2.2⟩
  exfalso
  refine ST.not_lt_of_barrier (f := F.omega) h.reg_conformal.rev ?_ ?_ ?_ zy
  · exact (Atlas.funcAt_euclid hy).mpr ⟨_, EventuallyEq.refl _ _,
      eventually_mem_nhdsWithin.mono fun _ hw => h.c_omega (h.dom hw)⟩
  · rw [OK.omega_zero F zero]
    exact eventually_mem_nhdsWithin.mono fun _ hw => (h.nonneg hw.2.2).mpr hw.2.1
  · intro v hv
    have n := h.normal_light (h.dom hy)
    have o := (h.optics (h.dom hy)).oriented
    rw [Atlas.deriv_euclid hy, eDeriv_of_cAt h.thick hy (h.c_omega (h.dom hy)),
      ← h.normal_bil (h.dom hy), o.isMetric.symm.bil]
    have := o.rev.bil_neg hv n.neg.future n.neg.ne
    simpa using this

end Room

/-- Vertical motion in the rectangle, generating causal paths
of constant retarded time. -/
@[expose] public def move (x : X 4) (t : ℝ) := X.cons t (X.tail x)

@[simp] public lemma move_head : move x a 0 = a := X.cons_zero _ _
@[simp] public lemma move_self : move x (x 0) = x := X.cons_tail x
@[simp] public lemma move_move : move (move x a) b = move x b := by simp [move]
@[simp] public lemma move_rad : rad (move x a) = rad x := by simp [move, rad]
@[simp] public lemma move_ret : ret (move x a) = ret x := by simp [move, ret]

public lemma move_cont : Continuous (Function.uncurry move) := by
  unfold Function.uncurry move
  fun_prop

public lemma move_strip (hx : x ∈ F.deck k) (ha : a ∈ Ioo (-F.gate) 0) : move x a ∈ F.strip k :=
  ⟨by simpa, by simpa using hx.2.2⟩

public lemma move_top (hx : x ∈ F.deck k) : move x 0 ∈ top k :=
  ⟨move_head, by simpa using ret_lt.mpr hx.2.2⟩

def up : X 4 := X.cons 1 0

lemma move_deriv : HasDerivAt (move x) up a := by
  apply hasDerivAt_pi.mpr
  intro i
  cases i using Fin.cases with
  | zero => simpa [up] using hasDerivAt_id' a
  | succ i =>
    simpa [up, move] using hasDerivAt_const a ((X.tail x) i)

namespace Room
variable (h : F.Room d k)
include h

lemma up_future (hx : x ∈ F.deck k) : (F.collar k).Future x up := by
  have p := neg_pos.mpr (h.ret_neg (h.dom hx))
  have f := (h.optics (h.dom hx)).lightlike_L.future.smul (inv_pos.mpr p).le
  rwa [L, ← X.cons_smul, inv_mul_cancel₀ p.ne', smul_zero] at f

public lemma ascend (hx : x ∈ F.deck k) : (F.collar k).Le x (move x 0) := by
  have m : MapsTo (move x) (Icc (x 0) 0) (F.deck k) :=
    fun _ ht => ⟨by simpa using hx.1.trans_le ht.1, by simpa using ht.2, by simpa using hx.2.2⟩
  have c := ST.Causal.of_tangent h.reg_conformal ordConnected_Icc
    (v := fun _ => up) (Atlas.tangent_euclid.mpr ⟨m, fun _ _ => move_deriv.hasDerivWithinAt⟩)
    (fun _ ht => h.up_future (m ht))
  simpa using c.le_icc hx.2.1

/-!
### Causal paths on the edge

To show they preserve generator labels, add a small positive multiple of
ret to a label function, giving strictly positive normal derivative.
Then add a sufficiently large multiple of -omega at each point to get
a temporal test there.
-/

lemma penalize (hx : x ∈ F.deck k) {g : X 4 → ℝ} (hg : CAt 1 g x)
    (hp : 0 < fderiv ℝ g x (F.normal x)) :
    ∃ c : ℝ, (F.collar k).TempoAt (g - c • F.omega) x := by
  let n := F.normal x
  let w := gradVec F.h g x
  have bw : ∀ v, (F.h x).bil w v = fderiv ℝ g x v := Conf.grad_bil (h.m_at (h.dom hx)) g
  have o := (h.optics (h.dom hx)).oriented
  have l : Lightlike (F.h x) (τ x) n := h.normal_light (h.dom hx)
  have pos : 0 < (F.h x).bil w n := (bw n).symm ▸ hp
  obtain ⟨c, big⟩ := exists_gt ((F.h x).bil w w / (2 * (F.h x).bil w n))
  rw [div_lt_iff₀ (by positivity)] at big
  have e := o.isMetric.symm.bil n w
  have sq : (F.h x).bil (c • n - w) (c • n - w) < 0 := by
    simp only [Mat.bil_sub_left, Mat.bil_sub_right, Mat.bil_smul_left,
      Mat.bil_smul_right, l.1, e, smul_eq_mul]
    linarith only [big]
  have f := o.future_of_neg l.future sq.le (by simpa [Mat.bil_sub_right, l.1, e])
  have t : Timelike (F.h x) (τ x) (c • n - w) := by
    refine ⟨sq, o.dot_pos f ?_⟩
    intro E
    simp [E] at sq
  have co := h.c_omega (k := 1) (h.dom hx)
  refine ⟨c, (ST.tempoAt_coord h.reg_conformal hx (hg.sub (co.const_smul c))).mpr ?_⟩
  intro v hv ne
  change 0 < fderiv ℝ (g - c • F.omega) x v
  rw [fderiv_sub hg.diff1 (co.diff1.const_smul c),
    fderiv_const_smul co.diff1, sub_apply, smul_apply]
  simpa [Mat.bil_sub_left, sub_neg, sub_pos, bw, n, h.normal_bil (h.dom hx)] using o.bil_neg t hv ne

lemma top_future (xy : (F.collar k).Le x y) (hx : x ∈ top k) : y ∈ top k :=
  ⟨le_antisymm xy.right.2.1 (hx.1 ▸ h.head_le xy), ret_lt.mpr xy.right.2.2⟩

lemma top_inc (xy : (F.collar k).Le x y) (hx : x ∈ top k) {g : X 4 → ℝ}
    (hg : ∀ z ∈ top k, CAt 1 g z ∧ 0 < fderiv ℝ g z (F.normal z)) :
    g x ≤ g y := by
  obtain ⟨p, c, _, rfl, rfl⟩ := xy
  have top' : MapsTo p (Icc 0 1) (top k) :=
    fun _ ht => h.top_future (c.le ht.1 (Icc_subset_Icc_right ht.2)) hx
  apply ST.propagate_rel (fun s t => g (p s) ≤ g (p t)) zero_le_one
    (fun _ _ _ _ _ => le_trans)
  intro t ht
  obtain ⟨a, b⟩ := hg _ (top' ht)
  obtain ⟨j, test⟩ := h.penalize (c.maps ht) a b
  obtain ⟨U, un, m⟩ := c.test t ht _ test
  have tu := mem_of_mem_nhdsWithin ht un
  filter_upwards [self_mem_nhdsWithin, un] with s hs su
  have zero := OK.omega_zero F (top' ht).1
  have zero' := OK.omega_zero F (top' hs).1
  exact ⟨fun le => by simpa [zero, zero'] using m su tu le,
    fun le => by simpa [zero, zero'] using m tu su le⟩

theorem label_eq (xy : (F.collar k).Le x y) (hx : x ∈ top k) : F.label x = F.label y := by
  ext i
  let L : X 3 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have test (a : ℝ) : ret x + a * F.label x i ≤ ret y + a * F.label y i := by
    apply h.top_inc (g := ret + a • (L ∘ F.label)) xy hx
    intro z hz
    have zt := top_mono h.le hz
    have zd := h.top_dom zt
    have cr := h.c_ret (k := 1) zd
    have cl := h.label_reg zt
    have cp : CAt 1 (L ∘ F.label) z := L.contDiff.contDiffAt.comp _ cl
    refine ⟨cr.add (cp.const_smul a), ?_⟩
    rw [fderiv_add cr.diff1 (cp.diff1.const_smul a), fderiv_const_smul cp.diff1,
      fderiv_comp z L.differentiableAt cl.diff1]
    simpa [h.label_deriv zt] using h.normal_ret_pos zd
  by_contra ne
  let a := (ret y-ret x+1) / (F.label x i - F.label y i)
  have e : a * (F.label x i - F.label y i) = ret y-ret x+1 :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr ne)
  linarith only [test a, e]

end Room

/-! ### Access from spacetime -/

namespace Placed
variable (h : F.Placed d k place)
include h

public lemma maps (hx : x ∈ F.strip k) : place x ∈ S.pts := h.emb.maps hx

lemma cone : (F.core k).ConeEmb S place := h.iso.coneEmb h.core_one h.reg1

lemma to_S (xy : (F.collar k).Le x y) (hy : y ∈ F.strip k) : S.Le (place x) (place y) :=
  h.cone.le h.core_one h.reg1 (h.to_core xy hy)

/-- Push-up through the collar.
If reaching x timelike in spacetime, then reaching y causally
in the collar, move x to make both legs timelike. -/
lemma retouch (op : S.Open) (hx : x ∈ F.strip k) (lt : S.Lt p (place x))
    (xy : (F.collar k).Le x y) :
    ∃ z ∈ F.strip k, S.Lt p (place z) ∧ (F.collar k).Lt z y := by
  have near : ∀ᶠ z in 𝓝[F.strip k] x, S.Lt p (place z) :=
    ((h.emb.cont _ hx).tendsto_nhdsWithin h.emb.maps).eventually
      (lt.eventually_right h.reg1 (h.reg1.gated op))
  have freq := h.core_one.rev.freq_lt
    ((Atlas.open_euclid open_strip).interior h.core_one.good hx)
  obtain ⟨z, zx, pz⟩ := (freq.and_eventually near).exists
  have zx' := h.to_deck.lt h.core_one h.reg_conformal zx.unrev
  exact ⟨z, zx.right, pz, zx'.trans_le h.reg_conformal h.gated xy⟩

lemma visible (op : S.Open) (hx : x ∈ F.strip k) (lt : S.Lt p (place x)) :
    (F.window k place).VisibleFrom p := by
  have xd := strip_deck hx
  obtain ⟨z, hz, L, L'⟩ := h.retouch op hx lt (h.ascend xd)
  exact ⟨_, h.edge_iff.mpr (move_top xd), z, h.inner place hz, L, L'⟩

public lemma at_visible (op : S.Open) (hx : x ∈ F.strip k) :
    (F.window k place).VisibleFrom (place x) := by
  have int := (Atlas.open_euclid open_strip).interior h.core_one.good hx
  obtain ⟨y, L⟩ := (h.core_one.freq_lt int).exists
  exact h.visible op L.right (h.cone.lt h.core_one h.reg1 L)

end Placed

/-!
## Crossing to the collar

In the original spacetime the placed strip is future-invariant and the
only possible relative boundary is on the gate side. We express the latter
as closedness of the terraces (tails after any constant-head section).
-/

@[expose] public def terrace (F : Far) (k a : ℝ) := {x ∈ F.strip k | a ≤ x 0}

@[expose] public def ClosedTerraces (F : Far) (k : ℝ) (place : X 4 → S) :=
  ∀ a ∈ Ioo (-F.gate) 0, RelClosed S.pts (place '' F.terrace k a)

open Classical in
/-- The head coordinate extended to spacetime; used to split paths
at convenient sections (`Coast.split`). Continuous under the closed-terraces
hypothesis. -/
@[expose] public def depth (F : Far) (k : ℝ) (place : X 4 → S) (p : S) : ℝ :=
  if p ∈ place '' F.strip k then Function.invFunOn place (F.strip k) p 0 else -F.gate

namespace Placed
variable (h : F.Placed d k place)
include h

public lemma depth_place (hx : x ∈ F.strip k) : F.depth k place (place x) = x 0 := by
  rw [depth, ite_eq_left (mem_image_of_mem _ hx), h.emb.inj.leftInvOn_invFunOn hx]

lemma depth_range (p : S) : F.depth k place p ∈ Ico (-F.gate) 0 := by
  by_cases e : p ∈ place '' F.strip k
  · obtain ⟨x, hx, rfl⟩ := e
    rw [h.depth_place hx]
    exact Ioo_subset_Ico_self hx.1
  rw [depth, ite_eq_right e]
  exact ⟨le_rfl, neg_lt_zero.mpr h.gate_pos⟩

omit h in
lemma above (e : -F.gate < F.depth k place p) : p ∈ place '' F.strip k := by
  by_contra n
  simp [depth, n] at e

lemma open_image : RelOpen S.pts (place '' F.strip k) :=
  h.emb.relOpen h.core_one.good h.reg1.good (by decide) (Atlas.open_euclid open_strip)

lemma onto (hx : x ∈ F.strip k) :
    𝓝[S.pts] (place x) ≤ map place (𝓝[F.strip k] x) :=
  h.emb.relEmbedding.onto_of_mem hx (h.open_image.2 _ ⟨_, hx, rfl⟩)

public lemma depth_here (hp : p ∈ place '' F.strip k) :
    ContinuousWithinAt (F.depth k place) S.pts p := by
  obtain ⟨x, hx, rfl⟩ := hp
  rw [ContinuousWithinAt, h.depth_place hx]
  apply Tendsto.mono_left _ (h.onto hx)
  rw [tendsto_map'_iff]
  exact (continuous_apply 0).continuousWithinAt.tendsto.congr'
    (eventually_mem_nhdsWithin.mono fun _ hy => (h.depth_place hy).symm)

lemma depth_cont (c : F.ClosedTerraces k place) : ContinuousOn (F.depth k place) S.pts := by
  intro p hp
  by_cases m : p ∈ place '' F.strip k
  · exact h.depth_here m
  have e : F.depth k place p = -F.gate := ite_eq_right m
  rw [ContinuousWithinAt, e]
  refine tendsto_order.2 ⟨fun _ lt => .of_forall fun q => lt.trans_le (h.depth_range q).1,
    fun b gt => ?_⟩
  obtain ⟨a, lo, hi⟩ := exists_between (lt_min gt (neg_lt_zero.mpr h.gate_pos))
  rw [lt_min_iff] at hi
  have n : p ∉ place '' F.terrace k a := fun hz =>
    m (image_mono (show F.terrace k a ⊆ F.strip k from fun _ hx => hx.1) hz)
  filter_upwards [(c a ⟨lo, hi.2⟩).relOpen_diff.2 p ⟨hp, n⟩] with q nq
  by_contra! ge
  obtain ⟨x, hx, rfl⟩ := above (gt.trans_le ge)
  rw [h.depth_place hx] at ge
  exact nq.2 ⟨x, ⟨hx, hi.1.le.trans ge⟩, rfl⟩

public lemma separated (c : ContinuousOn (F.depth k place) S.pts) :
    (F.window k place).Separated := by
  intro x hx p hp
  obtain ⟨a, lo, hi⟩ := exists_between (h.depth_range p).2
  rw [← h.edge_time hx] at hi
  refine ⟨{z : X 4 | a < z 0}, (continuous_apply 0).continuousWithinAt (lt_mem_nhds hi),
    {q | F.depth k place q < a}, c p hp (gt_mem_nhds lo), disjoint_left.mpr ?_⟩
  rintro _ ⟨z, ⟨lt, hz⟩, rfl⟩ (gt : F.depth k place (place z) < a)
  exact gt.not_ge (by rw [h.depth_place (h.to_strip hz)]; exact le_of_lt lt)

end Placed

/-- Collar well placed in spacetime, plus global causal hypotheses.
In particular, from any compact set of starting events the retarded times
that can be reached are bounded below (height hypothesis). -/
public structure Coast (F : Far) (d : ℝ) (place : X 4 → S) : Prop extends F.Placed d 0 place where
  op : S.Open
  gh : S.GH
  terraces : F.ClosedTerraces 0 place
  invariant : ∀ ⦃x q⦄, x ∈ F.strip 0 → S.Le (place x) q → q ∈ place '' F.strip 0
  access : ∀ p ∈ S.pts, ∃ x ∈ F.strip 0, S.Lt p (place x)
  height : ∀ K ⊆ S.pts, IsCompact K →
    ∃ l, ∀ x ∈ F.strip 0, place x ∈ S.J K → l ≤ ret x

namespace Coast
local notation "B" => F.window 0 place
variable (h : F.Coast d place)
include h

public lemma depthC : ContinuousOn (F.depth 0 place) S.pts := h.depth_cont h.terraces

lemma convex : S.CausalConvex (place '' F.strip 0) := by
  rintro _ q _ ⟨x, hx, rfl⟩ _ le _
  exact h.invariant hx le

lemma lift (hx : x ∈ F.strip 0) (hy : y ∈ F.strip 0)
    (le : S.Le (place x) (place y)) : (F.collar 0).Le x y :=
  h.to_deck.le h.core_one h.reg_conformal
    ((h.cone.leIn h.core_one h.reg1 Subset.rfl hx hy).mp
      (h.convex.leIn ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩ le))

omit h in
private lemma crosses {g : S → ℝ} (c : ContinuousOn g S.pts)
    (le : S.Le p q) (lo : g p ≤ a) (hi : a ≤ g q) :
    ∃ z, g z = a ∧ S.Le p z ∧ S.Le z q := by
  obtain ⟨v, hv, _, rfl, rfl⟩ := le
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one
    (c.comp hv.cont hv.maps) (show a ∈ _ from ⟨lo, hi⟩)
  exact ⟨_, e, hv.le ht.1 (Icc_subset_Icc_right ht.2),
    hv.le ht.2 (Icc_subset_Icc_left ht.1)⟩

/-- Causal arrival can be witnessed via any **section**
`{x | x 0 = a}` above the starting event. -/
lemma split (arr : (B).Arrives p y)
    (ha : a ∈ Ioo (-F.gate) 0) (lo : F.depth 0 place p ≤ a) :
    ∃ z ∈ F.strip 0, z 0 = a ∧ S.Le p (place z) ∧ (F.collar 0).Le z y := by
  obtain ⟨ey, x, hx, px, xy⟩ := arr
  rcases le_total a (x 0) with hi | low
  · have hx := h.to_strip hx
    obtain ⟨q, e, pq, qx⟩ := crosses h.depthC px lo (by rwa [h.depth_place hx])
    obtain ⟨z, hz, rfl⟩ := Placed.above (ha.1.trans_eq e.symm)
    rw [h.depth_place hz] at e
    exact ⟨z, hz, e, pq, (h.lift hz hx qx).trans xy⟩
  · have hi : a ≤ y 0 := ha.2.le.trans (h.edge_time ey).ge
    obtain ⟨z, e, xz, zy⟩ := crosses (continuous_apply 0).continuousOn xy low hi
    have hz : z ∈ F.strip 0 := ⟨⟨zy.left.1, e.trans_lt ha.2⟩, zy.left.2.2⟩
    exact ⟨z, hz, e, px.trans (h.to_S xz hz), zy⟩

public theorem signal (hp : p ∈ S.pts) : (B).VisibleFrom p := by
  obtain ⟨_, hx, L⟩ := h.access p hp
  exact h.visible h.op hx L

/-!
## First arrival

For compact K of starting events, compactness of all arrivals with
retarded time below a cutoff. As in V, split at an intermediate
section: causal closedness in spacetime, compact blocks in the collar.
-/

variable {K : Set S} {n : X 3}

lemma compact_depth (hk : K ⊆ S.pts) (ck : IsCompact K) (nk : K.Nonempty) :
    ∃ a ∈ Ioo (-F.gate) 0, ∀ p ∈ K, F.depth 0 place p < a := by
  obtain ⟨p, _, mx⟩ := ck.exists_isMaxOn nk (h.depthC.mono hk)
  obtain ⟨a, lo, hi⟩ := exists_between (h.depth_range p).2
  exact ⟨a, ⟨(h.depth_range p).1.trans_lt lo, hi⟩, fun _ hp => (mx hp).trans_lt lo⟩

lemma compact_arrivals (hk : K ⊆ S.pts) (ck : IsCompact K) (nk : K.Nonempty)
    (hu : u < -1+0) :
    IsCompact {y | ret y ≤ u ∧ ∃ p ∈ K, (B).Arrives p y} := by
  obtain ⟨a, ha, early⟩ := h.compact_depth hk ck nk
  obtain ⟨l, low⟩ := h.height _ hk ck
  -- Reachable points in the intermediate compact section
  let E := block a a l u ∩ place ⁻¹' S.J K
  have sec : block a a l u ⊆ F.strip 0 := block_strip ha.1 ha.2 hu
  have ce : IsCompact E :=
    ((h.gh.relClosed_J hk ck).preimage
      (fun _ hx => h.maps (sec hx)) (h.emb.cont.mono sec)).isCompact
      (h.compact_block (sec.trans strip_deck))
  -- And then to infinity in a compact block
  let R := block a 0 l u
  let pairs := {z : X 4 × X 4 | (F.collar 0).LeIn R z.1 z.2 ∧ z.1 ∈ E ∧ z.2 0 = 0}
  have sub : R ⊆ F.deck 0 := block_deck ha.1 le_rfl hu
  have c : IsCompact pairs := (h.compact_le sub).inter_right
    ((ce.isClosed.preimage continuous_fst).inter
      (isClosed_eq ((continuous_apply 0).comp continuous_snd) continuous_const))
  convert c.image continuous_snd using 1
  ext y
  constructor
  · rintro ⟨uy, p, hp, arr⟩
    obtain ⟨x, hx, e, px, xy⟩ := h.split arr ha (early _ hp).le
    have reach : place x ∈ S.J K := ⟨p, hp, px⟩
    have lx := low x hx reach
    have rx := h.ret_le xy
    have xE : x ∈ E := ⟨⟨⟨e.ge, e.le⟩, lx, rx.trans uy⟩, reach⟩
    have xR : x ∈ R := ⟨⟨e.ge, hx.1.2.le⟩, xE.1.2⟩
    have y0 := h.edge_time arr.1
    have yR : y ∈ R := ⟨⟨ha.2.le.trans y0.ge, y0.le⟩, lx.trans rx, uy⟩
    exact ⟨(x, y), ⟨h.convex_block.leIn xR yR xy, xE, y0⟩, rfl⟩
  · rintro ⟨⟨x, y⟩, ⟨xy, ⟨hx, p, hp, px⟩, y0⟩, rfl⟩
    exact ⟨xy.right_mem.2.2, p, hp,
      ⟨xy.right, OK.omega_zero F y0⟩, x, h.inner place (sec hx), px, xy.le⟩

/-- From a compact set, minimize retarded time of arrival,
restricting to generators in W. -/
lemma first (hk : K ⊆ S.pts) (ck : IsCompact K)
    {W : Set (X 3)} (cw : IsClosed W)
    (hp : p ∈ K) (arr : (B).Arrives p y) (yn : F.label y ∈ W) :
    ∃ q ∈ K, ∃ x, (B).Arrives q x ∧ F.label x ∈ W ∧
      ∀ q' ∈ K, ∀ z, (B).Arrives q' z → F.label z ∈ W → ret x ≤ ret z := by
  let E := {x | ret x ≤ ret y ∧ ∃ p ∈ K, (B).Arrives p x}
  have ce : IsCompact E := h.compact_arrivals hk ck ⟨_, hp⟩ (h.edge_iff.mp arr.1).2
  have c : ContinuousOn F.label E := by
    rintro x ⟨_, q, _, ax⟩
    have hx := top_mono h.le (h.edge_iff.mp ax.1)
    exact (h.label_reg hx).continuousAt.continuousWithinAt
  have cf : IsCompact (E ∩ F.label ⁻¹' W) :=
    ((relClosed_of_closed cw (subset_univ _)).preimage (fun _ _ => trivial) c).isCompact ce
  obtain ⟨x, ⟨⟨r, q, hq, ax⟩, e⟩, m⟩ := cf.exists_isMinOn
    ⟨y, ⟨le_rfl, p, hp, arr⟩, yn⟩ continuous_ret.continuousOn
  refine ⟨q, hq, x, ax, e, fun q' hq' z az zn => ?_⟩
  rcases le_total (ret z) (ret y) with hz | hz
  · exact m ⟨⟨hz, q', hq', az⟩, zn⟩
  · exact r.trans hz

/-- A path to a first arrival stays in the interior till its endpoint.
Thus there are interior points on the way arbitrarily close to it. -/
lemma approach (hy : y ∈ (B).edge)
    (m : ∀ z, (B).Arrives p z → F.label z = F.label y → ret y ≤ ret z)
    (hx : x ∈ F.strip 0) (px : S.Le p (place x)) (xy : (F.collar 0).Le x y) :
    ∃ᶠ z in 𝓝[F.deck 0] y, z ∈ F.strip 0 ∧ (F.collar 0).Le x z ∧ (F.collar 0).Le z y := by
  have yt := h.edge_iff.mp hy
  have ne : x ≠ y := fun e => hx.1.2.ne (e ▸ yt.1)
  refine frequently_iff.mpr fun {U} mem => ?_
  obtain ⟨ε, pos, sub⟩ := Metric.mem_nhdsWithin_iff.mp mem
  obtain ⟨δ, dpos, lt⟩ := exists_between (lt_min pos (dist_pos.mpr ne))
  rw [lt_min_iff] at lt
  obtain ⟨z, e, xz, zy⟩ := crosses (a := -δ)
    (continuous_id.dist (continuous_const (y := y))).neg.continuousOn
    xy (neg_le_neg lt.2.le) (by simpa using dpos.le)
  have dz : dist z y = δ := neg_injective e
  refine ⟨z, sub ⟨Metric.mem_ball.mpr (dz.trans_lt lt.1), zy.left⟩,
    ⟨⟨zy.left.1, zy.left.2.1.lt_of_ne ?_⟩, zy.left.2.2⟩, xz, zy⟩
  -- If this point were on the edge it would be on the same generator.
  -- But y is the earliest arrival there.
  intro top
  have az : (B).Arrives p z := ⟨⟨zy.left, OK.omega_zero F top⟩, x, h.inner place hx, px, xz⟩
  have zt := h.edge_iff.mp az.1
  have lab := h.label_eq zy zt
  have ret_eq := le_antisymm (h.ret_le zy) (m z az lab)
  have eq := (h.walk_label (top_mono h.le zt)).2
  rw [lab, ret_eq, (h.walk_label (top_mono h.le yt)).2] at eq
  exact (dist_pos.mp (dz.symm ▸ dpos)) eq.symm

/-- No timelike shortcut on the way to a first arrival: it would buy
some retarded time on the generator. -/
lemma tight (hy : y ∈ (B).edge)
    (m : ∀ z, (B).Arrives p z → F.label z = F.label y → ret y ≤ ret z)
    (hx : x ∈ F.strip 0) (xy : (F.collar 0).Le x y) :
    ¬ S.Lt p (place x) := by
  intro l
  obtain ⟨z, hz, pz, L⟩ := h.retouch h.op hx l xy
  have yt := h.edge_iff.mp hy
  have yd := top_mono h.le yt
  obtain ⟨hn, e⟩ := h.walk_label yd
  let f := F.walk (F.label y)
  have edge (r) (hr : r < ret y) : f r ∈ (B).edge := h.edge_iff.mpr
    ⟨(h.walk_top hn (hr.trans yd.2)).1,
      (h.walk_ret hn (hr.trans yd.2)).trans_lt (hr.trans yt.2)⟩
  have c : Tendsto f (𝓝[<] ret y) (𝓝[F.deck 0] y) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨?_, eventually_mem_nhdsWithin.mono fun _ hr => (edge _ hr).1⟩
    rw [show 𝓝 y = 𝓝 (f (ret y)) from congrArg nhds e.symm]
    exact (h.walk_deriv hn yd.2).continuousAt.continuousWithinAt
  obtain ⟨r, hr, L'⟩ := (eventually_mem_nhdsWithin.and
    (c.eventually (L.eventually_right h.reg_conformal h.gated))).exists
  change r < ret y at hr
  have le := m _ ⟨edge r hr, z, h.inner place hz, pz.le h.reg1, L'.le h.reg_conformal⟩
    (h.label_walk hn (hr.trans yd.2))
  exact hr.not_ge (le.trans_eq (h.walk_ret hn (hr.trans yd.2)))

/-- A causal path visiting arbitrarily close
to a given edge point converges there. By strong causality;
the head coordinate forces late returns. -/
private lemma limit {g : ℝ → X 4} {I : Set ℝ}
    (hy : y ∈ (B).edge)
    (c : (F.core 0).Causal g I) (ord : I.OrdConnected) (nn : I.Nonempty)
    (near : ∃ᶠ z in 𝓝[F.deck 0] y, z ∈ g '' I) :
    Tendsto g (topOf I) (𝓝 y) := by
  have deck : (F.collar 0).Causal g I := h.to_deck.causal h.core_one h.reg_conformal c
  refine h.shore_strong.tendsto_top (h.to_shore.causal h.reg_conformal h.shore_reg deck) ord
    self_mem_topOf (fun _ => eventually_ge_topOf) (h.dom hy.1) ?_
  refine mapClusterPt_iff_frequently.mpr fun U hu => (frequently_topOf nn).mpr fun t ht => ?_
  have lt := (c.maps ht).1.2.trans_eq (h.edge_time hy).symm
  have high : ∀ᶠ z in 𝓝 y, g t 0 < z 0 := (continuous_apply 0).continuousAt (lt_mem_nhds lt)
  obtain ⟨_, ⟨r, hr, rfl⟩, ur, gt⟩ := (near.and_eventually
    (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds (inter_mem hu high)))).exists
  exact ⟨r, hr, le_of_not_ge fun rt => gt.not_ge (h.head_le (deck.le rt (ord.out hr ht))), ur⟩

theorem photon (arr : (B).Arrives p y)
    (m : ∀ z, (B).Arrives p z → F.label z = F.label y → ret y ≤ ret z) :
    (B).Photon p y := by
  -- Fix an intermediate section. To first arrival there can
  -- be no timelike shortcut there. Thus a null ray shoots to the section.
  obtain ⟨a, lo, hi⟩ := exists_between (h.depth_range p).2
  obtain ⟨x, hx, xa, px, xy⟩ := h.split arr ⟨(h.depth_range p).1.trans_lt lo, hi⟩ lo.le
  have hp := px.left
  have ne : p ≠ place x := fun eq => lo.ne (by rw [eq, h.depth_place hx, xa])
  obtain ⟨v, light, one, hit⟩ := ST.Le.exists_light px h.regular h.op (h.tight arr.1 m hx xy) ne
  change S.shoot p v 1 = place x at hit
  -- From there on, the ray lifts into the collar.
  have shot := h.regular.shoot_causal hp light.future
  let I := S.times p v ∩ Ici 1
  have ord : I.OrdConnected := ST.ordConnected_times.inter ordConnected_Ici
  have oneI : (1 : ℝ) ∈ I := ⟨one, mem_Ici.mpr le_rfl⟩
  have nn : I.Nonempty := ⟨_, oneI⟩
  have tail := shot.mono (show I ⊆ _ from inter_subset_left)
  obtain ⟨z, cz, ez⟩ := h.cone.lift h.core_one h.reg1 tail nn fun s hs =>
    h.invariant hx (hit ▸ tail.le hs.2 (ord.out oneI hs))
  change ∀ ⦃s⦄, s ∈ I → place (z s) = S.shoot p v s at ez
  -- Along the path after x, still-interior points must lie
  -- on this same ray. There are such points arbitrarily near y.
  have near : ∃ᶠ w in 𝓝[F.deck 0] y, w ∈ z '' I := by
    refine (h.approach arr.1 m hx px xy).mono ?_
    rintro w ⟨hw, xw, wy⟩
    obtain ⟨b, hb, ab, ew⟩ := ST.shoot_continue h.regular h.op light one zero_lt_one
      (by rw [hit]; exact h.to_S xw hw) (h.tight arr.1 m hw wy)
    exact ⟨b, ⟨hb, ab⟩, h.emb.inj (cz.maps ⟨hb, ab⟩) hw ((ez ⟨hb, ab⟩).trans ew)⟩
  have lim := h.limit arr.1 cz ord nn near
  -- Thus complete by the arrivals analysis.
  have geo := h.regular.geodesic_shoot p v
  have geo' : S.Geodesic (place ∘ z) (S.shootVel p v) I :=
    (geo.mono inter_subset_left).congr (fun _ hs => (ez hs).symm) (fun _ _ => rfl)
  have ub := (h.arrival ord nn geo'
    (fun s hs => ez hs ▸ (h.regular.shoot_lightlike hs.1 light).future)
    cz.maps lim (h.edge_time arr.1)).1
  have sub : Ici 0 ⊆ S.times p v := by
    intro s hs
    obtain ⟨b, hb, sb⟩ := not_bddAbove_iff.mp ub s
    exact ST.ordConnected_times.out (ST.zero_mem_times.mpr hp) hb.1 ⟨hs, sb.le⟩
  refine ⟨arr.1, _, _, geo.mono sub, ST.shoot_zero hp v,
    fun _ hs => h.regular.shoot_lightlike (sub hs) light, z, ?_⟩
  rw [← topOf_atTop ord ub]
  refine ⟨lim, ?_⟩
  filter_upwards [self_mem_topOf] with s hs using ⟨h.inner place (cz.maps hs), ez hs⟩

/-- If a generator is accessible from p, its first arrival
exists and is realized by a complete null geodesic. -/
public theorem earliest (arr : (B).Arrives p y) (yn : F.label y = n) :
    ∃ t, IsLeast {s | s < 0 ∧ (B).Arrives p (F.line n s)} t ∧
      (B).Photon p (F.line n t) := by
  have hp : p ∈ S.pts := by
    obtain ⟨_, _, le, _⟩ := arr.2
    exact le.left
  obtain ⟨_, rfl, x, ax, e, m⟩ := h.first (singleton_subset_iff.mpr hp)
    isCompact_singleton (isClosed_singleton (x := n)) rfl arr yn
  obtain ⟨⟨n', t⟩, ⟨hn, ht : t < 0⟩, rfl⟩ := (h.line_bij place).surjOn ax.1
  obtain rfl : n' = n := (h.label_line hn ht.le).symm.trans e
  refine ⟨t, ⟨⟨ht, ax⟩, ?_⟩, h.photon ax (fun z az ez => m _ rfl z az (ez.trans e))⟩
  intro s hs
  exact ((h.ret_line hn).le_iff_le (mem_Iic.mpr ht.le) (mem_Iic.mpr hs.1.le)).mp
    (m _ rfl _ hs.2 (h.label_line hn hs.1.le))

/-- Arrivals of late emissions approach the last cut uniformly.
Any earlier arrival would force passage through
a fixed compact subset of an intermediate section. -/
public theorem final {ev : S → ℝ → Prop} (hk : K ⊆ S.pts) (ck : IsCompact K)
    (begins : ∀ p τ, ev p τ → p ∈ S.J K)
    (early : ∀ p τ, ev p τ → p ∉ place '' F.strip 0)
    (escape : ∀ M ⊆ S.pts, IsCompact M →
      ∀ᶠ τ in atTop, ∀ p, ev p τ → ∀ q ∈ M, ¬ S.Le p q)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ L, ∀ p τ, ev p τ → L ≤ τ →
      ∀ n ∈ shell 3, ∀ t < 0, (B).Arrives p (F.line n t) → -ε < t := by
  have neg := neg_lt_zero.mpr hε
  -- Maximum retarded time at the cut of affine time -ε.
  let g := fun n => ret (F.line n (-ε))
  have c : ContinuousOn g (shell 3) := by
    intro n hn
    have ct : ContinuousAt (fun n => F.line n (-ε)) n :=
      (h.line_cont hn neg.le).comp (f := fun n => (n, -ε))
        (continuousAt_id.prodMk continuousAt_const)
    exact (continuous_ret.continuousAt.comp ct).continuousWithinAt
  obtain ⟨m, hm, mx⟩ := (isCompact_shell 3).exists_isMaxOn ⟨_, axis_mem_shell 0⟩ c
  have hi : g m < -1+0 := (h.line_top hm neg).2
  obtain ⟨a, a1, a2⟩ := exists_between (neg_lt_zero.mpr h.gate_pos)
  obtain ⟨l, low⟩ := h.height _ hk ck
  have sub : block a a l (g m) ⊆ F.strip 0 := block_strip a1 a2 hi
  have ck' := h.compact_block (sub.trans strip_deck)
  obtain ⟨L, out⟩ := eventually_atTop.mp (escape _
    (image_subset_iff.mpr fun _ hx => h.maps (sub hx))
    (ck'.image_of_continuousOn (h.emb.cont.mono sub)))
  refine ⟨L, fun p τ ep le n hn t ht arr => ?_⟩
  by_contra! lt
  have dp : F.depth 0 place p ≤ a := by rw [depth, ite_eq_right (early _ _ ep)]; exact a1.le
  obtain ⟨x, hx, xa, px, xy⟩ := h.split arr ⟨a1, a2⟩ dp
  have bound := (h.ret_le xy).trans
    ((h.ret_line hn).monotoneOn (mem_Iic.mpr ht.le) (mem_Iic.mpr neg.le) lt)
  obtain ⟨q, hq, qp⟩ := begins _ _ ep
  have lx := low x hx ⟨q, hq, qp.trans px⟩
  exact out _ le p ep _ ⟨x, ⟨⟨xa.ge, xa.le⟩, lx, bound.trans (mx hn)⟩, rfl⟩ px

end Coast
end

/-!
## An expanding leaf

From an arbitrary compact starting set, minimize retarded time
of arrival. Near infinity this minimum gives a support function
on spacetime with strictly negative Hessian on the screen.
-/

namespace Coast

variable {S : ST} {F : Far} {d : ℝ} {place : X 4 → S} (h : F.Coast d place)
  {x : X 4} {K : Set S}
include h

lemma outgoing (hx : x ∈ F.strip 0) :
    ∃ n, (F.core 0).Lightlike x n ∧ ∀ v, fderiv ℝ ret x v = -(F.g x).bil n v := by
  have xd := h.dom_strip hx
  have o := h.optics_g xd hx.1.2
  refine ⟨_, (o.oriented.lightlike_iff (o.dt_isTime (h.uncY_pos xd hx.1.2))).mp
    (o.lightlike_L.smul (inv_pos.mpr o.f_pos)), fun v => ?_⟩
  rw [Opt.fderiv_ret, Mat.bil_smul_left, o.L_bil, smul_eq_mul]
  have := o.f_pos
  field_simp

lemma support_at (hx : x ∈ F.strip 0) (reach : place x ∈ S.J K)
    (outside : place x ∉ K)
    (min : ∀ y ∈ F.strip 0, place y ∈ S.J K → ret x ≤ ret y)
    (expands : ∀ v, fderiv ℝ ret x v = 0 → 0 < (F.g x).bil v v →
      (hess F.g ret x).bil v v < 0) :
    Nonempty (Support S K) := by
  obtain ⟨r, i, e, _⟩ := (h.iso.isoAt hx).exists_inverse h.core_one h.reg1 hx (h.onto hx)
  have eq : r (place x) = x := e.self_of_nhdsWithin hx
  have p := h.maps hx
  have fr : (F.core 0).FuncAt 2 ret (r (place x)) := by
    rw [eq]
    exact (Atlas.funcAt_euclid hx).mpr ⟨_, EventuallyEq.refl _ _,
      eventually_mem_nhdsWithin.mono fun _ hy => h.c_ret (h.dom_strip hy)⟩
  let D := S.diff (F.core 0).toAtlas r (place x)
  obtain ⟨n, light, dn⟩ := h.outgoing hx
  let w := D.inv.mv n
  have dw : D.mv w = n := Mat.mv_inv_mv (i.det h.reg1 p) _
  have xd := h.dom_strip hx
  have df (v) : S.deriv (ret ∘ r) (place x) v = fderiv ℝ ret x (D.mv v) := by
    rw [(fr.of_le (by decide)).deriv_comp (i.map.of_le (by decide))
      h.reg1.good h.core_one.good p, eq, Atlas.deriv_euclid hx,
      eDeriv_of_cAt thick_strip hx (h.c_ret xd)]
  refine ⟨⟨_, reach, outside, ret ∘ r, fr.comp i.map h.reg1.good h.core_one.good p,
    ?_, w, ?_, ?_, ?_⟩⟩
  · apply (h.onto hx)
    change ∀ᶠ y in 𝓝[F.strip 0] x, place y ∈ S.J K →
      ret (r (place x)) ≤ ret (r (place y))
    filter_upwards [self_mem_nhdsWithin, e] with y hy (ey : r (place y) = y)
    rw [eq, ey]
    exact min y hy
  · apply (i.lightlike_iff h.reg1 h.core_one p).mp
    rwa [eq, dw]
  · intro v
    rw [df, dn, ← i.bil p, eq, dw]
  · intro v zero pos
    rw [df] at zero
    rw [← i.bil p, eq] at pos
    rw [i.hess_pull h.reg1 h.core_one p fr, eq, h.core_one.hess_coord hx
      (h.metric_g_one xd hx.1.2) (h.c_ret xd), Mat.pull_bil]
    exact expands _ zero pos

theorem support (hk : K ⊆ S.pts) (ck : IsCompact K) (nk : K.Nonempty) :
    Nonempty (Support S K) := by
  obtain ⟨a, ha, early⟩ := h.compact_depth hk ck nk
  obtain ⟨p, hp⟩ := nk
  obtain ⟨y, hy, x₀, hx₀, L, L'⟩ := h.signal (hk hp)
  obtain ⟨q, hq, z, ⟨hz, x, hx, qx, xz⟩, _, m⟩ := h.first hk ck isClosed_univ hp
    ⟨hy, x₀, hx₀, L.le h.reg1, L'.le h.reg_conformal⟩ trivial
  have near := h.approach hz (fun _ arr _ => m q hq _ arr trivial)
    (h.to_strip hx) qx xz
  -- Find an expanding point on the path
  have top := h.edge_time hz
  have lt : a < z 0 := ha.2.trans_eq top.symm
  obtain ⟨w, ⟨hw, xw, wz⟩, aw, ex⟩ := (near.and_eventually
    (((continuous_apply 0).continuousWithinAt.tendsto.eventually (lt_mem_nhds lt)).and
      ((h.expansion (h.dom hz.1) top).filter_mono (nhdsWithin_mono z h.dom)))).exists
  apply h.support_at hw ⟨q, hq, qx.trans (h.to_S xw hw)⟩ _ _ (ex hw.1.2)
  · intro wk
    exact (early _ wk).not_ge (by rw [h.depth_place hw]; exact aw.le)
  · -- Global minimum by vertical ascent test
    rintro u hu ⟨s, hs, su⟩
    have d := strip_deck hu
    exact (h.ret_le wz).trans ((m s hs _
      ⟨h.edge_iff.mpr (move_top d), _, h.inner place hu, su, h.ascend d⟩
      trivial).trans_eq move_ret)

public theorem noTrap (hs : S.Regular 3) (vac : S.Vacuum 0) : S.NoTrap :=
  Variation.noTrap hs h.op vac (fun _ => h.support)

end Coast

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Far
