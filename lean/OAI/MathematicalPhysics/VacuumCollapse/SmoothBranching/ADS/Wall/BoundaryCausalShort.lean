module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryCausalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorNormalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryFGFacePhysics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManHessian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Local-to-global at the timelike boundary

The key is a short-cut property at each point (including boundary):
a local timelike short-cut through the ambient manifold implies
timelike connectivity within the set. With this, push-up and
null geodesic existence follow from the ambient versions.

We prove the property with the help of an auxiliary conformal metric
in which the boundary is a strict barrier for timelike geodesics.
We do not have to make two copies of the spacetime.

* `Short.push`, `Short.segment`: consequences of the short-cut property.
  Without a timelike shortcut, use ambient results on a small patch to show
  that two consecutive null segments can be merged.
* `Bowl.patch`: abstract setting for the strict Hessian barrier.
* `Hess`: Hessian calculations (also used later on focusing).
* `Aux.neg`: locally near the wall, use exp(2aΩ) times the compact metric,
  with a large; then the Hessian of Ω is strictly negative on timelike vectors
  at the wall, by Einstein.
* `Local.short`: concludes the argument.
* `NullSegment.dichotomy`: transversality alternative.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Lor _root_.Set _root_.Filter
open scoped Topology

variable {M : Mfd 4}

def Short (W : Wall M) (U : Set M) : Prop :=
  ∀ x ∈ U, ∃ V, W.h.Regular 2 V ∧ x ∈ V ∧
    ∀ ⦃y z⦄, y ∈ U → z ∈ U → W.h.Chron V y z → W.h.Chron U y z

variable {W : Wall M} {U : Set M} {x y z : M}

namespace Short

variable [PathTheory]

lemma eventually_left (h : W.Short U) (p : W.h.Chron U x y) :
    ∀ᶠ z in 𝓝[U] x, W.h.Chron U z y := by
  obtain ⟨V, hv, hx, b⟩ := h x p.left_mem
  obtain ⟨a, p₁, p₂⟩ := p.split_left (nhdsWithin_le_nhds (hv.isOpen.mem_nhds hx))
  have e := (p₁.mono inter_subset_right).eventually_left hv.toGoodOn hv.isOpen
  filter_upwards [self_mem_nhdsWithin, e.filter_mono nhdsWithin_le_nhds] with z hz pa
  exact (b hz p₂.left_mem pa).trans p₂

lemma eventually_right (h : W.Short U) (p : W.h.Chron U x y) :
    ∀ᶠ z in 𝓝[U] y, W.h.Chron U x z := by
  obtain ⟨V, hv, hy, b⟩ := h y p.right_mem
  obtain ⟨a, p₁, p₂⟩ := p.split_right (nhdsWithin_le_nhds (hv.isOpen.mem_nhds hy))
  have e := (p₂.mono inter_subset_right).eventually_right hv.toGoodOn hv.isOpen
  filter_upwards [self_mem_nhdsWithin, e.filter_mono nhdsWithin_le_nhds] with z hz pa
  exact p₁.trans (b p₁.right_mem hz pa)

lemma push [PushAPI] (h : W.Short U) : W.h.PushUp U where
  left {x y z} p q := by
    refine q.of_local (fun a b => W.h.Chron U x a → W.h.Chron U x b)
      (fun f g r => g (f r)) ?_ p
    intro w hw
    obtain ⟨V, hv, hw, bridge⟩ := h w hw
    refine ⟨V, hv.isOpen.mem_nhds hw, fun a b r s => ?_⟩
    obtain ⟨c, s₁, s₂⟩ := s.split_right
      (nhdsWithin_le_nhds (hv.isOpen.mem_nhds r.left_mem.2))
    have t := (hv.of_le (by decide)).pushUp.left (s₂.mono inter_subset_right)
      (r.mono inter_subset_right)
    exact s₁.trans (bridge s₁.right_mem r.right_mem.1 t)
  right {x y z} q p := by
    refine q.of_local (fun a b => W.h.Chron U b z → W.h.Chron U a z)
      (fun f g r => f (g r)) ?_ p
    intro w hw
    obtain ⟨V, hv, hw, bridge⟩ := h w hw
    refine ⟨V, hv.isOpen.mem_nhds hw, fun a b r s => ?_⟩
    obtain ⟨c, s₁, s₂⟩ := s.split_left
      (nhdsWithin_le_nhds (hv.isOpen.mem_nhds r.right_mem.2))
    have t := (hv.of_le (by decide)).pushUp.right (r.mono inter_subset_right)
      (s₁.mono inter_subset_right)
    exact (bridge r.left_mem.1 s₂.left_mem t).trans s₂

end Short

local notation "J" => Icc (0 : ℝ) 1

section Segment

private lemma j0 : (0 : ℝ) ∈ J := left_mem_Icc.mpr zero_le_one
private lemma j1 : (1 : ℝ) ∈ J := right_mem_Icc.mpr zero_le_one

namespace NullSegment

variable {p : ℝ → Tangent M} {s t : ℝ} {V : Set M}

lemma causalOn [PathCalc] (hp : W.NullSegment U p) :
    W.h.CausalOn (fun t => (p t).base) J :=
  hp.geo.causalOn hp.causal

lemma causal_pair [PathCalc] (hp : W.NullSegment U p) (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t) :
    W.h.Causal U (p s).base (p t).base :=
  hp.causalOn.causal_of_le (fun s => hp.mem s) hst (Icc_subset_Icc hs.1 ht.2)

variable [GeoCore]

lemma eval (hp : W.NullSegment U p) (hv : W.h.Regular 2 V) (h : U ⊆ V) (hs : s ∈ J) :
    W.h.Lives V (p 0) s ∧ W.h.flow V (p 0) s = p s := by
  have i : uIcc 0 s ⊆ J := ordConnected_Icc.uIcc_subset j0 hs
  have m : MapsTo (fun u => (p u).base) J V := fun _ hu => h (hp.mem _ hu)
  exact ⟨by simpa only [sub_zero] using hp.geo.lives m i, hp.geo.flow_eq hv m i rfl⟩

private lemma near (hp : W.NullSegment U p) (hs : s ∈ J) (hv : V ∈ 𝓝 (p s).base) :
    (J ∩ {u | (p u).base ∈ V}) ∈ 𝓝[J] s :=
  inter_mem self_mem_nhdsWithin
    (hp.geo.continuousOn s hs (Tangent.continuous_base.continuousAt hv))

private lemma local_eval (hp : W.NullSegment U p) (hv : W.h.Regular 2 V)
    (hst : s ≤ t) (m : Icc s t ⊆ J ∩ {u | (p u).base ∈ V}) :
    W.h.Lives V (p s) (t - s) ∧ W.h.flow V (p s) (t - s) = p t := by
  rw [← uIcc_of_le hst] at m
  have h := hp.geo.mono (m.trans inter_subset_left)
  exact ⟨h.lives (fun _ hu => (m hu).2) subset_rfl,
    h.flow_sub hv (fun _ hu => (m hu).2) subset_rfl⟩

end NullSegment

variable {p q : ℝ → Tangent M}

/-- No corner, by the ambient result applied to short subsegments at the hinge. -/
private lemma hinge [NormalAPI] [GeoCore] [PathCalc]
    (h : W.Short U) (up : W.h.PushUp U)
    (hp : W.NullSegment U p) (hq : W.NullSegment U q)
    (e : (p 1).base = (q 0).base)
    (hn : ¬ W.h.Chron U (p 0).base (q 1).base) :
    SameRay ℝ (p 1).vec (q 0).vec := by
  obtain ⟨V, hv, hy, bridge⟩ := h _ (hp.mem _ j1)
  have op := hv.isOpen.mem_nhds hy
  have a := hp.near j1 op
  have b := hq.near j0 (e ▸ op : V ∈ 𝓝 _)
  rw [nhdsWithin_Icc_eq_nhdsLE zero_lt_one] at a
  rw [nhdsWithin_Icc_eq_nhdsGE zero_lt_one] at b
  obtain ⟨s, hs, ms⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp a
  obtain ⟨t, ht, mt⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp b
  have sj := (ms (left_mem_Icc.mpr hs.le)).1
  have tj := (mt (right_mem_Icc.mpr ht.le)).1
  obtain ⟨lp, ep⟩ := hp.local_eval hv hs.le ms
  obtain ⟨lq, eq⟩ := hq.local_eval hv ht.le mt
  rw [← ep] at e ⊢
  apply hv.no_corner (sub_pos.mpr hs) (sub_pos.mpr ht)
    (hp.causal _ sj) (hq.causal _ j0) lp lq e
  rw [pos, eq]
  intro chron
  exact hn (up.right (hp.causal_pair j0 sj sj.1) (up.left
    (bridge (hp.mem _ sj) (hq.mem _ tj) chron)
    (hq.causal_pair tj j1 tj.2)))

/-! Track an arbitrary causal path through the concatenation, not just its endpoints. -/

def Param (c f : ℝ → M) (a b l r : ℝ) : Prop :=
  ∃ s, ContinuousOn s (Icc a b) ∧ MonotoneOn s (Icc a b) ∧
    s a = l ∧ s b = r ∧ ∀ t ∈ Icc a b, f (s t) = c t

variable {c f f' : ℝ → M} {a b d l m r : ℝ}

namespace Param

private lemma ends (h : Param c f a b l r) (i : a ≤ b) :
    f l = c a ∧ f r = c b := by
  obtain ⟨s, -, -, rfl, rfl, e⟩ := h
  exact ⟨e _ ⟨le_rfl, i⟩, e _ ⟨i, le_rfl⟩⟩

private lemma mapsTo (h : Param c f a b l r) (i : a ≤ b)
    (m : MapsTo c (Icc a b) U) : MapsTo f (Icc l r) U := by
  obtain ⟨s, ct, -, rfl, rfl, e⟩ := h
  intro t ht
  obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc i ct ht
  exact (e _ hu).symm ▸ m hu

private lemma change_time (h : Param c f a b l r) (i : a ≤ b)
    (g : ℝ → ℝ) (ct : Continuous g) (mo : Monotone g)
    (he : ∀ t ∈ Icc l r, f' (g t) = f t) : Param c f' a b (g l) (g r) := by
  obtain ⟨s, cs, ms, rfl, rfl, e⟩ := h
  exact ⟨g ∘ s, ct.comp_continuousOn cs, fun _ u _ v j => mo (ms u v j), rfl, rfl, fun t ht =>
    (he _ ⟨ms ⟨le_rfl, i⟩ ht ht.1, ms ht ⟨i, le_rfl⟩ ht.2⟩).trans (e t ht)⟩

private lemma flat (e : ∀ t ∈ Icc a b, f l = c t) : Param c f a b l l :=
  ⟨fun _ => l, continuousOn_const, monotoneOn_const, rfl, rfl, e⟩

private lemma join (h : Param c f a b l m) (k : Param c f b d m r)
    (i : a ≤ b) (j : b ≤ d) : Param c f a d l r := by
  obtain ⟨s, cs, ms, rfl, e, ex⟩ := h
  obtain ⟨u, cu, mu, h, rfl, ey⟩ := k
  have left : MapsTo (min b) (Icc a d) (Icc a b) :=
    fun _ ht => ⟨le_min i ht.1, min_le_left ..⟩
  have right : MapsTo (max b) (Icc a d) (Icc b d) :=
    fun _ ht => ⟨le_max_left .., max_le j ht.2⟩
  refine ⟨fun t => s (min b t) + u (max b t) - m, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((cs.comp (continuousOn_const.inf continuousOn_id) left).add
      (cu.comp (continuousOn_const.sup continuousOn_id) right)).sub continuousOn_const
  · exact fun _ x _ y z => sub_le_sub_right
      (add_le_add (ms (left x) (left y) (min_le_min le_rfl z))
        (mu (right x) (right y) (max_le_max le_rfl z))) _
  · dsimp only; rw [min_eq_right i, max_eq_left i, h, add_sub_cancel_right]
  · dsimp only; rw [min_eq_left j, max_eq_right j, e, add_sub_cancel_left]
  · intro t ht
    rcases le_total t b with z | z
    · dsimp only; rw [min_eq_right z, max_eq_left z, h, add_sub_cancel_right]
      exact ex _ ⟨ht.1, z⟩
    · dsimp only; rw [min_eq_left z, max_eq_right z, e, add_sub_cancel_left]
      exact ey _ ⟨z, ht.2⟩

end Param

private def Linked (W : Wall M) (U : Set M) (c : ℝ → M) (a b : ℝ) : Prop :=
  (∀ t ∈ Icc a b, c a = c t) ∨
  ∃ p, W.NullSegment U p ∧ Param c (fun t => (p t).base) a b 0 1

private lemma link [GeoAPI] {V : Set M} (hv : W.h.Regular 2 V) {p : Tangent M}
    (hc : W.h.IsCausal p) (hn : W.h.normSq p = 0) (hne : p.vec ≠ 0)
    {b : ℝ} (hb : 0 < b) (hl : W.h.Lives V p b)
    (i : a ≤ d) (hm0 : MapsTo c (Icc a d) U)
    (par : Param c (W.h.pos V p) a d 0 b) :
    Linked W U c a d := by
  have hm := par.mapsTo i hm0
  right
  have m : MapsTo (b * ·) J (Icc 0 b) := fun s hs =>
    ⟨mul_nonneg hb.le hs.1, mul_le_of_le_one_right hb.le hs.2⟩
  have l : ∀ s ∈ J, W.h.Lives V p (b * s) :=
    fun _ hs => hl.of_mem (Icc_subset_uIcc (m hs))
  refine ⟨_, ⟨(hv.geoOn_flow p).scale b (fun s => l s), fun _ hs => hm (m hs), ?_, ?_, ?_⟩,
    ?_⟩
  · intro s hs
    exact (Cone.causal_smul_iff _ hb).mpr ((l s hs).isCausal hv hc)
  · intro s hs
    rw [normSq, Tangent.smul_base, Tangent.smul_vec, bil_smul_smul, ← normSq,
      (l s hs).normSq_flow hv, hn, mul_zero]
  · intro s hs
    exact smul_ne_zero hb.ne' ((l s hs).flow_vec_ne_zero hv hne)
  · rw [show (0 : ℝ) = 0 / b by rw [zero_div], show (1 : ℝ) = b / b from (div_self hb.ne').symm]
    refine par.change_time i (· / b) (continuous_id.div_const _) (fun _ _ h =>
      div_le_div_of_nonneg_right h hb.le) ?_
    intro t ht
    rw [Tangent.smul_base, mul_div_cancel₀ t hb.ne']

private lemma concat [GeoAPI] {V : Set M}
    (hv : W.h.Regular 2 V) (sub : U ⊆ V)
    (hp : W.NullSegment U p) (hq : W.NullSegment U q)
    (e : (p 1).base = (q 0).base) (same : SameRay ℝ (p 1).vec (q 0).vec)
    (i : a ≤ b) (j : b ≤ d) (m : MapsTo c (Icc a d) U)
    (pc : Param c (fun t => (p t).base) a b 0 1)
    (qc : Param c (fun t => (q t).base) b d 0 1) :
    Linked W U c a d := by
  obtain ⟨r, hr, e'⟩ := same.exists_pos_left (hp.ne _ j1) (hq.ne _ j0)
  obtain ⟨lp, ep⟩ := hp.eval hv sub j1
  have step (t : ℝ) (ht : t ∈ J) :
      W.h.Lives V (p 0) (1 + r * t) ∧ W.h.pos V (p 0) (1 + r * t) = (q t).base := by
    obtain ⟨lq, eq⟩ := hq.eval hv sub ht
    rw [← show r • p 1 = q 0 from Tangent.ext e e', ← ep] at lq eq
    rw [hv.lives_smul] at lq
    rw [lq.flow_smul hv] at eq
    exact ⟨lp.add hv lq, by rw [pos, lp.flow_add hv lq, ← eq, Tangent.smul_base]⟩
  have l := (step _ j1).1
  rw [mul_one] at l
  refine link hv (hp.causal _ j0) (hp.null _ j0) (hp.ne _ j0) (add_pos one_pos hr) l
    (i.trans j) m (Param.join (m := 1) ?_ ?_ i j)
  · refine pc.change_time i id continuous_id monotone_id (fun t ht =>
      congrArg Tangent.base (hp.eval hv sub ht).2)
  · simpa only [mul_zero, add_zero, mul_one] using qc.change_time j (fun t => 1 + r * t)
      (continuous_const.add (continuous_const.mul continuous_id))
      (fun _ _ lt => by dsimp only; gcongr)
      (f' := W.h.pos V (p 0)) (fun t ht => (step t ht).2)

variable [NormalAPI] [GeoAPI] [PathTheory] [PushAPI]

private lemma Linked.join {V : Set M}
    (h : W.Short U) (hv : W.h.Regular 2 V) (sub : U ⊆ V)
    (i : a ≤ b) (j : b ≤ d) (m : MapsTo c (Icc a d) U)
    (hn : ¬ W.h.Chron U (c a) (c d))
    (L : Linked W U c a b) (R : Linked W U c b d) :
    Linked W U c a d := by
  rcases L with flat | ⟨p, hp, pc⟩
  · have e := flat _ ⟨i, le_rfl⟩
    rcases R with g | ⟨q, hq, qc⟩
    · left
      intro t ht
      rcases le_total t b with h | h
      · exact flat _ ⟨ht.1, h⟩
      · exact e.trans (g _ ⟨h, ht.2⟩)
    · exact .inr ⟨q, hq, Param.join
        (Param.flat (fun _ ht => (qc.ends j).1.trans (e.symm.trans (flat _ ht)))) qc i j⟩
  rcases R with flat | ⟨q, hq, qc⟩
  · exact .inr ⟨p, hp, Param.join pc
      (Param.flat (fun _ ht => (pc.ends i).2.trans (flat _ ht))) i j⟩
  have e := (pc.ends i).2.trans (qc.ends j).1.symm
  rw [← (pc.ends i).1, ← (qc.ends j).2] at hn
  exact concat hv sub hp hq e (hinge h h.push hp hq e hn) i j m pc qc

omit [PathTheory] [PushAPI] in
private lemma Linked.of_patch {V : Set M} (hv : W.h.Regular 2 V) (i : a ≤ b)
    (hc : W.h.CausalOn c (Icc a b)) (mu : MapsTo c (Icc a b) U) (mv : MapsTo c (Icc a b) V)
    (hn : ∀ t ∈ Icc a b, ¬ W.h.Chron V (c a) (c t)) :
    Linked W U c a b := by
  by_cases e : ∀ t ∈ Icc a b, c a = c t
  · exact .inl e
  push Not at e
  have ha : a ∈ Icc a b := ⟨le_rfl, i⟩
  have hb : b ∈ Icc a b := ⟨i, le_rfl⟩
  obtain ⟨p, s, -, pn, pc, pz, sa, cs, ms, st⟩ :=
    hv.null_param ordConnected_Icc ⟨ha, fun _ ht => ht.1⟩ hc mv hn e
  have pos : s a < s b := by
    obtain ⟨t, ht, n⟩ := e
    apply lt_of_lt_of_le _ (ms ht hb ht.2)
    exact (ms ha ht ht.1).lt_of_ne fun eq =>
      n ((st _ ha).2.symm.trans (eq.symm ▸ (st _ ht).2))
  rw [sa] at pos
  exact link hv pc pz pn pos (st _ hb).1 i mu ⟨s, cs, ms, sa, rfl, fun _ ht => (st _ ht).2⟩

lemma Short.param {B : Set M}
    (h : W.Short U) (reg : W.h.Regular 2 B) (sub : U ⊆ B)
    (i : a < b) (hc : W.h.CausalOn c (Icc a b)) (m : MapsTo c (Icc a b) U)
    (hn : ¬ W.h.Chron U (c a) (c b)) (ne : ∃ t ∈ Icc a b, c a ≠ c t) :
    ∃ p, W.NullSegment U p ∧ Param c (fun t => (p t).base) a b 0 1 := by
  suffices L : Linked W U c a b by
    obtain ⟨t, ht, n⟩ := ne
    exact Or.resolve_left L fun flat => n (flat _ ht)
  have up := h.push
  have n {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : ¬ W.h.Chron U (c x) (c y) :=
    fun p => hn (up.right (hc.causal_of_le m hx.1 (Icc_subset_Icc le_rfl hx.2))
      (up.left p (hc.causal_of_le m hy.2 (Icc_subset_Icc hy.1 le_rfl))))
  refine (chain_Icc_of_local (fun x y =>
    x ≤ y ∧ x ∈ Icc a b ∧ y ∈ Icc a b ∧ Linked W U c x y) i ?_ ?_).2.2.2
  · rintro x y z ⟨xy, hx, -, L⟩ ⟨yz, -, hz, R⟩
    exact ⟨xy.trans yz, hx, hz, Linked.join h reg sub xy yz
      (m.mono_left (Icc_subset_Icc hx.1 hz.2)) (n hx hz) L R⟩
  · intro t ht
    obtain ⟨V, hv, w, bridge⟩ := h _ (m ht)
    refine ⟨_, inter_mem self_mem_nhdsWithin (hc.continuousOn _ ht (hv.isOpen.mem_nhds w)),
      fun x y xy k => ?_⟩
    have incl := k.trans inter_subset_left
    have hx := incl ⟨le_rfl, xy.le⟩
    exact ⟨xy.le, hx, incl ⟨xy.le, le_rfl⟩,
      Linked.of_patch hv xy.le (hc.mono incl) (m.mono_left incl) (fun _ u => (k u).2)
        (fun _ u p => n hx (incl u) (bridge (m hx) (m (incl u)) p))⟩

lemma Short.segment {B : Set M}
    (h : W.Short U) (reg : W.h.Regular 2 B) (sub : U ⊆ B)
    (hc : W.h.Causal U x y) (hn : ¬ W.h.Chron U x y) (hne : x ≠ y) :
    ∃ γ, W.NullSegment U γ ∧ (γ 0).base = x ∧ (γ 1).base = y := by
  obtain ⟨c, path, m, rfl, rfl⟩ := hc
  obtain ⟨p, hp, par⟩ := h.param reg sub zero_lt_one path m hn ⟨_, j1, hne⟩
  exact ⟨_, hp, par.ends zero_le_one⟩

end Segment

/-! ## Shortcuts via a strict barrier -/

section Barrier

/-!
Timelike geodesics with endpoints in U (on a small patch) have a property
of *staying* in U, which is open and closed. Openness: if a nearby segment
were to leave, at a negative minimum of Ω we'd get negative second derivative.

Anchor to the future of the point under consideration, by making a short
outgoing segment in a direction strictly into the spacetime. All nearby points
in U can then be connected to the same anchor with a segment staying in U.
Now given an ambient shortcut from x to y nearby, move y along the segment from y
to the anchor. The open/closed argument lets us transfer *staying* from the pair
(x, anchor) back to (x, y).
-/

/-- Hypotheses on a small open patch. `g` will be conformal to the compactified
metric; `H` the Hessian along its geodesics. -/
structure Bowl (W : Wall M) (U V : Set M) (g : Lor M) (H : Tangent M → ℝ) : Prop where
  reg : W.h.Regular 2 V
  one_side {x : M} : x ∈ V → (x ∈ U ↔ 0 ≤ W.Ω x)
  cont {x : M} : x ∈ V → ContinuousAt W.Ω x
  conform : g.SameCones W.h
  normal : g.Normal V
  neg {p : Tangent M} : p.base ∈ V → g.Time p → W.Ω p.base = 0 → ∀ᶠ q in 𝓝 p, H q < 0
  min {p t} : g.Lives V p t → IsLocalMin (W.Ω ∘ g.pos V p) t → 0 ≤ H (g.flow V p t)

namespace Bowl

variable {V : Set M} {g : Lor M} {H : Tangent M → ℝ} (h : Bowl W U V g H)

def Stays (W : Wall M) (V : Set M) (g : Lor M) (x y : M) : Prop :=
  ∀ t ∈ J, 0 ≤ W.Ω (g.pos V (g.log V x y) t)

/-- A Bowl around a smaller region of endpoints.
Timelike chords between allowed points there never leave. -/
structure Patch (W : Wall M) (U B V : Set M) (g : Lor M)
    (H : Tangent M → ℝ) : Prop extends Bowl W U V g H where
  subset : B ⊆ V
  isOpen : IsOpen B
  beats ⦃x y : M⦄ : x ∈ B → y ∈ B → x ∈ U → y ∈ U → g.Chron V x y → Stays W V g x y

include h

lemma lives (hx : x ∈ V) (hy : y ∈ V) {t : ℝ} (ht : t ∈ J) :
    g.Lives V (g.log V x y) t :=
  (h.normal.lives_log hx hy).of_mem (Icc_subset_uIcc ht)

private lemma stays [GeoCore] (hx : x ∈ V) (hy : y ∈ V) (xu : x ∈ U) (yu : y ∈ U)
    (strict : ∀ t ∈ J, W.Ω (g.pos V (g.log V x y) t) < 0 →
      H (g.flow V (g.log V x y) t) < 0) :
    Stays W V g x y := by
  let f := W.Ω ∘ g.pos V (g.log V x y)
  have ct : ContinuousOn f J := by
    intro t ht
    have l := h.lives hx hy ht
    exact ((h.cont l.pos_mem).comp
      (l.continuousAt_path h.normal.toRegular)).continuousWithinAt
  obtain ⟨t, ht, m⟩ := isCompact_Icc.exists_isMinOn ⟨_, j0⟩ ct
  suffices 0 ≤ f t from fun _ hs => this.trans (m hs)
  rcases ht.1.eq_or_lt with rfl | hp
  · rw [show f 0 = W.Ω x by simp only [f, Function.comp_apply, pos_zero, log_base]]
    exact (h.one_side hx).mp xu
  rcases ht.2.eq_or_lt with rfl | hq
  · have e : f 1 = W.Ω y := congrArg _ (h.normal.exp_log hx hy)
    exact e.symm ▸ (h.one_side hy).mp yu
  exact le_of_not_gt fun neg =>
    (strict t ht neg).not_ge (h.min (h.lives hx hy ht) (m.isLocalMin (Icc_mem_nhds hp hq)))

lemma cont_flow [GeoCore] (hx : x ∈ V) (hy : y ∈ V) {t : ℝ} (ht : t ∈ J) :
    Tendsto (fun z => g.flow V (g.log V z.1.1 z.1.2) z.2)
      (𝓝 ((x, y), t)) (𝓝 (g.flow V (g.log V x y) t)) :=
  by
    have a := (h.normal.continuousAt_log hx hy).tendsto.comp
      (continuousAt_fst.tendsto (x := ((x, y), t)))
    have ab := a.prodMk_nhds (continuousAt_snd.tendsto (x := ((x, y), t)))
    have r := ((h.lives hx hy ht).continuousAt_flow h.normal.toRegular).tendsto.comp ab
    exact r

private lemma cont_value [GeoCore] (hx : x ∈ V) (hy : y ∈ V) {t : ℝ} (ht : t ∈ J) :
    Tendsto (fun z => W.Ω (g.pos V (g.log V z.1.1 z.1.2) z.2))
      (𝓝 ((x, y), t)) (𝓝 (W.Ω (g.pos V (g.log V x y) t))) :=
  (h.cont (h.lives hx hy ht).pos_mem).tendsto.comp
    (Tangent.continuous_base.continuousAt.tendsto.comp (h.cont_flow hx hy ht))

variable [GeoAPI] [NormalAPI]

private lemma stable (c : g.Chron V x y) :
    ∀ᶠ z in 𝓝 (x, y), z.1 ∈ U → z.2 ∈ U → (Stays W V g x y ↔ Stays W V g z.1 z.2) := by
  have hx := c.left_mem
  have hy := c.right_mem
  by_cases s : Stays W V g x y
  · have near : ∀ᶠ z in 𝓝 (x, y), ∀ t ∈ J, W.Ω (g.pos V (g.log V z.1 z.2) t) < 0 →
        H (g.flow V (g.log V z.1 z.2) t) < 0 := by
      apply isCompact_Icc.eventually_all
      intro t ht
      rw [← nhds_prod_eq]
      rcases (s t ht).eq_or_lt with e | e
      · have l := h.lives hx hy ht
        have ti := l.time h.normal.toRegular ((h.normal.chron_iff hx hy).mp c)
        exact ((h.cont_flow hx hy ht).eventually (h.neg l.pos_mem ti e.symm)).mono
          fun _ hn _ => hn
      · exact ((h.cont_value hx hy ht).eventually (lt_mem_nhds e)).mono
          fun _ hp hn => (hn.not_ge (le_of_lt hp)).elim
    filter_upwards [near, (h.reg.isOpen.prod h.reg.isOpen).mem_nhds ⟨hx, hy⟩]
      with z hz hz' hu hv
    exact iff_of_true s (h.stays hz'.1 hz'.2 hu hv hz)
  · obtain ⟨t, ht, hn⟩ := not_forall₂.mp s
    have near := (h.cont_value hx hy ht).comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
    exact (near.eventually (gt_mem_nhds (lt_of_not_ge hn))).mono fun _ h _ _ =>
      iff_of_false s (fun stays => not_lt.mpr (stays t ht) h)

variable [PathTheory]

private lemma carry (xy : g.Chron V x y) (yz : g.Chron V y z)
    (xu : x ∈ U) (sy : Stays W V g y z) (sx : Stays W V g x z) :
    Stays W V g x y := by
  let p := g.log V y z
  let f := g.pos V p
  have ti : g.Time p := (h.normal.chron_iff yz.left_mem yz.right_mem).mp yz
  have l (t) (ht : t ∈ J) := h.lives yz.left_mem yz.right_mem ht
  have s : Stays W V g x (f 1) ↔ Stays W V g x (f 0) := by
    refine isPreconnected_Icc.induction₂ (fun a b => Stays W V g x (f a) ↔ Stays W V g x (f b))
      ?_ (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) j1 j0
    intro t ht
    have c : g.Chron V x (f t) := by
      rcases ht.1.eq_or_lt with rfl | hp
      · simpa only [f, p, pos_zero, log_base] using xy
      exact xy.trans ((l t ht).chron h.normal.toRegular ti hp)
    have ct : ContinuousAt f t := (l t ht).continuousAt_path h.normal.toRegular
    have ev := ((tendsto_const_nhds.prodMk_nhds ct.tendsto).eventually (h.stable c))
      |>.filter_mono (nhdsWithin_le_nhds (s := J))
    exact (ev.and self_mem_nhdsWithin).mono fun t' he =>
      he.1 xu ((h.one_side (l t' he.2).pos_mem).mpr (sy _ he.2))
  rw [show f 1 = z from h.normal.exp_log yz.left_mem yz.right_mem,
    show f 0 = y by simp only [f, p, pos_zero, log_base]] at s
  exact s.mp sx

omit [NormalAPI] in
private lemma anchor {p : Tangent M} (hv : p.base ∈ V) (hp : g.Time p)
    (direction : ∀ᶠ t in 𝓝[≥] (0 : ℝ), 0 ≤ W.Ω (g.pos V p t)) :
    ∃ z ∈ U, g.Chron V p.base z ∧ Stays W V g p.base z := by
  have reg := h.normal.toRegular
  have ev := direction.and (((reg.lives_zero hv).eventually_time reg).filter_mono
     nhdsWithin_le_nhds)
  obtain ⟨s, hs, m⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp ev
  obtain ⟨o, l⟩ := m (right_mem_Icc.mpr hs.le)
  change g.Lives V p s at l
  refine ⟨_, (h.one_side l.pos_mem).mpr o, l.chron reg hp hs, ?_⟩
  intro t ht
  obtain ⟨a, b⟩ := m (show s * t ∈ Icc 0 s from
    ⟨mul_nonneg hs.le ht.1, mul_le_of_le_one_right hs.le ht.2⟩)
  rw [h.normal.log_pos l, pos, Lives.flow_smul b reg]
  exact a

lemma patch {p : Tangent M} (hv : p.base ∈ V) (hp : g.Time p)
    (direction : ∀ᶠ t in 𝓝[≥] (0 : ℝ), 0 ≤ W.Ω (g.pos V p t)) :
    ∃ B, p.base ∈ B ∧ Patch W U B V g H := by
  obtain ⟨z, zu, c, s⟩ := h.anchor hv hp direction
  have ev : ∀ᶠ x in 𝓝 p.base, x ∈ V ∧ g.Chron V x z ∧ (x ∈ U → Stays W V g x z) := by
    filter_upwards [c.eventually_left h.normal.toGoodOn h.normal.isOpen,
      (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (h.stable c)] with x cx he
    exact ⟨cx.left_mem, cx, fun xu => (he xu zu).mp s⟩
  obtain ⟨B, sub, op, b⟩ := mem_nhds_iff.mp ev
  refine ⟨B, b, h, fun _ hb => (sub hb).1, op, ?_⟩
  intro x y xb yb xu yu xy
  exact h.carry xy (sub yb).2.1 xu ((sub yb).2.2 yu) ((sub xb).2.2 xu)

omit h [PathTheory]

/-- Causal and membership facts about the timelike chord provided by a patch. -/
lemma Patch.chord {B : Set M} (b : Patch W U B V g H)
    (xb : x ∈ B) (yb : y ∈ B) (xu : x ∈ U) (yu : y ∈ U) (xy : g.Chron V x y) :
    let p := g.pos V (g.log V x y)
    W.h.TimelikeOn p J ∧ MapsTo p J U ∧ p 0 = x ∧ p 1 = y := by
  have hx := b.subset xb
  have hy := b.subset yb
  have st := b.beats xb yb xu yu xy
  have arc := b.normal.toRegular.timelikeOn_pos ((b.normal.chron_iff hx hy).mp xy)
  rw [← b.conform.timelikeOn]
  exact ⟨arc.mono (fun _ ht => b.lives hx hy ht),
    fun _ ht => (b.one_side (b.lives hx hy ht).pos_mem).mpr (st _ ht),
    by rw [pos_zero, log_base], b.normal.exp_log hx hy⟩

end Bowl

end Barrier

/-! ## Hessians and conformal change -/

sb_fix_matrix
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff
attribute [local irreducible] CdWithinAt HasJacWithinAt

namespace Hess

variable {g h : M → Mat 4 4} {f u : M → ℝ}

def d (M : Mfd 4) (f : M → ℝ) (x : M) (v : V 4) : ℝ :=
  (jac M line f x *ᵥ v) 0

lemma d_def (v : V 4) :
    d M f x v = fderiv ℝ (f ∘ (M.chart x).symm) (M.chart x x) v := by
  rw [d, jac_eq_fderiv_chart, linCL_symm_mulVec]
  rfl

lemma curve {c : ℝ → M} {v : V 4} {I : Set ℝ} {t : ℝ}
    (hf : CdAt M line 1 f (c t)) (hc : HasVelWithinAt M c v I t) :
    HasDerivWithinAt (f ∘ c) (d M f (c t) v) I t :=
  hasVelWithinAt_line_iff.mp ((hf.hasJacAt le_rfl).comp_hasVelWithinAt t hc)

lemma d_chart {p : M} (hf : CdAt M line 1 f x) (hx : x ∈ (M.chart p).source) (v : V 4) :
    d M f x v = fderiv ℝ (f ∘ (M.chart p).symm) (M.chart p x)
      (jac M (flat 4) (M.chart p) x *ᵥ v) := by
  have e : f =ᶠ[𝓝 x] (f ∘ (M.chart p).symm) ∘ (M.chart p) :=
    mem_of_superset ((M.chart p).open_source.mem_nhds hx) <|
      fun _ hy => (congrArg f ((M.chart p).left_inv hy)).symm
  rw [d, jac_congr e, jac_comp x
    ((cdAt_iff_contDiffAt (flat 4) line).mpr (hf.linear_target p hx))
    ((M.isChart p).cdAt hx), ← Matrix.mulVec_mulVec, jac_eq_fderiv,
    linCL_symm_mulVec]
  rfl

lemma curve_d {c : ℝ → M} {w : ℝ → V 4} {v a : V 4} {I : Set ℝ} {t : ℝ}
    (hf : CdAt M line 2 f (c t)) (hc : M.HasCovWithinAt g c w v a I t) :
    HasDerivWithinAt (fun s => d M f (c s) (w s))
      (bil (M.hessian g f (c t)) v (w t) + d M f (c t) a) I t := by
  obtain ⟨ct, b⟩ := hasVelWithinAt_iff_chart.mp hc.hasVel
  have m := M.mem (c t)
  have F := hf.linear_target _ m
  have F' := (F.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have r := (F'.hasFDerivAt.comp_hasDerivWithinAt (f := M.chart (c t) ∘ c) t b).clm_apply hc.hasDeriv
  rw [jac_chart, Matrix.one_mulVec] at r
  rw [map_sub, ← add_sub_assoc, add_sub_right_comm] at r
  have hf₁ := hf.of_le (by decide : (1 : ℕ∞ω) ≤ 2)
  rw [Mfd.hessian, Coord.bil_hessian F, d_def]
  refine r.congr_of_eventuallyEq ?_ (d_chart hf₁ m _)
  have ev := hf₁.eventually M.reg_one reg_line (by decide)
  filter_upwards [ct.eventually ev, ct ((M.chart _).open_source.mem_nhds m)] with s hs ms
  exact d_chart hs ms _

section Continuity

lemma coord_ct {G : V 4 → Mat 4 4} {F : V 4 → ℝ} {p : V 4}
    (hg : Coord.IsMetricAt 2 G p) (hf : ContDiffAt ℝ 2 F p) :
    ContDiffAt ℝ 0 (Coord.hessian G F) p := by
  let fields : BoundaryLaw.Fields 2 G F p := ⟨hg, hf⟩
  have hm : (0 : ℕ∞ω) + 2 ≤ 2 := by decide
  have h := (fields.cd_A hm).sub
    ((hf.of_le bot_le).smul (hg.schouten_contDiffAt hm))
  change ContDiffAt ℝ 0 (fun x => BoundaryLaw.A G F x - F x • Coord.schouten G x) p at h
  simpa only [BoundaryLaw.A, add_sub_cancel_right] using h

variable [CurvatureAPI]

lemma pullback {N : Mfd 4} {i : N → M} {p : N}
    (hg : M.IsMetricAt 1 g (i p)) (hf : CdAt M line 2 f (i p))
    (hi : CdAt N M 2 i p) (hd : (jac N M i p).det ≠ 0) :
    N.hessian (N.pullback M i g) (f ∘ i) p =
      N.pullback M i (M.hessian g f) p := by
  let j := inCharts N M i p (i p)
  have hj : ContDiffAt ℝ 2 j (N.chart p p) := hi.contDiffAt (N.mem p) (M.mem _)
  have ej : j (N.chart p p) = M.chart (i p) (i p) := by
    simp only [j, inCharts, Function.comp_apply, (N.chart p).left_inv (N.mem p)]
  have dj : jacmat j (N.chart p p) = jac N M i p := by rw [jacmat_eq_jac, jac_flat]; rfl
  have m := hi.continuousAt.tendsto.comp ((N.chart p).tendsto_symm (N.mem p))
  have e : (f ∘ i) ∘ (N.chart p).symm =ᶠ[𝓝 (N.chart p p)]
      (f ∘ (M.chart (i p)).symm) ∘ j := by
    filter_upwards [m ((M.chart _).open_source.mem_nhds (M.mem _))] with _ hy
    exact (congrArg f ((M.chart _).left_inv hy)).symm
  have ge := Mfd.inChart_pullback (hi.of_le (by decide)) (N.mem p) (M.mem _) g
  have l := ej.symm ▸ hg.coord
  rw [Mfd.hessian, Coord.hessian_congr ge e,
    l.hessian_pullback hj (dj.symm ▸ hd), ej, dj]
  · rfl
  · rw [ej]
    exact hf.linear_target _ (M.mem _)

/-- Continuity of both tensors in the compactification identity. -/
lemma tensors (h : ∀ᶠ y in 𝓝 x, M.IsMetricAt 2 g y ∧ CdAt M line 2 f y ∧ CdAt M M 3 id y) :
    M.TensorAt 0 (M.hessian g f) x ∧ M.TensorAt 0 (M.schouten g) x := by
  have near (p : M) (hp : x ∈ (M.chart p).source) :
      let e := M.chart p
      ∀ᶠ y in 𝓝 (e x),
        M.inChart (M.hessian g f) e y = Coord.hessian (M.inChart g e) (f ∘ e.symm) y ∧
        M.inChart (M.schouten g) e y = Coord.schouten (M.inChart g e) y := by
    intro e
    filter_upwards [(e.tendsto_symm hp).eventually h, e.open_target.mem_nhds (e.map_source hp)]
      with y ⟨hg, hf, hm⟩ hy
    have hi := cdAt_chart_symm hm (e.map_target hy)
    rw [e.right_inv hy] at hi
    have hd := (M.isChart p).det_jac_symm_ne hy
    have a := (pullback (hg.of_le (by decide)) hf (hi.of_le (by decide)) hd).symm
    have b := (hg.schouten_pullback hi hd).symm
    rw [Mfd.hessian, Mfd.inChart_flat] at a
    rw [Mfd.schouten_flat] at b
    exact ⟨a, b⟩
  obtain ⟨hg, hf, _⟩ := h.self_of_nhds
  exact ⟨fun p hp => (coord_ct (hg.chart hp) (hf.linear_target p hp)).congr_of_eventuallyEq
      ((near p hp).mono fun _ h => h.1),
    fun p hp => ((hg.chart hp).schouten_contDiffAt (by decide)).congr_of_eventuallyEq
      ((near p hp).mono fun _ h => h.2)⟩

end Continuity

def eval (M : Mfd 4) (g : M → Mat 4 4) (p : Tangent M) : ℝ :=
  bil (g p.base) p.vec p.vec

lemma continuous_eval {p : Tangent M} (hg : M.TensorAt 0 g p.base) :
    ContinuousAt (eval M g) p := by
  let e := M.chart p.base
  have m := M.mem p.base
  have b : ContinuousAt Tangent.base p := Tangent.continuous_base.continuousAt
  have v : ContinuousAt (Tangent.coord M e) p :=
    ((Tangent.tendsto_iff _ m).mp tendsto_id).2
  refine ((((hg _ m).continuousAt.comp (e.continuousAt m)).comp b).bil v v).congr ?_
  filter_upwards [b (e.open_source.mem_nhds m)] with q hq
  exact Mfd.bil_inChart (M.isChart _) hq g _ _

lemma bil_grad (hg : (g x).det ≠ 0) (f : M → ℝ) (v : V 4) :
    bil (g x) v (M.gradUp g f x) = d M f x v := by
  rw [Mfd.gradUp, Coord.gradUp, Mfd.inChart_center, bil, mulVec_inv_mulVec₀ hg, d_def,
    fderiv_apply_eq_sum_pd]
  rfl

lemma conformal [ConformalAPI]
    (hg : M.IsMetricAt 1 g x) (hh : M.IsMetricAt 1 h x)
    (hu : CdAt M line 1 u x) (hne : u x ≠ 0) (scale : ∀ᶠ y in 𝓝 x, g y = u y ^ 2 • h y)
    (hf : CdAt M line 2 f x) (v w : V 4) :
    u x * bil (M.hessian h f x) v w =
      u x * bil (M.hessian g f x) v w +
      (d M u x v * d M f x w + d M u x w * d M f x v -
        bil (g x) v w * d M f x (M.gradUp g u x)) := by
  let e := M.chart x
  have m := M.mem x
  have ue : (u ∘ e.symm) (e x) = u x := congrArg u (e.left_inv m)
  have s : ∀ᶠ y in 𝓝 (e x),
      M.inChart g e y = (u ∘ e.symm) y ^ 2 • M.inChart h e y := by
    filter_upwards [(e.tendsto_symm m).eventually scale] with y hy
    unfold Mfd.inChart Mfd.pullback
    rw [hy, smul_pull]; rfl
  have c := hg.coord.conformal_christApply hh.coord (hu.linear_target _ m)
    (ue.symm ▸ hne) s v w
  rw [ue, Mfd.inChart_center] at c
  have b := congrArg (fderiv ℝ (f ∘ e.symm) (e x)) c
  simp only [map_sub, map_add, map_smul, smul_eq_mul] at b
  simp only [Mfd.hessian, Coord.bil_hessian (hf.linear_target _ m), d_def, Mfd.gradUp]
  rw [← b, mul_sub, mul_sub, mul_sub]
  abel

end Hess

open Hess

lemma ambient_tensors [CurvatureAPI] {g : Lor M} {f : M → ℝ}
    (hg : g.Regular 2 U) (hx : x ∈ U) (hf : CdAt M line 2 f x) :
    M.TensorAt 0 (M.hessian g.mat f) x ∧ M.TensorAt 0 (M.schouten g.mat) x := by
  apply tensors
  filter_upwards [hf.eventually hg.reg₂ reg_line (by decide), hg.isOpen.mem_nhds hx]
    with y hy my
  exact ⟨hg.isMetricAt my, hy, hg.reg.cdAt (hg.isOpen.mem_nhds my)⟩

namespace Local

variable [CurvatureAPI] [ConformalAPI] (h : W.Local 2 U)
include h

lemma face_eqs (hx : x ∈ W.face U) :
    M.hessian W.h.mat W.Ω x = W.lap x • W.h.mat x ∧ d M W.Ω x (W.normal x) = 1 := by
  obtain ⟨a, b⟩ := h.equations hx.1
  rw [hx.2, zero_smul, add_zero] at a
  rw [hx.2, mul_zero, zero_mul, add_zero] at b
  exact ⟨a, (bil_grad (h.isMetricAt hx.1).det_ne _ _).symm.trans b⟩

lemma lap_ct (hx : x ∈ W.face U) : ContinuousWithinAt W.lap (W.face U) x := by
  obtain ⟨B, sub, reg⟩ := h.regularNear
  obtain ⟨v, hv⟩ := (h.good hx.1).exists_time
  let g := W.h.mat
  let k := M.hessian g W.Ω
  let val (r : M → Mat 4 4) (y : M) :=
    bil (M.inChart r (M.chart x) (M.chart x y)) v v
  have m := M.mem x
  have ct : ContinuousAt (val k) x :=
    (((ambient_tensors reg (sub hx.1) (h.cdNear.cdAt hx.1)).1 _ m).continuousAt.comp
      ((M.chart x).continuousAt m)).bil continuousAt_const continuousAt_const
  have cg : ContinuousAt (val g) x :=
    (((h.isMetricAt hx.1).chart m).contDiffAt.continuousAt.comp
      ((M.chart x).continuousAt m)).bil continuousAt_const continuousAt_const
  have n : val g x ≠ 0 := by
    simp only [val, Mfd.inChart_center]
    exact ((h.good hx.1).neg hv).ne
  refine (ct.div cg n).continuousWithinAt.congr_of_eventuallyEq_of_mem ?_ hx
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((M.chart x).open_source.mem_nhds m),
    (cg.eventually_ne n).filter_mono nhdsWithin_le_nhds] with y hy my ny
  apply (eq_div_iff ny).mpr
  simp only [val, k, g, Mfd.inChart, Mfd.pullback, (M.chart x).left_inv my,
    (h.face_eqs hy).1, smul_pull, smul_bil]

end Local

/-! ## The auxiliary metric -/

namespace Aux

private def u (W : Wall M) (a : ℝ) : M → ℝ := fun x => Real.exp (-a * W.Ω x)
private def r (W : Wall M) (a : ℝ) : M → ℝ := fun x => ((u W a x)^2)⁻¹
private def g (W : Wall M) (a : ℝ) : Lor M := rescale W.h (r W a)

variable {a : ℝ}

private lemma upos : 0 < u W a x := Real.exp_pos _
private lemma pos : 0 < r W a x := inv_pos.mpr (pow_pos upos 2)

private lemma scale (x : M) : W.h.mat x = u W a x ^ 2 • (g W a).mat x :=
  (smul_inv_smul₀ (pow_pos upos 2).ne' (W.h.mat x)).symm

private lemma same : (g W a).SameCones W.h := by
  refine ⟨rfl, ?_⟩
  funext x v
  exact propext ((W.h.cone x).scale_causal pos)

private lemma cd {k : ℕ∞ω} (h : CdAt M line k W.Ω x) : CdAt M line k (u W a) x :=
  ((cdAt_iff_contDiffAt line line).mpr Real.contDiff_exp.contDiffAt).comp x
    (cdAt_const.mul h)

private lemma regular (reg : W.h.Regular 2 U) (ho : ∀ x ∈ U, CdAt M line 2 W.Ω x) :
    (g W a).Regular 2 U :=
  rescale_regular reg
    (fun _ hx => (((cd (ho _ hx)).pow 2).inv (pow_pos upos 2).ne').cdWithinAt)
    (fun _ _ => pos)

private lemma du (h : CdAt M line 1 W.Ω x) (hx : W.Ω x = 0) (v : V 4) :
    d M (u W a) x v = -a * d M W.Ω x v := by
  rw [d_def, d_def]
  have m := M.mem x
  have df := (h.linear_target _ m).differentiableAt one_ne_zero
  erw [(df.hasFDerivAt.const_mul (-a)).exp.fderiv]
  simp only [Function.comp_apply, (M.chart x).left_inv m, hx, mul_zero, Real.exp_zero, one_smul]
  rfl

variable [CurvatureAPI] [ConformalAPI]

private lemma neg (h : W.Local 2 U) (hx : x ∈ W.face U)
    (hg : M.IsMetricAt 1 (g W a).mat x) (ha : 0 < a) (hl : 0 < W.lap x + a)
    {v : V 4} (hv : W.h.time x v) :
    bil (M.hessian (g W a).mat W.Ω x) v v < 0 := by
  obtain ⟨e, n⟩ := h.face_eqs hx
  have hh := (h.isMetricAt hx.1).of_le h.one_le
  have f := h.cdNear.cdAt hx.1
  have f₁ := f.of_le h.one_le
  have b := conformal hh hg (cd (a := a) f₁) upos.ne' (.of_forall scale) f v v
  have z : d M W.Ω x (M.gradUp W.h.mat (u W a) x) = -a := by
    rw [← bil_grad hh.det_ne, bil_comm hh.isSymm, bil_grad hh.det_ne, du f₁ hx.2]
    rw [normal] at n
    rw [n, mul_one]
  rw [e, smul_bil, du f₁ hx.2, z, show u W a x = 1 by simp [u, hx.2], one_mul,
    one_mul] at b
  have t : bil (W.h.mat x) v v < 0 := (h.good hx.1).neg hv
  have d := mul_nonneg ha.le (sq_nonneg (d M W.Ω x v))
  rw [b]
  linarith only [mul_neg_of_pos_of_neg hl t, d]

end Aux

/-! ## Negativity and the shortcut property -/

private lemma second {f g : ℝ → ℝ} {a t : ℝ} (h : IsLocalMin f t)
    (d : ∀ᶠ s in 𝓝 t, HasDerivAt f (g s) s) (e : HasDerivAt g a t) : 0 ≤ a := by
  by_contra! hn
  have z := d.self_of_nhds.deriv.symm.trans h.deriv_eq_zero
  have ev : ∀ᶠ s in 𝓝[>] t, slope g t s < 0 :=
    (e.tendsto_slope.mono_left (nhdsGT_le_nhdsNE t)).eventually (gt_mem_nhds hn)
  obtain ⟨b, hb, m⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (ev.and ((d.and h).filter_mono nhdsWithin_le_nhds))
  change t < b at hb
  have ct : ContinuousOn f (Icc t b) := by
    intro s hs
    rcases hs.1.eq_or_lt with rfl | ht
    · exact d.self_of_nhds.continuousAt.continuousWithinAt
    · exact (m ⟨ht, hs.2⟩).2.1.continuousAt.continuousWithinAt
  obtain ⟨s, hs, c⟩ := exists_hasDerivAt_eq_slope f g hb ct
    (fun s hs => (m ⟨hs.1, hs.2.le⟩).2.1)
  apply (m ⟨hs.1, hs.2.le⟩).1.not_ge
  rw [slope_def_field, z, sub_zero, c]
  exact div_nonneg (div_nonneg (sub_nonneg.mpr (m ⟨hb, le_rfl⟩).2.2)
    (sub_nonneg.mpr hb.le)) (sub_nonneg.mpr hs.1.le)

lemma hessian_geo {g : Lor M} {p : ℝ → Tangent M} {I : Set ℝ} {t : ℝ} {f : M → ℝ}
    (hp : g.GeoOn p I) (ht : t ∈ I) (hf : CdAt M line 2 f (p t).base) :
    HasDerivWithinAt (fun s => f (p s).base) (d M f (p t).base (p t).vec) I t ∧
    HasDerivWithinAt (fun s => d M f (p s).base (p s).vec)
      (eval M (M.hessian g.mat f) (p t)) I t := by
  refine ⟨curve (hf.of_le (by decide)) (hp.hasVelWithinAt ht), ?_⟩
  have r := curve_d (hc := hp t ht) hf
  simpa only [d, Matrix.mulVec_zero, Pi.zero_apply, add_zero, eval] using r

private lemma min_geo [GeoCore] {g : Lor M} (reg : g.Regular 2 U)
    {p : Tangent M} {t : ℝ} {f : M → ℝ}
    (hf : ∀ x ∈ U, CdAt M line 2 f x)
    (l : g.Lives U p t) (h : IsLocalMin (f ∘ g.pos U p) t) :
    0 ≤ eval M (M.hessian g.mat f) (g.flow U p t) := by
  have e {s} (ls : g.Lives U p s) :=
    hessian_geo (reg.geoOn_flow p) ls (hf _ ls.pos_mem)
  exact second h ((l.eventually_time reg).mono fun s ls =>
    (e ls).1.hasDerivAt (ls.eventually_time reg)) ((e l).2.hasDerivAt (l.eventually_time reg))

private lemma direction_geo [GeoCore] {g : Lor M} (reg : g.Regular 2 U)
    {p : Tangent M} {f : M → ℝ} (hp : p.base ∈ U)
    (hf : CdAt M line 2 f p.base) (z : f p.base = 0) (pos : 0 < d M f p.base p.vec) :
    ∀ᶠ t in 𝓝[≥] (0 : ℝ), 0 ≤ f (g.pos U p t) := by
  have l := reg.lives_zero (p := p) hp
  have geo := hessian_geo (reg.geoOn_flow p) l (f := f)
  rw [flow_zero] at geo
  have e := (geo hf).1.hasDerivAt (l.eventually_time reg)
  have ev := (e.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)).eventually (lt_mem_nhds pos)
  obtain ⟨b, hb, m⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ev
  refine mem_nhdsGE_iff_exists_Icc_subset.mpr ⟨b, hb, ?_⟩
  rintro t ⟨ht, hle⟩
  change 0 ≤ f (g.pos U p t)
  rcases ht.eq_or_lt with rfl | ht
  · rw [pos_zero, z]
  have s : 0 < slope (fun s => f (g.flow U p s).base) 0 t := m ⟨ht, hle⟩
  rw [slope_def_field, flow_zero, z, sub_zero, sub_zero, div_pos_iff_of_pos_right ht] at s
  exact s.le

namespace Local
open Aux
variable [CurvatureAPI] [ConformalAPI] (h : W.Local 2 U)
include h

lemma inward (hx : x ∈ W.face U) : ∃ v, W.h.time x v ∧ 0 < d M W.Ω x v := by
  obtain ⟨v, hv, hz⟩ := h.exists_time hx
  let w (t : ℝ) := v + t • W.normal x
  have ct : ContinuousWithinAt w (Ioi 0) 0 :=
    continuousWithinAt_const.add (continuousWithinAt_id.smul continuousWithinAt_const)
  have e : ∀ᶠ t in 𝓝[>] (0 : ℝ), W.h.time x (w t) :=
    ct ((h.good hx.1).isOpen_time.mem_nhds (show W.h.time x (w 0) by simpa [w]))
  obtain ⟨t, hw, ht⟩ := (e.and self_mem_nhdsWithin).exists
  refine ⟨_, hw, ?_⟩
  have n := (h.face_eqs hx).2
  unfold d w
  unfold d at n
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, hz, zero_add, Pi.smul_apply, n, smul_eq_mul, mul_one]
  exact ht

/-- Timelike chords of a suitable auxiliary metric stay in the region. -/
lemma exists_patch [GeoAPI] [PathTheory] [NormalAPI] (hf : x ∈ W.face U) :
    ∃ B V g H, x ∈ B ∧ Bowl.Patch W U B V g H := by
  have hx := hf.1
  obtain ⟨a, ha⟩ := exists_gt (max 0 (-W.lap x))
  obtain ⟨ha, hax⟩ := max_lt_iff.mp ha
  have lap : ∀ᶠ y in 𝓝 x, y ∈ W.face U → 0 < W.lap y + a :=
    eventually_nhdsWithin_iff.mp (((h.lap_ct hf).add continuousWithinAt_const).eventually
      (lt_mem_nhds (neg_lt_iff_pos_add'.mp hax)))
  obtain ⟨B, sub, r⟩ := h.regularNear
  obtain ⟨C, s, op, xc⟩ := mem_nhds_iff.mp
    ((h.cdNear.eventually hx).and (show ∀ᶠ y in 𝓝 x, y ∈ B from r.isOpen.mem_nhds (sub hx)))
  have rc := r.mono op (show C ⊆ B from fun _ hy => (s hy).2)
  have rg := Aux.regular (a := a) rc (fun _ hy => (s hy).1)
  obtain ⟨V, hv, xv, sv⟩ := rg.exists_normal xc ((h.eventually hx).and lap)
  have cd (y) (hy : y ∈ V) : CdAt M line 2 W.Ω y := (s (sv hy).1).1
  have bowl : Bowl W U V (Aux.g W a) (eval M (M.hessian (Aux.g W a).mat W.Ω)) := by
    refine ⟨rc.mono hv.isOpen (fun _ hy => (sv hy).1), fun hy => (sv hy).2.1,
      fun hy => (cd _ hy).continuousAt, Aux.same, hv, ?_, min_geo hv.toRegular cd⟩
    intro p hp ti z
    have face : p.base ∈ W.face U := ⟨(sv hp).2.1.mpr z.ge, z⟩
    have hn := Aux.neg h face ((hv.isMetricAt hp).of_le h.one_le) ha ((sv hp).2.2 face) ti
    exact (continuous_eval (ambient_tensors hv.toRegular hp (cd _ hp)).1).eventually
      (gt_mem_nhds hn)
  obtain ⟨v, vt, pos⟩ := h.inward hf
  obtain ⟨B, xb, patch⟩ := bowl.patch (p := ⟨x, v⟩) xv vt
    (direction_geo hv.toRegular xv (cd _ xv) hf.2 pos)
  exact ⟨B, _, _, _, xb, patch⟩

/-- Targeted form of timelike geodesic convexity, using a conformal metric. -/
lemma short [GeoAPI] [PathTheory] [NormalAPI] : W.Short U := by
  intro x hx
  rcases h.dichotomy hx with hi | hf
  · exact ⟨interior U, h.regular, hi, fun _ _ _ _ c => c.mono interior_subset⟩
  obtain ⟨B, V, g, H, xb, patch⟩ := h.exists_patch hf
  refine ⟨B, patch.reg.mono patch.isOpen patch.subset, xb, ?_⟩
  intro y z yu zu c
  refine ⟨_, patch.chord c.left_mem c.right_mem yu zu ?_⟩
  rw [patch.conform.chron]
  exact c.mono patch.subset

end Local

/-! ## The transversality alternative -/

private lemma oscillator {f g c : ℝ → ℝ}
    (cont : ContinuousOn c J)
    (der : ∀ t ∈ J, HasDerivWithinAt f (g t) J t ∧ HasDerivWithinAt g (c t * f t) J t)
    {s : ℝ} (hs : s ∈ J) (z : f s = 0) (z' : g s = 0) :
    ∀ t ∈ J, f t = 0 := by
  let A (t : ℝ) (v : ℝ × ℝ) := (v.2, c t * v.1)
  obtain ⟨B, b⟩ := isCompact_Icc.exists_bound_of_continuousOn cont
  let K : NNReal := ⟨max 1 B, zero_le_one.trans (le_max_left _ _)⟩
  have lip (t) (ht : t ∈ J) : LipschitzOnWith K (A t) univ := by
    apply LipschitzWith.lipschitzOnWith
    apply LipschitzWith.of_dist_le_mul
    intro v w
    rw [Prod.dist_eq]
    apply max_le
    · exact (show dist v.2 w.2 ≤ dist v w by rw [Prod.dist_eq]; exact le_max_right ..).trans
        (le_mul_of_one_le_left dist_nonneg (le_max_left _ _))
    · rw [show (A t v).2 = c t * v.1 from rfl, show (A t w).2 = c t * w.1 from rfl,
        dist_eq_norm_sub, ← mul_sub, norm_mul, ← dist_eq_norm_sub]
      exact mul_le_mul ((b t ht).trans (le_max_right _ _))
        (by rw [Prod.dist_eq]; exact le_max_left ..) dist_nonneg K.2
  let F (t) := (f t, g t)
  have D (t) (ht : t ∈ J) : HasDerivWithinAt F (A t (F t)) J t :=
    (der t ht).1.prodMk (der t ht).2
  have C : ContinuousOn F J := fun t ht => (D t ht).continuousWithinAt
  have Dz (t) (I) : HasDerivWithinAt (fun _ => 0) (A t 0) I t := by
    rw [show A t 0 = 0 from Prod.ext rfl (mul_zero _)]
    exact hasDerivWithinAt_const ..
  have Z : F s = 0 := Prod.ext z z'
  intro t ht
  suffices F t = 0 from congrArg Prod.fst this
  rcases le_total s t with h | h
  · have sub : Icc s 1 ⊆ J := Icc_subset_Icc hs.1 le_rfl
    refine ODE_solution_unique_of_mem_Icc_right
      (fun _ hu => lip _ (sub (Ico_subset_Icc_self hu))) (C.mono sub) ?_
      (fun _ _ => trivial) continuousOn_const (fun _ _ => Dz _ _)
      (fun _ _ => trivial) Z ⟨h, ht.2⟩
    intro u hu
    have hj := sub (Ico_subset_Icc_self hu)
    exact (D _ hj).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hu.2) (Icc_subset_Icc hj.1 le_rfl))
  · have sub : Icc 0 s ⊆ J := Icc_subset_Icc le_rfl hs.2
    refine ODE_solution_unique_of_mem_Icc_left
      (fun _ hu => lip _ (sub (Ioc_subset_Icc_self hu))) (C.mono sub) ?_
      (fun _ _ => trivial) continuousOn_const (fun _ _ => Dz _ _)
      (fun _ _ => trivial) Z ⟨ht.1, h⟩
    intro u hu
    have hj := sub (Ioc_subset_Icc_self hu)
    exact (D _ hj).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsLE hu.1) (Icc_subset_Icc le_rfl hj.2))

/-- A null geodesic in the compactified spacetime that meets the wall is either
everywhere in the wall or meets it only at endpoints, and transversally there.
Indeed Ω obeys a linear second order equation along the geodesic. -/
lemma NullSegment.dichotomy [CurvatureAPI] [ConformalAPI] [GeoCore]
    (h : W.Local 2 U) {p} (hp : W.NullSegment U p) :
    (∀ t ∈ J, (p t).base ∈ W.face U) ∨
    ((∀ t ∈ Ioo (0 : ℝ) 1, (p t).base ∈ interior U) ∧
      ((p 0).base ∈ W.face U → 0 < d M W.Ω (p 0).base (p 0).vec) ∧
      ((p 1).base ∈ W.face U → d M W.Ω (p 1).base (p 1).vec < 0)) := by
  let f := fun t => W.Ω (p t).base
  let g := fun t => d M W.Ω (p t).base (p t).vec
  let c := fun t => -Hess.eval M (M.schouten W.h.mat) (p t)
  have nn (t) (ht : t ∈ J) : 0 ≤ f t := h.nonneg (hp.mem t ht)
  have der (t) (ht : t ∈ J) : HasDerivWithinAt f (g t) J t ∧
      HasDerivWithinAt g (c t * f t) J t := by
    convert hessian_geo hp.geo ht (h.cdNear.cdAt (hp.mem t ht)) using 2
    simp only [f, c, Hess.eval]
    rw [eq_sub_of_add_eq (h.equations (hp.mem t ht)).1, sub_bil, smul_bil, smul_bil]
    have z := hp.null t ht
    unfold normSq at z
    rw [z, mul_zero, zero_sub, neg_mul, mul_comm]
  have ct : ContinuousOn c J := by
    obtain ⟨B, sub, reg⟩ := h.regularNear
    intro t ht
    have m := hp.mem t ht
    have k := (ambient_tensors reg (sub m) (h.cdNear.cdAt m)).2
    exact ((continuous_eval k).comp_continuousWithinAt (hp.geo.continuousOn t ht)).neg
  refine or_iff_not_imp_left.mpr fun hn => ?_
  have ne (t) (ht : t ∈ J) (z : f t = 0) : g t ≠ 0 := fun e =>
    hn (fun s hs => ⟨hp.mem s hs, oscillator ct der ht z e s hs⟩)
  have bot (t) (ht : t ∈ J) : (𝓝[Ioo (0 : ℝ) 1] t).NeBot := by
    rwa [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
  have slope (t) (ht : t ∈ J) (n : t ∉ Ioo (0 : ℝ) 1) :=
    (hasDerivWithinAt_iff_tendsto_slope' n).mp ((der t ht).1.mono Ioo_subset_Icc_self)
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have m := Ioo_subset_Icc_self ht
    have b := Icc_mem_nhds ht.1 ht.2
    refine h.interior_iff.mpr ⟨hp.mem t m, (nn t m).lt_of_ne fun z => ?_⟩
    have min : IsLocalMin f t := by
      filter_upwards [b] with s hs
      exact z.ge.trans (nn s hs)
    exact ne t m z.symm (((der t m).1.hasDerivAt b).deriv.symm.trans min.deriv_eq_zero)
  · rintro ⟨_, z⟩
    change f 0 = 0 at z
    have := bot 0 j0
    refine lt_of_le_of_ne (ge_of_tendsto (slope 0 j0 (by simp)) ?_) (ne 0 j0 z).symm
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [slope_def_field, z, sub_zero, sub_zero]
    exact div_nonneg (nn s (Ioo_subset_Icc_self hs)) hs.1.le
  · rintro ⟨_, z⟩
    change f 1 = 0 at z
    have := bot 1 j1
    refine lt_of_le_of_ne (le_of_tendsto (slope 1 j1 (by simp)) ?_) (ne 1 j1 z)
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [slope_def_field, z, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (nn s (Ioo_subset_Icc_self hs))
      (sub_nonpos.mpr hs.2.le)

/-- A causal path with no chronological shortcut is an ordinary null geodesic
(up to monotone reparameterization, pauses allowed). By `NullSegment.dichotomy`
it meets the wall only transversely at endpoints, unless wholly there.
In particular, applies to all first-arrival paths in the measurement interpretation. -/
lemma Local.prompt_param [CurvatureAPI] [ConformalAPI]
    [NormalAPI] [GeoAPI] [PathTheory] [PushAPI]
    {k : ℕ∞ω} (h : W.Local k U) {a b : ℝ} {c : ℝ → M}
    (i : a < b) (hc : W.h.CausalOn c (Icc a b)) (m : MapsTo c (Icc a b) U)
    (hn : ¬ W.h.Chron U (c a) (c b)) (ne : ∃ t ∈ Icc a b, c a ≠ c t) :
    ∃ p, W.NullSegment U p ∧ Param c (fun t => (p t).base) a b 0 1 := by
  have h₂ := h.of_le le_rfl h.low
  obtain ⟨_, sub, reg⟩ := h₂.regularNear
  exact h₂.short.param reg sub i hc m hn ne

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall
