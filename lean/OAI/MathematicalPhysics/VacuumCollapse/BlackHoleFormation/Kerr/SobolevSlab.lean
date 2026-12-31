module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Sobolev
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Tube.Measure
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.TubeProbes
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarAxisJet
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.SlabMajor
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Slab
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Cost
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import Mathlib.Data.Set.Finite.List
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.TubeStripProbes
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Caps

/-!
# Point and slab estimates by localized Sobolev
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
noncomputable section
open SmoothBranching
open scoped SmoothBranching.Ultra.Grow

/-!
## Localized trace inequalities inside a tube

Around any point we can use an annulus of width proportional to x, ending
or starting there. With the far flag set we keep it inside x ≤ 1/8.
And unless near initial time, we can look backwards one time unit at that
fixed annulus: the moving wall only recedes.
-/

section
namespace Sobolev
open SmoothBranching.Extensions
open _root_.Set MeasureTheory
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-! ## Space-time version of the shell inequality -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {g : Word → V 4 → E} {H : V 4 → ℝ}

private lemma Chain.shift {n m : ℕ} {z : V 4} {h : ℝ}
    (hc : Chain g n z h) (l : Word) (hm : m + l.length ≤ n) :
    Chain (fun w => g (w ++ l)) m z h where
  cd w := hc.cd (w ++ l)
  step a w := hc.step a (w ++ l)
  bound w hw := hc.bound (w ++ l) (List.length_append ▸ (Nat.add_le_add_right hw _).trans hm)

private def annulus (a b : ℝ) : Set (V 3) := rad ⁻¹' Icc a b

private lemma compact (a b : ℝ) : IsCompact (annulus a b) :=
  (isCompact_rad_le b).of_isClosed_subset (isClosed_Icc.preimage continuous_rad) fun _ h => h.2

private lemma shell_time {a b t : ℝ} (ha : 1 ≤ a) (hab : a < b) (hb : b-a ≤ 2-b)
    (hc : ContinuousOn (fun p => H (tx p.1 p.2)) (Icc (t-1) t ×ˢ annulus a b))
    (chain : ∀ s ∈ Icc (t-1) t, ∀ y ∈ annulus a b, Chain g 4 (tx s y) (H (tx s y)))
    {y : V 3} (hy : rad y ∈ Icc a b) :
    (b-a) * ‖g [] (tx t y)‖ ^ 2 ≤
      3 * (3 * (216 ^ 2 * 4)) * ∫ p in Icc (t-1) t ×ˢ annulus a b, H (tx p.1 p.2) := by
  let F (s : ℝ) := ∫ y in annulus a b, H (tx s y)
  have hi : Integrable (fun p => H (tx p.1 p.2))
      ((volume.restrict (Icc (t-1) t)).prod (volume.restrict (annulus a b))) := by
    rw [Measure.prod_restrict]
    exact hc.integrableOn_compact (isCompact_Icc.prod (compact a b))
  have fi : IntegrableOn F (Icc (t-1) t) := hi.integral_prod_left
  let f s := g [] (tx s y)
  have cd s (hs : s ∈ Icc (t-1) t) : ContDiffAt ℝ 1 f s :=
    ((chain s hs y hy).cd []).comp s (contDiffAt_id.tx contDiffAt_const)
  let C : ℝ := 3 * (216 ^ 2 * 4)
  let G s := (b-a)⁻¹ * (C * F s)
  have ht := sub_lt_self t zero_lt_one
  have h := square_trace (H := G) ht (right_mem_Icc.mpr ht.le)
    ((fi.const_mul C).const_mul _) cd (by
      intro s hs
      have le (w : Word) (hw : 3 + w.length ≤ 4) :
          ‖g w (tx s y)‖ ^ 2 ≤ G s := by
        refine (le_inv_mul_iff₀ (sub_pos.mpr hab)).mpr ?_
        exact shell_trace ha hab hb
          (hc.comp (continuousOn_const.prodMk continuousOn_id) (fun _ h => ⟨hs,h⟩))
          (fun y hy => (chain s hs y hy).shift w hw) hy
      refine ⟨le [] (by decide), ?_⟩
      have ch := chain s hs y hy
      have d : HasDerivAt f (Z .time (g []) (tx s y)) s :=
        ((ch.cd []).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
          s ((hasDerivAt_id' s).tx (hasDerivAt_const s y))
      rw [sub_sub_cancel, one_mul, d.deriv, ch.step]
      exact le _ (by decide))
  unfold G at h
  rw [sub_sub_cancel, one_mul, integral_const_mul, integral_const_mul, mul_left_comm] at h
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hi, mul_assoc (3:ℝ)]
  exact (le_inv_mul_iff₀ (sub_pos.mpr hab)).mp h

/-! ## Fitting a box -/

variable {u : Tube} {t T : ℝ} {z : V 4}

@[expose] public def Local (z p : V 4) : Prop :=
  p 0 ∈ Icc (z 0 - 1) (z 0) ∧ x p ∈ Icc (x z / 2) (2 * x z) ∧
    (x z ≤ 1/8 → x p ≤ 1/8)

private structure Fits (u : Tube) (z : V 4) (a b : ℝ) : Prop where
  lo : 1 ≤ a
  lt : a < b
  width : b-a = x z / 16
  hi : b-a ≤ 2-b
  here : rad (sp z) ∈ Icc a b
  small : annulus a b ⊆ u.shell (z 0)
  near (p : V 4) (ht : p 0 ∈ Icc (z 0 - 1) (z 0)) (hp : sp p ∈ annulus a b) : Local z p

private lemma fits (hu : u.Good (z 0)) (hz : z ∈ u.face (z 0)) :
    ∃ a b, Fits u z a b := by
  obtain ⟨hz₁,hz₂⟩ := hz.2
  obtain ⟨il,iu⟩ := hu.inner
  have ou := hu.outer
  have pos := (hu.b_pos _).trans_le hz₁
  obtain ⟨l,h,ll,lz,zh,hh,width,far⟩ :
      ∃ l h, u.b (z 0) ≤ l ∧ l ≤ x z ∧ x z ≤ h ∧ h ≤ u.a ∧
        h - l = x z / 16 ∧ (x z ≤ 1/8 → h ≤ 1/8) := by
    have wpos : 0 < x z / 16 := by positivity
    rcases le_total (x z) (9/80) with le | le
    · have h : x z + x z / 16 ≤ 1/8 := by linarith only [le]
      exact ⟨x z, _, hz₁, le_rfl, (lt_add_of_pos_right _ wpos).le,
        h.trans ((by norm_num : (1:ℝ)/8 ≤ 0.5).trans il), add_sub_cancel_left _ _, fun _ => h⟩
    · exact ⟨x z - x z / 16, x z, by linarith only [ou,le], sub_le_self _ wpos.le,
        le_rfl, hz₂, sub_sub_cancel _ _, id⟩
  have ex : 2-l - (2-h) = x z / 16 := (by ring : 2-l - (2-h) = h-l).trans width
  have lpos : x z / 2 ≤ l := by linarith only [width,zh,pos]
  refine ⟨2-h, 2-l, by linarith only [hh,iu], ?_, ex, ?_, ?_, ?_, ?_⟩
  · rw [← sub_pos, ex]; positivity
  · rw [ex, sub_sub_cancel]; exact le_trans (by linarith only [pos]) lpos
  · rw [← two_sub_x]
    exact ⟨sub_le_sub_left zh _, sub_le_sub_left lz _⟩
  · exact fun _ hy => ⟨(sub_le_sub_left hh _).trans hy.1, hy.2.trans (sub_le_sub_left ll _)⟩
  · intro p ht hp
    have ph : x p ≤ h := sub_le_comm.mp hp.1
    exact ⟨ht, ⟨lpos.trans (le_sub_comm.mp hp.2), ph.trans (by linarith only [lz,width,pos])⟩,
      fun h => ph.trans (far h)⟩

private def cell (a b : ℝ) (z : V 4) : Set (V 4) :=
  {p | p 0 ∈ Icc (z 0 - 1) (z 0) ∧ sp p ∈ annulus a b}

private lemma cell_meas (a b : ℝ) (z : V 4) : MeasurableSet (cell a b z) :=
  ((continuous_apply 0).measurable measurableSet_Icc).inter
    (continuous_sp.measurable (compact a b).measurableSet)

public theorem cell_slice (hu : u.Good t) (hz : z ∈ u.face t)
    (hc : ContinuousOn H (u.face t))
    (chain : ∀ p ∈ u.face t, Chain g 3 p (H p)) :
    ∃ s, MeasurableSet s ∧ (∀ p ∈ s, Local z p) ∧
      x z / 16 * ‖g [] z‖ ^ 2 ≤
        3 * (216 ^ 2 * 4) * ∫ p in s, H p ∂u.slice t := by
  obtain rfl := hz.1
  obtain ⟨a,b,f⟩ := fits hu hz
  refine ⟨_, cell_meas a b z, fun p hp => f.near p hp.1 hp.2, ?_⟩
  have pre : tx (z 0) ⁻¹' cell a b z = annulus a b := by
    ext y
    simp only [cell, mem_preimage, mem_ofPred_eq, tx_zero, sp_tx]
    exact and_iff_right (right_mem_Icc.mpr (sub_le_self _ zero_le_one))
  have mp := (u.mp_slice (z 0)).restrict_preimage (cell_meas a b z)
  rw [pre, Measure.restrict_restrict (compact a b).measurableSet,
    inter_eq_self_of_subset_left f.small] at mp
  rw [← mp.integral_comp (Tube.me_tx _) H, ← f.width]
  have maps : MapsTo (tx (z 0)) (annulus a b) (u.face (z 0)) :=
    fun _ hy => u.tx_face.mpr (f.small hy)
  conv_lhs => rw [← tx_sp z]
  exact shell_trace f.lo f.lt f.hi
    (hc.comp (continuous_const.tx continuous_id).continuousOn maps)
    (fun y hy => chain _ (maps hy)) f.here

public theorem cell_bulk (hu : u.Good T) (hz : z ∈ u.dom T) (late : 1 ≤ z 0)
    (hc : ContinuousOn H (u.dom T))
    (chain : ∀ p ∈ u.dom T, Chain g 4 p (H p)) :
    ∃ s, MeasurableSet s ∧ (∀ p ∈ s, Local z p) ∧
      x z / 16 * ‖g [] z‖ ^ 2 ≤
        3 * (3 * (216 ^ 2 * 4)) * ∫ p in s, H p ∂u.bulk T := by
  obtain ⟨a,b,f⟩ := fits (hu.mono hz.1) ⟨rfl,hz.2⟩
  refine ⟨_, cell_meas a b z, fun p hp => f.near p hp.1 hp.2, ?_⟩
  let S := Icc (z 0 - 1) (z 0) ×ˢ annulus a b
  have maps : MapsTo (txCLE 3) S (u.dom T) :=
    fun _ hp => u.tx_dom.mpr
      ⟨⟨(sub_nonneg.mpr late).trans hp.1.1,hp.1.2.trans hz.1.2⟩,
        hu.shell_anti hp.1.2 (f.small hp.2)⟩
  have sub : cell a b z ⊆ u.dom T := by
    intro p hp
    rw [← tx_sp p]
    exact @maps (p 0, sp p) hp
  have pre : txCLE 3 ⁻¹' cell a b z = S := by
    ext p
    change tx p.1 p.2 ∈ cell a b z ↔ _
    simp only [cell, mem_ofPred_eq, tx_zero, sp_tx, S, mem_prod]
  have mp := Tube.volume_tx.restrict_preimage (cell_meas a b z)
  rw [pre] at mp
  rw [Tube.bulk, Measure.restrict_restrict (cell_meas a b z),
    inter_eq_self_of_subset_left sub, ← mp.integral_comp Tube.me_txCLE H, ← f.width]
  conv_lhs => rw [← tx_sp z]
  exact shell_time f.lo f.lt f.hi
    (hc.comp (txCLE 3).continuous.continuousOn maps)
    (fun s hs y hy => chain _ (@maps (s,y) ⟨hs,hy⟩)) f.here

end Sobolev
end

/-!
## Sobolev at a point

Point bounds from slice or bulk bounds. The latter need only be supplied at
probes `Local` to the point of interest: within one time unit backwards,
comparable x, also in the far collar if we started there. Lose three conormal
orders with slice input; four with space-time input (also need time at least
one then). `Local` makes it easy to exchange weights at the point and probe.
-/

section
namespace Sobolev
open Set SmoothBranching.Ultra Filter MeasureTheory
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {d : Drum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def words (k : ℕ) : Finset Word := (List.finite_length_le Axis k).toFinset

section
variable [UIdx] (f : Jet d.zone E) (k : ℕ)

private def h (z : d.zone.Loc) : ℝ :=
  ∑ w ∈ words k, ‖f.Zs w z‖ ^ 2

private lemma continuousOn_h : ContinuousOn (fun z => h f k (d.zone.loc z)) d.zone.set :=
  continuousOn_finsetSum _ fun w _ => (f.Zs w).continuousOn.norm.pow _

private lemma chain_h {n : ℕ} (l : Word) (hl : n + l.length ≤ k) (z : d.zone.Loc) :
    Chain (fun w => (f.Zs (w ++ l)).rep) n z.val (h f k (d.zone.loc z.val)) where
  cd w := ((f.Zs (w ++ l)).cd z).of_le (by simp)
  step a w := ((f.Zs ((a :: w) ++ l)).rep_val z).symm
  bound w hw := by
    rw [d.zone.loc_val, Jet.rep_val]
    exact Finset.single_le_sum (f := fun w => ‖f.Zs w z‖ ^ 2) (fun _ _ => sq_nonneg _)
      ((Set.Finite.mem_toFinset _).mpr
        (show (w ++ l).length ≤ k from
          List.length_append ▸ (Nat.add_le_add_right hw _).trans hl))
end

variable {f : Jet d.zone E} {z : ∀ [UIdx], d.zone.Loc}
variable {k : ℕ} {θ : Bool} {r : Hy ℝ}

private lemma h_bound (hc : Jet.ZCap z k θ f r) :
    h f k z ≲{θ} r ^ 2 := by
  have le (w) (hw : w ∈ words k) : ‖f.Zs w z‖ ^ 2 ≲{θ} r ^ 2 :=
    GRel.lpow .two (hc w ((Set.Finite.mem_toFinset (List.finite_length_le Axis k)).mp hw))
  cases θ
  · exact Bound.sum le
  · exact Little.sum le

private lemma h_integral (μ : Test d.zone)
    (hp : ∀ᶠ p in μ.probes, Jet.ZCap p.x k θ f (r * p.A)) :
    (∫ p, h f k (d.zone.loc p) ∂μ.m) ≲{θ} r ^ 2 := by
  refine ((μ.l1_iff (h f k)).mpr ?_).lintegral_real
  filter_upwards [hp] with p cp
  refine Rel.pre ?_ ((h_bound cp).trans (by ugrow []))
  change |h f k p.x| ≲ h f k p.x
  ugrow []

private lemma finish (μ : Test d.zone)
    (hp : ∀ᶠ p in μ.probes, Ev (Local z.val p.x.val) → Jet.ZCap p.x k θ f (r * p.A))
    {C : ℝ} (l : Word)
    (ineq : Ev (∃ s, MeasurableSet s ∧ (∀ p ∈ s, Local z.val p) ∧
      x z.val / 16 * ‖f.Zs l z‖ ^ 2 ≤ C * ∫ p in s, h f k (d.zone.loc p) ∂μ.m)) :
    ‖f.Zs l z‖ ≲{θ} r / √(x z.val) := by
  obtain ⟨s,ev⟩ := ev_exists.mp ineq
  have hi := h_integral (μ.restrict s) (f := f) (k := k) (θ := θ) (r := r)
    ((μ.probes_restrict_iff ev.left).mpr (hp.mono fun p hp mem =>
      hp (((ev.right.left.all p.x.val).and mem).mono fun ⟨h,g⟩ => h g)))
  change (∫ p in s, h f k (d.zone.loc p) ∂μ.m) ≲{θ} r ^ 2 at hi
  have pos : Ev (0 < x z.val) := Ev.of_forall (d.good.x_pos z.property)
  cases θ <;> simp only [Rel] at hi ⊢ <;> ugrow [pos,ev.right.right,hi]

public theorem point_slice {t : d.Time} (hz : Ev (z.val 0 = t.val))
    (hp : ∀ᶠ p in t.slice.probes, Ev (Local z.val p.x.val) →
      Jet.ZCap p.x (k+3) θ f (r * p.A)) :
    Jet.ZCap z k θ f (r / √(x z.val)) := by
  intro l hl
  refine finish (C := 3 * (216 ^ 2 * 4)) t.slice hp l (hz.mono ?_)
  intro i eq
  have mem : z.val ∈ d.tube.face t.val := ⟨eq, by rw [← eq]; exact z.property.2⟩
  rw [← (f.Zs l).rep_val z]
  exact cell_slice (g := fun w => (f.Zs (w ++ l)).rep)
    (H := fun p => h f (k+3) (d.zone.loc p)) t.good mem ((continuousOn_h f _).mono t.face_sub)
    (fun p hp => chain_h f _ l (by omega) ⟨p,t.face_sub hp⟩)

public theorem point_bulk {t : d.Time} (hz : Ev (z.val 0 ≤ t.val)) (late : Ev (1 ≤ z.val 0))
    (hp : ∀ᶠ p in t.bulk.probes, Ev (Local z.val p.x.val) →
      Jet.ZCap p.x (k+4) θ f (r * p.A)) :
    Jet.ZCap z k θ f (r / √(x z.val)) := by
  intro l hl
  refine finish (C := 3 * (3 * (216 ^ 2 * 4))) t.bulk hp l ((hz.and late).mono ?_)
  intro i hs
  have mem : z.val ∈ d.tube.dom t.val := ⟨⟨z.property.1.1,hs.1⟩,z.property.2⟩
  rw [← (f.Zs l).rep_val z]
  exact cell_bulk (g := fun w => (f.Zs (w ++ l)).rep)
    (H := fun p => h f (k+4) (d.zone.loc p)) t.good mem hs.2 ((continuousOn_h f _).mono t.dom_sub)
    (fun p hp => chain_h f _ l (by omega) ⟨p,t.dom_sub hp⟩)

variable {q : ∀ [UIdx], d.zone.Loc}

/-- Useful order comparisons for localizing the probe hypotheses. -/
public theorem local_facts (h : Ev (Local z.val q.val)) :
    Ev (0 < x z.val) ∧ Ev (0 < x q.val) ∧ x z.val ≐ x q.val ∧
    Ev (0 < 1 + z.val 0) ∧ Ev (0 < 1 + q.val 0) ∧
    1 + z.val 0 ≐ 1 + q.val 0 := by
  have hz : Ev (0 ≤ z.val 0) := Ev.of_forall z.property.1.1
  have hq : Ev (0 ≤ q.val 0) := Ev.of_forall q.property.1.1
  have pos : Ev (0 < x z.val) := Ev.of_forall (d.good.x_pos z.property)
  unfold Local at h
  simp only [mem_Icc] at h
  ugrow [hz, hq, pos, h.left.left, h.left.right, h.right.left.left, h.right.left.right]

end Sobolev
end

/-!
## Sobolev to slab estimates

For slabwise pointwise control use bulk estimates and, near time zero, slice estimates.
The Sobolev cell for a late time meets at most this slab and the preceding one (up to
boundaries). Bulk input on each of them with the additional slab amplitude is sufficient.
-/

section
namespace Sobolev
open SmoothBranching.Ultra Filter
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {d : Drum}

open Kerr.Gauge in
private lemma early {T v : ℝ} {n : ℕ} (h : v ∈ slab T n) (hv : v ≤ 1) : n = 0 := by
  cases n
  · rfl
  next n =>
    have := h.1
    rw [tick_succ] at this
    linarith only [this, hv, tick_nonneg n]

open Kerr.Gauge in
private lemma back {T v w : ℝ} {n : ℕ} (h : v ∈ slab T n) (hw : w ∈ Set.Icc (v - 1) v) (hw' : 0 ≤ w) :
    w ∈ slab T n ∨ 0 < n ∧ w ∈ slab T (n-1) := by
  rcases le_or_gt (tick n) w with hl | hl
  · exact Or.inl ⟨hl, hw.2.trans h.2⟩
  cases n
  · exact (not_lt_of_ge (tick_zero.le.trans hw') hl).elim
  next n =>
    refine Or.inr ⟨Nat.succ_pos n, ?_, le_min hl.le (hw.2.trans (slab_subset h).2)⟩
    change tick n ≤ w
    linarith only [h.1,hw.1,tick_succ n]

private lemma back_often {t : d.Time} {P : Probe d.zone → Prop}
    (h : ∀ᶠ p in t.bulk.probes, P p) :
    Often fun n A =>
      ∀ z : ∀ [UIdx], d.zone.Loc, Ev (z.val 0 ∈ slab t.val n) →
        ∀ᶠ p in t.bulk.probes, Ev (Local z.val p.x.val) →
          ∀ hp, P {p with A := A * p.A, pos := hp} := by
  have h' := t.often_of_bulk h
  majorize [h', often_prev h'] with n A cur prev
  intro z hz
  filter_upwards [(t.strip_iff _).mp cur,
    eventually_all.mpr fun (hn : Ev (0 < n)) => (t.strip_iff _).mp (prev hn)] with p c b hl
  rcases ev_or.mp ((hz.and hl).mono fun ⟨h,l⟩ => back h l.1 p.x.property.1.1) with hw | hw
  · exact c hw
  · exact b hw.left hw.right

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : Jet d.zone E} {k : ℕ} {θ : Bool} {t : d.Time}

public theorem point_slab
    (gate : (∀ [UIdx], d.zone.Loc) → Prop)
    (r : (∀ [UIdx], d.zone.Loc) → Hy ℝ)
    (hs : ∀ s ≤ t, ∀ᶠ p in s.slice.probes,
      ∀ z : ∀ [UIdx], d.zone.Loc, Ev (Local z.val p.x.val) → gate z → Ev (z.val 0 ≤ 1) →
        Jet.ZCap p.x (k+3) θ f (r z * √(x z.val) * p.A))
    (hb : ∀ᶠ p in t.bulk.probes,
      ∀ z : ∀ [UIdx], d.zone.Loc, Ev (Local z.val p.x.val) → gate z →
        Jet.ZCap p.x (k+4) θ f (r z * √(x z.val) * p.A)) :
    Often fun n A =>
      ∀ z : ∀ [UIdx], d.zone.Loc, Ev (z.val 0 ∈ slab t.val n) → gate z →
        Jet.ZCap z k θ f (r z * A) := by
  majorize [back_often hb, often_pos, often_atom 0] with n A b hA hA'
  intro z hz g
  have ht := hz.mono fun h => (slab_subset h).2
  have pos : Ev (0 < x z.val) := .of_forall (d.good.x_pos z.property)
  rcases ev_or.mp (Ev.of_forall (le_total (z.val 0) 1)) with he | he
  · let s : d.Time := ⟨z.val 0, z.property.1⟩
    refine (point_slice (t := s) (.of_forall rfl)
      ((hs s ht).mono fun _ h l => h z l g he)).trans ?_
    ugrow [pos, hA' ((hz.and he).mono fun h => early h.1 h.2)]
  · refine (point_bulk (t := t) (r := r z * √(x z.val) * A) ht he ?_).trans (by ugrow [pos])
    filter_upwards [b z hz] with p h l
    exact (h l ((hA.and p.pos).mono fun h => mul_pos h.1 h.2) z l g).trans (by
      change r z * √(x z.val) * (A * p.A) ≲ _
      ugrow [])

end Sobolev
end

/-!
## Sobolev estimates with weights on the outer collar

To pass to pointwise estimates from a FarCost one only needs to compute
the comparison between the density and desired pointwise price at
nearby points, paying the usual spatial loss of a square-root of x.
-/

namespace Far.FarCost
open SmoothBranching.Ultra Filter Sobolev
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {d : Drum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : Jet d.zone E} {w : V 4 → ℝ} {weak : Bool} {m k : ℕ} {ε : Hy ℝ} {θ : Bool} {t : d.Time}

public theorem trace_slice (h : FarCost f w weak m ε θ t) (hk : k+3 ≤ m)
    {z : ∀ [UIdx], d.zone.Loc} (ht : Ev (z.val 0 ≤ t.val)) (hx : Ev (x z ≤ 1/8))
    (r : Hy ℝ)
    (cmp : ∀ q : ∀ [UIdx], d.zone.Loc, Ev (Local z.val q.val) →
      1 / √(w q) ≲ r * √(x z)) :
    Jet.ZCap z k θ f (ε * r) := by
  let s : d.Time := ⟨z.val 0, z.property.1⟩
  have pos : Ev (0 < x z) := .of_forall (d.good.x_pos z.property)
  refine (point_slice (t := s) (r := ε * r * √(x z)) (.of_forall rfl) ?_).trans (by ugrow [pos])
  filter_upwards [h.slice s ht] with p hp l
  exact ((hp ((l.and hx).mono fun h => h.1.2.2 h.2)).mono hk).trans (by ugrow [cmp p.x l])

public theorem trace_slab (h : FarCost f w weak m ε θ t) (hk : k+4 ≤ m)
    (r : (∀ [UIdx], d.zone.Loc) → Hy ℝ)
    (slice : ∀ z q : ∀ [UIdx], d.zone.Loc, Ev (Local z.val q.val) → Ev (z.val 0 ≤ 1) →
      1 / √(w q) ≲ r z * √(x z))
    (bulk : ∀ z q : ∀ [UIdx], d.zone.Loc, Ev (Local z.val q.val) →
      1 / √(bulkWeight w weak q) ≲ r z * √(x z)) :
    Often fun n A =>
      ∀ z : ∀ [UIdx], d.zone.Loc, Ev (z.val 0 ∈ slab t.val n) → Ev (x z ≤ 1/8) →
        Jet.ZCap z k θ f (ε * r z * A) := by
  refine point_slab (f := f) (fun z => Ev (x z ≤ 1/8)) (fun z => ε * r z) ?_ ?_
  · intro s ht
    filter_upwards [h.slice s ht] with p hp z l hx e
    exact ((hp ((l.and hx).mono fun h => h.1.2.2 h.2)).mono (by omega)).trans
      (by ugrow [slice z p.x l e])
  · filter_upwards [h.bulk] with p hp z l hx
    exact ((hp ((l.and hx).mono fun h => h.1.2.2 h.2)).mono hk).trans (by ugrow [bulk z p.x l])

end Far.FarCost

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
