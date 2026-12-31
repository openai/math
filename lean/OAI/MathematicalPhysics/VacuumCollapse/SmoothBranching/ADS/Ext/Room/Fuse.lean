module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.TieRaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.BoilerHot

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.BoilerAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field

/-!
# Conserving the real representative

We have a zoom-field stationary stress and a real representative. We
hope the divergence for its solved metric already vanishes in the zoom
field; alternatively we have arranged it *very* small. We need actual
conservation for a real stress. We must preserve support within a
prescribed waste region.

Our hypotheses include basin geometry and two tiers of smallness for
the stress. Off the terminal region it's already quite small compared
with clearance losses. On the terminal region we can to some extent do
vertical transport with no clearance loss, so a prominent stress is
allowed there (parameter `D` below refers to this region).

Apply the *real* waste correction at even the very finest price. When
the zoom-field stress already conserved, the correction is in fact flat.
We also handle nonzero zoom divergence of high enough price.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Fuse

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix

public section

open Ultra ZoomCalc Ell EE.Spot
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [Respond]

/-- Real hypotheses, independent of the fine-scale divergence estimate.
`T` is a piece of S supported in D. -/
structure Ready (h a Λ : ℝ) (S : FieldM) (H : FieldV) (T : FieldM)
    (θ : ℝ) (W D : Set (V 4)) (gd : FieldM) : Prop where
  anchor : Allowed 0.01 (h ^ (0.01 : ℝ) / 2) h a Λ S H
  basin : Basin h θ W D
  nominal : NomCap h a θ gd
  close : X 0.01 h (θ ^ (5*tieLoss)) (cr h a Λ S H - gd)
  source : SourceM T
  support : Function.support S ⊆ W
  terminal : Function.support T ⊆ D
  small : Y 0.01 h (θ ^ (5*tieLoss)) (S - T)
  smallT : Y 0.01 h (h ^ (0.01 : ℝ)) T

structure Corrects (h a Λ : ℝ) (S : FieldM) (H : FieldV)
    (W : Set (V 4)) (B : FieldM) : Prop where
  source : SourceM B
  support : Function.support B ⊆ W
  safe : Safe h a Λ (S+B) H
  equation : divDen (cr h a Λ (S+B) H) (S+B) = 0

structure Correction [Zoom] (w e : ℝ) (h : K) (F : KFieldV)
    (hr ar Λr : Hy ℝ) (Sr : Hy FieldM) (Hr : Hy FieldV)
    (T : Hy FieldM) (W : Hy (Set (V 4))) (gd B : Hy FieldM) : Prop where
  good : Ev (Corrects hr ar Λr Sr Hr W B)
  bound {q} : KY h q F → ∃ C : Hy ℝ, C ≲[thin] stepR (q - 0.01*w - tieLoss*e) ∧
    Ev (Y 0.01 hr C B)
  tame : TameZ gd kBelt → TameZ T (Set.univ : Set (KV 4)) →
    TameZ B (Set.univ : Set (KV 4))
  flat : TameZ gd kBelt → TameZ T (Set.univ : Set (KV 4)) → F = 0 → MatchesM 0 B

variable [Threshold] [KRespond]

class Theory : Prop where
  solve [Zoom] {w e : ℝ} {h a Λ : K} {S H} {hr ar Λr : Hy ℝ}
      {Sr : Hy FieldM} {Hr : Hy FieldV} {T : Hy FieldM} {θ : Hy ℝ}
      {W D : Hy (Set (V 4))} {gd : Hy FieldM} :
    Hot w h a Λ S H hr ar Λr Sr Hr →
    (∃ t : K, Reads t θ ∧ ExactPrice e t) →
    Ev (Ready hr ar Λr Sr Hr T θ W D gd) →
    (∃ q > 10*(tieLoss : ℝ)*e + 0.01*w, KY h q (divDen (kcr h a Λ S H) S)) →
    ∃ B, Correction w e h (divDen (kcr h a Λ S H) S) hr ar Λr Sr Hr T W gd B

end

section
open Ultra ZoomCalc Ell EE.Spot
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Real step -/

section
variable {h a Λ θ : ℝ} {S T gd B : FieldM} {H : FieldV} {W D : Set (V 4)}

open Filter Topology in
/-- Even if W was not closed, we can get the exact support constraint.
Translate a little backwards along a route, then forwards again. -/
lemma enter (b : Basin h θ W D) : interior (closure W) ⊆ W := by
  intro x hx
  obtain ⟨y, hy, d⟩ := Metric.mem_closure_iff.mp (interior_subset hx) θ b.clearance
  obtain ⟨ζ, r⟩ := b.route _ hy
  have u : Tendsto (fun t => x - ζ t) (𝓝[>] 0) (𝓝 x) := by
    simpa only [r.start, sub_zero] using tendsto_const_nhds (x := x) |>.sub
      ((r.cd 0 ⟨le_rfl, zero_le_one⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  obtain ⟨t, ht, i, j⟩ := (show ∀ᶠ t in 𝓝[>] 0,
      t ∈ Set.Ioc (0 : ℝ) 1 ∧ x - ζ t ∈ closure W ∧ dist (x - ζ t) y < θ from
    (eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and <|
      (u.eventually (mem_interior_iff_mem_nhds.mp hx)).and
        (u.eventually (Metric.isOpen_ball.mem_nhds d))).exists
  obtain ⟨z, hz, k⟩ := Metric.mem_closure_iff.mp i _ <|
    lt_min (sub_pos.mpr j) (mul_pos ht.1 b.clearance)
  obtain ⟨k, l⟩ := lt_min_iff.mp k
  refine r.through z hz ((dist_triangle z (x - ζ t) y).trans ?_) t ⟨ht.1.le, ht.2⟩ ?_
  · rw [dist_comm z]
    exact (lt_sub_iff_add_lt.mp k).le
  · rw [Metric.mem_closedBall, ← sub_add_cancel x (ζ t)]
    simpa using l.le

lemma carries (g : FieldM) (s : Function.support S ⊆ W) (b : Basin h θ W D)
    (c : Continuous (divDen g S)) : Function.support (-divDen g S) ⊆ W := by
  rw [Function.support_neg]
  refine Set.Subset.trans (interior_maximal ?_ c.isOpen_support) (enter b)
  intro x hx
  by_contra k
  apply hx
  have e : Filter.EventuallyEq (Cal.hood x) (fun _ => 0) S :=
    Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds k)
      (fun _ h => (not_ne_iff.mp fun l => h (subset_closure (s l))).symm)
  rw [← (divDen_linear g).congr (Cal.niceM.const _) e]
  exact (divDen_linear g).zero x

variable [Respond]

def force (h a Λ : ℝ) (S : FieldM) (H : FieldV) : FieldV :=
  divDen (cr h a Λ S H) S

/-- Prescribe cancellation of all the old divergence.
This uses the two-tier version of tie; it will also absorb
*changes* in the divergence due to the repaired field. -/
def program (h a Λ : ℝ) (S : FieldM) (H : FieldV) (T : FieldM)
    (θ : ℝ) (W D : Set (V 4)) (gd : FieldM) : Tie.Data :=
  ⟨h, a, Λ, S, H, θ, W, D, gd, S-T, T, -force h a Λ S H⟩

lemma valid [Threshold] (r : Ready h a Λ S H T θ W D gd) (f : Fine h)
    (m : SourceV (force h a Λ S H))
    (y : Y 0.01 h (θ ^ (10*tieLoss)) (force h a Λ S H)) :
    Tie.Valid (program h a Λ S H T θ W D gd) :=
  ⟨f, r.anchor, r.basin, r.nominal, r.close, r.anchor.sourceS.sub r.source, r.source, m.neg,
    (Function.support_sub S T).trans (Set.union_subset r.support (r.terminal.trans r.basin.sub)),
    r.terminal, carries _ r.support r.basin m.cd.continuous, r.small, r.smallT, y.neg⟩

lemma corrects (s : SourceM S) (b : Tie.Goal (program h a Λ S H T θ W D gd) B) :
    Corrects h a Λ S H W B := by
  refine ⟨b.source, b.support, b.safe, ?_⟩
  let g := cr h a Λ (S+B) H
  have e : divDen g B = -divDen (cr h a Λ S H) S -
      (divDen g (S-T+T) - divDen (cr h a Λ S H) (S-T+T)) := b.equation
  rw [sub_add_cancel, sub_sub_eq_add_sub, neg_add_cancel, zero_sub] at e
  have l : divDen g (S+B) = divDen g S + divDen g B :=
    funext fun _ => (divDen_linear g).add
      (Cal.niceM_real.mpr (.of_contDiff s.cd))
      (Cal.niceM_real.mpr (.of_contDiff b.source.cd))
  exact l.trans (by rw [e, add_neg_cancel])

end

/-! ## Paying the losses -/

lemma small_uniform {C h : ℝ} {B : FieldM} (b : SourceM B)
    (y : Y 0.01 h C B) (p : 0 < h) (q : h ≤ 1) (x : V 4) :
    ‖B x‖ ≤ C / h := by
  by_cases e : B x = 0
  · rw [e, norm_zero]; exact div_nonneg y.nonneg p.le
  obtain ⟨l, u⟩ := b.support e
  apply (le_div_iff₀' p).mpr
  refine le_trans ?_ (y.bound x ⟨(by norm_num : (2.35:ℝ) ≤ 2.5).trans l,
    u.trans (by norm_num)⟩)
  refine mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le ?_) (norm_nonneg _)
  have z : h^2 ≤ h ^ (0.9:ℝ) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge p q (by norm_num)
  exact (z.trans (le_add_of_nonneg_right (abs_nonneg _))).trans
    (le_add_of_nonneg_right (abs_nonneg _))

variable [Zoom]
variable {w e q : ℝ} {h : K} {hr C : Hy ℝ}

lemma pay (r : Reads h hr) (l : Low w h) (j : C ≲[thin] stepR q) :
    C / hr ≲[thin] stepR (q-w) := by
  simp only [div_eq_mul_inv, sub_eq_add_neg, stepR_add]
  exact j.mul ((r.inv l.ne_zero).price_iff.mp l.inv)

lemma fits (r : Reads h hr) (l : Low w h) (p : Ev (0 < hr))
    (j : C ≲[thin] stepR q) (z : w < q) : Ev (C ≤ hr) :=
  ((thin_lt (pay r l j) (sub_pos.mpr z)).and p).mono fun ⟨a, b⟩ => by
    simpa only [stepR_zero, div_le_one b] using (le_abs_self _).trans a.le

lemma models_zero {B : Hy FieldM} (b : Ev (SourceM B))
    (r : Reads h hr) (l : Low w h) (p : Ev (0 < hr ∧ hr ≤ 1))
    (j : ∀ q : ℝ, ∃ C : Hy ℝ, C ≲[thin] stepR q ∧ Ev (Y 0.01 hr C B)) :
    ModelsOn (0 : KFieldM) B Set.univ := by
  intro _ _ x _
  apply reads_zero_iff_flat_norm.mpr
  apply flat_iff.mpr
  intro q
  obtain ⟨C, k, u⟩ := j (q+1+w)
  have z : ‖B x‖ ≲[thin] C / hr :=
    .of_le (.of_forall (norm_nonneg _)) <| (b.and (p.and u)).mono
      fun ⟨i, ⟨a, d⟩, f⟩ => small_uniform i f a d _
  exact thin_lt (z.trans (pay r l k)) (by linarith)

/-! ## Correction theorem -/

omit [Zoom]

public theorem provider [Respond] [Threshold] [KRespond]
    [SealTheory] [HotTheory] [BoxTheory] [TieRawTheory] : Theory := by
  constructor
  intro _ w e h a Λ S H hr ar Λr Sr Hr T θ W D gd hot size ready forced
  obtain ⟨t, rt, p⟩ := size
  let d : Hy Tie.Data := program hr ar Λr Sr Hr T θ W D gd
  let F := divDen (kcr h a Λ S H) S
  let f : Hy FieldV := force hr ar Λr Sr Hr
  -- Divergence estimate lifts from K.
  have matchF : MatchesV F f := hot.steam.div hot.matchS
  have raw := hot.fine.mono (fun j => SealTheory.rawOK j)
  have le := hot.reads.le Reads.one (raw.mono fun j => j.lt_one.le)
  have buy : BuyY 0.01 w h hr F f :=
    matchF.buy hot.steam.force.hol hot.reads hot.pos le hot.width
      (by norm_num) (by norm_num)
  -- Enough to run the real correction.
  have budget : Ev (Y 0.01 hr (θ ^ (10*tieLoss)) f) := by
    obtain ⟨q, g, y⟩ := forced
    obtain ⟨C, k, b⟩ := buy.y y
    have l := fits (rt.pow (10*tieLoss)) (p.pow _).low
      (ready.mono fun j => pow_pos j.basin.clearance _) k (by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        exact lt_sub_iff_add_lt.mpr g)
    exact (b.and l).mono fun j => j.1.mono j.2
  have v : Ev (Tie.Valid d) :=
    (ready.and (hot.fine.and (matchF.source.and budget))).mono
      fun ⟨r, i, s, y⟩ => valid r i s y
  obtain ⟨solve, s⟩ := TieRawTheory.raw
  let B : Hy FieldM := solve d
  have goal : Ev (Tie.Goal d B) := v.mono fun j => s.goal _ j
  -- Any stronger estimate too.
  have bound {q} (y : KY h q F) :
      ∃ C : Hy ℝ, C ≲[thin] stepR (q - 0.01*w - tieLoss*e) ∧ Ev (Y 0.01 hr C B) :=
    (buy.y y).elim fun _ j =>
      ⟨_, pay (rt.pow tieLoss) (p.pow _).low j.1,
        (goal.and j.2).mono fun k => k.1.bound k.2.neg⟩
  have src := goal.mono fun j => j.source
  have S := hot.matchS
  have tame := fun g τ => s.tame d v ⟨_, rt, p.ne_zero⟩ g S.tame hot.matchH.tame
    (S.tame.sub τ) τ matchF.neg.tame
  refine ⟨B, (S.source.and goal).mono fun j => corrects j.1 j.2, bound, tame,
    fun g τ z => ⟨src, ?_, tame g τ⟩⟩
  refine models_zero src hot.reads hot.width (raw.mono fun j => ⟨j.pos, j.lt_one.le⟩) ?_
  intro q
  rw [← add_sub_cancel_right q (tieLoss*e),
    ← add_sub_cancel_right (q + tieLoss*e) (0.01*w)]
  exact bound (by rw [show F = 0 from z]; exact fun _ _ _ _ => Price.zero)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Fuse.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Fuse
