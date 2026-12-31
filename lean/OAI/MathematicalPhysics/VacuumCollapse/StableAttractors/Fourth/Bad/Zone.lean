module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Register
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.ReleaseDefs
meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSupported
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Punch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinBand
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewSupport

/-!
# Unweighted zones to weighted repair

Bridge between the unweighted corridor solvers (`Punch`, `Release`) and
`Register`, used in the mild and macro phases of EBad. If at each active target
we can solve a single equation, unweighted, on a suitable zone, we're done:
solve the two rows in succession (`repair`), after renormalizing by the local
value of the weight (`lift`), and use a single-scale patching (`cover`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad

open scoped Accelerate FastAdditive

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Price

open I Set
open Ep (K)

variable [Epoch]

/-- Patch exponent for both phases. -/
@[price_unfold] def radius : ℝ := Ep.a * Epoch.big 49_600_000

/-- Budget per unweighted single-copy repair. -/
@[price_unfold] def charge (x : ℝ) : ℝ := Epoch.big 1_600_000 * x

variable {j : Job}

/-- Zone for a local erasure: unweighted single-copy repair on target,
support preserved within D (allowing a second repair). -/
structure Zone (s : Session j) (w r r' : ℝ) (T : (ℋ (X 4)) → Prop)
    (p : ℋ (X 4)) (D : ℋ (Set (X 4))) : Prop where
  sub : Ev (D ⊆ Ep.wedge w ∩ s.gate r' ∩ {y | p 0 - 1 ≤ y 0})
  seed : Ev (Metric.closedBall p (2 * K.val ^ (-radius)) ∩ s.clock r ⊆ D)
  mend (x b : ℝ) : Ep.eps0 ≤ x →
    ∀ f : ℋ j.Field, Bound j.shape D j.order x b f →
      ∃ u : ℋ j.Field, Bound j.shape D j.order (x + radius) (b + charge x) u ∧
        ∀ y : ℋ (X 4), T y → Ev (y ∈ D) → Ev (j.op u y = f y)

namespace Zone
open scoped VDom

open Twin

variable {s : Session j} {w w' r r' : ℝ} {T : (ℋ (X 4)) → Prop}
    {D : ℋ (Set (X 4))} {p : ℋ (X 4)} {x b : ℝ}

private lemma rows (u : ℋ j.Pair) (hu : Ev (COn ⊤ u univ))
    (hs : Ev (tsupport u ⊆ D)) (hb : (View.all K _).Band j.order x b u) (i : Bool) :
    Bound j.shape D j.order x b (row i u) where
  smooth := by evt [hu]; exact fun _ h => (hu _ h).row i
  supp := by
    evt [hs]
    exact (tsupport_row i _).trans hs
  band := hb.row i

variable [Ladder]

private lemma couple (valid : s.Valid) (sub : Ev (D ⊆ Ep.wedge 50))
    {u : ℋ j.Field} (hu : Bound j.shape D j.order x b u) (hx : Ep.eps0 ≤ x) :
    Bound j.shape D j.order x (b + 3*x) (fun y => (s.op.off y).acc u y) := by
  apply Bound.of_local sub
  · evt [hu.smooth, valid.smooth] with sm op
    exact fun y hy => CAt.acc (op y hy).snd ((sm y trivial).lower le_top)
  · evt [hu.supp] with supp
    exact (tsupport_acc ..).trans supp
  · have hb : (Ep.wedgeV 50).Band j.order x b u :=
      hu.band.restrict (fun _ _ => ⟨trivial, .refl⟩)
    exact (hb.acc (valid.op.off.widen (by price only [hx]))).grow (by price! only [hx])

private lemma repair (z : Zone s w r r' T p D) (valid : s.Valid)
    (sub : Ev (D ⊆ Ep.wedge 50)) (hx : Ep.eps0 ≤ x)
    {f : ℋ j.Pair} (sm : Ev (COn ⊤ f univ)) (hs : Ev (tsupport f ⊆ D))
    (hb : (View.all K _).Band j.order x b f) :
    ∃ u : ℋ j.Pair, Ev (COn ⊤ u univ) ∧ Ev (tsupport u ⊆ D) ∧
      (View.all K _).Band j.order (x + Ep.p) (b + 4 * charge x) u ∧
      ∀ y : ℋ (X 4), T y → Ev (s.op.act u y = f y) := by
  have h := rows f sm hs hb
  obtain ⟨u₁, b₁, e₁⟩ := z.mend _ _ hx _ (h false)
  have pos : x ≤ x + radius := by price only
  have hx' := hx.trans pos
  have coup := couple valid sub b₁ hx'
  obtain ⟨u₂, b₂, e₂⟩ := z.mend _ _ hx' _
    (((h true).weaken pos (by price only [hx])).add coup)
  have hs' := join_supp b₁.supp b₂.supp
  refine ⟨join u₁ u₂, ?_, hs', .twinJoin
    (b₁.band.mono le_rfl (by price only) (by price only [hx]))
    (b₂.band.mono le_rfl (by price only) (by price only [hx])), ?_⟩
  · evt [b₁.smooth, b₂.smooth] with s₁ s₂
    exact fun y hy => (s₁ y hy).twinJoin (s₂ y hy)
  · intro y hy
    by_cases hm : Ev (y ∈ D)
    · evt [e₁ y hy hm, e₂ y hy hm] with a b
      refine row_ext a ?_
      exact sub_eq_iff_eq_add.mpr b
    · evt [Ev.not_iff.mpr hm, hs', hs] with n hs' hs
      rw [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport f from fun h => n (hs h))]
      exact image_eq_zero_of_notMem_tsupport (fun h => n (hs' (s.op.tsupport_act _ h)))

private lemma lift (z : Zone s w r r' T p D) (valid : s.Valid)
    (sub : Ev (Ep.wedge w ⊆ Ep.wedge 50)) (hx : Ep.eps0 ≤ x)
    {f : ℋ j.Pair} (sm : Ev (COn ⊤ f (Ep.wedge w)))
    (hs : Ev (tsupport f ⊆ D)) (t : Ev (tsupport f ⊆ {y | y 0 ≤ p 0 + 1}))
    (hb : (wed w s.γ).Band j.order x b f) :
    (s.task w' (x + Ep.p) r' T).Can (b + 4 * charge x) f := by
  have wd : Ev (D ⊆ Ep.wedge w) := z.sub.mono fun h _ n => (h n).1.1
  let A : ℋ ℝ := Real.exp (s.γ * p 0)
  -- Normalize: f is supported at times ≤ anchor time + 1, so g is bounded.
  let g : ℋ j.Pair := A⁻¹ • f
  have gm : Ev (COn ⊤ g univ) := by
    evt [hs, wd, sm]
    exact fun y _ => (CAt.const _).smul (contDiffAt_of_tsupport fun h => sm y (wd (hs h)))
  have gs : Ev (tsupport g ⊆ D) := by
    evt [hs]; exact (tsupport_smul_subset_right (fun _ => A⁻¹) f).trans hs
  have gb : (View.all K _).Band j.order x b g := by
    rw [← add_zero b]
    refine hb.scale_supported A⁻¹ (fun y _ hy => ⟨?_, ?_⟩)
    · change Ev (y ∈ Ep.wedge w)
      evt [hs, wd, hy]; exact wd (hs hy)
    · change K.g.Dom (A⁻¹ * Real.exp (s.γ * y 0)) (1 * K.val ^ (0 : ℝ))
      simp only [Real.rpow_zero, mul_one]
      have tm : Ev (y 0 ≤ p 0 + 1) := by evt [t, hy]; exact t hy
      have h : K.g.Dom (Real.exp (s.γ * y 0)) A := valid.weight.exp_le tm
      refine ((Gauge.Dom.refl (a := A⁻¹)).mul h).congr_right ?_
      exact Ev.all (inv_mul_cancel₀ (Real.exp_pos _).ne')
  have inside : Ev (D ⊆ Ep.wedge 50) := by evt [wd, sub]; exact wd.trans sub
  obtain ⟨u, mu, su, bu, eu⟩ := z.repair valid inside hx gm gs gb
  -- Restore: u is supported at times ≥ anchor time − 1.
  refine ⟨A • u, .mk ?_ ?_ ?_ ?_⟩
  · rw [← add_zero (b + 4 * charge x)]
    exact bu.scale_supported A (fun y _ hy => ⟨trivial, by
      change K.g.Dom (A * 1) (Real.exp (s.γ * y 0) * K.val ^ (0 : ℝ))
      simp only [Real.rpow_zero, mul_one]
      apply valid.weight.exp_le (r := 1)
      evt [su, z.sub, hy] with su zs hy
      exact sub_le_iff_le_add.mp (zs (su hy)).2⟩)
  · evt [mu]; exact fun y hy => (CAt.const _).smul (mu y hy)
  · evt [su, z.sub] with su zs
    exact fun _ h => (zs (su (tsupport_smul_subset_right (fun _ => A) u h))).1.2
  · intro y hy
    change Ev (s.op.act (A • u) y = f y)
    evt [mu, eu y hy] with mu eqn
    rw [s.op.act_smul _ ((mu y trivial).lower le_top), eqn]
    exact smul_inv_smul₀ (Real.exp_pos _).ne' _

/-- One unweighted zone per active point suffices. -/
theorem cover (hx : Ep.eps0 ≤ x)
    (geo : Ep.Wedges) (hw : Ev (Ep.wedge w ⊆ Ep.wedge 50)) (valid : s.Valid)
    {v : ℋ j.Pair} (hv : s.Load w x b r v) (hr : r ≤ 1) (ht : Fits w' T)
    (ok : ∀ p : ℋ (X 4), T p → Ev (v p ≠ 0) → ∃ D, Zone s w r r' T p D) :
    (s.task w' (x + Ep.p) r' T).Can (b + due x) v := by
  apply Session.patch geo ht hx hv.supp hr {radius}
    (fun _ h => Finset.mem_singleton.mp h ▸ (by price only : radius ∈ Icc 0 (3 * Ep.p)))
  intro p hp nz
  refine ⟨radius, Finset.mem_singleton_self _, ?_⟩
  intro χ sm bd supp
  obtain ⟨D, z⟩ := ok p hp nz
  have ct : (View.all K _).Band j.order x x χ := by
    have h := bd.trade Ep.root
    simp only [zero_add, Nat.sub_zero, max_eq_left (by price only : 0 ≤ radius)] at h
    exact h.mono (order_le j) (by price only [hx]) (by price only [hx])
  have c : (Ep.wedgeV w).Band j.order x x χ :=
    ct.restrict (fun _ _ => ⟨trivial, .refl⟩)
  refine (z.lift valid hw hx ?_ ?_ ?_ (hv.band.smul_left c)).grow (by price only [hx])
  · evt [sm, hv.smooth] with sm vs
    exact fun y hy => (sm y trivial).smul (vs y hy)
  · evt [z.seed, supp, hv.supp] with seed supp vs
    exact fun _ h => seed ⟨supp (tsupport_smul_subset_left χ v h),
      (vs (tsupport_smul_subset_right χ v h)).1⟩
  · have h : Ev (2 * K.val ^ (-radius) ≤ 1) := by vdom []
    evt [supp, h]
    intro y hy
    have d : dist y p ≤ 2 * K.val ^ (-radius) := supp (tsupport_smul_subset_left χ v hy)
    change y 0 ≤ p 0 + 1
    price! only [dist_le_pi_dist y p 0, d, h]

end Zone

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad
