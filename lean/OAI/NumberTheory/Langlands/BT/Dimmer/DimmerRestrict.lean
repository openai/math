module

public import OAI.NumberTheory.Langlands.BT.Dimmer.DimmerBasic
public import OAI.NumberTheory.Langlands.BT.AptAPI
import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-!
# Restriction on completed BT spaces

Restriction extends continuously, commutes with meets and shifts, increases
towards a geodesic midpoint in the sense of `interp_le_restrict`.
-/

public section

namespace OAI.NumberTheory.Langlands.BT.Dimmer
open BTMetric

variable {X Y : Type*} [Lattice X] [Ranked X] [BT X] [Lattice Y] [Ranked Y] [BT Y]
  {o : X} {p : Y} (d : Dimmer o p)
  [MetricSpace X] [BTMetric X] [MetricSpace Y] [BTMetric Y] [CompleteSpace Y]
  {x : X} {f : Frame}

lemma isRestriction : d.IsRestriction d.restrict := by
  let D := dense_isScalarBound o
  let s : {x // IsScalarBound o x} → Y := fun x => d.snip x
  have h : LipschitzWith 1 s := LipschitzWith.of_dist_le_mul fun x z => by
    rw [NNReal.coe_one, one_mul, Subtype.dist_eq, dist_eq_d₂, dist_eq_d₂]
    exact d.d₂_snip x.property z.property
  apply Classical.epsilon_spec
  refine ⟨D.extend s, ?_, ?_⟩
  · intro f x hx
    have eq : D.extend s x = d.snip x := D.extend_eq h.continuous ⟨x,hx.bound⟩
    exact eq.symm ▸ d.projects_snip hx
  · intro x z
    simpa only [dist_eq_d₂, NNReal.coe_one, one_mul] using
      lipschitzWith_iff_dist_le_mul.mp (D.lipschitzWith_extend h) x z

lemma lipschitz_restrict : LipschitzWith 1 d.restrict :=
  LipschitzWith.of_dist_le_mul fun x z => by
    rw [NNReal.coe_one, one_mul, dist_eq_d₂, dist_eq_d₂]
    exact d.isRestriction.dist_le x z

lemma continuous_restrict : Continuous d.restrict :=
  d.lipschitz_restrict.continuous

lemma projects_restrict (hx : f.Has o x) :
    d.projects f x (d.restrict x) :=
  d.isRestriction.projects _ _ hx

lemma restrict_frame (hx : f.Has o x) :
    d.restrict x = f.make (d.pull _ (f.view o x)) :=
  d.projects_eq (d.projects_restrict hx)

lemma restrict_eq_snip (hx : IsScalarBound o x) :
    d.restrict x = d.snip x := by
  obtain ⟨f,h⟩ := (Frame.eventually_has hx).exists
  rw [d.restrict_frame h, d.snip_frame h]

lemma restrict_make (f : Frame) (u : BTWin o f.w) :
    d.restrict (f.make u) = f.make (d.pull _ u) := by
  rw [d.restrict_frame (Frame.has_make u), Frame.view_make]

lemma restrict_base : d.restrict o = p := by
  rw [d.restrict_eq_snip (.refl o), d.snip_base]

lemma restrict_shift (x : X) (a : ℝ) :
    d.restrict (shift x a) = shift (d.restrict x) a := by
  revert x
  refine (dense_isScalarBound o).induction ?_ (isClosed_eq
    (d.continuous_restrict.comp (isometry_shift _).continuous)
    ((isometry_shift _).continuous.comp d.continuous_restrict))
  intro x hx
  change IsScalarBound o x at hx
  rw [d.restrict_eq_snip hx, d.restrict_eq_snip (hx.shift a), d.snip_shift hx]

lemma gap_restrict (x z : X) :
    gap (d.restrict x) (d.restrict z) ≤ gap x z := by
  revert x z
  refine (dense_isScalarBound o).denseRange_val.induction_on₂
    (isClosed_le (BTMetric.continuous_gap.comp
      (d.continuous_restrict.prodMap d.continuous_restrict)) BTMetric.continuous_gap) ?_
  intro x z
  rw [d.restrict_eq_snip x.property, d.restrict_eq_snip z.property]
  exact d.gap_snip x.property z.property

lemma restrict_inf (x z : X) :
    d.restrict (x ⊓ z) = d.restrict x ⊓ d.restrict z := by
  revert x z
  refine (dense_isScalarBound o).denseRange_val.induction_on₂ (isClosed_eq
    (d.continuous_restrict.comp lipschitz_inf.continuous)
    (lipschitz_inf.continuous.comp (d.continuous_restrict.prodMap d.continuous_restrict))) ?_
  intro x z
  rw [d.restrict_eq_snip x.property, d.restrict_eq_snip z.property,
    d.restrict_eq_snip (IsScalarBound.inf x.property z.property)]
  exact d.snip_inf x.property z.property

lemma monotone_restrict : Monotone d.restrict :=
  fun _ _ h => inf_eq_left.mp (by rw [← d.restrict_inf, inf_of_le_left h])

lemma gap_make_emb (hx : f.Has o x) (u : BTWin p f.w) :
    gap (f.make (d.emb f.w u)) x = gap (f.make u) (d.restrict x) := by
  rw [← hx.make_view, d.restrict_make, Frame.gap_make, Frame.gap_make,
    ← d.gap_emb u, d.emb_pull]
  have h := d.le_iff.mpr (show u ≤ ⊤ from le_top)
  rw [gap, gap, ← inf_assoc, inf_of_le_left (inf_le_left.trans h)]

lemma apt_le_restrict [Charted X] [Charted Y] (x z : X) (r : Ramp) :
    apt (d.restrict x) (d.restrict z) r ≤ d.restrict (apt x z r) := by
  apply (isLUB_apt ..).2
  rintro _ ⟨s,rfl⟩
  dsimp only
  rw [← d.restrict_shift, ← d.restrict_shift, ← d.restrict_inf]
  exact d.monotone_restrict ((isLUB_apt ..).1 ⟨s,rfl⟩)

lemma interp_le_restrict [Flat X] [Flat Y] (x z : X) (t : ℝ) :
    interp (d.restrict x) (d.restrict z) t ≤ d.restrict (interp x z t) := by
  rw [interp_eq_apt, interp_eq_apt]
  exact d.apt_le_restrict ..

end OAI.NumberTheory.Langlands.BT.Dimmer
