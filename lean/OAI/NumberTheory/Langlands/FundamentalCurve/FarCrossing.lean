module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.FarExact
public import OAI.NumberTheory.Langlands.ToProfile
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Guard
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Covariance
public import OAI.NumberTheory.Langlands.OverlapExt
import OAI.NumberTheory.Langlands.Profile.InteractionLemmas

/-!
# Guard tests and the far crossing fee

Relating the geometry of overlaps on one level with durations
prescribed on the full group.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open Filter TimeGroup _root_.MeasureTheory TopologicalSpace
open scoped Pointwise

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [T2Space K] [MeasurableSpace K] [BorelSpace K]

namespace Pattern

variable {a b c : Pattern (TimeGroup K)}

omit [T2Space K] [MeasurableSpace K] [BorelSpace K] [IsTopologicalGroup K] in
theorem Guard.one_le (h : Guard a b c) (p : 1 ∈ b.carrier) : a ≤ c := by
  have m : a.Margin c := fun _ hx => by simpa using h.left hx p
  exact m.le

omit [IsTopologicalGroup K] in
theorem Guard.erodes (h : Guard a b c) :
    Contact.Erodes a.toProfile b.toProfile c.toProfile :=
  fun _ _ hx hy => (h _ (mem_carrier hx) _ (mem_carrier hy)).le

theorem Guard.caps (h : Guard a.flip b c) :
    Contact.Caps a.toProfile b.toProfile c.toProfile :=
  fun _ _ hx hy => by simpa only [toProfile_apply, inv_mul_cancel_left]
    using (h.upper (mem_carrier hx) (mem_carrier hy)).le

theorem Guard.disjoint_support (h : Guard a.flip b c) (p : c 1 = 0) :
    Disjoint (Function.support a.toProfile) (Function.support b.toProfile) :=
  (h.disjoint p).mono a.support_subset b.support_subset

end Pattern

variable {G : Ground}
namespace Ground

omit [IsTopologicalGroup K] in
theorem fee_of_pull (π : G.K →ₜ* K) {a : Pattern (TimeGroup K)} (p : a 1 = 0) (χ) :
    a.toProfile.fee (mapOffOne (TimeGroup.map π) (G.contact χ)) =
      G.duration (a.pull π) χ :=
  (Profile.fee_pull _ _ (A := a.toProfile) p).symm

theorem fee_of_shift (π : G.K →ₜ* K) {a : Pattern (TimeGroup K)} {x y}
    (p : a.pull π (x / y) = 0) (χ) :
    (a.shift (TimeGroup.map π x) (TimeGroup.map π y)).toProfile.fee
        (mapOffOne (TimeGroup.map π) (G.contact χ)) =
      G.D (a.pull π) x y χ := by
  rw [fee_of_pull, D_eq, a.shift_pull]
  simp only [Pattern.pull_apply, map_div] at p
  simp [p]

section

variable [CompactSpace K] [SecondCountableTopology K]

omit [T2Space K] in
/-- Interaction of unilateral translate. -/
theorem interaction (a b : Profile K) (x u : TimeGroup K) :
    (a.right x).crossing b u = scale x * a.crossing b (x * u) := by
  rw [Profile.crossing_apply, Profile.interaction, ← integral_mul_right_eq_self _ x,
    Profile.crossing_apply, Profile.interaction, ←integral_const_mul]
  congr 1
  ext
  simp [mul_assoc, scale_mul]
  ring

end

variable [G.Places] (q : LieQuotient G.K) (x : G.Z)

private theorem out {s : Set (TimeGroup q.G)} (hs : IsCompact s) :
    ∀ᶠ f in Far.escape G, TimeGroup.map q.proj (x / f.jump) ∉ s := by
  have P : IsProperMap (TimeGroup.map q.proj) :=
    isProperMap_id.prodMap q.proj.continuous.isProperMap
  filter_upwards [Far.eventually_out (s := {x}) isCompact_singleton
    (P.isCompact_preimage hs)] with f h
  exact h _ rfl

theorem eventually_far_disjoint (a b : Profile q.G) :
    ∀ᶠ f in Far.escape G,
      Disjoint (Function.support (a.right (TimeGroup.map q.proj (x / f.jump))))
        (Function.support b) := by
  filter_upwards [out q x
    ((show IsCompact (tsupport a) from a.hasCompactSupport).inv.mul
      (show IsCompact (tsupport b) from b.hasCompactSupport))] with f h
  rw [Set.disjoint_left]
  intro z hz hzb
  simp only [Function.mem_support, Profile.right_apply] at hz
  exact h ⟨_ , Set.inv_mem_inv.mpr (subset_closure hz), z, subset_closure hzb, by simp⟩

variable [G.LambdaRules] [G.OrbitRules] [G.Marginal] [G.Shrinking]

theorem eventually_far_fee (a b : Profile q.G) :
    ∀ᶠ f in Far.escape G,
      ((a.right (TimeGroup.map q.proj (x / f.jump))).crossing b).fee
          (mapOffOne (TimeGroup.map q.proj) (G.contact f.pt)) =
        ENNReal.ofReal (f.duration x * a.crossing b (TimeGroup.map q.proj x)) := by
  let c := (a.crossing b).pattern ((a.continuous_crossing b).upperSemicontinuous)
  filter_upwards [out q x c.isCompact,
    eventually_far_general (s := {x}) isCompact_singleton (b := c.pull q.proj)
      q c rfl] with f h e
  have p : c.pull q.proj (x / f.jump / 1) = 0 := by simpa using Pattern.of_notMem h
  have k : (c.shift (TimeGroup.map q.proj (x / f.jump)) (TimeGroup.map q.proj 1)).toProfile =
      ((a.right (TimeGroup.map q.proj (x / f.jump))).crossing b) := by
    ext
    simp [interaction, c]
  rw [← k, fee_of_shift _ p, e x rfl, ENNReal.ofReal_mul (f.duration_pos x).le]
  rfl

end Ground
end OAI.NumberTheory.Langlands.FundamentalCurve
