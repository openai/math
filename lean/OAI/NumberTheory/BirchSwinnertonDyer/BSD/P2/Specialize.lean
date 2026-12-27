module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Calibration
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SensorScale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Capacity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Up
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Roof
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.GapCompletion.GapCompletion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Grid


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

universe u

namespace BSD.P2
open Probe Probe.Stone SharedCat

variable {I L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]

namespace SensorScale

open UniformSpace GapCompletion

/-- In the pair chart: `X+Y ≥ a+b` implies `X ≥ a` or `Y ≥ b`; so the sum level
lands in the join. (Also follows from the lattice formula via `level_add_le_sup`.) -/
private theorem pair_cover (f g : Score L) (a b : ℝ) :
    (f+g).level (a+b) ≤ f.level a ⊔ g.level b := by
  have ex : f.Grid g f Prod.fst := .fst
  have ey : f.Grid g g Prod.snd := .snd
  refine ((ex.add ey (a+b)).le_iff ((ex a).union (ey b))).mpr (.of_forall fun z hz => ?_)
  change a + b ≤ z.1 + z.2 at hz
  change a ≤ z.1 ∨ b ≤ z.2
  exact or_iff_not_imp_left.mpr fun h => le_of_not_gt fun k =>
    (add_lt_add (lt_of_not_ge h) k).not_ge hz

variable {K : Type*} [CompleteLattice K] [MetricSpace K] [LengthLattice K]
variable {v : I → Score L} {φ : L → K} {r : ℝ}
variable (h : SensorScale v φ r)
include h

/-- Scaling into the gap completion, where one can then transfer flags. -/
theorem completion : SensorScale v (fun x => (φ x : Completion K)) r where
  nonneg := h.nonneg
  top := by rw [h.top, coe_top]
  inf hx hy := by rw [h.inf hx hy, coe_inf]
  size_eq hx := by rw [size_coe, h.size_eq hx]

/-- After specializing, sum levels are covered by summand levels. -/
theorem add_le (hv : ∀ i, (v i).Bounded) {f g : Score L}
    (hf : Readable v f) (hg : Readable v g) (a b : ℝ) :
    φ ((f+g).level (a+b)) ≤ φ (f.level a) ⊔ φ (g.level b) := by
  rw [← coe_le_coe, coe_sup]
  have fac := pair_cover (h.completion.map hf) (h.completion.map hg) a b
  rw [← h.completion.map_add hv] at fac
  exact fac

end SensorScale

namespace Calibrated

variable {P : Probe.{u}} {B : P.Stone}
variable {v : I → Score L} {q : B.Privacy} {F : L → B.Privacy} {r : ℝ}
variable (h : Calibrated v q F r)

include h

theorem up : Calibrated v q.up (fun x => (F x).up) r where
  nonneg := h.nonneg
  mono := fun _ _ le => Privacy.up_mono (h.mono le)
  le x := Privacy.up_mono (h.le x)
  width hx := (h.width hx).up
  inf hx hy := by rw [h.inf hx hy, Privacy.up_inf]

variable (M : Type u) [AddCommGroup M] [Finite M]

omit [Finite M] in
theorem group_inf {x y} (hx : IsSensor v x) (hy : IsSensor v y) :
    (F (x ⊓ y)).group q M = (F x).group q M ⊓ (F y).group q M := by
  rw [h.inf hx hy, Privacy.group_inf (h.le y)]

theorem esize_group {x} (hx : IsSensor v x) :
    esize ((F x).group q M) = ENNReal.ofReal (Real.log (Nat.card M) * r * size x) := by
  rw [(h.width hx).esize_group, mul_comm (r * _), mul_assoc _ r]

@[instance_reducible]
def roof : Roof (q.W M) :=
  ⟨(F ⊤).group q M, by rw [h.esize_group M (.top _)]; exact ENNReal.ofReal_ne_top⟩

/-- Send a sensor to its finite-coefficient class group. -/
@[instance_reducible]
def specialize (x : L) : UnderRoof (h.roof M) :=
  ⟨(F x).group q M, Privacy.group_mono (h.mono le_top)⟩

@[simp] theorem cut_specialize (x : L) : (h.specialize M x).cut = (F x).group q M := rfl

theorem specialize_scale :
    SensorScale v (h.specialize M) (Real.log (Nat.card M) * r) := by
  have hn : 0 ≤ Real.log (Nat.card M) * r :=
    mul_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr Nat.card_pos)) h.nonneg
  refine ⟨hn, UnderRoof.ext rfl, fun hx hy => UnderRoof.ext (h.group_inf M hx hy),
    fun hx => ?_⟩
  rw [UnderRoof.size_eq, rsize, cut_specialize, h.esize_group M hx,
    ENNReal.toReal_ofReal (mul_nonneg hn (size_nonneg _))]

theorem group_of_sup {x y z} (hx : IsSensor v x) (hy : IsSensor v y) (hz : IsSensor v z)
    (e : z = x ⊔ y) :
    (F z).group q M = (F x).group q M ⊔ (F y).group q M :=
  congrArg UnderRoof.cut ((h.specialize_scale M).tails.of_sup hx hy hz e)

section

variable {f g : Score L}
variable (hv : ∀ i, (v i).Bounded)
include hv

/-- A sum level maps inside the sum of the groups. -/
theorem group_add_le (hf : Readable v f) (hg : Readable v g) (a b : ℝ) :
    (F ((f+g).level (a+b))).group q M ≤
      (F (f.level a)).group q M ⊔ (F (g.level b)).group q M :=
  UnderRoof.le_iff.mp ((h.specialize_scale M).add_le hv hf hg a b)

theorem group_weighted (hf : Readable v f) (hg : Readable v g)
    {a₁ a₂ a b₁ b₂ b c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (h₁ : a*c + b*d ≤ a₁*c + b₁*d) (h₂ : a*c + b*d ≤ a₂*c + b₂*d) :
    ((F (f.level a₁) ⊓ F (g.level b₁)) ⊔ (F (f.level a₂) ⊓ F (g.level b₂))).group q M ≤
      (F (f.level a)).group q M ⊔ (F (g.level b)).group q M := by
  have lower {a' b'} (h' : a*c + b*d ≤ a'*c + b'*d) :
      F (f.level a') ⊓ F (g.level b') ≤ F ((f.scale c + g.scale d).level (a*c + b*d)) := by
    rw [← h.inf (hf.level _).isSensor (hg.level _).isSensor]
    apply h.mono
    simpa only [Score.level_scale _ hc, Score.level_scale _ hd,
      mul_div_cancel_right₀ _ hc.ne', mul_div_cancel_right₀ _ hd.ne'] using
      (Score.inf_le_level_add (f := f.scale c) (g := g.scale d) h')
  apply (Privacy.group_mono (sup_le (lower h₁) (lower h₂))).trans
  simpa only [Score.level_scale _ hc, Score.level_scale _ hd,
    mul_div_cancel_right₀ _ hc.ne', mul_div_cancel_right₀ _ hd.ne'] using
    h.group_add_le M hv (hf.scale c) (hg.scale d) (a*c) (b*d)

/-- Interpolation for classes of labels jointly read from two fields. -/
theorem interpolate (hf : Readable v f) (hg : Readable v g)
    {a₁ a₂ b₁ b₂ : ℝ} (ha : a₂ < a₁) (hb : b₁ < b₂) (t : ℝ) :
    ((F (f.level a₁) ⊓ F (g.level b₁)) ⊔ (F (f.level a₂) ⊓ F (g.level b₂))).group q M ≤
      (F (f.level (a₁ + t * (a₂-a₁)))).group q M ⊔
        (F (g.level (b₁ + t * (b₂-b₁)))).group q M :=
  h.group_weighted M hv hf hg (sub_pos.mpr hb) (sub_pos.mpr ha)
    (le_of_eq (by ring)) (le_of_eq (by ring))

theorem group_score_sup (hf : Readable v f) (hg : Readable v g)
    (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) (a b : ℝ) :
    (F (f.level (a+b)) ⊔ F (g.level (a+b))).group q M ≤
      (F (f.level a)).group q M ⊔ (F (g.level b)).group q M :=
  (Privacy.group_mono (sup_le (h.mono ((show f ≤ f+g from le_add_of_nonneg_right hg0) _))
    (h.mono ((show g ≤ f+g from le_add_of_nonneg_left hf0) _)))).trans
    (h.group_add_le M hv hf hg a b)

section Mul

variable {A : Type u} [AddCommGroup A] [Mul A] [Finite A]

omit h hv [Finite A] in
private theorem cls_mul_sup {S T : B.Privacy} {U} {x y : B.L U A}
    (hx : S.read x) (hy : T.read y) :
    ((S ⊔ T).group q A).part (q.cls (x*y)) :=
  q.cls_group (((hx.mono le_sup_left).pair (hy.mono le_sup_right)).map
    (fun a : A × A => a.1 * a.2))

theorem interpolate_mul (hf : Readable v f) (hg : Readable v g)
    {a₁ a₂ b₁ b₂ : ℝ} (ha : a₂ < a₁) (hb : b₁ < b₂) (t : ℝ)
    {U} {x y : B.L U A}
    (hx₁ : (F (f.level a₁)).read x) (hx₂ : (F (g.level b₁)).read x)
    (hy₁ : (F (f.level a₂)).read y) (hy₂ : (F (g.level b₂)).read y) :
    ((F (f.level (a₁ + t * (a₂-a₁)))).group q A ⊔
        (F (g.level (b₁ + t * (b₂-b₁)))).group q A).part (q.cls (x*y)) :=
  Subobject.part_mono (h.interpolate A hv hf hg ha hb t)
    (cls_mul_sup ((Privacy.read_inf ..).mpr ⟨hx₁,hx₂⟩)
      ((Privacy.read_inf ..).mpr ⟨hy₁,hy₂⟩))

theorem product (hf : Readable v f) (hg : Readable v g)
    (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) {t : ℝ} (s : ℝ)
    {U} {x y : B.L U A}
    (hx : (F (f.level t)).read x) (hy : (F (g.level t)).read y) :
    ((F (f.level s)).group q A ⊔ (F (g.level (t-s))).group q A).part (q.cls (x*y)) := by
  have le := h.group_score_sup A hv hf hg hf0 hg0 s (t-s)
  rw [add_sub_cancel] at le
  exact Subobject.part_mono le (cls_mul_sup hx hy)

end Mul
end

section Reflect

variable {K : Type*} [CompleteLattice K] [MetricSpace K] [LengthLattice K]
variable {M}

/-- Pull the specialization back along a scaled chart of the subobjects under the roof. -/
theorem reflect {s : ℝ} (hs : 0 < s)
    (chart : K → Subobject (q.W M)) (hle : ∀ x y, chart x ≤ chart y ↔ x ≤ y)
    (hsize : ∀ x, esize (chart x) = ENNReal.ofReal (s * size x))
    (htop : chart ⊤ = (F ⊤).group q M)
    (hrange : ∀ x, (F x).group q M ∈ Set.range chart) :
    ∃ φ : L → K, SensorScale v φ (Real.log (Nat.card M) * r / s) ∧
      ∀ x, chart (φ x) = (F x).group q M := by
  choose φ hm using hrange
  have hn : 0 ≤ Real.log (Nat.card M) * r :=
    mul_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr Nat.card_pos)) h.nonneg
  refine ⟨φ, ⟨div_nonneg hn hs.le, ?_, ?_, ?_⟩, hm⟩
  · apply top_unique
    rw [← hle, hm, htop]
  · intro x y hx hy
    apply eq_of_forall_le_iff
    intro z
    rw [le_inf_iff, ← hle, ← hle z, ← hle z, hm, hm, hm, h.group_inf M hx hy, le_inf_iff]
  · intro x hx
    rw [div_mul_eq_mul_div, eq_div_iff hs.ne', mul_comm _ s]
    rw [← ENNReal.ofReal_eq_ofReal_iff (mul_nonneg hs.le (size_nonneg _))
      (mul_nonneg hn (size_nonneg _)), ← hsize, hm, h.esize_group M hx]

end Reflect

end Calibrated
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
