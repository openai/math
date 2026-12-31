module

public import OAI.Analysis.AsymptoticField.Sequence
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import OAI.Analysis.NormEstimates.ScopedInstances
import OAI.Analysis.AsymptoticField.Growth
import OAI.Analysis.AsymptoticField.Saturation


open OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField

/-- A space with points represented by sequences. -/
class Model (X : Type) (F : outParam (ℕ → Type)) where
  rel : (∀ i, F i) → X → Prop
  sound' : ∀ {x a b}, rel x a → rel x b → a = b
  exists' : ∀ a, ∃ x, rel x a

section

variable {X : Type} {F : ℕ → Type} [Model X F]

/-- `x` represents `z`. The API uses arbitrary representatives throughout. -/
def Represents (x : ∀ i, F i) (z : X) : Prop := Model.rel x z

theorem Represents.eq {x : ∀ i, F i} {a b : X} (hx : Represents x a) (hy : Represents x b) : a = b :=
  Model.sound' hx hy

private theorem Represents.same {x y : ∀ i, F i} {a b : X}
    (hx : Represents x a) (hy : Represents y b) (h : x = y) : a = b :=
  hx.eq (h ▸ hy)

theorem Represents.eq_pt {x y : ∀ i, F i} {a b : X}
    (hx : Represents x a) (hy : Represents y b) (h : ∀ i, x i = y i) : a = b :=
  hx.same hy (funext h)

theorem exists_represents (a : X) : ∃ x, Represents x a := Model.exists' a

/-- Choose a representative. -/
def reprSeq (a : X) : ∀ i, F i := (exists_represents a).choose

theorem represents_reprSeq (a : X) : Represents (reprSeq a) a := (exists_represents a).choose_spec

end

-- `Nonempty` synthesis can spend a long time trying other routes.
scoped instance (priority := high) {X Y : Type*} [Nonempty X] [Nonempty Y] :
    Nonempty (X × Y) := inferInstance

variable [Scale]

/-- Moderate sequences in a family `E`, modulo rapid decay (as cosets). -/
structure DCol (E : ℕ → Type) [∀ i, SeminormedAddCommGroup (E i)] where
  coset : Set (∀ i, E i)
  moderate : ∃ x, PolyGrowth x ∧ coset = {y | Rapid (y - x)}

/-- As `DCol`, for a constant family. -/
abbrev Col (E : Type) [SeminormedAddCommGroup E] := DCol (fun _ => E)

-- Abbreviate (rather than use notation alone) to keep terms smaller.
abbrev ColReal := Col ℝ
scoped notation "𝓡" => ColReal

abbrev ColComplex := Col ℂ
scoped notation "𝓒" => ColComplex

variable {E : ℕ → Type} [∀ i, SeminormedAddCommGroup (E i)]

open Set Filter

variable {a b : DCol E} {x y : ∀ i, E i}

private theorem mem_coset_iff (hx : x ∈ a.coset) :
    y ∈ a.coset ↔ Rapid (y - x) := by
  obtain ⟨v, -, hv⟩ := a.moderate
  rw [hv, mem_ofPred_eq] at hx ⊢
  exact ⟨fun h => by simpa using h.sub hx, fun h => by simpa using h.add hx⟩

private theorem eq_of_coset (h : a.coset = b.coset) : a = b := by
  cases a; cases b; exact DCol.mk.injEq .. |>.mpr h

instance : Model (DCol E) E where
  rel x z := x ∈ z.coset
  sound' := by exact fun hx hy => eq_of_coset (Set.ext fun _ =>
    (mem_coset_iff hx).trans (mem_coset_iff hy).symm)
  exists' := by
    intro a
    obtain ⟨x, -, hx⟩ := a.moderate
    exact ⟨x, by rw [hx, mem_ofPred_eq, sub_self]; exact Rapid.zero⟩

namespace DCol

/-- Form a point from a moderate sequence. -/
def of (x : ∀ i, E i) (hx : PolyGrowth x) : DCol E :=
  ⟨{y | Rapid (y - x)}, x, hx, rfl⟩

theorem represents_of {x : ∀ i, E i} (hx : PolyGrowth x) : Represents x (of x hx) := by
  change Rapid (x - x)
  rw [sub_self]
  exact Rapid.zero

/- `no_expose` on primitive operations keeps definitional equality
from reducing them in ordinary client modules. Here we additionally define
them via opaque packages (the operations with their specifications),
for performance also on full kernel replay with private definitions.
In particular we do not need a definitional reduction to `lift`. -/

private opaque zeroData : {z : DCol E // z = of 0 PolyGrowth.zero} := ⟨_, rfl⟩

@[no_expose]
instance : Zero (DCol E) := ⟨zeroData.1⟩

open Classical in
/-- Form a point, returning 0 for non-moderate sequences. -/
def lift (x : ∀ i, E i) : DCol E := if h : PolyGrowth x then of x h else 0

private opaque addData :
    {f : DCol E → DCol E → DCol E // ∀ a b, f a b = lift (reprSeq a + reprSeq b)} :=
  ⟨_, fun _ _ => rfl⟩

private opaque negData :
    {f : DCol E → DCol E // ∀ a, f a = lift (-reprSeq a)} :=
  ⟨_, fun _ => rfl⟩

@[no_expose]
instance : Add (DCol E) := ⟨addData.1⟩

@[no_expose]
instance : Neg (DCol E) := ⟨negData.1⟩

theorem represents_lift {x : ∀ i, E i} (hx : PolyGrowth x) : Represents x (lift x) := by
  rw [lift, dite_eq_left hx]
  exact represents_of hx

end DCol

/-! ### Calculus of representatives -/

namespace Represents

theorem dc_poly (hx : Represents x a) : PolyGrowth x := by
  obtain ⟨v, hv, e⟩ := a.moderate
  change x ∈ a.coset at hx
  rw [e, mem_ofPred_eq] at hx
  simpa using hx.polyGrowth.add hv

theorem dc_iff (hx : Represents x a) : Represents y a ↔ Rapid (y - x) :=
  mem_coset_iff hx

theorem dc_congr (hx : Represents x a) (h : Ev i, x i = y i) : Represents y a :=
  hx.dc_iff.mpr (Rapid.of_zero (h.mono fun _ e => sub_eq_zero.mpr e.symm))

theorem dc_eq_iff (hx : Represents x a) (hy : Represents y b) : a = b ↔ Rapid (x - y) :=
  ⟨fun h => hy.dc_iff.mp (h ▸ hx), fun h => hx.eq (hy.dc_iff.mpr h)⟩

theorem dc_zero : Represents (0 : ∀ i, E i) (0 : DCol E) := by
  rw [show (0 : DCol E) = _ from DCol.zeroData.2]
  exact DCol.represents_of _

theorem dc_zero_iff (hx : Represents x a) : a = 0 ↔ Rapid x := by
  simpa only [sub_zero] using hx.dc_eq_iff dc_zero

theorem dc_add (hx : Represents x a) (hy : Represents y b) : Represents (x + y) (a + b) := by
  rw [show a + b = _ from DCol.addData.2 a b]
  have ha := represents_reprSeq a
  have hb := represents_reprSeq b
  apply (DCol.represents_lift (ha.dc_poly.add hb.dc_poly)).dc_iff.mpr
  rw [add_sub_add_comm]
  exact (ha.dc_iff.mp hx).add (hb.dc_iff.mp hy)

theorem dc_neg (hx : Represents x a) : Represents (-x) (-a) := by
  rw [show -a = _ from DCol.negData.2 a]
  have ha := represents_reprSeq a
  apply (DCol.represents_lift ha.dc_poly.neg).dc_iff.mpr
  rw [neg_sub_neg]
  exact hx.dc_iff.mp ha

end Represents

namespace DCol

abbrev auxGroup : AddCommGroup (DCol E) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by
    have ha := represents_reprSeq a
    have hb := represents_reprSeq b
    have hc := represents_reprSeq c
    exact ((ha.dc_add hb).dc_add hc).same (ha.dc_add (hb.dc_add hc)) (add_assoc ..)
  zero_add a := by
    have h := represents_reprSeq a
    exact (Represents.dc_zero.dc_add h).same h (zero_add _)
  add_zero a := by
    have h := represents_reprSeq a
    exact (h.dc_add .dc_zero).same h (add_zero _)
  neg_add_cancel a := by
    have h := represents_reprSeq a
    exact (h.dc_neg.dc_add h).same .dc_zero (neg_add_cancel _)
  add_comm a b := by
    have ha := represents_reprSeq a
    have hb := represents_reprSeq b
    exact (ha.dc_add hb).same (hb.dc_add ha) (add_comm ..)

end DCol

/-! ### Tropical norm -/

section

attribute [local instance] DCol.auxGroup

theorem Represents.dc_sub (hx : Represents x a)
    (hy : Represents y b) : Represents (x - y) (a - b) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hx.dc_add hy.dc_neg

namespace DCol

@[no_expose]
private def bounds (a : DCol E) : Set ℝ :=
  {r | ∃ t, Real.exp t = r ∧ reprSeq a ≼ scalePower t}

private opaque normData : {f : DCol E → ℝ // ∀ a, f a = sInf (bounds a)} :=
  ⟨_, fun _ => rfl⟩

@[no_expose]
instance : Norm (DCol E) := ⟨normData.1⟩

private theorem norm_eq (a : DCol E) : ‖a‖ = sInf (bounds a) := normData.2 a

private theorem bounds_nonempty (a : DCol E) : (bounds a).Nonempty := by
  obtain ⟨t, ht⟩ := (represents_reprSeq a).dc_poly
  exact ⟨_, t, rfl, ht⟩

private theorem bounds_lower (a : DCol E) : 0 ∈ lowerBounds (bounds a) :=
  fun _ ⟨_, e, _⟩ => (Real.exp_pos _).le.trans_eq e

private theorem nonneg (a : DCol E) : 0 ≤ ‖a‖ := by
  rw [norm_eq]
  exact le_csInf (bounds_nonempty a) (bounds_lower a)

end DCol

open DCol

theorem Represents.dc_norm (hx : Represents x a) {t : ℝ} : ‖a‖ ≤ Real.exp t ↔ x ≼ scalePower t := by
  rw [norm_eq]
  have ha := represents_reprSeq a
  constructor
  · intro h
    rw [growth_iff_le_scalePower]
    intro u hu
    obtain ⟨_, ⟨v, rfl, hv⟩, hvu⟩ :=
      exists_lt_of_csInf_lt (bounds_nonempty a) (h.trans_lt (Real.exp_lt_exp.mpr hu))
    have hx' : x ≼ scalePower v := by
      simpa using (ha.dc_iff.mp hx v).add hv
    exact growth_iff_le_scalePower.mp hx' _ (Real.exp_lt_exp.mp hvu)
  · intro h
    apply csInf_le ⟨_, bounds_lower a⟩
    exact ⟨t, rfl, by simpa using (hx.dc_iff.mp ha t).add h⟩

theorem Represents.dc_norm_lt (hx : Represents x a)
    {t : ℝ} : ‖a‖ < Real.exp t ↔ x ≺ scalePower t := by
  constructor
  · intro h
    obtain ⟨r, hr, hr'⟩ := exists_between h
    have e := Real.exp_log ((nonneg _).trans_lt hr)
    rw [← e] at hr hr'
    exact (hx.dc_norm.mp hr.le).trans_smaller (smaller_scalePower (Real.exp_lt_exp.mp hr'))
  · rintro ⟨ε, hε, h⟩
    have h' : x ≼ scalePower (-ε + t) := by
      apply Growth.of_le_scalePower
      simp only [abs_scalePower, ← scalePower_add_apply] at h
      exact h.mono fun _ e => e.le
    exact (hx.dc_norm.mpr h').trans_lt (Real.exp_lt_exp.mpr (by linarith))

omit [Scale] in
theorem dc_le_by_exp {r s : ℝ} (hs : 0 ≤ s)
    (h : ∀ t, s ≤ Real.exp t → r ≤ Real.exp t) : r ≤ s := by
  refine le_of_forall_gt_imp_ge_of_dense fun t ht => ?_
  rw [← Real.exp_log (hs.trans_lt ht)]
  exact h _ (ht.le.trans_eq (Real.exp_log (hs.trans_lt ht)).symm)

namespace DCol

private theorem zero_iff (a : DCol E) : ‖a‖ = 0 ↔ a = 0 := by
  have ha := represents_reprSeq a
  rw [ha.dc_zero_iff]
  exact ⟨fun h t => ha.dc_norm.mp (h.trans_le (Real.exp_pos _).le),
    fun h => le_antisymm (dc_le_by_exp le_rfl fun t _ => ha.dc_norm.mpr (h t)) (nonneg _)⟩

private theorem neg_le (a : DCol E) : ‖-a‖ ≤ ‖a‖ :=
  dc_le_by_exp (nonneg _) fun _ h =>
    (represents_reprSeq a).dc_neg.dc_norm.mpr ((represents_reprSeq a).dc_norm.mp h).neg

private theorem add_le (a b : DCol E) : ‖a + b‖ ≤ max ‖a‖ ‖b‖ := by
  have ha := represents_reprSeq a
  have hb := represents_reprSeq b
  refine dc_le_by_exp (le_max_of_le_left (nonneg _)) fun _ h => ?_
  rw [max_le_iff] at h
  exact (ha.dc_add hb).dc_norm.mpr ((ha.dc_norm.mp h.1).add (hb.dc_norm.mp h.2))

private theorem triangle (a b c : DCol E) : ‖-a + c‖ ≤ max ‖-a + b‖ ‖-b + c‖ := by
  simpa using add_le (-a + b) (-b + c)

private theorem dist_comm_le (a b : DCol E) : ‖-a + b‖ ≤ ‖-b + a‖ := by
  simpa using neg_le (-b + a)

private abbrev metric : MetricSpace (DCol E) where
  dist a b := ‖-a + b‖
  dist_self _ := (zero_iff _).mpr (neg_add_cancel _)
  dist_comm a b := le_antisymm (dist_comm_le a b) (dist_comm_le b a)
  dist_triangle a b c := (triangle a b c).trans
    (max_le (le_add_of_nonneg_right (nonneg _)) (le_add_of_nonneg_left (nonneg _)))
  eq_of_dist_eq_zero h := neg_add_eq_zero.mp ((zero_iff _).mp h)

private opaque metricData :
    {m : MetricSpace (DCol E) // ∀ a b, m.dist a b = ‖-a + b‖} :=
  ⟨metric, fun _ _ => rfl⟩

@[no_expose]
instance : MetricSpace (DCol E) := metricData.1

instance : NormedAddCommGroup (DCol E) where
  __ := auxGroup
  toMetricSpace := inferInstance
  dist_eq := by exact metricData.2

end DCol
end

namespace DCol

instance : IsUltrametricDist (DCol E) where
  dist_triangle_max a b c := by
    simpa only [dist_eq_norm_neg_add] using triangle a b c

-- Impose countably many raw ball constraints to synthesize a limit.
instance : CompleteSpace (DCol E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf => ?_
  choose N hN using fun k : ℕ => Metric.cauchySeq_iff.mp hf _ (Real.exp_pos (-k))
  choose x hx using fun n => exists_represents (f n)
  obtain ⟨y, hy⟩ : ∃ y : ∀ i, E i, ∀ k : ℕ, Ev i, ‖x (N k) i - y i‖ ≤ scalePower (-k) i := by
    apply saturation_internal (p := fun k i v => ‖x (N k) i - v‖ ≤ scalePower (-k) i)
    intro n
    let m := (Finset.Iic n).sup N
    refine ⟨x m, fun k hk => ?_⟩
    have h := hN k _ le_rfl m (Finset.le_sup (Finset.mem_Iic.mpr hk))
    rw [dist_eq_norm] at h
    have hlt := (((hx _).dc_sub (hx _)).dc_norm_lt.mp h).lt
    simp only [abs_scalePower, Pi.sub_apply] at hlt
    exact hlt.mono fun _ hi => hi.le
  have hy' (k) : x (N k) - y ≼ scalePower (-k) := Growth.of_le_scalePower (hy k)
  have hyp : PolyGrowth y := by simpa using (hx (N 0)).dc_poly.sub (hy' 0).polyGrowth
  refine ⟨lift y, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (-Real.log ε)
  have he : Real.exp (-k) < ε := by rw [← Real.lt_log_iff_exp_lt hε]; linarith
  refine ⟨N k, fun n hn => (IsUltrametricDist.dist_triangle_max _ (f (N k)) _).trans_lt ?_⟩
  refine lt_of_le_of_lt (max_le (hN k _ hn _ le_rfl).le ?_) he
  rw [dist_eq_norm]
  exact ((hx _).dc_sub (represents_lift hyp)).dc_norm.mpr (hy' _)

end DCol

theorem Represents.dc_norm_eq (hx : Represents x a) {r : ℝ} :
    ‖a‖ = Real.exp r ↔ x ≼ scalePower r ∧ scalePower r ≼ mag x := by
  rw [le_antisymm_iff, hx.dc_norm, ← not_lt, hx.dc_norm_lt, ← smaller_mag,
    smaller_iff_not_growth, not_not]

theorem Represents.dc_norm_const {F : Type} [SeminormedAddCommGroup F] {a : Col F} {x : F}
    (hx : Represents (fun _ => x) a) (h : 0 < ‖x‖) : ‖a‖ = 1 := by
  rw [← Real.exp_zero, hx.dc_norm_eq, scalePower_zero]
  refine ⟨Growth.const _, BoundedBy.growth ⟨‖x‖⁻¹, inv_pos.mpr h, ?_⟩⟩
  exact holds_of_all fun _ => by simp [h.ne']

/-! ### Field and module -/

variable {𝕜 : Type} [RCLike 𝕜]
variable {t : Col 𝕜} {s : RepresentativeSequence 𝕜}

namespace DCol

private opaque smulData [∀ i, NormedSpace 𝕜 (E i)] :
    {f : Col 𝕜 → DCol E → DCol E //
      ∀ a b, f a b = lift (fun i => reprSeq a i • reprSeq b i)} :=
  ⟨_, fun _ _ => rfl⟩

private opaque oneData : {z : Col 𝕜 // z = lift (fun _ => 1)} := ⟨_, rfl⟩

open Classical in
private opaque invData :
    {f : Col 𝕜 → Col 𝕜 //
      ∀ a, f a = if a = 0 then 0 else lift (fun i => (reprSeq a i)⁻¹)} :=
  ⟨_, fun _ => rfl⟩

@[no_expose]
def smul [∀ i, NormedSpace 𝕜 (E i)] (a : Col 𝕜) (b : DCol E) : DCol E := smulData.1 a b

@[no_expose]
def colOne : Col 𝕜 := oneData.1

@[no_expose]
def colInv (a : Col 𝕜) : Col 𝕜 := invData.1 a

end DCol

section

variable [∀ i, NormedSpace 𝕜 (E i)]

private theorem Represents.dc_smul' (hs : Represents s t) (hx : Represents x a) :
    Represents (fun i => s i • x i) (DCol.smul t a) := by
  rw [show DCol.smul t a = _ from DCol.smulData.2 t a]
  have ht := represents_reprSeq t
  have ha := represents_reprSeq a
  apply (DCol.represents_lift (ht.dc_poly.smul ha.dc_poly)).dc_iff.mpr
  apply ((ht.dc_iff.mp hs).smul hx.dc_poly |>.add (ht.dc_poly.smul_rapid (ha.dc_iff.mp hx))).congr
  exact holds_of_all fun i => by simp [sub_smul, smul_sub]

namespace DCol

private theorem smul_z (t : Col 𝕜) : smul t (0 : DCol E) = 0 :=
  ((represents_reprSeq t).dc_smul' .dc_zero).eq_pt .dc_zero fun _ => smul_zero _

private theorem z_smul (a : DCol E) : smul (0 : Col 𝕜) a = 0 :=
  (Represents.dc_zero.dc_smul' (represents_reprSeq a)).eq_pt .dc_zero fun _ => zero_smul ..

private theorem norm_smul' (t : Col 𝕜) (a : DCol E) :
    ‖smul t a‖ = ‖t‖ * ‖a‖ := by
  by_cases ht : t = 0
  · simp [ht, z_smul]
  by_cases ha : a = 0
  · simp [ha, smul_z]
  have et := Real.exp_log (norm_pos_iff.mpr ht)
  have ea := Real.exp_log (norm_pos_iff.mpr ha)
  obtain ⟨s, hs⟩ := exists_represents t
  obtain ⟨x, hx⟩ := exists_represents a
  rw [← et, ← ea, ← Real.exp_add, (hs.dc_smul' hx).dc_norm_eq]
  obtain ⟨hs₁, hs₂⟩ := hs.dc_norm_eq.mp et.symm
  obtain ⟨hx₁, hx₂⟩ := hx.dc_norm_eq.mp ea.symm
  refine ⟨hs₁.smul_scalePower hx₁, ?_⟩
  rw [scalePower_add]
  exact (hs₂.mul hx₂).congr_right (holds_of_all fun _ => (norm_smul ..).symm)

private theorem repOne : Represents (fun _ => 1) (colOne : Col 𝕜) := by
  rw [show (colOne : Col 𝕜) = _ from oneData.2]
  exact represents_lift (PolyGrowth.const _)

private theorem unit_smul (a : DCol E) : smul (colOne : Col 𝕜) a = a :=
  (repOne.dc_smul' (represents_reprSeq a)).eq_pt (represents_reprSeq a) fun _ => one_smul ..

private theorem smul_assoc' (t u : Col 𝕜) (a : DCol E) :
    smul (smul t u) a = smul t (smul u a) := by
  have T := represents_reprSeq t
  have U := represents_reprSeq u
  have A := represents_reprSeq a
  exact ((T.dc_smul' U).dc_smul' A).eq_pt (T.dc_smul' (U.dc_smul' A)) fun _ => mul_smul ..

private theorem smul_add' (t : Col 𝕜) (a b : DCol E) : smul t (a + b) = smul t a + smul t b := by
  have T := represents_reprSeq t
  have A := represents_reprSeq a
  have B := represents_reprSeq b
  exact (T.dc_smul' (A.dc_add B)).eq_pt ((T.dc_smul' A).dc_add (T.dc_smul' B))
    fun _ => smul_add ..

private theorem add_smul' (t u : Col 𝕜) (a : DCol E) : smul (t + u) a = smul t a + smul u a := by
  have T := represents_reprSeq t
  have U := represents_reprSeq u
  have A := represents_reprSeq a
  exact ((T.dc_add U).dc_smul' A).eq_pt ((T.dc_smul' A).dc_add (U.dc_smul' A))
    fun _ => add_smul ..

end DCol
end

namespace DCol

private theorem mul_comm' (t u : Col 𝕜) : smul t u = smul u t :=
  ((represents_reprSeq t).dc_smul' (represents_reprSeq u)).eq_pt
    ((represents_reprSeq u).dc_smul' (represents_reprSeq t)) fun _ => mul_comm ..

private theorem inverse (hs : Represents s t) (ht : t ≠ 0) :
    Represents s⁻¹ (lift s⁻¹) ∧ smul t (lift s⁻¹) = colOne := by
  have hn : ¬ Rapid s := mt hs.dc_zero_iff.mpr ht
  rw [rapid_iff_le_scalePower, not_forall] at hn
  obtain ⟨r, hr⟩ := hn
  rw [← holds_not] at hr
  have hi : s⁻¹ ≼ scalePower (-r) := by
    apply Growth.of_le_scalePower
    internal i
    rw [Pi.inv_apply, norm_inv, scalePower_neg, Pi.inv_apply]
    exact inv_anti₀ (scalePower_pos ..) (le_of_not_ge hr)
  have he := represents_lift hi.polyGrowth
  refine ⟨he, (hs.dc_smul' he).eq (repOne.dc_congr ?_)⟩
  internal i
  exact (mul_inv_cancel₀ (norm_pos_iff.mp ((scalePower_pos ..).trans (lt_of_not_ge hr)))).symm

private theorem big : ∃ a : Col 𝕜, 1 < ‖a‖ := by
  let s : RepresentativeSequence 𝕜 := fun i => scalePower 1 i
  have e : mag s = scalePower 1 := funext fun i => by simp [s]
  have hs : s ≼ scalePower 1 := growth_mag.mp (by rw [e]; exact Growth.refl _)
  refine ⟨_, (Real.one_lt_exp_iff.mpr zero_lt_one).trans_eq
    ((represents_lift hs.polyGrowth).dc_norm_eq.mpr ⟨hs, by rw [e]; exact Growth.refl _⟩).symm⟩

-- `by` blocks permit mentioning the private lemmas.
instance : NontriviallyNormedField (Col 𝕜) where
  __ := (inferInstance : NormedAddCommGroup (Col 𝕜))
  one := colOne
  mul := smul
  inv := colInv
  nnqsmul := _
  qsmul := _
  mul_assoc := by exact smul_assoc'
  one_mul := by exact unit_smul
  mul_one := by exact fun a => (mul_comm' a _).trans (unit_smul a)
  zero_mul := by exact z_smul
  mul_zero := by exact smul_z
  left_distrib := by exact smul_add'
  right_distrib := by exact add_smul'
  mul_comm := by exact mul_comm'
  exists_pair_ne := by
    obtain ⟨a, ha⟩ := big (𝕜 := 𝕜)
    exact ⟨a, 0, norm_pos_iff.mp (zero_lt_one.trans ha)⟩
  mul_inv_cancel := by
    intro a ha
    change smul a (colInv a) = colOne
    rw [show colInv a = _ from invData.2 a, ite_eq_right ha]
    exact (inverse (represents_reprSeq a) ha).2
  inv_zero := by
    change colInv (0 : Col 𝕜) = 0
    rw [show colInv (0 : Col 𝕜) = _ from invData.2 _, ite_eq_left rfl]
  norm_mul := by exact norm_smul'
  non_trivial := by exact big

instance [∀ i, NormedSpace 𝕜 (E i)] : NormedSpace (Col 𝕜) (DCol E) where
  smul := smul
  mul_smul := by exact smul_assoc'
  one_smul := by exact unit_smul
  smul_zero := by exact smul_z
  smul_add := by exact smul_add'
  add_smul := by exact add_smul'
  zero_smul := by exact z_smul
  norm_smul_le := by exact fun t a => (norm_smul' t a).le

end DCol

theorem Represents.dc_smul [∀ i, NormedSpace 𝕜 (E i)] (hs : Represents s t) (hx : Represents x a) :
    Represents (fun i => s i • x i) (t • a) := hs.dc_smul' hx

theorem Represents.one : Represents (fun _ => 1) (1 : Col 𝕜) := DCol.repOne

theorem Represents.mul {x y : RepresentativeSequence 𝕜}
    {a b : Col 𝕜} (hx : Represents x a) (hy : Represents y b) :
    Represents (fun i => x i * y i) (a * b) := hx.dc_smul' hy

theorem Represents.inv {x : RepresentativeSequence 𝕜} {a : Col 𝕜} (hx : Represents x a) (ha : a ≠ 0) :
    Represents (fun i => (x i)⁻¹) a⁻¹ := by
  obtain ⟨hr, he⟩ := DCol.inverse hx ha
  rwa [inv_eq_of_mul_eq_one_right (show a * _ = 1 from he)]

theorem Represents.natCast (n : ℕ) : Represents (fun _ => ↑n) (n : Col 𝕜) := by
  induction n with
  | zero => simp only [Nat.cast_zero]; exact dc_zero
  | succ n ih => simp only [Nat.cast_succ]; exact ih.dc_add one

namespace DCol

instance : CharZero (Col 𝕜) where
  cast_injective := by
    intro m n h
    by_contra hn
    have hp : 0 < ‖(m : 𝕜) - n‖ := by simpa [sub_eq_zero] using hn
    have hz : ‖(m : Col 𝕜) - n‖ = 1 :=
      ((Represents.natCast m).dc_sub (Represents.natCast n)).dc_norm_const hp
    simp [h] at hz

/-! ### Scalar order -/

-- Convenient definition via `reprSeq`; `Represents.le` for arbitrary representatives.
open Classical in
private abbrev order : LinearOrder 𝓡 where
  le a b := Ev i, reprSeq a i ≤ reprSeq b i
  toDecidableLE := Classical.decRel _
  le_refl a := holds_of_all fun _ => le_rfl
  le_trans a b c h k := (h.and k).mono fun _ e => e.1.trans e.2
  le_antisymm a b h k := ((represents_reprSeq a).dc_congr
    ((h.and k).mono fun _ e => le_antisymm e.1 e.2)).eq (represents_reprSeq b)
  le_total a b := holds_or.mp (holds_of_all fun _ => le_total ..)

private opaque orderData :
    {o : LinearOrder 𝓡 // ∀ a b, o.le a b → Ev i, reprSeq a i ≤ reprSeq b i} :=
  ⟨order, fun _ _ h => h⟩

@[no_expose]
instance : LinearOrder 𝓡 := orderData.1

private theorem le_reprSeq {a b : 𝓡} (h : a ≤ b) :
    Ev i, reprSeq a i ≤ reprSeq b i := orderData.2 a b h

end DCol

theorem Represents.le {x y : RepresentativeSequence ℝ}
    {a b : 𝓡} (hx : Represents x a) (hy : Represents y b)
    (h : Ev i, x i ≤ y i) : a ≤ b := by
  by_contra! hn
  have hr := DCol.le_reprSeq hn.le
  have ha := represents_reprSeq a
  have hb := represents_reprSeq b
  apply hn.ne'
  apply (ha.dc_eq_iff hb).mpr
  apply ((hx.dc_iff.mp ha).add (hb.dc_iff.mp hy)).mono
  internal i
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr)]
  refine le_trans ?_ (le_abs_self _)
  simp only [Pi.add_apply, Pi.sub_apply]
  linarith

theorem Represents.lt {x y : RepresentativeSequence ℝ}
    {a b : 𝓡} (hx : Represents x a) (hy : Represents y b)
    (h : a < b) : Ev i, x i < y i := by
  simp only [← not_le, holds_not]
  exact fun e => h.not_ge (hy.le hx e)

namespace DCol

instance : IsStrictOrderedRing 𝓡 := by
  have : IsOrderedAddMonoid 𝓡 := by
    refine { add_le_add_left := ?_ }
    intro a b h c
    apply ((represents_reprSeq a).dc_add (represents_reprSeq c)).le
      ((represents_reprSeq b).dc_add (represents_reprSeq c))
    exact (le_reprSeq h).mono fun _ e => add_le_add_left e _
  have : ZeroLEOneClass 𝓡 :=
    ⟨Represents.dc_zero.le Represents.one (holds_of_all fun _ => zero_le_one)⟩
  refine IsStrictOrderedRing.of_mul_pos fun a b ha hb =>
    lt_of_le_of_ne ?_ (mul_ne_zero ha.ne' hb.ne').symm
  apply Represents.dc_zero.le ((represents_reprSeq a).mul (represents_reprSeq b))
  exact ((Represents.dc_zero.lt (represents_reprSeq a) ha).and
    (Represents.dc_zero.lt (represents_reprSeq b) hb)).mono fun _ e => (mul_pos e.1 e.2).le

end DCol

theorem norm_mono {a b : 𝓡} (ha : 0 ≤ a) (h : a ≤ b) : ‖a‖ ≤ ‖b‖ := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  refine dc_le_by_exp (norm_nonneg _) fun _ he => (represents_reprSeq a).dc_norm.mpr ?_
  apply ((represents_reprSeq b).dc_norm.mp he).mono
  exact ((Represents.dc_zero.lt (represents_reprSeq a) ha).and (DCol.le_reprSeq h)).mono fun _ e =>
    ((abs_of_pos e.1).trans_le e.2).trans (le_abs_self _)

instance : HasSolidNorm 𝓡 := by
  have h (x : 𝓡) : ‖|x|‖ = ‖x‖ := by rcases abs_choice x with e | e <;> simp [e]
  exact ⟨fun _ _ hx => by simpa only [h] using norm_mono (abs_nonneg _) hx⟩

/-- Strict dominance in tropical norm implies strict dominance in order. -/
theorem col_lt {a b : 𝓡} (hb : 0 ≤ b) (h : ‖a‖ < ‖b‖) : a < b :=
  lt_of_not_ge fun g => h.not_ge (norm_mono hb g)

theorem col_pos {a b : 𝓡} (hb : 0 ≤ b) (h : ‖a - b‖ < ‖b‖) : 0 < a :=
  (sub_lt_self_iff b).mp (col_lt hb ((norm_sub_rev b a).trans_lt h))

theorem col_abs_lt {a b : 𝓡} (hb : 0 ≤ b) (h : ‖a‖ < ‖b‖) : |a| < b :=
  col_lt hb ((norm_abs_eq_norm _).trans_lt h)

/-- Tropical length is monotone on intervals. -/
theorem col_span {s t u v : 𝓡} (h : uIcc u v ⊆ uIcc s t) : ‖v - u‖ ≤ ‖t - s‖ := by
  simpa only [norm_abs_eq_norm] using norm_mono (abs_nonneg _) (abs_sub_le_of_uIcc_subset_uIcc h)

theorem col_step {s t r : 𝓡} (h : r ∈ uIcc s t) : ‖r - s‖ ≤ ‖t - s‖ :=
  col_span (uIcc_subset_uIcc_left h)

theorem col_unit_le {t : 𝓡} (h : t ∈ Icc 0 1) : ‖t‖ ≤ 1 :=
  (norm_mono h.1 h.2).trans_eq norm_one

theorem col_unit_le' {t : 𝓡} (h : t ∈ uIcc 0 1) : ‖t‖ ≤ 1 :=
  col_unit_le (uIcc_of_le (zero_le_one' 𝓡) ▸ h)

namespace DCol

instance : OrderTopology 𝓡 := by
  refine ⟨TopologicalSpace.ext_nhds fun z => Metric.nhds_basis_ball.ext
    (@nhds_basis_abs_sub_lt _ (Preorder.topology _) _ _ _
      (@OrderTopology.mk _ (Preorder.topology _) _ rfl) _ z) ?_ ?_⟩
  · intro r hr
    obtain ⟨t, ht, ht'⟩ := NormedField.exists_norm_lt 𝓡 hr
    refine ⟨|t|, abs_pos.mpr (norm_pos_iff.mp ht), fun w (hw : |w - z| < _) => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, ← norm_abs_eq_norm]
    exact (norm_mono (abs_nonneg _) hw.le).trans_lt ((norm_abs_eq_norm _).trans_lt ht')
  · intro t ht
    refine ⟨‖t‖, norm_pos_iff.mpr ht.ne', fun w hw => col_abs_lt ht.le ?_⟩
    rwa [Metric.mem_ball, dist_eq_norm] at hw

end DCol

/-! ### Instance aliases

Short-circuit expensive synthesis (including through the ring hierarchy and
through RCLike). Favor paths compatible with the ubiquitous normed-space
parameters (including the seminormed-group argument). `open scoped AsymptoticField`
activates these as well as notation; see `NormEstimates.ScopedInstances` for some rationale.
Only reducible aliases (for data). -/

section

open scoped Topology

cached_group high - 10 (DCol E)
cached_instances high - 10 (DCol E) [] [Nonempty]

-- Keep NormedField via NontriviallyNormedField.
local macro "cache_col_field " K:term:max : command => `(
  cached_instances high $K
    [NontriviallyNormedField, Field, NormedCommRing, CommRing, Ring, Semiring,
      One, Mul, Inv, Div]
    [CharZero, Nonempty]
  cached_group high $K)

cache_col_field 𝓡
cache_col_field 𝓒

section
variable [∀ i, NormedSpace ℝ (E i)]
cached_action high - 10 𝓡 (DCol E)
end

section
variable [∀ i, NormedSpace ℂ (E i)]
cached_action high - 10 𝓒 (DCol E)
end

section
variable {d : ℕ}
cached_instances high (Fin d → 𝓡) [] [Nonempty]
end

cached_action high 𝓡 𝓡
cached_action high 𝓡 𝓒
cached_action high 𝓒 𝓒

@[reducible] scoped instance (priority := high) : Model 𝓡 (fun _ => ℝ) := inferInstance
@[reducible] scoped instance (priority := high) : Model 𝓒 (fun _ => ℂ) := inferInstance

-- This instance crops up very often in calculus.
scoped instance (priority := high) (x : Col 𝕜) : (𝓝[≠] x).NeBot := inferInstance

-- Frequently used by inequalities.
cached_instances high 𝓡
  [PartialOrder, Preorder, LE, LT]
  [AddLeftMono, AddRightMono, AddLeftStrictMono, AddRightStrictMono, AddLeftReflectLE,
    AddRightReflectLE, AddLeftReflectLT, AddRightReflectLT, ExistsAddOfLE, PosMulMono,
    MulPosMono, PosMulStrictMono, MulPosStrictMono, PosMulReflectLT, MulPosReflectLT,
    PosMulReflectLE, MulPosReflectLE, ZeroLEOneClass]

-- As for continuous linear maps and products in Base.FastNormed, but
-- specialized at 𝓡. Keep below caches of more specific spaces.
section

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

cached_group 2001 (X →L[𝓡] Y)
cached_action 2001 𝓡 (X →L[𝓡] Y)

cached_ns 2001 𝓡 (X × Y)

end

end

/-! ### Constants -/

/-- Large parameter to a fixed power (hence moderate). -/
def cpowN (a : ℝ) : 𝓡 := DCol.lift (scalePower a)

/-- Constant sequence. -/
def fixed {F : Type} [SeminormedAddCommGroup F] (x : F) : Col F := DCol.lift (fun _ => x)

theorem represents_fixed {F : Type} [SeminormedAddCommGroup F] (x : F) :
    Represents (fun _ => x) (fixed x) :=
  DCol.represents_lift (PolyGrowth.const x)

private theorem smul_mul (r : 𝓡) (x y : Col 𝕜) : r • x * y = r • (x * y) := by
  have R := represents_reprSeq r
  have X := represents_reprSeq x
  have Y := represents_reprSeq y
  exact ((R.dc_smul X).mul Y).eq_pt (R.dc_smul (X.mul Y)) fun _ => smul_mul_assoc ..

abbrev colNormedAlgebra : NormedAlgebra 𝓡 (Col 𝕜) where
  toAlgebra := Algebra.ofModule (by exact smul_mul) (by
    intro r x y
    rw [mul_comm, smul_mul, mul_comm])
  norm_smul_le := norm_smul_le

instance : NormedAlgebra 𝓡 𝓒 := colNormedAlgebra

cached_instances high 𝓡 [] [FiniteDimensional 𝓡]

/-!
### Vector instance cache

For optional speedup, `open scoped FastCol` (in `AsymptoticField`).
Caches instances for vectors over 𝓡 (in particular `Vc d`),
spacetime and some operators, via aliases as above;
see `NormEstimates.ScopedInstances` for rationale and caveats.
-/

namespace FastCol

local macro "space " X:term:max : command => `(
  fast_space 𝓡 $X
  cached_instances high $X [] [FiniteDimensional 𝓡])

variable {d e : ℕ}
local notation "S" n:arg => Fin n → 𝓡

space (S d)
space (𝓡 × S d)
space (S d →L[𝓡] 𝓡)
space (S d →L[𝓡] S e)

end FastCol

/-!
### Two comparisons within an order of growth

These concern the **ordered field**, not the ultrametric norm. Strict
comparison `x ≺ₐ y` means *not* `y ≼ₐ x`, and similarly for `≺ₚ`.
-/

/-- Log of the large parameter, as a Colombeau real. -/
def clogN : 𝓡 := DCol.lift (fun i => Real.log (Scale.n i))

/-- Comparison allowing constant factors. -/
def Arch (x y : 𝓡) : Prop := ∃ k : ℕ, |x| ≤ 2 ^ k * |y|

/-- Comparison allowing polylogarithmic factors. -/
def PolyLog (x y : 𝓡) : Prop := ∃ k : ℕ, |x| ≤ clogN ^ k * |y|

scoped infix:50 " ≼ₐ " => Arch
scoped infix:50 " ≼ₚ " => PolyLog

def ArchLT (x y : 𝓡) : Prop := ¬ y ≼ₐ x
def PolyLogLT (x y : 𝓡) : Prop := ¬ y ≼ₚ x

scoped infix:50 " ≺ₐ " => ArchLT
scoped infix:50 " ≺ₚ " => PolyLogLT

end AsymptoticField

end

end OAI.Analysis
