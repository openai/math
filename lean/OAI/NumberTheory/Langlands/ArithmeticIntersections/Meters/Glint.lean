module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stone
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PosModel.MotionSignal
public import OAI.NumberTheory.Langlands.MovesBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Lambda

/-!
# Moving sensor rows
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Digit BLine Measurements PosModel Stone MeasureTheory Real Filter
open scoped Topology

variable {p : Nat.Primes}
local notation "Gr" => Tilt p (Cp p)
variable {D : ALab finiteKit} {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}

namespace Glint

variable (r : SensorRow D S V) (t : ℝ)

lemma bevel : ∃ B, Bevel p B r.depth := by
  obtain ⟨B,hB⟩ := r.bounded
  obtain ⟨_,_,i,j⟩ := r.support
  exact ⟨_,r.lip,r.nonneg,hB, fun _ h => not_ne_iff.mp fun k => h (i (j k))⟩

def request (q : Plane) := face t r.depth q.re

lemma continuous : Continuous (request r t) :=
  (bevel r).choose_spec.lip_face t |>.choose_spec.continuous.comp Complex.continuous_re

lemma depth : IsDepth (request r t) :=
  ((continuous r t).max continuous_const).lowerSemicontinuous

lemma bounded : ∃ B, ∀ q, request r t q ∈ Set.Icc 0 B := by
  obtain ⟨B,hB⟩ := r.bounded
  refine ⟨B,fun q => ?_⟩
  rw [request,face]
  split
  · exact ⟨r.nonneg _,hB _⟩
  exact ⟨le_rfl,(r.nonneg 0).trans (hB 0)⟩


lemma integrable : Integrable (request r t) (Λ Plane) := by
  let A := {q : Plane | exp (-t) ≤ q.re}
  have hc : IsClosed A := isClosed_le continuous_const Complex.continuous_re
  have hfin := Λ_lt_top (show 0 ∉ closure A by
    rw [hc.closure_eq]; exact (exp_pos _).not_ge)
  obtain ⟨B,hB⟩ := bounded r t
  have k : Integrable (A.indicator (fun _ => B)) (Λ Plane) :=
    (integrable_indicator_iff hc.measurableSet).mpr (integrableOn_const hfin.ne)
  refine k.mono' (continuous r t).aestronglyMeasurable (.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (hB q).1]
  by_cases h : q ∈ A
  · rw [Set.indicator_of_mem h]
    exact (hB q).2
  rw [Set.indicator_of_notMem h,request,face]
  split
  next hp =>
    refine le_of_eq ((bevel r).choose_spec.support _ fun i => h ?_)
    exact (Real.le_log_iff_exp_le hp).mp (by linarith [i.2])
  exact le_rfl


abbrev wire (z : Gr) := (r.atPoint z).reading

variable [VerticalSystem] {N : Type} [Nontrivial N]
variable (c : LocalScene p N) (a : Apt N)

def spark (z : Gr) :=
  c.D.record (0,0) id ⊔ c.test a 0 (wire r z) (request r t)

variable [TestAPI]
open Measurements.Reading


lemma quiet (h : V ⊆ S.region) {z} (hz : pt z ∈ V) :
    ∀ᶠ y in 𝓝 z, ∀ (c : LocalScene p N) a,
      spark r t c a y = spark r t c a z := by
  obtain ⟨B,hB⟩ := bounded r t
  obtain ⟨b,hb⟩ := exists_rat_gt (B / logP p)
  let M := DA p (ZMod (p.val ^ r.k))
  let k (z : Gr) (i : D) := r.f z (DA.ι p i)
  have g : ∀ᶠ y in 𝓝 z, ∀ i,
      inc p M (k y i - k z i) ∈ qshift b (std p M) :=
    eventually_all.mpr fun _ => (r.reg _).eventually_sub_mem_qshift h hz _
  filter_upwards [g] with y gy c a
  have balls (q) :
      (wire r y).ball (request r t q) = (wire r z).ball (request r t q) := by
    let C := Digit.shift (request r t q) (std p M)
    have hi : qshift b (std p M) ≤ C :=
      qshift_le_shift ((hB q).2.trans ((div_le_iff₀ (logP_pos p)).mp hb.le))
    apply Submodule.ext; intro u
    change inc p M (combine p (k y) u) ∈ C ↔ inc p M (combine p (k z) u) ∈ C
    have hd : inc p M (combine p (k y) u) - inc p M (combine p (k z) u) ∈ C := by
      let _ := Fintype.ofFinite D
      rw [← map_sub]
      rw [combine_apply,combine_apply]

      rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
        ← Finset.sum_sub_distrib,map_sum]
      apply C.sum_mem
      intro i _
      rw [← smul_sub,map_smul]
      exact C.smul_mem _ (hi (gy i))
    constructor
    · intro hx; simpa using C.sub_mem hx hd
    · intro hx; simpa using C.add_mem hd hx
  have valid x : (wire r x).Valid := Digit.Row.valid_reading _
  unfold spark
  congr 1
  apply eq_of_forall_ge_iff; intro s
  rw [← State.pull_id (c.test _ _ (wire r y) _),
    ← State.pull_id (c.test _ _ (wire r z) _),
    c.test_le_iff (valid y) (depth r t), c.test_le_iff (valid z) (depth r t)]
  simp only [Spectrum.Accepts,Spectrum.le_profile _ (valid _),balls]


end Glint
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
