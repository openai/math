module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Purse.Toll
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Swatch
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic

/-!
# Reserves decay on full vista

The dyad ray cost needed at mixer wages. Here we only ask for some price,
not an a priori cap or a particular price: uniformity is only along a
ray, not as we change pilots or appointments.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

namespace Purse

open Supply Lab

variable {I : Type} {U : UFrame I} {G : Galaxy g K}
variable {f : Purse U G} {q : Pole g K} {v : Vista g K}

/-- Decay of cost on the positive integer ray. -/
def Reserve (f : Purse U G) (q : Pole g K) (v : Vista g K)
    (x : Palette g.clock U) (z : x.shape → ℂ) (u : (q.orbit G).V) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ n : ℕ, 0 < n →
    f.due q v x ((n:ℝ) • z) u (L / (n:ℝ) ^ (g.clock.totalDim / 2))

variable {b : Spark g} (h : f.Valid b.slot) (fresh : v.Fresh q.d)
  (full : q.Full G v)
  (ok : b.All v.plain.Fits)
  (aux : ∃ a, Fresh b a)

include h fresh full ok aux

lemma spark_reserve (u) : f.Reserve q v (b.palette U) (base b.face) u := by
  have triangle {n : ℕ} (hn : 0 < n) :
      f.Triangle q v (b.palette U) ((n:ℝ) • base b.face) :=
    h.triangle fresh ok.abs_pal (scale_in (Lab.base_mem _) (by exact_mod_cast hn))
  have zero : f.Reserve q v (b.palette U) (base b.face) 0 :=
    ⟨1,one_pos,fun _ hn => (triangle hn).mono (triangle hn).zero (by positivity)⟩
  have hu := SetLike.ext_iff.mp full u |>.mpr Submodule.mem_top
  induction hu using Submodule.span_induction with
  | zero => exact zero
  | add _ _ _ _ hx hy =>
    obtain ⟨L,hL,x⟩ := hx
    obtain ⟨M,hM,y⟩ := hy
    refine ⟨L+M,add_pos hL hM, fun _ hn => ?_⟩
    rw [add_div]
    exact (triangle hn).add (x _ hn) (y _ hn)
  | smul z x _ hx =>
    obtain rfl|hne := eq_or_ne z 0
    · rwa [zero_smul]
    obtain ⟨L,hL,x⟩ := hx
    refine ⟨‖z‖ * L,by positivity,fun _ hn => ?_⟩
    rw [mul_div_assoc]
    exact (triangle hn).smul (x _ hn) z
  | mem _ hx =>
    obtain ⟨k,hk,rfl⟩ := hx
    change q.Site k v at hk
    obtain ⟨a,ha⟩ := aux
    obtain ⟨L,hL,cost⟩ := h.raw q ha.short ha.slot
    obtain ⟨C,hC,toll⟩ := h.toll (a := b) (b := q.atLag k a)
      ha.disjoint.symm rfl ha.slot (Lab.base_mem _) (Lab.base_mem _)
    have lamp := div_pos hL (q.amp_pos k v)
    refine ⟨C * (L / q.amp k v),mul_pos hC lamp,fun n hn => ?_⟩
    rw [mul_div_assoc]
    specialize toll (r := 0) (u := q.z G k) (t := (n:ℝ))
      (L := L / q.amp k v / (n:ℝ) ^ (g.clock.totalDim / 2)) fresh
    change _ → _ → _ → _ →
      (f.budget base) q v ((q.atLag k a).atTurn 0) _ n _ →
      (f.budget base) q v (b.atTurn 0) _ n _ at toll
    rw [Spark.atTurn_zero,Spark.atTurn_zero] at toll
    exact toll ok (hk.plain ha.short) (by positivity) (by positivity) (cost k v hk n hn)

lemma reserve {x : Swatch g} (pal : Pal v (x.palette U) b.slot) (le : b.swatch ≤ x)
    (u) : ∃ z ∈ x.shape.cone.tube, f.Reserve q v (x.palette U) z u := by
  obtain ⟨L,hL,s⟩ := spark_reserve h fresh full ok aux u
  obtain ⟨z,hz⟩ := Invoice.at_spark (col := x.color) b le.1
    (fun i hi => (le.2 i hi).symm) (Lab.base_mem _)
  refine ⟨z,hz.to_mem,L,hL,fun n hn => ?_⟩
  have np : 0 < (n:ℝ) := by positivity
  exact (h.entry fresh ok.abs_pal pal (Swatch.mono le U) (fun _ _ => tendsto_const_nhds)
    ((hz.shift (-v.r)).scale np) (by positivity)).mp (s n hn)

end Purse
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
