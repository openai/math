module

public import OAI.NumberTheory.BSD.RADCOM.ST.Z
import OAI.NumberTheory.BSD.RADCOM.ST.Coset.Topology

@[expose] public section
noncomputable section
open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM

/-- Left multiplier constant on left cosets of `H ≤ G`, adjusting phases to `H`. -/
structure CosetGauge (G H : QGroup) where
  le : H ≤ G
  r : G → G
  measurable : Measurable r
  mem (g : G) : ((r g * g : G) : ℍ) ∈ H
  invariant (g y : G) (hy : (y : ℍ) ∈ H) : r (g*y) = r g

namespace CosetGauge
variable {G H : QGroup} (s : CosetGauge G H)

attribute [fun_prop] CosetGauge.measurable

def adjust (g : G) : H := ⟨_, s.mem g⟩

@[simp] lemma coe_adjust (g : G) : (s.adjust g : ℍ) = (s.r g : ℍ) * (g : ℍ) := rfl

lemma inclusion_adjust (g : G) :
    QGroup.inclusion s.le (s.adjust g) = s.r g * g := rfl

@[fun_prop] lemma measurable_adjust : Measurable s.adjust :=
  (measurable_subtype_coe.comp (s.measurable.mul measurable_id)).subtype_mk

def map (z : Z G) : Z H := ⟨z.t, s.adjust z.g⟩

@[simp] lemma t_map (z : Z G) : (s.map z).t = z.t := rfl

@[simp] lemma g_map (z : Z G) : (s.map z).g = s.adjust z.g := rfl

@[fun_prop] lemma measurable_map : Measurable s.map := by unfold map; fun_prop

lemma adjust_mul (g y : G) (k : H) (e : (y : ℍ) = k) :
    s.adjust (g * y) = s.adjust g * k := by
  apply Subtype.ext
  rw [coe_adjust, s.invariant g y (by rw [e]; exact k.property)]
  simp [e, mul_assoc]

lemma map_mul (z y : Z G) (a : Z H) (ht : y.t = a.t) (hg : (y.g : ℍ) = a.g) :
    s.map (z * y) = s.map z * a := by
  apply Z.ext
  · simp [ht]
  exact s.adjust_mul _ _ _ hg

lemma map_div (z y : Z G) (a : Z H) (ht : y.t = a.t) (hg : (y.g : ℍ) = a.g) :
    s.map (z / y) = s.map z / a := by
  apply mul_right_cancel (b := a)
  rw [div_mul_cancel, ← s.map_mul _ y a ht hg, div_mul_cancel]

def sub (G H : QGroup) : Subgroup G where
  carrier := {g | (g : ℍ) ∈ H}
  one_mem' := one_mem H
  mul_mem' ha hb := H.mul_mem' ha hb
  inv_mem' ha := H.inv_mem' ha

lemma mem_sub (g : G) : g ∈ sub G H ↔ (g : ℍ) ∈ H := Iff.rfl

instance sub_closed (G H : QGroup) : IsClosed (sub G H : Set G) :=
  H.isClosed.preimage continuous_subtype_val

lemma nonempty (h : H ≤ G) : Nonempty (CosetGauge G H) := by
  obtain ⟨f, hf, rep⟩ := ST.Coset.inverse_representative (sub G H) (sub_closed G H)
  refine ⟨h, f ∘ QuotientGroup.mk, hf.comp QuotientGroup.continuous_mk.measurable, rep, ?_⟩
  intro g y hy
  apply congrArg f
  symm
  apply QuotientGroup.eq.mpr
  rw [inv_mul_cancel_left]
  exact hy

lemma factor : ∃ f : G ⧸ sub G H → G, Measurable f ∧ ∀ g, f (QuotientGroup.mk g) = s.r g := by
  obtain ⟨f, hf, rep⟩ := ST.Coset.inverse_representative (sub G H) (sub_closed G H)
  refine ⟨fun x => s.r (f x)⁻¹, s.measurable.comp hf.inv, ?_⟩
  intro g
  exact (s.invariant (f _)⁻¹ _ (rep g)).symm.trans (by rw [inv_mul_cancel_left])

end CosetGauge
end OAI.NumberTheory.BSD.RADCOM
