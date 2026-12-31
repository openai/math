module
public import OAI.Geometry.PlaneColoring.Cover.BlockerProperties
public import OAI.Geometry.PlaneColoring.Reflection
public import OAI.Geometry.PlaneColoring.Words.Plot
public import Mathlib.Topology.Baire.LocallyCompactRegular

public import OAI.Geometry.PlaneColoring.Words.Definitions

/-! # Words on a circle -/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring
open Set Filter _root_.Topology
open scoped ComplexConjugate

namespace Words

lemma ray_hex (θ : ℝ) (k : ℤ) : ray (θ + (k : Hex).val) = ray (θ + k) := by
  symm
  apply ray_eq_ray_iff.mpr
  use k / 6
  rw [add_assoc]
  congr 1
  have h : k = (k : Hex).val + k / 6 * 6 := by
    rw [ZMod.val_intCast, mul_comm]
    exact (Int.emod_add_mul_ediv _ _).symm
  exact_mod_cast h

lemma ray_hex_add (θ : ℝ) (k : Hex) (m : ℤ) :
    ray (θ + (k + m).val) = ray (θ + k.val + m) := by
  simpa [add_assoc] using ray_hex θ (k.val + m)

end Words

open Words

namespace Cover

variable (H : Cover) (x : ℂ)

/-- Simultaneous readings around `x`. The letters are the whole palettes. -/
def plot : Plot Word where
  occ θ w := ∀ k, H.Reading x (θ + k.val) (w k)
  unique ha hb := by funext k; exact (ha k).eq.symm.trans (hb k).eq
  eventually h := eventually_all.mpr fun k =>
    (continuous_add_const _).continuousAt.eventually (h k).eventually
  dense := by
    let s (k : Hex) := {θ | H.Regular x (θ + k.val)}
    have d : Dense (⋂ k, s k) :=
      dense_iInter_of_isOpen
        (fun _ => (H.isOpen_regular x).preimage (continuous_add_const _))
        (fun _ => (H.dense_regular x).preimage (isOpenMap_add_right _))

    exact d.mono fun θ h => ⟨fun k => H.M (x + ray (θ + k.val)), fun k =>
      Regular.reading (mem_iInter.mp h k)⟩

lemma plot_iff (θ w) : H.plot x θ w ↔ ∀ k, H.Reading x (θ + k.val) (w k) := Iff.rfl

lemma plot_int {θ w} (h : H.plot x θ w) (m : ℤ) :
    H.Reading x (θ + m) (w m) :=
  (h m).congr_ray (ray_hex _ _).symm

lemma plot_int_iff (θ w) : H.plot x θ w ↔ ∀ m : ℤ, H.Reading x (θ + m) (w m) := by
  refine ⟨H.plot_int x, fun h k => ?_⟩
  simpa using h k.val

lemma plot_add (θ w) (k : ℤ) : H.plot x (θ + k) (rho k w) ↔ H.plot x θ w := by
  rw [plot_int_iff, plot_int_iff]
  constructor
  · intro h m
    simpa [add_assoc, add_comm] using h (m - k)
  · intro h m
    simpa [add_assoc, add_comm] using h (k + m)

lemma cl_add (θ w) (k : ℤ) (t) :
    rho k w ∈ (H.plot x).cl (θ + k) t ↔ w ∈ (H.plot x).cl θ t := by
  rw [Plot.mem_cl_iff, ← map_add_germ, frequently_map, Plot.mem_cl_iff]
  simp_rw [plot_add]

lemma plot_add_one (θ w) : H.plot x (θ + 1) (rho 1 w) ↔ H.plot x θ w := by
  simpa using H.plot_add x θ w 1

lemma cl_add_one (θ w t) :
    rho 1 w ∈ (H.plot x).cl (θ + 1) t ↔ w ∈ (H.plot x).cl θ t := by
  simpa using H.cl_add x θ w 1 t

lemma plot_add_hex (θ w) (k : Hex) : H.plot x (θ + k.val) (rho k w) ↔ H.plot x θ w := by
  simpa using H.plot_add x θ w k.val

lemma cl_add_hex (θ w) (k : Hex) (t) :
    rho k w ∈ (H.plot x).cl (θ + k.val) t ↔ w ∈ (H.plot x).cl θ t := by
  simpa using H.cl_add x θ w k.val t

lemma plot_relabel (θ w σ) :
    (H.relabel σ).plot x θ (rename σ w) ↔ H.plot x θ w := by
  simp [plot_iff]

lemma cl_relabel (θ w σ t) :
    rename σ w ∈ ((H.relabel σ).plot x).cl θ t ↔ w ∈ (H.plot x).cl θ t := by
  simp [Plot.mem_cl_iff, plot_relabel]

lemma plot_reflect (θ w) :
    H.reflect.plot (conj x) (-θ) (mirror w) ↔ H.plot x θ w := by
  rw [plot_int_iff, plot_int_iff]
  constructor
  · intro h m
    simpa [add_comm] using h (-m)
  · intro h m
    rw [reading_reflect]
    simpa [add_comm] using h (-m)

lemma cl_reflect (θ w t) :
    mirror w ∈ (H.reflect.plot (conj x)).cl (-θ) (!t) ↔ w ∈ (H.plot x).cl θ t := by
  rw [Plot.mem_cl_iff, ← map_neg_germ, frequently_map, Plot.mem_cl_iff]
  simp_rw [plot_reflect]

end Cover
end OAI.Geometry.PlaneColoring
