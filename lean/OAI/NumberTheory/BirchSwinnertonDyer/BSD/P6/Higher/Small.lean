module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Wave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Exhibit
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Power sequences and local representations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
open Plate Plate.ExtQ Plate.Rzn TensorProduct Filter Module
open scoped Topology

open Weight (Fr)

section

variable {G : Type*} [Group G] {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- Representation laws on a subgroup. -/
structure RepOn (r : G → End ℂ M) (H : Subgroup G) : Prop where
  one : r 1 = 1
  mul : ∀ ⦃x y⦄, x ∈ H → y ∈ H → r (x*y) = r x * r y

namespace RepOn

variable {r : G → End ℂ M} {H : Subgroup G} (h : RepOn r H)
include h

theorem pow {x} (hx : x ∈ H) (n : ℕ) : r (x^n) = (r x)^n := by
  induction n with
  | zero => simp [h.one]
  | succ n ih => rw [pow_succ,pow_succ,h.mul (H.pow_mem hx _) hx,ih]

theorem cancel {x} (hx : x ∈ H) : r x * r x⁻¹ = 1 := by
  rw [←h.mul hx (H.inv_mem hx),mul_inv_cancel,h.one]

theorem injective {x} (hx : x ∈ H) : Function.Injective (r x) := by
  have he : r x⁻¹ * r x = 1 := by simpa using h.cancel (H.inv_mem hx)
  exact Function.LeftInverse.injective (DFunLike.congr_fun he)

end RepOn
end

theorem small_subgroup {p : GalAbs ℚ → Prop} (h : ∀ᶠ x in 𝓝 1, p x) :
    ∃ H : OpenNormalSubgroup (GalAbs ℚ), ∀ x ∈ H, p x := by
  obtain ⟨u,hu,ho,he⟩ := mem_nhds_iff.mp h
  obtain ⟨H,hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho he
  exact ⟨H,fun _ hx => hu (hH hx)⟩

theorem small_powers {p : GalAbs ℚ → Prop} (h : ∀ᶠ x in 𝓝 1, p x)
    (y : GalAbs ℚ) : ∃ d : ℕ, d ≠ 0 ∧ ∀ n : ℕ, p (y^(d*n)) := by
  obtain ⟨H,h⟩ := small_subgroup h
  refine ⟨H.index, Subgroup.finiteIndex_iff.mp H.finiteIndex_of_finite_quotient,
    fun n => h _ ?_⟩
  rw [pow_mul]
  exact H.pow_mem (H.pow_index_mem y) n

theorem smaller_powers {p : GalAbs ℚ → Prop} (h : ∀ᶠ x in 𝓝 1, p x) :
    ∀ᶠ x in 𝓝 1, ∀ n : ℕ, p (x ^ n) := by
  obtain ⟨H,h⟩ := small_subgroup h
  filter_upwards [H.mem_nhds_one] with x hx
  exact fun n => h _ (H.pow_mem hx n)

theorem tendsto_factorial (y : GalAbs ℚ) :
    Tendsto (fun d : ℕ => y ^ d.factorial) atTop (𝓝 1) := by
  intro p hp
  obtain ⟨d,hd,h⟩ := small_powers (p := (· ∈ p)) hp y
  change ∀ᶠ k : ℕ in atTop, y ^ k.factorial ∈ p
  filter_upwards [eventually_ge_atTop d] with k hk
  obtain ⟨n,hn⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero hd) hk
  rw [hn]
  exact h n

theorem eventual_powers {p : GalAbs ℚ → Prop} (h : ∀ᶠ x in 𝓝 1, p x) :
    ∀ᶠ fr in Fr.filter, ∀ n : ℕ, p (fr.g ^ n) :=
  Fr.tendsto_g.eventually (smaller_powers h)

variable {M : Type} [AddCommGroup M] [Module ℂ M]
  {r : GalAbs ℚ → End ℂ M}

theorem LocalRep.exists_repOn (hr : LocalRep r) :
    ∃ H : OpenNormalSubgroup (GalAbs ℚ), RepOn r H.toSubgroup := by
  obtain ⟨s,hs,t,ht,h⟩ := mem_nhds_prod_iff.mp hr.mul
  obtain ⟨H,hH⟩ := small_subgroup (p := (· ∈ s ∩ t)) (inter_mem hs ht)
  exact ⟨H,hr.one,fun x y hx hy => @h (x,y) ⟨(hH _ hx).1,(hH _ hy).2⟩⟩

/-- Along powers of sufficiently small elements, our function is a wave. -/
def Pulses (f : GalAbs ℚ → ℂ) : Prop :=
  ∀ᶠ x in 𝓝 1, Wave (fun _ => True) (fun n => f (x^n))

theorem tendsto_inner_one (x : GalAbs ℚ) :
    Tendsto (fun g => x*g*x⁻¹) (𝓝 1) (𝓝 1) := by
  simpa using ((tendsto_const_nhds (x := x)).mul (show Tendsto id (𝓝 1) (𝓝 1) from tendsto_id)).mul
    (tendsto_const_nhds (x := x⁻¹))

namespace Pulses

variable {f g : GalAbs ℚ → ℂ}

theorem const (c : ℂ) : Pulses (fun _ => c) :=
  Eventually.of_forall fun _ => .const _ trivial

theorem add (hf : Pulses f) (hg : Pulses g) : Pulses (fun x => f x + g x) := by
  filter_upwards [hf,hg] with x h k using h.add k

theorem mul (hf : Pulses f) (hg : Pulses g) : Pulses (fun x => f x * g x) := by
  filter_upwards [hf,hg] with x h k using h.mul k (by intros; trivial)

theorem inner (hf : Pulses f) (x : GalAbs ℚ) : Pulses (fun g => f (x*g*x⁻¹)) := by
  filter_upwards [(tendsto_inner_one x).eventually hf] with y h
  simpa [conj_pow] using h

theorem congr (hf : Pulses f) (e : f =ᶠ[𝓝 1] g) : Pulses g := by
  filter_upwards [hf,smaller_powers e] with x h k
  simpa only [k] using h

end Pulses

theorem LocalRep.pulses [FiniteDimensional ℂ M] (hr : LocalRep r)
    (e : M →ₗ[ℂ] ℂ) (v) : Pulses (fun x => e (r x v)) := by
  obtain ⟨H,h⟩ := hr.exists_repOn
  filter_upwards [H.mem_nhds_one] with x hx
  simp only [h.pow hx]
  exact (wave_pow (h.injective hx) e v).any

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
