module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.SlotTests
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Mist.FogUniversal

/-!
# Any complete algebraically closed same-value-group extension realizing the Gauss point
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open BLine Study Filter Set Topology
open Digit

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
variable {V : Set (BLine (Tilt p (Cp p)))}

variable [IsAlgClosed (Tilt p (Cp p))]

open Mist

namespace Basin

variable {d : Disk (Tilt p (Cp p))} (b : Basin (Fog d))

/-- Sky's A-algebra is precisely coefficient inclusion via the field extension. -/
theorem sky_base (x : A) (n : ℕ) :
    ((algebraMap A b.Sky x).coeff n).val = b.field.i (x.coeff n).val := rfl

theorem sky_center (z : K) (x : Paint V) (n : ℕ) :
    (((b.high.comp (atPoint d z)) x).coeff n).val = b.field.i ((x.coeff n).val.val z) := rfl

theorem sky_gauss (hd : d.g ∈ V) (x : Paint V) (n : ℕ) :
    Reads d b.field.i b.pt (x.coeff n).val.val
      (((b.high.comp (atDisk d hd)) x).coeff n).val :=
  have hf := germ_le d ((x.coeff n).val.property d.g hd)
  Reads.map d (see_reads d ⟨_,hf⟩) b.same.i b.same.iso

end Basin

/-- Thus `⟨B.L, j⟩ : Basin (Fog d)`, with the same field inclusion and desired point. -/
theorem Basin.appears (d : Disk K) (B : Basin K)
    (t : B.L) (ht : ∀ a, ‖t - B.same.i a‖ = d.g a) :
    ∃ j : Same (Fog d) B.L,
      ((fogSame d).trans j).i = B.same.i ∧ j.i (eta d) = t := by
  obtain ⟨j,hj,e,et⟩ := fog_universal d B.same.i B.same.iso t ht
  refine ⟨⟨j,hj,fun x ↦ ?_⟩,e,et⟩
  obtain ⟨a,h⟩ := B.same.value x
  exact ⟨_, (norm_embed d a).trans h⟩

omit [IsAlgClosed (Tilt p (Cp p))] in
theorem Basin.realizes (B : Basin K) (t : B.L)
    (ht : ∀ a, ‖t - B.same.i a‖ = max ‖a‖ 1)
    (d : Disk K) :
    ∃ u : B.L, ∀ a, ‖u - B.same.i a‖ = d.g a := by
  obtain ⟨x,hx⟩ := d.strict
  have hp := hx.trans_gt d.pos
  have hn := norm_pos_iff.mp hp
  refine ⟨B.same.i x * t + B.same.i d.c, fun a ↦ ?_⟩
  change _ = max (dist d.c a) d.r
  have e : B.same.i x * B.same.i ((a - d.c) / x) = B.same.i a - B.same.i d.c := by
    rw [← map_mul, mul_div_cancel₀ _ hn, map_sub]
  rw [← sub_sub_eq_add_sub, ← e, ← mul_sub, norm_mul, B.same.iso, ht, norm_div,
    mul_max_of_nonneg _ _ hp.le, mul_div_cancel₀ _ hp.ne', mul_one,
    dist_comm, dist_eq_norm_sub, hx]

theorem realizes_all :
    ∃ B : Basin K, ∀ d : Disk K, ∃ u : B.L, ∀ a, ‖u - B.same.i a‖ = d.g a := by
  let d : Disk K := ⟨0,1,zero_lt_one,1,norm_one⟩
  obtain ⟨b⟩ := basin_exists d
  refine ⟨_, Basin.realizes (b.pre (fogSame d)) b.pt (fun a ↦ (b.gauss a).trans ?_)⟩
  change max (dist 0 a) 1 = _
  rw [dist_zero_left]

theorem Scroll.pair_of_some_sky {L : ℕ → Type} [∀ i, AddCommGroup (L i)] [∀ i, Finite (L i)]
    (s : Scale) (c : ∀ i, Scroll V (L i))
    (h : ∀ z, pt z ∈ V → ∀ᶠ d in buds z, ∀ hd : d.g ∈ V, ∃ b : Basin (Fog d),
      Tendsto (fun i => (c i).skyBill b hd z / ((s.n i : ℝ)^2 * s.M i)) s.l (𝓝 0)) :
    Scroll.pair s c := by
  intro z hz
  filter_upwards [h z hz] with d t
  intro hd
  obtain ⟨_,h'⟩ := t hd
  simpa only [skyBill_eq] using h'
