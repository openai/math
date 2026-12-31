module

public import OAI.NumberTheory.Langlands.GlobalCharacter
import OAI.NumberTheory.Langlands.Adele.StrongApprox
import OAI.NumberTheory.Langlands.AddCharacter.Scale
import OAI.NumberTheory.Langlands.AdeleStrongApproximation

/-!
# The annihilator of the number field in the adeles

For any nontrivial character trivial on K, its scalings by K separate
points of A/K. Indeed strong approximation shows the pairing on A is
nondegenerate at every place, yielding discreteness of the annihilator.
Then cocompactness of K forces its annihilator to equal K.
-/

public section

noncomputable section

open Filter Topology NumberField
open scoped NNReal RestrictedProduct

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Field K] [NumberField K]

namespace AddCharacter.IsGlobal

variable {ψ : AddCharacter (Adele K)} (h : ψ.IsGlobal)

include h

theorem loc_ne_one (v : Place K) : ψ.loc v ≠ 1 := by
  intro h0
  apply h.1
  refine AddCharacter.ext fun x => ?_
  refine closure_minimal ?_ (isClosed_eq ψ.continuous (AddCharacter.continuous 1))
    (Adele.dense_diagonal_single v x)
  rintro _ ⟨a, b, rfl⟩
  simp [h.2, h0]

theorem scale_ne_one {x : Adele K} (hx : x ≠ 0) : ψ.scale x ≠ 1 := by
  intro hx'
  apply hx
  refine DFunLike.ext _ _ fun v =>
    (scale_eq_one_iff (h.loc_ne_one v) _).mp ?_
  rw [← scale_loc, hx']
  rfl

open Set

private theorem isolated :
    ∀ᶠ x in 𝓝 (0 : Adele K), (∀ a : K, ψ (x * algebraMap K _ a) = 1) → x = 0 := by
  obtain ⟨R, -, hR⟩ := Adele.exists_body_cover K
  have harc : Circle.centeredArc (Real.pi / 2) ∈ 𝓝 1 := by
    simpa using Circle.hasBasis_centeredArc_div_two_pow.mem_of_mem (i := 0) trivial
  let f := fun p : Adele K × Adele K => ψ (p.1 * p.2)
  obtain ⟨U, hU, ho, h1⟩ := mem_nhds_iff.mp harc
  have sub : {(0 : Adele K)} ×ˢ Adele.body K R ⊆ f ⁻¹' U :=
    fun p hp => by simp [f, (show p.1 = 0 from hp.1), h1]
  obtain ⟨V, W, hV, -, h0, hW, hvw⟩ := generalized_tube_lemma isCompact_singleton
    (Adele.isCompact_body K R) (ho.preimage (by fun_prop : Continuous f)) sub
  filter_upwards [hV.mem_nhds (h0 rfl)] with x hx hx'
  by_contra hn
  apply h.scale_ne_one hn
  refine AddCharacter.ext fun y =>
    Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two (fun n _ => ?_)
  obtain ⟨a, ha⟩ := hR (n • y)
  have hy : ψ (x * (n • y - algebraMap K _ a)) ∈ U :=
    hvw (a := (x, _)) ⟨hx, hW ha⟩
  rw [mul_sub, ψ.map_sub, hx', div_one] at hy
  rw [← AddCharacter.map_nsmul]
  exact hU hy

/-- Annihilator of K. -/
theorem annihilator {x : Adele K} (hx : ∀ a : K, ψ (x * algebraMap K _ a) = 1) :
    ∃ b : K, algebraMap K _ b = x := by
  obtain ⟨R, -, hR⟩ := Adele.exists_body_cover K
  choose b hb using (fun c : K => hR (x * algebraMap K _ c))
  let f (c : K) := x * algebraMap K _ c - algebraMap K _ (b c)
  obtain ⟨z, -, hz⟩ := (Adele.isCompact_body K R).exists_mapClusterPt_of_frequently
    (l := cofinite) (f := f) (Eventually.of_forall hb).frequently
  have sub : Tendsto (fun p : Adele K × Adele K => p.1 - p.2) (𝓝 z ×ˢ 𝓝 z) (𝓝 0) := by
    simpa using (tendsto_fst (f := 𝓝 z) (g := 𝓝 z)).sub tendsto_snd
  obtain ⟨V, hV, W, hW, he⟩ := mem_prod_iff.mp (sub.eventually h.isolated)
  obtain ⟨c, hc⟩ := (hz.frequently (show ∀ᶠ y in 𝓝 z, y ∈ V from hV)).exists
  obtain ⟨d, hd, hdc⟩ :=
    ((hz.frequently (show ∀ᶠ y in 𝓝 z, y ∈ W from hW)).and_eventually (eventually_cofinite_ne c)).exists
  have eq : f c - f d = 0 := by
    apply he (a := (f c, f d)) ⟨hc, hd⟩
    intro a
    simp only [f, sub_mul, mul_assoc, ← map_mul, ψ.map_sub, hx, h.2, div_one]
  have eq' : algebraMap K _ (b c - b d) = x * algebraMap K _ (c - d) := by
    unfold f at eq
    rw [map_sub, map_sub, mul_sub]
    linear_combination -eq
  refine ⟨(b c - b d) * (c - d)⁻¹, ?_⟩
  rw [map_mul, eq', mul_assoc, ← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr (Ne.symm hdc)),
    map_one, mul_one]

end AddCharacter.IsGlobal
end OAI.NumberTheory.Langlands
