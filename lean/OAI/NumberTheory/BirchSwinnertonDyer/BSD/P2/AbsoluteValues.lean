module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AbsoluteDefs

/-! Elementary estimates with absolute places, common levels. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Level

lemma eventually_mem (x : Qbar) :
    ∀ᶠ F : Level in Filter.atTop, x ∈ F.toIntermediateField := by
  obtain ⟨F,hF⟩ := exists_mem x
  filter_upwards [Filter.eventually_ge_atTop F] with _ h using (le_iff.mp h) hF

lemma eventually_mem_all {ι : Type*} [Finite ι] (x : ι → Qbar) :
    ∀ᶠ F : Level in Filter.atTop, ∀ i, x i ∈ F.toIntermediateField :=
  Filter.eventually_all.mpr (fun _ => eventually_mem _)

lemma exists_coe (x : Qbar) : ∃ F : Level, ∃ a : F, (a : Qbar) = x := by
  obtain ⟨F,hF⟩ := exists_mem x
  exact ⟨F, ⟨x,hF⟩, rfl⟩

lemma exists_coe₂ (x y : Qbar) :
    ∃ F : Level, ∃ a b : F, (a : Qbar) = x ∧ (b : Qbar) = y := by
  obtain ⟨F,hx,hy⟩ := ((eventually_mem x).and (eventually_mem y)).exists
  exact ⟨F, ⟨x,hx⟩, ⟨y,hy⟩, rfl, rfl⟩

end Level

namespace AbsPlace

def IsArch (x : AbsPlace) : Prop := x.base = .infinite ratInf

variable {x : AbsPlace} {F : Level}

lemma isArch_of_res {v : IPlace F} (h : x.res F = .infinite v) : x.IsArch := by
  rw [IsArch, ← x.below F, h]
  exact congrArg Place.infinite (Subsingleton.elim ..)


lemma not_isArch_of_res {v : FPlace F} (h : x.res F = .finite v) : ¬x.IsArch := by
  rw [IsArch, ← x.below F, h]; exact nofun

lemma IsArch.res (hx : x.IsArch) (F) : ∃ v, x.res F = .infinite v := by
  cases hv : x.res F with
  | finite => exact (not_isArch_of_res hv hx).elim
  | infinite => exact ⟨_, rfl⟩

lemma finite_of_not_isArch (hx : ¬x.IsArch) (F) : ∃ v, x.res F = .finite v := by
  cases hv : x.res F with
  | finite => exact ⟨_, rfl⟩
  | infinite => exact (hx (isArch_of_res hv)).elim

lemma nonarch (hx : ¬x.IsArch) : IsNonarchimedean x.abs := by
  intro a b
  obtain ⟨F,a,b,rfl,rfl⟩ := Level.exists_coe₂ a b
  obtain ⟨v,hv⟩ := finite_of_not_isArch hx F
  change x.abs ((a+b : F) : Qbar) ≤ _
  rw [x.abs_coe, x.abs_coe, x.abs_coe, hv, map_add]
  exact IsUltrametricDist.norm_add_le_max (algebraMap F v.Completion a) (algebraMap F v.Completion b)

lemma abs_sum_le_of_not_isArch (hx : ¬x.IsArch) {ι : Type*} {s : Finset ι}
    {f : ι → Qbar} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i ∈ s, x.abs (f i) ≤ B) :
    x.abs (∑ i ∈ s, f i) ≤ B := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simpa
  exact ((nonarch hx).apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)

lemma IsArch.abs_ratCast (hx : x.IsArch) (q : ℚ) : x.abs q = |(q : ℝ)| := by
  obtain ⟨F⟩ : Nonempty Level := inferInstance
  obtain ⟨v,hv⟩ := hx.res F
  have h : ((q : F) : Qbar) = (q : Qbar) := map_ratCast F.toIntermediateField.val q
  rw [← h, x.abs_coe, hv, map_ratCast]
  change ‖(q : v.Completion)‖ = _
  let := v.rclike
  rw [← map_ratCast (algebraMap ℝ v.Completion), norm_algebraMap, norm_one, mul_one, Real.norm_eq_abs]

lemma IsArch.abs_natCast (hx : x.IsArch) (n : ℕ) : x.abs n = n := by
  simpa using hx.abs_ratCast n

lemma IsArch.abs_intCast (hx : x.IsArch) (n : ℤ) : x.abs n = |(n : ℝ)| := by
  simpa using hx.abs_ratCast n

lemma abs_natCast_le_one (hx : ¬x.IsArch) (n : ℕ) : x.abs n ≤ 1 :=
  (nonarch hx).apply_natCast_le_one (by simp) (map_one _)

lemma abs_intCast_le_one (hx : ¬x.IsArch) (n : ℤ) : x.abs n ≤ 1 :=
  (nonarch hx).apply_intCast_le_one (by simp) (map_one _) x.abs.map_neg

lemma locallyConstant_abs (a : Qbar) : IsLocallyConstant (fun x : AbsPlace => x.abs a) := by
  obtain ⟨F,a,rfl⟩ := Level.exists_coe a
  simp_rw [abs_coe]
  exact fun s => (isOpen_discrete {v : Place F | ‖algebraMap F v.Completion a‖ ∈ s}).preimage
    (continuous_res F)

@[fun_prop] lemma continuous_abs (a : Qbar) : Continuous (fun x : AbsPlace => x.abs a) :=
  (locallyConstant_abs a).continuous

lemma abs_le_one (hx : ¬x.IsArch) {a : Qbar} (ha : IsIntegral ℤ a) : x.abs a ≤ 1 := by
  obtain ⟨F,a,rfl⟩ := Level.exists_coe a
  obtain ⟨v,hv⟩ := finite_of_not_isArch hx F
  rw [abs_coe, hv]
  have h : IsIntegral ℤ a :=
    (isIntegral_algebraMap_iff (A := F) (B := Qbar)).mp ha
  exact (v.norm_le_one_iff a).mpr (v.toPrime.valuation_le_one ⟨a,h⟩)

end AbsPlace
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
