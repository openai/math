module

public import OAI.NumberTheory.Langlands.CTensor

/-! d₁ bounds for cell operations. -/

public section

namespace OAI.NumberTheory.Langlands

open scoped Ac NNReal

namespace EBT

variable {X Y : Type*} [Lattice X] [EMetricSpace X] [EBT X]
  [Lattice Y] [EMetricSpace Y] [EBT Y] {x : X} {y : Y} {K : ℝ≥0} {f : X → Y}

lemma Lip.rdist_le (h : Lip K f) {u v : Cell x} {a b : Cell y}
    (ha : a.val = f u.val) (hb : b.val = f v.val) :
    rdist a b ≤ K * rdist u v := by
  have k : 0 ≤ (K : ℝ) := K.2
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg k (rdist_nonneg u v)),
    ENNReal.ofReal_mul k, ENNReal.ofReal_coe_nnreal,
    ← Cell.edist_val, ← Cell.edist_val, ha, hb]
  exact h.edist

lemma Lip.rdist_one (h : Lip 1 f) {u v : Cell x} {a b : Cell y}
    (ha : a.val = f u.val) (hb : b.val = f v.val) :
    rdist a b ≤ rdist u v := by
  simpa using h.rdist_le ha hb

@[simp] lemma Cell.rdist_rebase {z : X} (h : Same x z) (u v : Cell x) :
    rdist (rebase h u) (rebase h v) = rdist u v := by simp [rdist]

end EBT

namespace LForm.Cell

open CategoryTheory.Langlands

universe u

section
variable [GenericSeed.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] {P Q : FG C} {L : LForm P} {M : LForm Q}


@[simp] lemma rdist_reframe (e : IsoA P Q) (x y : Cell L) :
    rdist (reframe e x) (reframe e y) = rdist x y := by simp [rdist]

lemma rdist_project {f : Mor P Q} (hf : f.Epic) (x y : Cell L) :
    rdist (project hf x) (project hf y) ≤ rdist x y :=
  (CForm.lip_project hf).rdist_one rfl rfl

lemma rdist_restrict {f : Mor Q P} (hf : f.Monic) (x y : Cell L) :
    rdist (restrict hf x) (restrict hf y) ≤ rdist x y :=
  (CForm.lip_restrict hf).rdist_one rfl rfl

lemma rdist_restrict_project {R : FG C} {f : Mor Q P} {g : Mor P R} (h : ShortExactA f g)
    (x y : Cell L) :
    rdist (restrict h.monic x) (restrict h.monic y) +
      rdist (project h.epic x) (project h.epic y) ≤ rdist x y := by
  rw [rdist_eq, rdist_eq, rdist_eq, rk_restrict_project h (x ⊔ y),
    rk_restrict_project h (x ⊓ y), ← sub_add_sub_comm]
  exact add_le_add
    (sub_le_sub (rk_mono ((mono_restrict _).le_map_sup _ _))
      (rk_mono ((mono_restrict _).map_inf_le _ _)))
    (sub_le_sub (rk_mono ((mono_project _).le_map_sup _ _))
      (rk_mono ((mono_project _).map_inf_le _ _)))

lemma rdist_sum (x x' : Cell L) (y y' : Cell M) :
    rdist (sum x y) (sum x' y') = rdist x x' + rdist y y' := by
  simp only [rdist, gap_sum]
  exact add_add_add_comm ..

end

variable [GenericKit.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
  {P Q : FG C} {L : LForm P} {M : LForm Q}

lemma rdist_tensor (x x' : Cell L) (y y' : Cell M)
    {K H : ℝ≥0} (hl : ∀ e, genLen e Q ≤ K) (hr : ∀ e, genLen e P ≤ H) :
    rdist (tensor x y) (tensor x' y') ≤ K * rdist x x' + H * rdist y y' :=
  (rdist_triangle _ (tensor x' y) _).trans (add_le_add
    ((CForm.lip_tensor_left hl _).rdist_le rfl rfl) ((CForm.lip_tensor_right hr _).rdist_le rfl rfl))


lemma exists_rdist_tensor (L : LForm P) (M : LForm Q) :
    ∃ c > (0 : ℝ), ∀ (x x' : Cell L) (y y' : Cell M),
      rdist (tensor x y) (tensor x' y') ≤ c * (rdist x x' + rdist y y') := by
  obtain ⟨K,h⟩ := CForm.exists_bound Q
  obtain ⟨H,k⟩ := CForm.exists_bound P
  refine ⟨K + H + 1, by positivity, fun x x' y y' => (rdist_tensor x x' y y' h k).trans ?_⟩
  rw [mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ (H : ℝ) from H.2]) (rdist_nonneg ..))
    (mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ (K : ℝ) from K.2]) (rdist_nonneg ..))

end LForm.Cell
end OAI.NumberTheory.Langlands
