module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Division
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.DivBasics

/-!
# Grid coordinates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common CategoryTheory

namespace BSD.P4.Interp

local notation "Ω" => AlgebraicClosure ℚ

namespace Division

open Module

/-- The point corresponding to a logarithm divided by n. -/
def phase (G : GS ℚ) (n : ℕ+) : G.LieOver ℂ →+ G.pts ℂ where
  toFun x := G.expOver ℂ (((n : ℕ) : ℂ)⁻¹ • x)
  map_add' _ _ := by rw [smul_add, map_add]
  map_zero' := by rw [smul_zero, map_zero]

variable {G : GS ℚ} {m n : ℕ+}

lemma phase_apply (n : ℕ+) (x : G.LieOver ℂ) :
    phase G n x = G.expOver ℂ (((n : ℕ) : ℂ)⁻¹ • x) := rfl

lemma nsmul_phase (n : ℕ+) (x : G.LieOver ℂ) :
    (n : ℕ) • phase G n x = G.expOver ℂ x := by
  rw [phase_apply, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀]
  exact_mod_cast n.ne_zero

lemma phase_down (h : (m : ℕ) ∣ n) (x : G.LieOver ℂ) :
    ((n : ℕ) / m) • phase G n x = phase G m x := by
  have hm : ((m : ℕ) : ℂ) ≠ 0 := by exact_mod_cast m.ne_zero
  have hn : ((n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.ne_zero
  rw [phase_apply, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, ← mul_smul,
    Nat.cast_div h hm, phase_apply]
  congr 2
  field_simp

variable {ι : Type} [Fintype ι]

lemma phase_zero (n : ℕ+) (x : G.betti) :
    phase G n x = 0 ↔ ∃ y : G.betti, x = (n : ℕ) • y := by
  constructor
  · intro h
    refine ⟨⟨_,(G.mem_betti _).2 h⟩, ?_⟩
    apply Subtype.ext
    rw [Submodule.coe_smul_of_tower, ← Nat.cast_smul_eq_nsmul ℂ]
    symm
    exact smul_inv_smul₀ (by exact_mod_cast n.ne_zero) _
  · rintro ⟨y,rfl⟩
    rw [Submodule.coe_smul_of_tower, map_nsmul, nsmul_phase]
    exact y.prop

lemma phase_eq_repr (b : Basis ι ℤ G.betti) (n : ℕ+) (x y : G.betti) :
    phase G n x = phase G n y ↔
      ∀ i, b.equivFun x i ≡ b.equivFun y i [ZMOD (n : ℕ)] := by
  rw [eq_comm, ← sub_eq_zero, ← map_sub, ← Submodule.coe_sub, phase_zero]
  simp_rw [Int.modEq_iff_dvd]
  constructor
  · rintro ⟨z,h⟩ i
    refine ⟨b.equivFun z i, ?_⟩
    simpa [nsmul_eq_mul] using congrFun (congrArg b.equivFun h) i
  · intro h
    choose c hc using h
    refine ⟨b.equivFun.symm c, b.equivFun.injective ?_⟩
    rw [map_nsmul, LinearEquiv.apply_symm_apply]
    ext i
    simpa [nsmul_eq_mul] using hc i

lemma period_eq (b : Basis ι ℤ G.betti) (x : ι → ℤ) :
    (b.equivFun.symm x).val = ∑ i, x i • (b i).val := by
  rw [b.equivFun_symm_apply, Submodule.coe_sum]
  simp

lemma period_eq_nat (b : Basis ι ℤ G.betti) (x : ι → ℕ) :
    (b.equivFun.symm fun i => (x i : ℤ)).val = ∑ i, x i • (b i).val := by
  simp only [period_eq, natCast_zsmul]

lemma exp_period (b : Basis ι ℤ G.betti) (x : ι → ℤ) :
    G.expOver ℂ (∑ i, x i • (b i).val) = 0 := by
  rw [← period_eq]
  exact (b.equivFun.symm x).prop

lemma exp_period_nat (b : Basis ι ℤ G.betti) (x : ι → ℕ) :
    G.expOver ℂ (∑ i, x i • (b i).val) = 0 := by
  rw [← period_eq_nat]
  exact (b.equivFun.symm _).prop

lemma phase_eq (b : Basis ι ℤ G.betti) (n : ℕ+) (x y : ι → ℤ) :
    phase G n (∑ i, x i • (b i).val) = phase G n (∑ i, y i • (b i).val) ↔
      ∀ i, x i ≡ y i [ZMOD (n : ℕ)] := by
  rw [← period_eq, ← period_eq, phase_eq_repr b,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

lemma phase_eq_nat (b : Basis ι ℤ G.betti) (n : ℕ+) (x y : ι → ℕ) :
    phase G n (∑ i, x i • (b i).val) = phase G n (∑ i, y i • (b i).val) ↔
      ∀ i, x i ≡ y i [MOD (n : ℕ)] := by
  simpa only [natCast_zsmul, Int.natCast_modEq_iff] using
    phase_eq b n (fun i => (x i : ℤ)) (fun i => (y i : ℤ))

lemma exists_label (b : Basis ι ℤ G.betti) (hexp : Function.Surjective (G.expOver ℂ))
    (x : G.LieOver ℂ) (y : G.pts ℂ) (h : (n : ℕ) • y = G.expOver ℂ x) :
    ∃ j : ι → ℕ, (∀ i, j i < n) ∧ phase G n (x + ∑ i, j i • (b i).val) = y := by
  obtain ⟨y, rfl⟩ := hexp y
  let w : G.betti := ⟨(n : ℕ) • y - x, by rw [G.mem_betti, map_sub, map_nsmul, h, sub_self]⟩
  have hn : 0 < ((n : ℕ) : ℤ) := by exact_mod_cast n.pos
  let j (i : ι) : ℕ := (b.equivFun w i % (n : ℕ)).toNat
  have hj i : (j i : ℤ) = b.equivFun w i % (n : ℕ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne')
  refine ⟨j, fun i => ?_, ?_⟩
  · have : (j i : ℤ) < (n : ℕ) := (hj _).trans_lt (Int.emod_lt_of_pos _ hn)
    exact_mod_cast this
  · rw [← nsmul_phase n y, ← map_nsmul, map_add, add_comm, ← eq_sub_iff_add_eq, ← map_sub]
    change _ = phase G n w
    rw [← period_eq_nat, phase_eq_repr b, LinearEquiv.apply_symm_apply]
    intro i
    rw [hj]
    exact Int.mod_modEq _ _

variable {T : Tower} {U V : DivTable T}

lemma exists_grid (D : Division T G) (b : Basis ι ℤ G.betti)
    (hexp : Function.Surjective (G.expOver ℂ))
    (σ : Ω →ₐ[ℚ] ℂ) (n : ℕ+) (x : U.I → G.LieOver ℂ)
    (hx : ∀ a, G.expOver ℂ (x a) = G.mapPts σ (D.target a)) :
    ∃ A : D.Grid b σ U n, A.offset = x := by
  choose j hj he using fun a : U.Index n =>
    exists_label (n := n) b hexp (x a.base) (G.mapPts σ (D.divPoint a))
      (by rw [hx, ← map_nsmul, divPoint_spec])
  exact ⟨⟨x,j,hj,he⟩,rfl⟩

namespace Grid
variable {D : Division T G} {b : Basis ι ℤ G.betti} {σ τ : AlgebraicClosure ℚ →ₐ[ℚ] ℂ}
  (A : D.Grid b σ U n)

lemma label_spec (a : U.Index n) :
    phase G n (A.offset a.base + ∑ i, A.label a i • (b i).val) =
      G.mapPts σ (D.divPoint a) := A.exp a

lemma on_base (a : U.I) :
    G.expOver ℂ (A.offset a) = G.mapPts σ (D.target a) := by
  obtain ⟨a,rfl⟩ := U.fiber_nonempty n a
  rw [← D.divPoint_spec a, map_nsmul, ← A.label_spec, nsmul_phase, map_add,
      exp_period_nat, add_zero]

lemma label_eq (a : U.Index n) (j : ι → ℕ) (hj : ∀ i, j i < n)
    (h : phase G n (A.offset a.base + ∑ i, j i • (b i).val) =
      G.mapPts σ (D.divPoint a)) :
    A.label a = j := by
  rw [← A.label_spec a, map_add, map_add, add_right_inj, phase_eq_nat] at h
  exact funext fun i => (h i).symm.eq_of_lt_of_lt (A.lt a i) (hj i)

lemma label_sub (B : D.Grid b τ V n) (a : U.Index n) (c : V.Index n)
    (h : phase G n (A.offset a.base - B.offset c.base) =
      G.mapPts σ (D.divPoint a) - G.mapPts τ (D.divPoint c)) :
    A.label a = B.label c := by
  apply A.label_eq _ _ (B.lt c)
  rw [← B.label_spec c, ← sub_sub_sub_cancel_right
    (A.offset a.base) (B.offset c.base) (-∑ i, B.label c i • (b i).val), sub_neg_eq_add,
    sub_neg_eq_add, map_sub, sub_left_inj] at h
  exact h

lemma label_congr (B : D.Grid b τ V n) (a : U.Index n) (c : V.Index n)
    (ho : A.offset a.base = B.offset c.base)
    (hd : G.mapPts σ (D.divPoint a) = G.mapPts τ (D.divPoint c)) :
    A.label a = B.label c :=
  label_sub _ _ _ _ (by rw [ho, hd, sub_self, sub_self, map_zero])

lemma label_down (B : D.Grid b σ U m) (h : (m : ℕ) ∣ n)
    (ho : A.offset = B.offset) (a : U.Index n) (i : ι) :
    B.label (a.down h) i = A.label a i % m := by
  have ht : phase G m (B.offset (a.down h).base + ∑ i, A.label a i • (b i).val) =
      G.mapPts σ (D.divPoint (a.down h)) := by
    rw [← ho, DivTable.Index.down_base, divPoint_down, map_nsmul,
      ← phase_down h, label_spec]
  rw [← B.label_spec, map_add, map_add, add_right_inj, phase_eq_nat] at ht
  exact (Nat.mod_eq_of_lt (B.lt _ _)).symm.trans (ht i).symm

end Grid
end Division
end BSD.P4.Interp

end OAI.NumberTheory.BirchSwinnertonDyer
