module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Rational

/-! Cyclotomic coefficients and the cyclotomic field of modular functions. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF

open scoped IntermediateField MatrixGroups LaurentSeries
open Auto

lemma dmat_one {N : ℕ} [NeZero N] {σ} (h : cyc N σ = 1) : dmat N σ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dmat,h]

lemma cyc_one_of_dvd {N M : ℕ} [NeZero N] [NeZero M] {σ} (d : M ∣ N) (e : cyc N σ = 1) :
    cyc M σ = 1 := Units.ext (by rw [← cast_cyc M σ d,e,Units.val_one,map_one,Units.val_one])

namespace F

def Fixed (f : F) (N : ℕ) [NeZero N] :=
  ∀ σ, cyc N σ = 1 → gal σ f = f

variable {M N : ℕ} [NeZero M] [NeZero N] {f g : F}

lemma fixed_iff {d s} (h : f.mer.HasQ d s) :
    f.Fixed N ↔ ∀ i, s.coeff i ∈ ℚ⟮qp N 1⟯ := by
  constructor
  · intro a i
    apply (mem_subfield ..).mpr
    intro σ e
    have t := (cyc_one σ).mpr (e _ (IntermediateField.mem_adjoin_simple_self ℚ (qp N 1)))
    rw [← coeffMap_coeff,(gal_fixed_iff σ h).mp (a σ t)]
  · intro k σ e
    apply (gal_fixed_iff σ h).mpr
    ext i
    rw [coeffMap_coeff]
    exact IntermediateField.adjoin_induction ℚ (p := fun x _ ↦ σ x = x)
      (by rintro _ rfl; exact (cyc_one σ).mp e)
      (by simp)
      (fun _ _ _ _ a b ↦ by rw [map_add,a,b])
      (fun _ _ a ↦ by rw [map_inv₀,a])
      (fun _ _ _ _ a b ↦ by rw [map_mul,a,b])
      (k i)


namespace Fixed

lemma mono (h : f.Fixed N) (d : N ∣ M) : f.Fixed M :=
  fun σ e ↦ h σ (cyc_one_of_dvd d e)

lemma add (h : f.Fixed N) (k : g.Fixed N) : (f+g).Fixed N :=
  fun σ e ↦ by rw [map_add,h σ e,k σ e]

lemma mul (h : f.Fixed N) (k : g.Fixed N) : (f*g).Fixed N :=
  fun σ e ↦ by rw [map_mul,h σ e,k σ e]

lemma inv (h : f.Fixed N) : (f⁻¹).Fixed N := fun σ e ↦ by rw [map_inv₀,h σ e]

lemma slash (h : f.Fixed N) (l : f.Level N) (γ) : (slash (GQ.int γ) f).Fixed N :=
  fun σ e ↦ by rw [gal_slash σ l (δ := γ) (by simp [dmat_one e]),h σ e]

lemma diag (h : f.Fixed N) (a b p) : (F.slash (GQ.diag a b p) f).Fixed N :=
  fun σ e ↦ by rw [gal_diag,h σ e]

lemma same (h : f.Fixed N) {σ τ} (e : cyc N σ = cyc N τ) : gal σ f = gal τ f := by
  rw [← mul_inv_cancel_left τ σ,gal_mul,h (τ⁻¹*σ) (by simp [e])]


lemma gal (h : f.Fixed N) (τ) : (gal τ f).Fixed N :=
  fun σ e ↦ by rw [← gal_mul]; exact h.same (by simp [e])

end Fixed

def cyclo : Subfield F where
  carrier := {f | ∃ (k : ℕ) (_ : NeZero k), f.Fixed k}
  zero_mem' := ⟨1,inferInstance,fun σ _ ↦ map_zero _⟩
  one_mem' := ⟨1,inferInstance,fun σ _ ↦ map_one _⟩
  add_mem' := by
    rintro _ _ ⟨a,_,p⟩ ⟨b,_,q⟩
    exact ⟨a*b,inferInstance,(p.mono (dvd_mul_right ..)).add (q.mono (dvd_mul_left ..))⟩
  mul_mem' := by
    rintro _ _ ⟨a,_,p⟩ ⟨b,_,q⟩
    exact ⟨a*b,inferInstance,(p.mono (dvd_mul_right ..)).mul (q.mono (dvd_mul_left ..))⟩
  inv_mem' := by rintro _ ⟨a,_,p⟩; exact ⟨_,_,p.inv⟩
  neg_mem' := by rintro _ ⟨a,_,p⟩; exact ⟨a,inferInstance,fun σ e ↦ by rw [map_neg,p σ e]⟩

lemma mem_cyclo : f ∈ cyclo ↔ ∃ (k : ℕ) (_ : NeZero k), f.Fixed k := Iff.rfl

lemma Fixed.cyclo (h : f.Fixed N) : f ∈ cyclo := ⟨_,_,h⟩

lemma fixed_j : j.Fixed N := fun _ _ ↦ gal_j _

lemma j_cyclo : j ∈ cyclo := (fixed_j (N := 1)).cyclo


lemma root_cyclo (N : ℕ) [NeZero N] : ∃ ζ : cyclo, IsPrimitiveRoot ζ N := by
  have k : Fixed (algebraMap ℂ F (qp N 1)) N :=
    fun σ e ↦ by rw [gal_const,(cyc_one σ).mp e]
  exact ⟨⟨_,k.cyclo⟩,IsPrimitiveRoot.of_map_of_injective
    ((qp_primitive N).map_of_injective (algebraMap ℂ F).injective) cyclo.subtype.injective⟩

lemma gal_cyclo (h : f ∈ cyclo) (σ) : gal σ f ∈ cyclo :=
  let ⟨_,_,a⟩ := h
  (a.gal σ).cyclo

end F

open OnePoint in
lemma gq_induction (P : GQ → Prop)
    (m : ∀ g h, P g → P h → P (g*h))
    (i : ∀ γ, P (GQ.int γ))
    (d : ∀ a b p, P (GQ.diag a b p)) (g : GQ) : P g := by
  suffices ∀ b : GQ, b 1 0 = 0 → P b by
    obtain ⟨γ,e⟩ := GQ.exists_int (g • (∞ : OnePoint ℚ))
    rw [← mul_inv_cancel_left (GQ.int γ) g]
    exact m _ _ (i _) (this _ (by rw [← GQ.smul_infty_eq,mul_smul,← e,inv_smul_smul]))
  have u (x : ℚ) : P (GQ.upper x) := by
    have n : 0 < (x.den : ℚ) := by exact_mod_cast x.den_pos
    let γ : SL(2,ℤ) := ⟨!![1,x.num;0,1],by simp [Matrix.det_fin_two]⟩

    have e : GQ.upper x = GQ.diag 1 x.den (by positivity) * GQ.int γ *
        GQ.diag 1 (x.den : ℚ)⁻¹ (by positivity) := by
      ext a b
      rw [GQ.mul_apply,GQ.mul_apply,GQ.mul_apply]
      fin_cases a <;> fin_cases b <;> simp [γ,n.ne',← div_eq_mul_inv]
      exact x.num_div_den.symm
    exact e.symm ▸ m _ _ (m _ _ (d ..) (i _)) (d ..)
  intro b h
  have p : 0 < b 0 0 * b 1 1 := by simpa [b.det_eq,h] using b.det_pos
  have n := left_ne_zero_of_mul p.ne'
  have e : b = GQ.diag _ _ p * GQ.upper (b 0 1/b 0 0) := by
    ext r c; rw [GQ.mul_apply]
    fin_cases r <;> fin_cases c <;> simp [h]
    field_simp
  exact e.symm ▸ m _ _ (d ..) (u _)


namespace F

lemma slash_cyclo {f} (h : f ∈ cyclo) (g : GQ) : slash g f ∈ cyclo := by
  refine gq_induction (fun a ↦ ∀ x ∈ cyclo, slash a x ∈ cyclo) ?_ ?_ ?_ g _ h
  · intro a b i j x k; rw [slash_mul]; exact j _ (i x k)
  · rintro γ x ⟨m,_,k⟩
    obtain ⟨n,p,l⟩ := level x
    have : NeZero n := ⟨p.ne'⟩
    exact ((k.mono (dvd_mul_right m n)).slash (l.mono (dvd_mul_left ..)) γ).cyclo
  · rintro a b p x ⟨m,_,k⟩; exact (k.diag a b p).cyclo

end F

namespace Weight
variable {N : ℕ} [NeZero N] {u : GL2 (ZMod N) → F}

lemma fixed (h : Weight N 0 (fun A ↦ (u A).mer)) (A) : (u A).Fixed N :=
  fun σ e ↦ by rw [h.gal_of,dmat_one e,mul_one]

lemma fixed_toF {f} (h : Weight N 0 f) (A) : (h.toF A).Fixed N :=
  fun σ e ↦ by rw [h.gal_toF,dmat_one e,mul_one]

end Weight
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF
