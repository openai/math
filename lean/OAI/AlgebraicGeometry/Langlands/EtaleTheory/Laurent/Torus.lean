module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms.Cubic
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms.Sub
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Laurent.Log

/-! # Reading charts and overlaps of a standard blowup -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Laurent

open Forms

variable {K A ι : Type} [Field K] [CommRing A] [LinearOrder ι] [Fintype ι]
    {f : K →+* A} {J : Set ι} {ρ : A →+* Laurent K ι} {v r : ι → A}

local notation "τ" => algebraMap K (Laurent K ι)

lemma cubic : Cubic τ (x K) Set.univ where
  unit i _ := χ_unit ..
  lift g y hy := by
    let := g.toAlgebra
    obtain ⟨φ,hφ⟩ := exists_hom (K:=K) y (fun i => hy i trivial)
    exact ⟨φ.toRingHom,φ.commutes,hφ⟩
  ext φ ψ hf hx := by
    let := (ψ.comp τ).toAlgebra
    exact congrArg AlgHom.toRingHom (hom_ext ⟨φ,hf⟩ ⟨ψ,fun _ => rfl⟩ hx)

lemma reads_inj {y : ι → Laurent K ι} {U : Set ι}
    (h : Cubic f v U) (h' : Cubic τ y Set.univ) (hr : Reads f ρ J)
    (hv : ∀ i, ρ (v i) = y i) :
    Function.Injective (map ρ hr.allows) :=
  h.coords.injective h'.coords hr.allows hv (h.injective h' ρ hr.comm hv)

def ratio (K : Type) [Field K] (j i : ι) : Laurent K ι := χ K (atom i - atom j)

omit [Fintype ι] in
lemma x_ratio (j i : ι) : x K j * ratio K j i = x K i := by
  rw [x, ratio, ← χ_add, add_sub_cancel]; rfl

lemma read_ratio (u w t : A) (j i : ι) (hu : ρ u = x K j)
    (hw : ρ w = x K i) (ht : u*t = w) : ρ t = ratio K j i := by
  apply (cubic.unit j (K:=K) trivial).mul_left_cancel
  rw [x_ratio, ← hu, ← map_mul, ht, hw]

lemma reads_of_frame {U} {y : ι → A}
    (h : Cubic f y U)
    (hy : ∀ i, ρ (y i) ∈ chart K J)
    (hu : ∀ i ∈ U, IsUnit (⟨ρ (y i),hy i⟩ : chart K J))
    (hf : ∀ a, ρ (f a) = τ a)
    (hv : ∀ i, ρ (v i) = x K i)
    (hd : ∀ j ∈ J, ∀ i, v j ∣ v i) :
    Reads f ρ J where
  comm := hf
  lands a := by
    obtain ⟨φ,hf',hy'⟩ := h.lift (algebraMap K (chart K J)) _ hu
    have e : ρ = (chart K J).val.toRingHom.comp φ := by
      apply h.ext
      · intro a; rw [hf, RingHom.comp_apply, hf']; rfl
      · intro i; rw [RingHom.comp_apply, hy']; rfl
    rw [e]; exact (φ a).property
  lifts b hb := by
    let := f.toAlgebra
    have le := chart_le J (AlgHom.range (⟨ρ,hf⟩ : A →ₐ[K] _))
    refine le (fun i => ⟨v i,hv i⟩) ?_ hb
    intro i j hj
    obtain ⟨t,ht⟩ := hd j hj i
    exact ⟨t,read_ratio _ _ t _ _ (hv j) (hv i) ht.symm⟩

lemma empty_reads (h : Cubic f v ∅)
    (hf : ∀ a, ρ (f a) = τ a) (hv : ∀ i, ρ (v i) = x K i) : Reads f ρ ∅ :=
  reads_of_frame h (fun i => hv i ▸ x_mem i ∅) (by simp) hf hv (by simp)

def chartCoords {B : Type} (j : ι) (v r : ι → B) : ι → B :=
  fun i => if i = j then v j else r i

lemma cubic_chart (j : ι) : Cubic τ (chartCoords j (x K) (ratio K j)) Set.univ where
  unit i _ := by rw [chartCoords]; split <;> exact χ_unit ..
  lift g y hy := by
    obtain ⟨φ,hf,hx⟩ := cubic.lift g (fun i => if i = j then y j else y j * y i) (by
      intro i _; split
      · exact hy j trivial
      · exact (hy j trivial).mul (hy i trivial))
    have hj : φ (x K j) = y j := (hx j).trans (ite_eq_left rfl)
    refine ⟨φ,hf,?_⟩
    intro i; rw [chartCoords]; split
    · subst i; exact hj
    · apply (hy j trivial).mul_left_cancel
      exact (congrArg (· * _) hj.symm).trans (by rw [← map_mul, x_ratio, hx, ite_eq_right ‹_›])
  ext φ ψ hf hx := by
    have hj : φ (x K j) = ψ (x K j) := by simpa [chartCoords] using hx j
    refine cubic.ext _ _ hf ?_
    intro i
    by_cases hi : i = j
    · subst i; exact hj
    rw [← x_ratio j i, map_mul, map_mul, hj]
    exact congrArg (_ * ·) (by simpa [chartCoords, hi] using hx i)

structure Panel (f : K →+* A) (J : Set ι) (j : ι) (v r : ι → A)
    (ρ : A →+* Laurent K ι) : Prop where
  hj : j ∈ J
  eq (i : ι) : v j * r i = v i
  rj : r j = 1
  cubic : Cubic f (chartCoords j v r) (J \ {j})
  comm (a) : ρ (f a) = τ a
  val (i) : ρ (v i) = x K i

namespace Panel

variable {j : ι} (h : Panel f J j v r ρ)
include h

lemma val_coords (i : ι) : ρ (chartCoords j v r i) = chartCoords j (x K) (ratio K j) i := by
  rw [chartCoords, chartCoords]; split
  · exact h.val _
  · exact read_ratio _ _ _ _ _ (h.val j) (h.val i) (h.eq i)

lemma reads : Reads f ρ J := by
  refine reads_of_frame h.cubic ?_ ?_ h.comm h.val ?_
  · intro i
    rw [h.val_coords, chartCoords]; split
    · exact x_mem j J
    · exact ratio_mem h.hj i
  · rintro i ⟨hi,hij⟩
    rw [isUnit_iff_exists_inv]
    refine ⟨⟨_, ratio_mem hi j⟩,Subtype.ext ?_⟩
    change ρ _ * χ K _ = 1
    rw [h.val_coords, chartCoords, ite_eq_right (show i ≠ j from hij), ratio, ← χ_add]
    simp [χ_zero]
  · intro k hk i
    have u : IsUnit (r k) := by
      by_cases eq : k = j
      · rw [eq, h.rj]; exact isUnit_one
      · simpa [chartCoords, eq] using h.cubic.unit k ⟨hk,eq⟩
    rw [← h.eq i, ← h.eq k]
    exact mul_dvd_mul_left _ (u.dvd)

lemma inject : Function.Injective (map ρ h.reads.allows) :=
  reads_inj h.cubic (cubic_chart j) h.reads h.val_coords

omit [Fintype ι] in
lemma regular : ∃ V : VectorField f, V.v (v j) = 1 := by
  obtain ⟨V,hj,_⟩ := h.cubic.coords.dual j
  exact ⟨V, by simpa [chartCoords] using hj⟩

end Panel
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Laurent
