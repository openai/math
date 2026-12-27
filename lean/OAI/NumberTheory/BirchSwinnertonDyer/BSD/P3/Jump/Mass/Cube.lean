module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Length

/-!
## Measuring sublattices of a coefficient box
Coordinate upper and lower bounds for vLength. In particular, length on
a diagonal lattice computes as a sum; application to the whole cube gives
the normalization and finiteness needed to do arithmetic of masses.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump
open BSD.Common.Hodge
open scoped ENNReal


namespace Mass

open MvPolynomial

variable {p : Nat.Primes} {ι : Type} {a : ι → Marker.Ori} {k : ℕ}
  {d : ℝ}

/-- Absolute-depth sublattice of the cube. -/
def floorLat (p : Nat.Primes) (a : ι → Marker.Ori) (k : ℕ) (r : ℝ) : Mlat p ι :=
  cube p a k ⊓ coeffLattice (Cp p) (fun _ => valModule p (Cp p) r)

theorem mem_floorLat {r : ℝ} {f} : f ∈ floorLat p a k r ↔
    f ∈ cube p a k ∧ ∀ j, ↑r ≤ valp p (AddMonoidAlgebra.coeff f j) := Iff.rfl

theorem floorLat_tail (d : ℝ) :
    floorLat p a k (k * d) = tailLat p a d k := rfl

theorem floorLat_anti : Antitone (floorLat p a k) := by
  intro r r' h f hf
  rw [mem_floorLat] at hf ⊢
  exact ⟨hf.1, fun j => (WithTop.coe_le_coe.mpr h).trans (hf.2 j)⟩


theorem floorLat_zero : floorLat p a k 0 = cube p a k := by
  refine le_antisymm inf_le_left ?_
  intro f hf
  rw [mem_cube] at hf
  rw [mem_floorLat, mem_cube]
  exact ⟨hf,fun j => (valp_nonneg p).mpr (hf.2 j)⟩

variable {α : Type}

def diag (p : Nat.Primes) (t : α → ℝ) :
    Submodule (LocalInt (Cp p)) (α → Cp p) :=
  Submodule.pi Set.univ (fun i => valModule p (Cp p) (t i))

theorem mem_diag {t : α → ℝ} {x} :
    x ∈ diag p t ↔ ∀ i, ↑(t i) ≤ valp p (x i) :=
  ⟨fun h i => h i trivial, fun h i _ => h i⟩

theorem mem_diag_max {t : α → ℝ} {s : ℝ} {x} :
    x ∈ diag p (fun i => max (t i) s) ↔
      x ∈ diag p t ∧ ∀ i, ↑s ≤ valp p (x i) := by
  rw [mem_diag,mem_diag]
  simp [forall_and]

theorem diag_max_le (t : α → ℝ) (s : ℝ) :
    diag p (fun i => max (t i) s) ≤ diag p t :=
  fun _ h => (mem_diag_max.mp h).1

section coord
variable [Fintype α]

theorem diag_length (p : Nat.Primes) (t : α → ℝ) (s : ℝ) :
    vLength p (diag p fun i => max (t i) s) (diag p t) =
      ENNReal.ofReal (∑ i, max (s - t i) 0) := by
  unfold diag
  rw [vLength_pi p (fun i => valModule_anti p (le_max_left _ _)),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => le_max_right _ _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [vLength_valModule p (le_max_left _ _), ← max_sub_sub_right, sub_self, max_comm]

variable (t : α → ℝ)
variable (c : MvPolynomial ι (Cp p) →ₗ[Cp p] (α → Cp p))
variable {X : Mlat p ι} {s : ℝ}

theorem length_le
    (hm : ∀ f ∈ X, c f ∈ diag p t)
    (hd : ∀ f ∈ X, (∀ i, ↑s ≤ valp p (c f i)) → f ∈ floorLat p a k s) :
    vLength p (floorLat p a k s ⊓ X) X ≤ ENNReal.ofReal (∑ i, max (s - t i) 0) := by
  rw [← diag_length p]
  refine vLength_le_detect p (c.restrictScalars (LocalInt _)) inf_le_right
    (diag_max_le _ _) hm ?_
  intro f hf h
  exact ⟨hd f hf (mem_diag_max.mp h).2, hf⟩

theorem length_ge
    (hm : ∀ f ∈ X, c f ∈ diag p t)
    (hu : ∀ f ∈ floorLat p a k s ⊓ X, ∀ i, ↑s ≤ valp p (c f i))
    (hl : ∀ x ∈ diag p t, ∃ f ∈ X, c f = x) :
    ENNReal.ofReal (∑ i, max (s - t i) 0) ≤ vLength p (floorLat p a k s ⊓ X) X := by
  rw [← diag_length p]
  refine vLength_le_lift p (c.restrictScalars (LocalInt _)) (diag_max_le _ _) inf_le_right
    (fun f hf => mem_diag_max.mpr ⟨hm _ hf.2, hu _ hf⟩) ?_
  intro x hx
  obtain ⟨f,hf,rfl⟩ := hl x hx
  exact ⟨f,hf,by simp⟩

end coord

/-- Enumerates all monomials in the box. -/
def Indexing (a : ι → Marker.Ori) (k : ℕ) (τ : α → (ι →₀ ℕ)) : Prop :=
  Function.Injective τ ∧ ∀ j, j ∈ Set.range τ ↔
    ∀ i, (j i : ℝ) ≤ (k : ℝ) * (a i).aperture

/-- Read coefficients. -/
def readBox (p : Nat.Primes) (τ : α → (ι →₀ ℕ)) :
    MvPolynomial ι (Cp p) →ₗ[Cp p] (α → Cp p) :=
  LinearMap.pi fun i => lcoeff _ (τ i)

theorem readBox_apply (τ : α → (ι →₀ ℕ)) (f) (i : α) :
    readBox p τ f i = AddMonoidAlgebra.coeff f (τ i) := rfl

def buildBox (τ : α → (ι →₀ ℕ)) [Fintype α] (x : α → Cp p) :
    MvPolynomial ι (Cp p) :=
  ∑ i, monomial (τ i) (x i)

namespace Indexing

variable {τ : α → (ι →₀ ℕ)} (h : Indexing a k τ)

include h

theorem mono (i : α) : (monomial (τ i)) (1 : Cp p) ∈ cube p a k := by
  classical
  rw [mem_cube]
  refine ⟨?_, ?_⟩
  · intro j hj
    rw [mem_support_iff, coeff_monomial] at hj
    split at hj
    · exact (h.2 _).mp ⟨i,by assumption⟩
    · exact absurd rfl hj
  · intro j
    rw [coeff_monomial]
    split <;> simp

theorem coeff_zero {f : MvPolynomial ι (Cp p)} (hf : f ∈ cube p a k)
    {j} (hj : j ∉ Set.range τ) :
    AddMonoidAlgebra.coeff f j = 0 := by
  by_contra hh
  exact hj ((h.2 _).mpr (((mem_cube ..).mp hf).1 _ (mem_support_iff.mpr hh)))

theorem read_floor {f} (hf : f ∈ cube p a k) (r : ℝ) :
    f ∈ floorLat p a k r ↔ ∀ i, ↑r ≤ valp p (readBox p τ f i) := by
  rw [mem_floorLat]
  refine ⟨fun hx i => hx.2 (τ i), fun hx => ⟨hf,fun j => ?_⟩⟩
  by_cases hj : j ∈ Set.range τ
  · obtain ⟨i,rfl⟩ := hj
    exact hx i
  · simp [h.coeff_zero hf hj]

variable [Fintype α]

theorem read_build (x : α → Cp p) : readBox p τ (buildBox τ x) = x := by
  classical
  funext i
  simp_rw [readBox_apply, buildBox, coeff_sum, coeff_monomial, h.1.eq_iff]
  simp

theorem build_mem {x : α → Cp p} (hx : ∀ i, ‖x i‖ ≤ 1) :
    buildBox τ x ∈ cube p a k := by
  unfold buildBox
  apply Submodule.sum_mem
  intro i _
  have := (cube p a k).smul_mem (⟨_,hx i⟩ : LocalInt (Cp p)) (h.mono i)
  change x i • monomial _ _ ∈ _ at this
  rwa [← map_smul, smul_eq_mul, mul_one] at this

theorem build_read {f} (hf : f ∈ cube p a k) :
    buildBox τ (readBox p τ f) = f := by
  have hg := h.build_mem (x := readBox p τ f)
    (fun i => ((mem_cube ..).mp hf).2 (τ i))
  ext j
  by_cases hj : j ∈ Set.range τ
  · obtain ⟨i,rfl⟩ := hj
    exact congrFun (h.read_build (readBox p τ f)) i
  · rw [h.coeff_zero hf hj, h.coeff_zero hg hj]

end Indexing

variable [Fintype ι]

def expIdx {n : ι → ℕ} (e : α ≃ ((i : ι) → Fin (n i + 1))) (j : α) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (e j i).val

theorem expIdx_apply {n : ι → ℕ} (e : α ≃ ((i : ι) → Fin (n i + 1))) (j : α) (i : ι) :
    expIdx e j i = e j i := rfl

theorem indexing_expIdx {n : ι → ℕ} (e : α ≃ ((i : ι) → Fin (n i + 1)))
    (hn : ∀ i, n i = ⌊(k : ℝ) * (a i).aperture⌋₊) :
    Indexing a k (expIdx e) := by
  constructor
  · intro j l he
    apply e.injective
    funext i
    exact Fin.ext (congrArg (fun f : ι →₀ ℕ => f i) he)
  intro j
  have xi i : (j i : ℝ) ≤ k * (a i).aperture ↔ j i < n i + 1 := by
    rw [hn, Nat.lt_succ_iff, Nat.le_floor_iff
      (mul_nonneg (Nat.cast_nonneg k) (a i).aperture_pos.le)]
  simp_rw [xi]
  constructor
  · rintro ⟨l,rfl⟩ i
    exact (e l i).isLt
  · intro hj
    refine ⟨e.symm fun i => ⟨j i,hj i⟩, ?_⟩
    ext i; simp [expIdx_apply]

theorem exists_indexing (a : ι → Marker.Ori) (k : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (τ : I → (ι →₀ ℕ)),
      Indexing a k τ ∧ Fintype.card I = boxCount a k := by
  classical
  let I := (i : ι) → Fin (⌊(k : ℝ) * (a i).aperture⌋₊ + 1)
  refine ⟨I,inferInstance,_, indexing_expIdx (Equiv.refl I) (fun _ => rfl), ?_⟩
  simp [I, Fintype.card_pi, boxCount]

theorem floor_length (p : Nat.Primes) (a : ι → Marker.Ori) (k : ℕ) (s : ℝ) :
    vLength p (floorLat p a k s) (cube p a k) =
      ENNReal.ofReal ((boxCount a k : ℝ) * max s 0) := by
  obtain ⟨I,_,τ,h,card⟩ := exists_indexing a k
  let t : I → ℝ := fun _ => 0
  have hm : ∀ f ∈ cube p a k, readBox p τ f ∈ diag p t :=
    fun f hf => mem_diag.mpr fun i => (valp_nonneg p).mpr (((mem_cube ..).mp hf).2 (τ i))
  rw [show (boxCount a k : ℝ) * max s 0 = ∑ i, max (s - t i) 0 by simp [t,card],
      ← inf_of_le_left (show floorLat p a k s ≤ cube p a k from inf_le_left)]
  apply le_antisymm
  · exact length_le t _ hm (fun f hf => (h.read_floor hf _).mpr)
  · refine length_ge t _ hm
      (fun f hf => (h.read_floor hf.2 _).mp hf.1) ?_
    exact fun x hx => ⟨_, h.build_mem (fun i => (valp_nonneg p).mp (mem_diag.mp hx i)),
      h.read_build x⟩

theorem val_floor_map
    (φ : MvPolynomial ι (Cp p) →ₗ[Cp p] Cp p)
    (hφ : ∀ f ∈ cube p a k, ‖φ f‖ ≤ 1)
    {s : ℝ} {f} (hf : f ∈ floorLat p a k s) :
    ↑s ≤ valp p (φ f) := by
  obtain ⟨I,_,τ,h,_⟩ := exists_indexing a k
  obtain ⟨hf,hf'⟩ := mem_floorLat.mp hf
  rw [← h.build_read hf, buildBox, map_sum]
  change _ ∈ valModule p (Cp p) s
  apply Submodule.sum_mem
  intro i _
  rw [readBox_apply]
  have hw := h.mono (p := p) i
  let c := AddMonoidAlgebra.coeff f (τ i)
  change ↑s ≤ valp p (φ (monomial _ c))
  rw [show c = c • (1 : Cp p) by simp, map_smul, map_smul, smul_eq_mul,
    AddValuation.map_mul]
  exact le_add_of_le_of_nonneg (hf' _) ((valp_nonneg p).mpr (hφ _ hw))

/-- Length of the image in a depth quotient. -/
def value (a : ι → Marker.Ori) (k : ℕ) (s : ℝ) (X : Mlat p ι) : ℝ :=
  (vLength p (floorLat p a k s) (floorLat p a k s ⊔ X)).toReal

variable {X Y : Mlat p ι}

omit [Fintype ι] in
theorem value_inf (s : ℝ) :
    value a k s X = (vLength p (floorLat p a k s ⊓ X) X).toReal := by
  rw [vLength_exchange]; rfl

theorem vLength_finite {A B} {s : ℝ} (hA : floorLat p a k s ≤ A)
    (he : A ≤ B) (hB : B ≤ cube p a k) :
    vLength p A B ≠ ⊤ := by
  apply ne_top_of_le_ne_top _ (vLength_mono p hA he hB)
  rw [floor_length]
  exact ENNReal.ofReal_ne_top

theorem vLength_finite_sup (s : ℝ) (hX : X ≤ cube p a k) :
    vLength p (floorLat p a k s) (floorLat p a k s ⊔ X) ≠ ⊤ :=
  vLength_finite (s := s) le_rfl le_sup_left (sup_le inf_le_left hX)

theorem vLength_finite_inf (s : ℝ) (hX : X ≤ cube p a k) :
    vLength p (floorLat p a k s ⊓ X) X ≠ ⊤ := by
  rw [vLength_exchange]
  exact vLength_finite_sup s hX

theorem value_mono (s : ℝ) (h : X ≤ Y) (hY : Y ≤ cube p a k) :
    value a k s X ≤ value a k s Y :=
  ENNReal.toReal_mono (vLength_finite_sup s hY)
    (vLength_mono p le_rfl le_sup_left (sup_le_sup le_rfl h))

theorem value_cube (s : ℝ) :
    value a k s (cube p a k) = (boxCount a k : ℝ) * max s 0 := by
  have h : floorLat p a k s ≤ cube p a k := inf_le_left
  rw [value, sup_of_le_right h, floor_length, ENNReal.toReal_ofReal (by positivity)]

theorem value_submodular (s : ℝ) (hX : X ≤ cube p a k) (hY : Y ≤ cube p a k) :
    value a k s (X ⊔ Y) + value a k s (X ⊓ Y) ≤
    value a k s X + value a k s Y := by
  unfold value
  rw [← ENNReal.toReal_add (vLength_finite_sup s (sup_le hX hY))
      (vLength_finite_sup s (inf_le_left.trans hX)),
    ← ENNReal.toReal_add (vLength_finite_sup s hX) (vLength_finite_sup s hY)]
  apply ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨vLength_finite_sup s hX,vLength_finite_sup s hY⟩)
  let F := floorLat p a k s
  rw [vLength_modular p (le_sup_left : F ≤ F ⊔ X) (le_sup_left : F ≤ F ⊔ Y),
    show F ⊔ X ⊔ (F ⊔ Y) = F ⊔ (X ⊔ Y) by rw [sup_assoc, ← sup_left_comm F X, ← sup_assoc, sup_idem]]
  exact add_le_add le_rfl (vLength_mono p le_rfl le_sup_left
    (le_inf (sup_le_sup le_rfl inf_le_left) (sup_le_sup le_rfl inf_le_right)))

theorem value_lip {s t : ℝ} (h : s ≤ t) (hX : X ≤ cube p a k) :
    value a k t X ≤ value a k s X + boxCount a k * (t - s) := by
  let S := floorLat p a k s
  let T := floorLat p a k t
  have le : T ≤ S := floorLat_anti h
  have hs : S ≤ cube p a k := inf_le_left
  have len (Y : Mlat p ι) (hY : Y ≤ cube p a k) :
      value a k t (S ⊔ Y) = value a k s Y + (vLength p T S).toReal := by
    change (vLength p T (T ⊔ (S ⊔ Y))).toReal = _
    rw [← sup_assoc, sup_of_le_right le,
      ← vLength_add p le le_sup_left,
      ENNReal.toReal_add (vLength_finite (s := t) le_rfl le hs) (vLength_finite_sup s hY),
      add_comm]
    rfl
  have eq := len _ le_rfl
  rw [sup_of_le_right hs, value_cube, value_cube] at eq
  refine (value_mono t le_sup_right (sup_le hs hX)).trans ?_
  rw [len _ hX]
  refine add_le_add le_rfl ?_
  have hi : max t 0 ≤ max s 0 + (t-s) :=
    max_le (by linarith [le_max_left s (0:ℝ)])
      (add_nonneg (le_max_right _ _) (sub_nonneg.mpr h))
  have hmul := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (boxCount a k))
  rw [eq, mul_add] at hmul
  exact (add_le_add_iff_left _).mp hmul

theorem value_shrink (s : ℝ) (hX : X ≤ cube p a k) (hY : Y ≤ cube p a k)
    {e : ℝ} (he : 0 ≤ e) {r : Cp p} (hr : valp p r ≤ ↑e)
    (h : ∀ f ∈ X, r • f ∈ Y) :
    value a k s X ≤ value a k s Y + boxCount a k * e := by
  suffices val : value a k s X ≤ value a k (s+e) Y by
    exact val.trans (by simpa using value_lip (show s ≤ s + e from le_add_of_nonneg_right he) hY)
  rw [value_inf, value_inf]
  apply ENNReal.toReal_mono (vLength_finite_inf _ hY)
  refine vLength_le_detect p
    ((r • LinearMap.id : (MvPolynomial ι (Cp p) →ₗ[Cp p] MvPolynomial ι (Cp p))).restrictScalars _)
    inf_le_right inf_le_right (by simpa) ?_
  intro f hf hd
  have hd' : r • f ∈ floorLat p a k (s+e) := hd.1
  refine ⟨mem_floorLat.mpr ⟨hX hf, fun j => ?_⟩, hf⟩
  have hx := (mem_floorLat.mp hd').2 j
  rw [coeff_smul, smul_eq_mul, AddValuation.map_mul] at hx
  by_contra! lt
  apply hx.not_gt
  rw [add_comm s, WithTop.coe_add]
  exact (add_le_add hr le_rfl).trans_lt
    (WithTop.add_lt_add_left (WithTop.coe_ne_top) lt)

theorem mass_value (X : Mlat p ι) :
    mass a d k X =
      value a k (k*d) (cube p a k ⊓ X) / (k * boxCount a k : ℝ) := rfl

/-- Mass formula for a lattice which is diagonal in integral coordinates. -/
theorem mass_diag [Fintype α]
    (t : α → ℝ) (c : MvPolynomial ι (Cp p) →ₗ[Cp p] (α → Cp p))
    (hd : ∀ f ∈ cube p a k, ∀ s : ℝ,
      (∀ i, ↑s ≤ valp p (c f i)) ↔ f ∈ floorLat p a k s)
    (hm : ∀ f ∈ cube p a k ⊓ X, c f ∈ diag p t)
    (hl : ∀ x ∈ diag p t, ∃ f ∈ cube p a k ⊓ X, c f = x) :
    mass a d k X =
      (∑ i, max ((k : ℝ) * d - t i) 0) / ((k : ℝ) * boxCount a k) := by
  rw [mass_value,value_inf, le_antisymm
    (length_le t c hm (fun f hf => (hd f hf.1 _).mp))
    (length_ge t c hm (fun f hf => (hd f hf.2.1 _).mpr hf.1) hl),
    ENNReal.toReal_ofReal (by positivity)]

end Mass
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump
