module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Coordinate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.GroupBasic

/-!
# Coordinate ring lemmas

Generation by entries and inverse entries; evaluating at the Satake parameter
on the fiber.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Coordinate

variable {n : ℕ} {E : Type} (O : Coordinate n E)
variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

lemma eval_entry (y : D n E R) (σ : E) (i j : Fin n) :
    O.eval y ((O.x σ).val i j) = (y σ).val i j :=
  congrArg (fun z : D n E R => (z σ).val i j) (O.eval_x y)

lemma eval_inv_entry (y : D n E R) (σ : E) (i j : Fin n) :
    O.eval y (((O.x σ)⁻¹).val i j) = ((y σ)⁻¹).val i j :=
  congrArg (fun z : D n E R => ((z σ)⁻¹).val i j) (O.eval_x y)

lemma ext {f g : O →ₐ[ℂ] R} (h : mapD f.toRingHom O.x = mapD g.toRingHom O.x) :
    f = g := by rw [← O.unique f, h, O.unique]

lemma comp_eval (f : R →ₐ[ℂ] S) (y : D n E R) :
    f.comp (O.eval y) = O.eval (mapD f.toRingHom y) := by
  apply O.ext
  rw [O.eval_x]
  exact congrArg (fun z => mapD f.toRingHom z) (O.eval_x y)


lemma map_eval (f : R →ₐ[ℂ] S) (y : D n E R) (a : O) :
    f (O.eval y a) = O.eval (mapD f.toRingHom y) a :=
  DFunLike.congr_fun (O.comp_eval f y) a

lemma eval_self (a : O) : O.eval O.x a = a := by
  have hm : mapD (AlgHom.id ℂ O).toRingHom O.x = O.x := rfl
  have h := O.unique (AlgHom.id ℂ O)
  rw [hm] at h
  exact DFunLike.congr_fun h a

omit [Algebra ℂ S] [Algebra ℂ R] in
lemma exists_preimage_mapD {f : R →+* S} (hf : Function.Injective f)
    (y : D n E S)
    (hp : ∀ σ i j, (y σ).val i j ∈ Set.range f)
    (hm : ∀ σ i j, ((y σ)⁻¹).val i j ∈ Set.range f) :
    ∃ x, mapD f x = y := by
  simp only [Set.mem_range] at hp hm
  choose a ha using hp
  choose b hb using hm
  have hinj : Function.Injective (f.mapMatrix (m := Fin n)) := by
    intro u v e
    ext i j
    exact hf (congrArg (fun z : Sq n S => z i j) e)
  have ha' (σ) : f.mapMatrix (Matrix.of (a σ)) = (y σ).val :=
    Matrix.ext (ha σ)
  have hb' (σ) : f.mapMatrix (Matrix.of (b σ)) = ((y σ)⁻¹).val :=
    Matrix.ext (hb σ)
  refine ⟨fun σ => ⟨Matrix.of (a σ), Matrix.of (b σ),
    hinj (by rw [map_mul, map_one, ha', hb', Units.mul_inv]),
    hinj (by rw [map_mul, map_one, hb', ha', Units.inv_mul])⟩, ?_⟩
  funext σ
  exact Units.ext (ha' σ)

lemma eval_mem (B : Subalgebra ℂ R) (y : D n E R)
    (hp : ∀ σ i j, (y σ).val i j ∈ B)
    (hm : ∀ σ i j, ((y σ)⁻¹).val i j ∈ B)
    (a : O) :
    O.eval y a ∈ B := by
  obtain ⟨x, hx⟩ := exists_preimage_mapD (f := B.val.toRingHom) Subtype.val_injective y
    (fun σ i j => ⟨⟨_, hp σ i j⟩, rfl⟩) (fun σ i j => ⟨⟨_, hm σ i j⟩, rfl⟩)
  rw [← hx, ← O.map_eval]
  exact (O.eval x a).property

lemma generated (B : Subalgebra ℂ O)
    (hp : ∀ σ i j, (O.x σ).val i j ∈ B)
    (hm : ∀ σ i j, ((O.x σ)⁻¹).val i j ∈ B)
    (a : O) : a ∈ B := by
  rw [← O.eval_self a]
  exact O.eval_mem B O.x hp hm a

variable (θ : Equiv.Perm E) (s : D n E ℂ)

/-- Invariant regular functions as a subalgebra. -/
def invariants : Subalgebra ℂ O where
  carrier := {a | O.Invariant θ a}
  zero_mem' _ _ := by rw [map_zero, map_zero]
  one_mem' _ _ := by rw [map_one, map_one]
  add_mem' ha hb g y := by rw [map_add, map_add, ha g y, hb g y]
  mul_mem' ha hb g y := by rw [map_mul, map_mul, ha g y, hb g y]
  algebraMap_mem' _ _ _ := by rw [AlgHom.commutes, AlgHom.commutes]

lemma specialize_eq {a : O} (ha : O.Invariant θ a) :
    O.specialize θ s a = algebraMap ℂ _ (O.eval s a) := by
  rw [← AlgHom.commutes (O.specialize θ s), ← sub_eq_zero, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (show _ ∈ (fun a => a - algebraMap ℂ O (O.eval s a)) '' _ from
      ⟨a, ha, rfl⟩))

/-- Value at the chosen point on the fiber. -/
def value : O.Fiber θ s →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ (O.ideal θ s) (O.eval s) (by
    change O.ideal θ s ≤ RingHom.ker (O.eval s)
    rw [ideal, Ideal.span_le]
    rintro _ ⟨a, _, rfl⟩
    change O.eval s _ = 0
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self])

lemma value_specialize (a : O) : O.value θ s (O.specialize θ s a) = O.eval s a := rfl

lemma value_point : mapD (O.value θ s).toRingHom (O.point θ s) = s := by
  have h : (O.value θ s).comp (O.specialize θ s) = O.eval s :=
    DFunLike.ext _ _ (O.value_specialize θ s)
  rw [point, ← mapD_comp]
  change mapD ((O.value θ s).comp (O.specialize θ s)).toRingHom O.x = s
  rw [h, O.eval_x]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Coordinate
