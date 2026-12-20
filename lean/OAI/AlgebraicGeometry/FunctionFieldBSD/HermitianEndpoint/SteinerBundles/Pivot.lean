module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.SteinerBundles.Block

/-!
# Splitting on pivot charts

When each entry of the three-by-one base presentation is invertible
on its respective chart, we have split frames. Frames use the appropriate
pivot on that chart; to obtain strict equations on raws, off the chart
we pick an arbitrary working pivot.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Matrix

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Steiner

variable {X : Scheme.{0}}

variable {L : X.Line} {h : Matrix (Fin 3) Unit X.Raw}

private lemma pivot (U : X.Opens) (i : Fin 3)
    (reg : RMat L U h)
    (cover : ∀ x : X, ∃ j, IsUnit (h j () x))
    (hi : ∀ x ∈ U, IsUnit (h i () x)) :
    ∃ s : Matrix (Fin 3) (Fin 2) X.Raw, ∃ t : Matrix Unit (Fin 3) X.Raw,
      RMat 1 U s ∧ RMat L⁻¹ U t ∧ t * h = 1 ∧ t * s = 0 ∧ sᵀ * s = 1 := by
  classical
  have choosePivot (x : X) : ∃ j, IsUnit (h j () x) ∧ (x ∈ U → j = i) := by
    by_cases hx : x ∈ U
    · exact ⟨i, hi x hx, fun _ ↦ rfl⟩
    · obtain ⟨j, hj⟩ := cover x
      exact ⟨j, hj, fun h ↦ False.elim (hx h)⟩
  choose k hk e using choosePivot
  let u : X.Rawˣ := (Pi.isUnit_iff (x := fun x ↦ h (k x) () x)).mpr hk |>.unit
  have ru : L.RegOn U (u : X.Raw) :=
    (reg i ()).congr U.isOpen fun x hx ↦
      show h i () x = h (k x) () x from by rw [e x hx]
  refine ⟨of fun a b x ↦ if a = Fin.succAbove (k x) b then 1 else 0,
    of fun _ a x ↦ if a = k x then (u⁻¹ : X.Rawˣ).val x else 0,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    by_cases he : a = Fin.succAbove i b
    · exact (LineBundle.regOn_one _ _).congr U.isOpen fun x hx ↦ by simp [e x hx, he]
    · exact (LineBundle.regOn_zero _ _).congr U.isOpen fun x hx ↦ by simp [e x hx, he]
  · intro _ a
    by_cases he : a = i
    · exact ru.inv.congr U.isOpen fun x hx ↦ by simp [e x hx, he]
    · exact (LineBundle.regOn_zero _ _).congr U.isOpen fun x hx ↦ by simp [e x hx, he]
  · ext ⟨⟩ ⟨⟩ x
    simp [mul_apply, Finset.sum_apply, ite_mul]
    exact congrFun u.inv_val x
  · ext ⟨⟩ b x
    simp [mul_apply, Finset.sum_apply]
  · ext a b x
    simp [mul_apply, one_apply, Finset.sum_apply,
      Fin.succAbove_right_injective.eq_iff]
    simp only [eq_comm (a := b)]
    split <;> rfl

lemma base_split (U : Fin 3 → X.Opens)
    (reg : RMat L ⊤ h)
    (cover : ∀ x : X, ∃ i, x ∈ U i)
    (pivot_unit : ∀ i x, x ∈ U i → IsUnit (h i () x)) :
    Nonempty (Split U L h (Fin 2)) := by
  choose s t rs rt th ts ss using fun i ↦ pivot (U i) i (reg.mono le_top)
    (by intro x; obtain ⟨j, hj⟩ := cover x; exact ⟨j, pivot_unit j x hj⟩) (pivot_unit i)
  let p i := (s i)ᵀ * (1 - h * t i)
  have ph (i) : p i * h = 0 := by simp [p, Matrix.mul_assoc, Matrix.sub_mul, th]
  have ps (i) : p i * s i = 1 := by simp [p, Matrix.mul_assoc, Matrix.sub_mul, ts, ss]
  refine ⟨⟨p, s, t, ?_, rs, rt, ph, th, ps, ?_⟩⟩
  · intro i
    have rst : RMat 1 (U i) (s i)ᵀ := fun _ _ ↦ rs _ _ _
    exact rst.lmul (RMat.one.sub (by simpa using (reg.mono le_top).mul (rt i)))
  · intro i
    have he : fromRows (t i) (p i) * fromCols h (s i) = 1 := by
      rw [fromRows_mul_fromCols, th, ts, ph, ps, fromBlocks_one]
    have he' := (mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (by simp))).mp he
    rw [fromCols_mul_fromRows] at he'
    exact eq_sub_of_add_eq' he'

/-- A family of Steiner cocycles. The same fixed minor block
works in all ranks. -/
def Family (U : Fin 3 → X.Opens) : Prop :=
  ∃ a : Fin 3 → Matrix (Fin 2) (Fin 2) X.Raw, Cocycle U a ∧
    ∀ r : ℕ, [NeZero r] → ∃ g : Fin 3 → Matrix (Out r) (Out r) X.Raw,
      Cocycle U g ∧ TrVanish U g ∧ ∀ i, Upper (a i) (g i)

lemma family_of_separate (U : Fin 3 → X.Opens)
    (cover : ∀ z : X, ∃ i, z ∈ U i)
    {x : Six → X.Raw} (hx : ∀ e, L.Reg (x e))
    (hp : ∀ i z, z ∈ U i → IsUnit (x (.inl (some i)) z))
    (hv : OneVanish U L) (hs : Separate U x) :
    Family U := by
  have rb : RMat L ⊤ (base x) := fun _ _ _ _ ↦ hx _ _
  obtain ⟨S⟩ := base_split U rb cover hp
  refine ⟨S.g, S.cocycle, fun r _ ↦ ?_⟩
  obtain ⟨G, hG⟩ := enlarge x hx S r
  exact ⟨G.g, G.cocycle, G.trVanish hx hv hs, hG⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Steiner
