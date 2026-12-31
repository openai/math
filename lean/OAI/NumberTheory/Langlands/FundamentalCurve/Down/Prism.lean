module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Ward

/-! Transport of Ward labels under row embeddings. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open Gram Var

variable {I J K : Type} (e : I ↪ J)

theorem pad_induct (p : J → Prop) (h : ∀ i, p (e i)) (g : ∀ j, j ∉ Set.range e → p j) :
    ∀ j, p j := by
  intro j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hj
    exact h i
  exact g j hj

theorem pad_id {A : Type} [Zero A] (x : I → A) :
    pad (.refl _) x = x :=
  funext fun _ => pad_apply (.refl _) x _

theorem pad_pad {A : Type} [Zero A] (f : J ↪ K) (x : I → A) :
    pad f (pad e x) = pad (e.trans f) x := by
  apply funext
  apply pad_induct f
  · refine pad_induct e _ (fun i => ?_) (fun j hj => ?_)
    · rw [pad_apply,pad_apply]
      exact (pad_apply (e.trans f) x i).symm
    · rw [pad_apply,pad_zero _ _ _ hj, pad_zero]
      rintro ⟨i,hi⟩
      exact hj ⟨i,f.injective hi⟩
  · intro k hk
    rw [pad_zero _ _ _ hk, pad_zero]
    rintro ⟨i,rfl⟩
    exact hk ⟨e i,rfl⟩

variable {M : ModeAlg} {Λ : Type}

def padLin {A : Type} [AddCommGroup A] [Module ℝ A] :
    (I → A) →ₗ[ℝ] J → A where
  toFun := pad e
  map_add' x y := by
    apply funext
    apply pad_induct e
    · simp [pad_apply]
    · intro j hj
      simp [pad_zero _ _ _ hj]
  map_smul' r x := by
    apply funext
    apply pad_induct e
    · simp [pad_apply]
    · intro j hj
      simp [pad_zero _ _ _ hj]

theorem force_pad (k : I → Knob M) :
    Knob.force ∘ pad e k = pad e (Knob.force ∘ k) := by
  apply funext
  apply pad_induct e
  · simp [pad_apply]
  · intro j hj
    simp [pad_zero _ _ _ hj]

variable [Fintype I] [Fintype J]

theorem value_pad (x : I → ℤ) (H : Matrix J J ℝ) :
    value H (pad e x) = value (H.submatrix e e) x := by
  simp only [value, dotProduct, Matrix.mulVec]
  symm
  refine Fintype.sum_of_injective e e.injective _ _ (fun j hj => ?_) (fun i => ?_)
  · simp [pad_zero _ _ _ hj]
  rw [pad_apply]
  congr 1
  exact Fintype.sum_of_injective e e.injective _ _
    (fun j hj => by simp [pad_zero _ _ _ hj])
    (fun i => by rw [pad_apply]; rfl)

theorem Readable.pad_right {r : Readings M J} (h : Readable r) :
    Readable (fun k x => r (pad e k) (pad e x)) where
  quadratic x := by
    obtain ⟨Q,hQ⟩ := h.quadratic (pad e x)
    exact ⟨Q.comp (padLin e), fun k => by rw [hQ,force_pad]; rfl⟩
  model k := by
    obtain ⟨H,h₁,h₂,h₃⟩ := h.model (pad e k)
    exact ⟨_, h₁.submatrix e, (Nat.cast_le.mpr (H.rank_submatrix_le _ _)).trans h₂,
      fun x => (h₃ _).trans (value_pad ..)⟩
  vanish k x hx := by
    apply h.vanish
    apply pad_induct e
    · simpa [pad_apply]
    · intro j hj
      exact .inl (pad_zero _ _ _ hj)
  turn k l x u hl := by
    apply h.turn _ _ _ u
    apply pad_induct e
    · simpa [pad_apply]
    · intro j hj
      simp [pad_zero _ _ _ hj]

namespace Ward

def pull (w : Ward M Λ J) : Ward M Λ I :=
  ((w.1.1 ∘ e, w.1.2 ∘ e),
    ⟨fun k x => w.read (pad e k) (pad e x),w.2.property.pad_right e⟩)

@[fun_prop] theorem meas_pull [MeasurableSpace Λ] :
    Measurable (pull (M := M) (Λ := Λ) e) := by
  unfold pull
  refine Measurable.prodMk (Measurable.prodMk ?_ ?_) (Measurable.subtype_mk ?_)
  · simp only [measurable_pi_iff,Function.comp_apply]
    intro i
    fun_prop
  · apply measurable_pi_iff.mpr
    intro i
    exact (measurable_pi_apply (e i)).comp (measurable_snd.comp measurable_fst)
  · exact measurable_pi_iff.mpr (fun _ => measurable_pi_iff.mpr fun _ => meas ..)

theorem read_pull (w : Ward M Λ J) (k x) :
    (w.pull e).read k x = w.read (pad e k) (pad e x) := rfl

theorem pull_id (w : Ward M Λ I) : w.pull (.refl _) = w :=
  Prod.ext rfl (Subtype.ext <| funext fun k => funext fun x => by
    change w.read (pad _ k) (pad _ x) = _
    rw [pad_id, pad_id]
    rfl)

theorem pull_pull [Fintype K] (f : J ↪ K) (w : Ward M Λ K) :
    (w.pull f).pull e = w.pull (e.trans f) :=
  Prod.ext rfl (Subtype.ext <| funext fun k => funext fun x => by
    change w.read (pad f (pad e k)) (pad f (pad e x)) = _
    rw [pad_pad, pad_pad]
    rfl)

end Ward
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
