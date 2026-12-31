module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Award
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Formula

/-!
# Common lifting directions for bilateral plateau comparison

All `arcDial` with the same paint admit the same Kronecker lifts
after identifying panels with clock names. Applies in particular
at any fixed lag-zero `plainLag`, whose schedule after forgetting
labels is constant even as the donor varies.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Config

open LatticeModifications Wall Supply

variable {F : Type} [Field F] [NumberField F] (g : Config F)
  {p : Nat.Primes} (l : g.setup.Scope p)

/-- Ray names for salary panels. -/
abbrev hour : (g.arcForm l).Panel ≃ g.clock.Panel :=
  ((g.arcRise l).solo (fun _ _ => FieldSetup.Coil.beta p)).ray
    ((g.arcRise l).solo_sound _)

variable {c : Face}

def Spokes (t : g.ArcPaint c) (x : g.clock.Panel → c → ℝ) : Prop :=
  ∀ i, g.clock.span (g.clock.bleed (t (x i))) = Regalia.kronecker i

private lemma kron {ι κ : Type} (e : ι ≃ κ) (i j) :
    Regalia.kronecker (e i) (e j) = Regalia.kronecker i j := by
  classical
  simp only [Regalia.kronecker, EmbeddingLike.apply_eq_iff_eq]

lemma spokes_iff {t : g.ArcPaint c} {x : g.clock.Panel → c → ℝ} :
    g.Spokes t x ↔ (g.arcDial l c t).Lifts (x ∘ g.hour l) := by
  unfold Spokes Dial.Lifts
  rw [← (g.hour l).forall_congr_right]
  refine forall_congr' fun i => ?_
  rw [funext_iff, ← (g.hour l).forall_congr_right]
  conv_rhs => rw [funext_iff]
  refine forall_congr' fun j => ?_
  rw [kron, arcDial, FieldSetup.Scope.Quake.dial_width]
  rfl

lemma spokes_of_basis {t : g.ArcPaint c} {M : ℝ} (h : (g.arcDial l c t).Basis M) :
    ∃ x, g.Spokes t x := by
  choose u hu using
    fun i => h.surjective (Regalia.kronecker i)
  refine ⟨u ∘ (g.hour l).symm, (g.spokes_iff l).mpr fun i => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, Equiv.symm_apply_apply]
  exact hu i

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Config
