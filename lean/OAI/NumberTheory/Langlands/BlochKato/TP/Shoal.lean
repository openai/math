module

public import OAI.NumberTheory.Langlands.BlochKato.TP.TriTransfer
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Coast

/-!
# Coasts of sound shapes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Point

variable {M : Type} [AddCommGroup M] {E : Point} [Module E.R M]

abbrev Shore (E : Point) [Module E.R M] (X : ℝ → Submodule E.R M) : Prop :=
  E.Coast (fun i => (X i).toAddSubgroup)

theorem Shore.split {X Y : ℝ → Submodule E.R M} (h : E.Shore X) (k : E.Shore Y)
    {i j t : ℝ} (ht : i+j ≤ t) :
    tri X Y t ≤ X i ⊔ Y j := by
  change (tri X Y t).toAddSubgroup ≤ (X i ⊔ Y j).toAddSubgroup
  rw [tri_toAddSubgroup, Submodule.sup_toAddSubgroup]
  exact Coast.split h k ht

end Point

namespace Shape

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable {S : Type} [AddCommGroup S] [Lattice S] [Module ℝ S]
variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U] [IsOrderedAddMonoid S] [PosSMulMono ℝ S]
variable {B : Budget R U} {E : Point} [Module E.R R]
variable [B.toSpectrum.Resonates E] [B.FiniteLength E]

/-- A test path in depth space. -/
structure Track (f : ℝ → S) : Prop where
  mono : Monotone f
  slope : ∃ d : S, 0 ≤ d ∧ ∀ (i ε : ℝ), 0 < ε → f i - ε • d ≤ f (i - ε)

theorem Track.id : Track (fun i => i) :=
  ⟨monotone_id,1,zero_le_one,fun _ _ _ => by rw [smul_eq_mul,mul_one]⟩

omit [IsOrderedAddMonoid S] [PosSMulMono ℝ S] in
theorem Track.last (b : S) : Track (fun i => (b,i)) where
  mono _ _ h := ⟨le_rfl,h⟩
  slope := by
    refine ⟨(0,1),⟨le_rfl,zero_le_one⟩,fun i ε _ => ⟨?_,?_⟩⟩
    · change b - ε • 0 ≤ b; rw [smul_zero, sub_zero]
    · change i - ε * 1 ≤ i - ε; rw [mul_one]

namespace Sound

variable {X : Shape B S} (h : X.Sound E)
include h

theorem coast_const {f : ℝ → S} (hf : Track f) (I : Band) (C : ℝ → U) :
    E.Coast (fun i => X.family I C (fun _ => f i)) where
  stone := B.stone E
  compact _ := h.compact_family ..
  anti _ _ hij := h.family_mono le_rfl (fun _ _ => le_rfl) (fun _ _ => hf.mono hij)
  close hm := by
    obtain ⟨d,hd,hl⟩ := hf.slope
    refine h.family_closed (le_refl 0) hd fun ε he =>
      h.family_mono le_rfl (fun _ _ => by rw [smul_zero, add_zero])
        (fun _ _ => hl _ _ he) (hm ε he)

theorem coast_level {f : ℝ → S} (hf : Track f) (I : Band) (p : U) :
    E.Coast (fun i => X.level I p (f i)) := by
  simpa only [h.family_const] using h.coast_const hf I (fun _ => p)
variable {f : ℝ → S}

theorem coast_cone (hf : Track f) (I : Band) (a : U) :
    E.Coast (fun i => X.cone I a (f i)) where
  stone := B.stone E
  compact _ := h.compact_family ..
  anti _ _ hij := h.cone_mono le_rfl le_rfl (hf.mono hij)
  close hm := by
    obtain ⟨d,hd,hl⟩ := hf.slope
    refine h.cone_closed (le_refl 0) hd fun ε he => ?_
    rw [smul_zero, add_zero]
    exact h.cone_mono le_rfl le_rfl (hl _ _ he) (hm ε he)

variable (G : Type) [AddCommGroup G] [Finite G]

theorem coast_pulse (hf : Track f) (a : U) :
    E.Coast (fun i => X.pulse G a (f i)) where
  stone := B.stone_pulse E G
  compact _ := h.pulse_compact ..
  anti _ _ hij := h.pulse_mono le_rfl (hf.mono hij)
  close hm := by
    obtain ⟨d,hd,hl⟩ := hf.slope
    refine h.pulse_closed (le_refl 0) hd fun ε he => ?_
    rw [smul_zero, add_zero]
    exact h.pulse_mono le_rfl (hl _ _ he) (hm ε he)

theorem shore_slot (hf : Track f) (a : U) :
    E.Shore (fun i => X.slot E G a (f i)) := by
  simp only [Point.Shore, h.slot_add]
  exact h.coast_pulse G hf a

end Sound
end Shape
end OAI.NumberTheory.Langlands.BlochKato.TP
