module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesLevel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# Unramified levels

We work with the chosen prolongation of each place; of course the property is independent
of such choices since levels are Galois over ℚ.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level

open NumberField

/-- A level is unramified at a prime if inertia has trivial image on it. -/
def Unram (F : Level) (p : Nat.Primes) : Prop := (ratPlace p).inertia ≤ F.res.ker

/-- Logarithm of the root discriminant of a level. -/
def logRootDisc (F : Level) : ℝ :=
  Real.log |(discr F : ℝ)| / Module.finrank ℚ F

lemma logRootDisc_nonneg (F : Level) : 0 ≤ F.logRootDisc := by
  unfold logRootDisc
  refine div_nonneg (Real.log_nonneg ?_) (by positivity)
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

lemma ker_res (F : Level) : F.res.ker = F.toIntermediateField.fixingSubgroup := by
  ext g
  rw [MonoidHom.mem_ker, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x hx
    rw [← F.coe_res g ⟨x,hx⟩, h]; rfl
  · intro h
    ext x
    rw [coe_res, h x x.property]
    rfl

lemma ker_res_sup (F L : Level) : (F ⊔ L).res.ker = F.res.ker ⊓ L.res.ker := by
  rw [ker_res, ker_res, ker_res, ← IntermediateField.fixingSubgroup_sup]
  rfl

variable {F L : Level} {p : Nat.Primes}

lemma Unram.res_eq_one (h : F.Unram p) {g : GQ} (hg : g ∈ (ratPlace p).inertia) :
    F.res g = 1 :=
  h hg

lemma Unram.mono (h : L.Unram p) (hle : F ≤ L) : F.Unram p := by
  intro g hg
  rw [MonoidHom.mem_ker, ← restr_res hle g, h.res_eq_one hg, map_one]

@[simp]
lemma unram_sup : (F ⊔ L).Unram p ↔ F.Unram p ∧ L.Unram p := by
  unfold Unram
  rw [ker_res_sup, le_inf_iff]

lemma Unram.sup (hF : F.Unram p) (hL : L.Unram p) :
    (F ⊔ L).Unram p :=
  unram_sup.mpr ⟨hF, hL⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level
