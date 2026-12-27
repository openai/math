module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Marks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.See
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Fr
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BettiRoot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationTate


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw
open Common P6.Higher Module Filter TensorProduct
open Weight (Fr)
open scoped Topology _root_.Matrix

def little : Nat.Primes := ⟨2, Nat.prime_two⟩

namespace Dyadic

scoped instance : Algebra ℚ_[little] ℂ := Plate.dy.toAlgebra

end Dyadic

open scoped _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw.Dyadic

/-- Tate basis from Betti roots, corresponding to the period 2πi. -/
def tateBasis : ℂ ≃ₗ[ℂ] (GS.Gm ℚ).VpC little :=
  (AlgebraTensorModule.rid _ _ _).symm.trans
    ((GS.Gm.genV (GS.Gm.bettiGen_one_ne_zero little)).baseChange _ _ _ _)

theorem tateBasis_apply (a : ℂ) :
    tateBasis a = a ⊗ₜ ((1 : ℚ_[little]) ⊗ₜ[ℤ_[little]] GS.Gm.bettiGen little) := by
  simp [tateBasis]

theorem rhoGm (g : GalAbs ℚ) (x) :
    (GS.Gm ℚ).ρVC little g x = cycC g • x :=
  GS.Gm.ρVC_cyc _ _

def glide : ℤ_[little] →+* ℂ :=
  (algebraMap ℚ_[little] ℂ).comp (algebraMap ℤ_[little] ℚ_[little])

def crossT (G : GS ℚ) [G.IsSemiAV] :
    (G.cofShape → ℚ_[little]) ≃ₗ[ℚ_[little]] G.Vp little :=
  (piScalarRight _ _ _ _).symm.trans ((G.tateCofEquiv little).baseChange _ _ _ _)

def crossV (G : GS ℚ) [G.IsSemiAV] :
    (G.cofShape → ℂ) ≃ₗ[ℂ] G.VpC little :=
  (piScalarRight _ _ _ _).symm.trans ((crossT G).baseChange _ _ _ _)

def hands {G : GS ℚ} {a : Shape} (M : OneMotive G a) :
    Representation ℂ (GalAbs ℚ) (M.shape → ℂ) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp
    (glide.mapMatrix.toMonoidHom.comp (M.cof.act little))

variable (A : AV ℚ)

abbrev V := A.VpC little

abbrev ρV : Representation ℂ (GalAbs ℚ) (V A) := A.ρVC little

abbrev Slot := Fin A.rank → ℂ

variable [A.BlochSetup]

/-- Use all the P4 marks on points simultaneously. The other logs
will be realized as periods, using no additional markings. -/
def pendulum : OneMotive A.G (.fin A.rank) where
  point i := (A.mark (.inr i)).point default
  log i := (A.mark (.inr i)).log default
  exp_log i := (A.mark (.inr i)).exp_log default

abbrev W := A.G.VpC little

abbrev ρW : Representation ℂ (GalAbs ℚ) (W A) := A.G.ρVC little

abbrev U := (pendulum A).shape → ℂ

def ρU : Representation ℂ (GalAbs ℚ) (U A) := hands (pendulum A)

abbrev proj : W A →ₗ[ℂ] V A := A.projG.onVpC little

def into : W A →ₗ[ℂ] U A :=
  (pendulum A).incl.comp (crossV A.G).symm.toLinearMap

def slot : U A →ₗ[ℂ] Slot A := (pendulum A).proj

def tor (i : Fin A.rank) : W A := (A.torG i).onVpC little (tateBasis 1)

def notch : A.MarkIdx → (Shape.fin A.rank → ℤ) :=
  Sum.elim (fun _ => 0) (fun i => Pi.single i 1)

def columnZ (j : A.MarkIdx) : (pendulum A).shape → ℤ :=
  (pendulum A).vec (notch A j) ((A.mark j).log default)

private theorem columnZ_spec (j : A.MarkIdx) :
    (pendulum A).proj (columnZ A j) = notch A j ∧
      (pendulum A).perZ (columnZ A j) = (A.mark j).log default := by
  unfold columnZ
  apply OneMotive.vec_spec
  rw [(A.mark j).exp_log]
  congr 1
  rcases j with j | j
  · rw [A.mark_point_inl]
    exact (map_zero _).symm
  · change _ = (pendulum A).points (Pi.single _ 1)
    rw [OneMotive.points_single, one_smul]; rfl

theorem proj_columnZ_inr (j : Fin A.rank) :
    (pendulum A).proj (columnZ A (.inr j)) = Pi.single j 1 :=
  (columnZ_spec A _).1

def column (j : A.MarkIdx) : U A := fun i => columnZ A j i

def row (i : A.MarkIdx) : U A →ₗ[ℂ] ℂ :=
  ((A.basisGOver ℂ).coord i).comp (pendulum A).per

theorem row_column (i j : A.MarkIdx) : row A i (column A j) = A.perG i j := by
  unfold row column
  rw [LinearMap.comp_apply, ← OneMotive.perZ_eq, (columnZ_spec A j).2]
  exact A.repr_mark_log i j default

theorem slot_column_inl (j : Fin A.dim) : slot A (column A (.inl j)) = 0 := by
  ext i
  change (((pendulum A).proj (columnZ A _) i : ℤ) : ℂ) = 0
  rw [(columnZ_spec A _).1]
  exact Int.cast_zero

theorem slot_column_inr (j : Fin A.rank) :
    slot A (column A (.inr j)) = Pi.single j 1 := by
  ext i
  change (((pendulum A).proj (columnZ A _) i : ℤ) : ℂ) = _
  rw [proj_columnZ_inr]
  simp [Pi.single_apply]

theorem slot_surjective : Function.Surjective (slot A) :=
  (pendulum A).proj_surjective

theorem slot_into (w) : slot A (into A w) = 0 := rfl

theorem into_injective : Function.Injective (into A) :=
  (pendulum A).incl_injective.comp (crossV A.G).symm.injective

theorem into_slot : Function.Exact (into A) (slot A) := by
  intro u
  constructor
  · intro h
    obtain ⟨v, rfl⟩ := ((pendulum A).exact_incl_proj u).mp h
    exact ⟨crossV A.G v, by simp [into]⟩
  · rintro ⟨w, rfl⟩
    exact slot_into A w

theorem proj_tor (i) : proj A (tor A i) = 0 := by
  rw [proj, tor, ← LinearMap.comp_apply, ← GS.onVpC_comp, A.torG_projG, GS.onVpC_zero]
  rfl

theorem rhoW_tor (g : GalAbs ℚ) (i) : ρW A g (tor A i) = cycC g • tor A i := by
  rw [tor, ρW, ← GS.onVpC_intertwines, rhoGm, map_smul]

theorem proj_rhoW (g : GalAbs ℚ) (w) : proj A (ρW A g w) = ρV A g (proj A w) :=
  GS.onVpC_intertwines ..

structure Good (fr : Fr) : Prop where
  cyc : cycC fr.g = fr.q
  eigV : ∀ z ∈ spectrum ℂ (ρV A fr.g), ‖z‖ = Real.sqrt fr.q
  eigW : ∀ z ∈ spectrum ℂ (ρW A fr.g), 1 < ‖z‖

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw
