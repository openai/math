module

public import OAI.NumberTheory.BSD.Cat.Tensor

public section
noncomputable section

namespace OAI.NumberTheory.BSD.MRP
open ShaFiniteness Stage Obj HeckeWeil.AR Filter

/-- For any composable pair, tensor with some unit-volume spectator so that
there is a bridge witnessing maximal rank. -/
class Catalyst (C : Stage) [C.Tensor] : Prop where
  bridge {W X Z : C.Obj} (f : W ⟶ₒ X) (g : X ⟶ₒ Z) :
    ∃ B : C.Obj, B.vol = 1 ∧ ∃ t : X ⊗ₒ B ⟶ₒ X ⊗ₒ B,
      len (g ⊗ₕ B.id ∘ₒ t ∘ₒ f ⊗ₕ B.id).range = min (len f.range) (len g.range)

variable {C : Stage} [C.Tensor] [C.TensorVol]

namespace Catalyst

/-- The cone of extensions by a unit-volume spectator. -/
@[expose] def cone (A : C.Obj) : Set C.Obj :=
  {B | ∃ D : C.Obj, D.vol = 1 ∧ Nonempty (A ⊗ₒ D ≅ₒ B)}

theorem self_mem_cone (A : C.Obj) : A ∈ cone A :=
  ⟨C.unit, TensorVol.vol_unit, ⟨A.unitRight⟩⟩

theorem vol_of_mem_cone {A B : C.Obj} (h : B ∈ cone A) : B.vol = A.vol := by
  obtain ⟨D, hD, ⟨e⟩⟩ := h
  rw [← e.vol_eq, TensorVol.vol_tens, hD, mul_one]

theorem cone_subset {A B : C.Obj} (h : B ∈ cone A) : cone B ⊆ cone A := by
  obtain ⟨D, hD, ⟨e⟩⟩ := h
  rintro X ⟨E, hE, ⟨f⟩⟩
  exact ⟨D ⊗ₒ E, by simp [hD, hE],
    ⟨(A.assoc D E).symm.trans ((e.tens (.refl E)).trans f)⟩⟩

theorem cone_isBasis : IsBasis (fun A : C.Obj => A.vol = 1) cone where
  nonempty := ⟨_, TensorVol.vol_unit⟩
  inter {A B} hA hB := ⟨A ⊗ₒ B, by simp [hA, hB],
    Set.subset_inter (cone_subset ⟨B, hB, ⟨.refl _⟩⟩) (cone_subset ⟨A, hA, ⟨B.braid A⟩⟩)⟩

end Catalyst
open Catalyst

/-- Filter of sufficiently divisible unit-volume spectators. -/
def catalysts (C : Stage) [C.Tensor] [C.TensorVol] : Filter C.Obj :=
  cone_isBasis.filter

theorem basis_catalysts : (catalysts C).HasBasis (fun A => A.vol = 1) cone :=
  cone_isBasis.hasBasis

instance : (catalysts C).NeBot :=
  basis_catalysts.neBot_iff.mpr fun _ => ⟨_, self_mem_cone _⟩

theorem Catalyst.eventually_mem_cone {A : C.Obj} (hA : A.vol = 1) :
    ∀ᶠ B in catalysts C, B ∈ cone A :=
  basis_catalysts.mem_of_mem hA

variable (C) in
theorem eventually_vol_one : ∀ᶠ B in catalysts C, B.vol = 1 :=
  (eventually_mem_cone (C := C) TensorVol.vol_unit).mono
    fun _ h => (vol_of_mem_cone h).trans TensorVol.vol_unit

namespace Catalyst

variable {ι : Type*} {l : Filter ι} {f g : ι → C.Obj}

theorem tendsto_of_mem_cone (hf : Tendsto f l (catalysts C))
    (hg : ∀ᶠ i in l, g i ∈ cone (f i)) :
    Tendsto g l (catalysts C) :=
  basis_catalysts.tendsto_right_iff.mpr fun _ h =>
    ((hf.eventually (eventually_mem_cone h)).and hg).mono fun _ p => cone_subset p.1 p.2

theorem tendsto_tens_left (hf : Tendsto f l (catalysts C))
    (hg : ∀ᶠ i in l, (g i).vol = 1) :
    Tendsto (fun i => g i ⊗ₒ f i) l (catalysts C) :=
  tendsto_of_mem_cone hf (hg.mono fun i h => ⟨_, h, ⟨(f i).braid _⟩⟩)

theorem tendsto_tens_right (hf : Tendsto f l (catalysts C))
    (hg : ∀ᶠ i in l, (g i).vol = 1) :
    Tendsto (fun i => f i ⊗ₒ g i) l (catalysts C) :=
  tendsto_of_mem_cone hf (hg.mono fun _ h => ⟨_, h, ⟨.refl _⟩⟩)

end Catalyst
end OAI.NumberTheory.BSD.MRP
