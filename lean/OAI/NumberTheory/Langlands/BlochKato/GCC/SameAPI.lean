module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Roof
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Seed
public import OAI.NumberTheory.Langlands.CompactBasic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

open TopologicalSpace

/-- Multiplicity one in the representation having given character. -/
def Once {H : Type} [Group H] [TopologicalSpace H] (x : UDual H) (f : H → ℂ) : Prop :=
  ∀ V : URep H, (∀ h, V.char h = f h) → x.rep.homDim V.rep = 1

section
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ]

def ConjTo {G : Roof Γ} (g : G) (x y : UDual G.ker) : Prop :=
  ∀ h k : G.ker, (k : G) = g * h * g⁻¹ → x.char h = y.char k

/-- Weight lattice coordinates with Cartan and second product,
conjugation permuting the basis, and central character rule. -/
structure MapSheet (G : Roof Γ) (I : Type) [Fintype I] where
  r : Set I
  wt : UDual G.ker → I → ℤ
  inj : Function.Injective wt
  dom (v) : v ∈ Set.range wt ↔ ∀ i ∈ r, 0 ≤ v i
  cartan {J : Type} [Fintype J] (x : UDual G.ker) (y : J → UDual G.ker) :
    wt x = ∑ j, wt (y j) → Once x (fun h => ∏ j, (y j).char h)
  α : I → I → ℤ
  independent : LinearIndependent ℤ (fun i : r => α i)
  second (i) (hi : i ∈ r) (x) (hx : wt x = basisWt i) :
    ∃ y, wt y = wt x + wt x - α i ∧ Once y (fun h => x.char h * x.char h)
  perm (g : G) : ∃ s : I ≃ I, (∀ i, s i ∈ r ↔ i ∈ r) ∧
    (∀ i ∈ r, ∀ j, α (s i) (s j) = α i j) ∧
    (∀ x y, ConjTo g x y → ∀ i, wt y (s i) = wt x i)
  center (t : I → Circle) (h : ∀ i ∈ r, phase t (α i) = 1) :
    ∃ z : G.ker, z ∈ Subgroup.center _ ∧
      ∀ x : UDual G.ker, x.char z = (phase t (wt x) : ℂ) * x.char 1

def Prepared (G : Roof Γ) : Prop :=
  ∃ I : Type, ∃ _ : Fintype I, Nonempty (MapSheet G I)
end

class Same : Prop where
  align {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [T2Space Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ] [SecondCountableTopology Γ]
    (G P : Roof Γ) [IsLie G.ker] [IsLie P.ker]
    [ConnectedSpace G.ker] [ConnectedSpace P.ker]
    (t : Tate Γ) (prep : Prepared G) (r : G → P → Prop) (h : Paired G P r) :
    Aligned G P r

end OAI.NumberTheory.Langlands.BlochKato.GCC
