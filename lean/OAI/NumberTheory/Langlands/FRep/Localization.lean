module

public import OAI.NumberTheory.Langlands.FRep.GeoLoc
public import OAI.NumberTheory.Langlands.FRep.SelmerMap

/-!
# Localization and Selmer groups with arbitrary local conditions
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

variable {E : Type} [Field E] [TopologicalSpace E] [IsTopologicalRing E]

section

variable {K L : Type} [Field K] [Field L]
    (X : FRep E (AbsGal K)) (i : ClosureHom K L)

/-- Restriction along a field embedding. -/
def galResZ1 : X.Z1 →ₗ[E] (X.galRes i).Z1 :=
  X.resZ1 i.galMap.toMonoidHom i.galMap.continuous

def galResH1 : X.H1 →ₗ[E] (X.galRes i).H1 :=
  X.resH1 i.galMap.toMonoidHom i.galMap.continuous

@[simp] lemma galResZ1_apply (c : X.Z1) (g) :
    X.galResZ1 i c g = c (i.galMap g) := rfl

@[simp] lemma galResH1_mkH1 (c : X.Z1) :
    X.galResH1 i (X.mkH1 c) = (X.galRes i).mkH1 (X.galResZ1 i c) := rfl

end

variable {F : Type} [Field F] [NumberField F]
    (X : FRep E (AbsGal F))

section
variable (v : FinPlace F)

def locZ1 : X.Z1 →ₗ[E] (X.loc v).Z1 := X.galResZ1 v.loc

/-- Localization at a finite place. -/
def locH1 : X.H1 →ₗ[E] (X.loc v).H1 := X.galResH1 v.loc

@[simp] lemma locZ1_apply (c : X.Z1) (g) :
    X.locZ1 v c g = c (v.loc.galMap g) := rfl

@[simp] lemma locH1_mkH1 (c : X.Z1) :
    X.locH1 v (X.mkH1 c) = (X.loc v).mkH1 (X.locZ1 v c) := rfl

end

/-- A choice of local conditions at all finite places. -/
abbrev LocalFamily := (v : FinPlace F) → Submodule E (X.loc v).H1

/-- Selmer group with prescribed local conditions. -/
def selmerWith (m : X.LocalFamily) : Submodule E X.H1 :=
  ⨅ v, (m v).comap (X.locH1 v)

lemma mem_selmerWith (m : X.LocalFamily) (c) :
    c ∈ X.selmerWith m ↔ ∀ v, X.locH1 v c ∈ m v :=
  Submodule.mem_iInf _

lemma selmerWith_mono : Monotone X.selmerWith := by
  intro m n h c
  rw [mem_selmerWith, mem_selmerWith]
  exact fun hc v => h v (hc v)

end OAI.NumberTheory.Langlands.FRep
