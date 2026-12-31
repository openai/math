module

public import OAI.Logic.Langlands.Mix.Jar
public import OAI.Logic.Langlands.Mix.Dial.ScaleTensor
public import OAI.Logic.Langlands.Mix.Batch
public import OAI.Logic.Langlands.Mix.TrayTensor
public import OAI.NumberTheory.Langlands.LawProof
public import OAI.NumberTheory.Langlands.WindowProof
public import OAI.NumberTheory.Langlands.Serre.AbelClosure

@[expose] public section

noncomputable section

namespace OAI.Logic.Langlands.Mix

namespace Jar

open CategoryTheory.Langlands NumberTheory.Langlands

/-- Scale depth and length together by a positive factor. -/
def rescale (s : Dial) (a : Jar) : Jar where
  C := s.cat a.C

def Prefix.rescale (s : Dial) {a : Jar} (x : a.Prefix) : (a.rescale s).Prefix :=
  letI := x.star
  letI := x.window
  { star := (inferInstance : StarTensor (s.cat a.C))
    window := (inferInstance : WindowTensor (s.cat a.C)) }

universe u v

variable {I : Type u} {J : I → Type v}
variable [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]
variable (U : UFrame I) [U.CI]
variable (a : ∀ i, J i → Jar.{v})
variable (B : Batch (fun i j => (a i j).C))

/-- Limit of finite mixtures. -/
def batch : Jar where
  C := (B.recipe U).cat

def Prefix.batch (x : ∀ i j, (a i j).Prefix) : (Jar.batch U a B).Prefix :=
  letI : ∀ i j, StarTensor (a i j).C := fun i j => (x i j).star
  letI : ∀ i j, WindowTensor (a i j).C := fun i j => (x i j).window
  { star := (inferInstance : StarTensor (B.recipe U).cat)
    window := (inferInstance : WindowTensor (B.recipe U).cat) }

end Jar

end OAI.Logic.Langlands.Mix
