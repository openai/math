module
public import OAI.NumberTheory.HeckeWeil.EN.Map
public import OAI.NumberTheory.HeckeWeil.AR.Cost

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open AR

/-- System of generic and local geometries with height. -/
structure Sys (s : Scale) {ι : Type} (ν : ι → ℝ) where
  /-- Generic geometry. -/
  G : Geo s
  /-- Local geometries. -/
  L : ι → Geo s
  [conical : Conical G]
  [generic_proj : GroupLaw G]
  [local_proj : ∀ v, GroupLaw (L v)]
  /-- Solar morphisms. -/
  solar : ∀ v, Mor G (L v)
  /-- Geometric height. -/
  h : ∀ {A}, G A → WithTop ℝ
  good (A : Reg s) : GoodHeight ν (fun v => (solar v).apply (A := A)) h
  h_act {A B} (g : Gate A B) (x : G A) : h (g.act x) = h x
  h_tensor {A B} (x : G A) (y : G B) : h (x ⊗ₑ y) = h x + h y
  aug_split {A B} (V : Finset ι) (p : ∀ v, L v A) (q : ∀ v, L v B)
      (f : G A) (g : G B) (x : G (A ×ₑ B)) :
    let c := aug ν (fun v => (solar v).apply) h V (fun v => p v ⊗ₑ q v) (f ⊗ₑ g)
    c ((split x).1 ⊗ₑ (split x).2) ≤ c x

attribute [instance] Sys.conical Sys.generic_proj Sys.local_proj
attribute [simp] Sys.h_act Sys.h_tensor

namespace Sys

variable {s : Scale} {ι : Type} {ν : ι → ℝ}
variable (S : Sys s ν) {A : Reg s}

/-- Unbundled solar map; use `S.solar` when applied. -/
abbrev R (v) : S.G A → S.L v A := (S.solar v).apply

/-- Restricted solar map on emitters. -/
abbrev emR (v) : Em S.G A → Em (S.L v) A := (S.solar v).em

/-- Restricted height on emitters. -/
abbrev emH (x : Em S.G A) : WithTop ℝ := S.h x.val

/-- Minimizer (augmented cost plus half squared norm) on all states. -/
abbrev hn (V : Finset ι) (p : ∀ v, S.L v A) (f : S.G A) : S.G A :=
  AR.hn (aug ν S.R S.h V p f)

/-- Minimizer on emitters. -/
abbrev emHN [EmAPI] (V : Finset ι) (p : ∀ v, Em (S.L v) A) (f : Em S.G A) : Em S.G A :=
  AR.hn (aug ν S.emR S.emH V p f)

/-- The control property on all geometries (may need to be checked for growing registers). -/
class FullEA : Prop where
  generic : EA S.G
  loc : ∀ v, EA (S.L v)

attribute [instance] FullEA.generic FullEA.loc

end Sys

end OAI.NumberTheory.HeckeWeil.Ent
