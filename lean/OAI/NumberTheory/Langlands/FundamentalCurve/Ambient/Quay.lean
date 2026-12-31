module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Pseudo.PseudoDeck
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame
public import OAI.NumberTheory.Langlands.FundamentalCurve.Context.ContextShift
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Scene

/-!
Mild frame hypotheses: complete unary fiber, bare empty context.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

open Context
variable {k G : Type} [Field k] [Group G]

/-- A frame with ordinary bare and unary tests. -/
class Quay (F : Frame k G) : Prop extends F.Vertical where
  unary (X : (F.P.obj (free G 1)).Test) : F.good X
  low (S) : ∃ x : (F.P.obj (free G 0)).Obj S, F.good ⟨_,x⟩
  bottom (X : (F.P.obj (free G 0)).Test) : Bare X

namespace Quay

variable (F : Frame k G)

/-- The unary stack. -/
abbrev unarySite := F.P.obj (free G 1)

/-- Quotient by shifts. -/
abbrev deck : Deck (unarySite F) G :=
  F.P.deck (shiftHom (free G 1))

variable [Quay F]

/-- Unary quotient as unary sub-site. -/
abbrev plant : DisplayMap (deck F).quot F.site where
  data X := (F.test _ (unary ((deck F).up X))).data
  map' f := (F.P.deckIncl _).map f
  map_id' _ := (F.P.deckIncl _).map_id _
  map_comp' _ _ := rfl
  base_map' _ := rfl

lemma plant_subst {X Y : (deck F).quot.Test} (f : X ⟶ Y) :
    F.subst ((plant F).map f) = shift _ ((deck F).tag f) := f.idx

omit [Group G] in
private lemma empty_ctx (c : Context G) (h : c.n = 0) : c = free G 0 := by
  obtain ⟨n,s⟩ := c
  change n = 0 at h; subst n
  have : s = ⊥ := by ext i; exact Fin.elim0 i
  subst s; rfl

variable {F}

lemma base_bare {Y : (F.P.obj (free G 0)).Test} (hy : F.good Y) : Bare (F.test Y hy) := by
  intro X
  let s : F.idx X ⟶ free G 0 := toFree Fin.elim0
  have he (f : X ⟶ F.test Y hy) : F.subst f = s := hom_ext (fun i => Fin.elim0 i)
  constructor
  · intro f g e
    obtain ⟨a,rfl⟩ := F.exists_arr _ (he f)
    obtain ⟨b,rfl⟩ := F.exists_arr _ (he g)
    exact congrArg _ ((bottom Y).ext e)
  · intro p
    exact ⟨F.arr s ((bottom Y).up p), (bottom Y).base_up (X := F.evalObj X s) p⟩

variable (F)

def lowTest (S : Aff k) : F.site.Test :=
  F.test _ (low (F := F) S).choose_spec

/-- Fold frame's empty tests into a floor. -/
def lowData (S) : F.site.Obj S := (lowTest F S).data

lemma low_bare (S) : Bare (lowTest F S) := base_bare _

lemma of_low_test {Y : F.site.Test} {S} (f : lowTest F S ⟶ Y) :
    (F.idx Y).n = 0 := by
  by_contra h
  exact Fin.elim0 ((F.subst f).label ⟨0,Nat.pos_of_ne_zero h⟩).leg

lemma bare (Y : F.site.Test) : Bare Y ↔ (F.idx Y).n = 0 := by
  constructor
  · intro h
    exact of_low_test F (S := Y.base) (h.up (𝟙 _))
  · obtain ⟨_,⟨c,X⟩,h⟩ := Y
    intro e
    obtain rfl := empty_ctx c e
    exact base_bare h

abbrev floor : Floor F.site where
  data := lowData F
  bare := low_bare F
  close {X _} h f := (bare F _).2 (of_low_test F (S := X.base) (h.up (𝟙 _) ≫ f))

end Quay
end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
