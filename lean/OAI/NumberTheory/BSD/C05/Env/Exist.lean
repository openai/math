module

public import OAI.NumberTheory.BSD.C05.Env.Ext

/-!
# Existence API for environment extensions
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.C05.Env
open Filter

/-- Take a rank ultrapower of any environment. -/
class ExtensionAPI : Prop where
  extend (A : Env) {I : Type} (u : Ultrafilter I) : ∃ B, Nonempty (A.Ext B u)
  full {A B : Env} {I : Type} {u : Ultrafilter I} (e : A.Ext B u)
    (hu : ∃ f : I → ℕ, Tendsto f u atTop) : B.C.Full

theorem extend [ExtensionAPI] (A : Env) {I : Type} (u : Ultrafilter I) :
    ∃ B, Nonempty (A.Ext B u) :=
  ExtensionAPI.extend A u

theorem Ext.full [ExtensionAPI] {A B : Env} {I : Type} {u : Ultrafilter I}
    (e : A.Ext B u) (hu : ∃ f : I → ℕ, Tendsto f u atTop) : B.C.Full :=
  ExtensionAPI.full e hu

end OAI.NumberTheory.BSD.C05.Env
