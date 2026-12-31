module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Live
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Repeat

/-!
# Shadow repetition through live office
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open LatticeModifications Filter WireSys Stereo

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
  [GenericKit.{0}] {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {X : I → WireSys B.N}
  {r : Mission.Run X o l y} {b : U.Branch V} {T : J → Terrain l y}
  {p : Fuze X (fun _ : J => o.sys)}

lemma Live.escrow (h : Live r b T p) (f : Supply.Face) :
    Escrow f b (p.drop b) r T := by
  refine h.years.mono ?_
  rintro i ⟨φ,a,e,g⟩
  refine ⟨⟨φ,a⟩,?_,fun _ _ _ => g _ _ _⟩
  filter_upwards [e] with j hj
  rw [hj]
  exact Mirror.refl ..

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
