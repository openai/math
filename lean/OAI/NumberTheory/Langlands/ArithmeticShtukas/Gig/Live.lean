module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Cordial
public import OAI.NumberTheory.Langlands.LatticeModifications.Mission
public import OAI.NumberTheory.Langlands.WireSys.Fan

/-!
# Realization of an angle

A route representing a mission. At each fibre of years, gives the
agreement of coupons processed on the route with those processed at the
mission. On the entire year frame, pulls back the weather. Either of
these survives branch extension.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open LatticeModifications Filter WireSys

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
  [GenericKit.{0}] {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {X : I → WireSys B.N}

abbrev pitch (U : UFrame I) (r : Mission.Run X o l y) :
    U.Branch (r.during U) :=
  .left U (fun i => (r i).U)

structure Live (r : Mission.Run X o l y)
    (b : U.Branch V) (T : J → Terrain l y)
    (p : Fuze X (fun _ : J => o.sys)) : Prop where
  frame : ∃ g, Traces (pitch U r) b g ∧ T = r.site ∘ g
  years : ∀ᶠ i in U.f, ∃ φ : J → (r i).I,
    Tendsto φ (b.over i).f (r i).U.f ∧
    T =ᶠ[(b.over i).f] (r i).terrain ∘ φ ∧
    ∀ A (x : (X i).pred A) z, (r i).crossing.rel x z →
      (p.drop b i).rel x (z ∘ φ)

variable {r : Mission.Run X o l y} {b : U.Branch V} {T : J → Terrain l y}
    {p : Fuze X (fun _ : J => o.sys)}

lemma Live.trace (h : Live r b T p)
    {K : Type} {W : UFrame K} {c : U.Branch W} {g : K → J} (s : Traces b c g) :
    Live r c (T ∘ g) (fun i k => p i (g k)) where
  frame := by
    obtain ⟨_,a,rfl⟩ := h.frame
    exact ⟨_,a.trans s,rfl⟩
  years := by
    refine h.years.mono ?_
    rintro i ⟨φ,f,e,z⟩
    refine ⟨φ ∘ g,f.comp (s i),e.comp_tendsto (s i),?_⟩
    intro A x y a
    have k := z _ _ _ a
    change Tendsto _ _ _ at k
    exact k.comp (s i)

lemma Live.extend (h : Live r b T p)
    {K : Type} {W : UFrame K} (c : V.Branch W) :
    Live r (b.trans c) (T ∘ c.base) (fun i k => p i (c.base k)) :=
  h.trace (Traces.extend b c)

/-- Run driven by a branch. -/
def liveRun (b : U.Branch V) (T : J → Terrain l y)
    (p : Fuze X (fun _ : J => o.sys)) : Mission.Run X o l y :=
  fun i => ⟨_,b.over i,T,p.drop b i⟩

lemma driven (b : U.Branch V) (T : J → Terrain l y)
    (p : Fuze X (fun _ : J => o.sys)) :
    Live (liveRun b T p) b T p where
  frame := ⟨_,(Traces.inverse b).traces,rfl⟩
  years := .of_forall fun _ => ⟨id,tendsto_id,.refl ..,fun _ _ _ a => a⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
