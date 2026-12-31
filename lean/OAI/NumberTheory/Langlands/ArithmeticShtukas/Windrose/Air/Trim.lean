module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air

/-!
# Turning up the shutters

* Restriction without change in the underlying issuance.
* Shutter trimming bridle primitive.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose

open LatticeModifications Pair Illum Emission Supply DG Aero

variable [Serre.Available.{0}]
    {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open scoped Ac
namespace Air
variable [Db.Law]
    {A : Air g K} {e : A.Spool}
    {M : Type} {w : Coord g}
    {Y X : Galaxy g K} {q p : Pole g K}

variable {x y z : Swatch g} {i j : A.Pad} {c d : ℚ}

/-- Eye allowed at a lower shutter. -/
abbrev ease {pin : x.shape} (l : c ≤ d) :=
  Objective.Scope.widen (shutter_le (i := i) (pin := pin) l)

set_option backward.isDefEq.lazyProjDelta false
namespace Fitment
variable (f : Fitment e x i)

abbrev loosen (l : c ≤ d) (k : (f.hall d).ix) : (f.hall c).ix := ease (x := x) (i := i) l k

/-- Trimming both. -/
@[instance_reducible]
def trim {f : Fitment e x i} {g' : Fitment e y i}
    {a b : ℚ} (l : c ≤ d) (l' : a ≤ b)
    (u : Deal (f.hall c) (g'.hall a) M) : Deal (f.hall d) (g'.hall b) M where
  ker j k := u.ker (f.loosen l j) (g'.loosen l' k)
  mass j k := u.mass (f.loosen l j) (g'.loosen l' k)


abbrev album (c : ℚ) := f.star.lens.album (f.scope c)

lemma trim_glows (l : c ≤ d) (k) :
    (f.album c).Glows (f.album d) (.over (.refl _)) (f.loosen l k) k (.refl _) := by
  let b := f.album d
  refine ⟨AI.refl (b.view k), ?_⟩
  change aid _ ≫ₐ (b.view k).map (aid _) = (b.read k).inv ≫ₐ aid _ ≫ₐ (b.read k).hom
  rw [Mor.aid_seq,Mor.aid_seq,(b.read k).inv_hom,AF.map_aid]

lemma same_pin (l : c ≤ d) (feed : A.Feed X) (p : Pole g K) (v : Vista g K) (z) (j)
    {y' : Hall A.S}
    (u : Deal (f.hall c) y' M) (w : Deal (f.hall d) y' M)
    (μ : ∀ k, u.mass (f.loosen l k) = w.mass k)
    (ker : ∀ k, u.ker (f.loosen l k) = w.ker k) :
    ∃ a, (f.track c feed p v z j).Reins (f.track d feed p v z j) a ∧ Deal.Coupling u w a := by
  suffices ready : ∀ k, GlowClean e.d (A.f.zone mainU) (aid ((A.f.see mainU) ((f.hall d).wire k))) ∧ ∀ j ω,
      (A.f.see mainU).sub (u.ker (f.loosen l k) j ω) =
        (e.A.wr (aid _) _).pull ((A.f.see mainU).sub (w.ker k j ω)) by
    obtain ⟨a,eq,h⟩ := Album.SetUp.diffuse (f.setup c) (f.setup d)
      (a := .over (.refl _)) (d₁ := u) (d₂ := w)
      (fun _ _ => ⟨.refl _⟩) (fun k => ⟨_,_,f.trim_glows l k, (ready k).1,fun _ => congrFun (μ k) _,(ready k).2⟩)
    refine ⟨a, fun t => ?_,h⟩
    unfold Arch.obj
    rw [eq]
    rfl
  intro k; constructor
  · rw [← AF.map_aid]
    exact clean_passive _
  · intro _ ω
    rw [Active.wr_aid,Mor.aid_pull,ker]
    rfl

end Fitment
end Air
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose
