module

import OAI.NumberTheory.Langlands.DG.StableDiag
import OAI.NumberTheory.Langlands.DG.Quasi
public import OAI.NumberTheory.Langlands.DG.Stem.Director
public import OAI.NumberTheory.Langlands.DG.Stem.Stable
public import OAI.NumberTheory.Langlands.DG.DiagZero

/-!
# Assembly of doubly enhanced operations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Stem

open CategoryTheory DGCat Filter


open Limits

namespace Director

variable {I : Type} {A B C D : I → DGCat.{0}} {l : Filter I}
variable {R S T : DGCat.{0}}


lemma gather (f : ∀ i, Dir R S (C i)) :
    ∃ g : Dir R S (pi C), ∀ i, Nonempty (post g (piProj C i) ≅ f i) := by
  have h : (piDiag C S.bar).QEquiv := by
    constructor
    · intro x y
      exact Chain.quasiIso_of_bijective _ (piDiag_map ..)
    · constructor
      intro x
      obtain ⟨y,rfl⟩ := (piDiag_obj C S.bar).surjective x
      exact ⟨y,⟨Iso.refl _⟩⟩
  obtain ⟨g,⟨e⟩⟩ := (h.post R.bar).2.mem_essImage (Diag.pi f)
  refine ⟨g,fun i => ?_⟩
  let q := piProj (fun i => S ⇉ C i) i
  refine ⟨(eqToIso ?_) ≪≫ ((q.post R.bar).h.mapIso e) ≪≫ (eqToIso (Diag.proj_pi f i))⟩

  have hp : (piProj C i).post S.bar = q.comp (piDiag C S.bar) :=
    (Strict.proj_pi _ _).symm
  unfold post
  rw [hp, Strict.comp_post]
  rfl

lemma right [RoofLaw] [∀ i, Stable (B i)] [Stable T]
    (f : Dir R (pi B) T)
    (h : ∀ x (y : (pi B).Obj), (∀ᶠ i in l, IsZero (y i)) → IsZero (item f x y)) :
    ∃ g : Dir R (Stem l B) T, Nonempty (preR g (project l B) ≅ f) := by
  let v := (project_verdier l B).toFractions
  choose k e using (fun x => v.desc_iso (f.ob x) (h x))
  obtain ⟨g,r,_⟩ := (v.pre_qff T).lift f k (fun x => (e x).some)
  exact ⟨g,⟨r⟩⟩

def edge (l : Filter I) (g : Dir (Stem l A) (Stem l B) T) : Dir (pi A) (pi B) T :=
  preR (preL g (project l A)) (project l B)

lemma both [RoofLaw] [∀ i, Stable (A i)] [∀ i, Stable (B i)] [Stable T]
    (f : Dir (pi A) (pi B) T)
    (h : ∀ (x : (pi A).Obj) (y : (pi B).Obj),
      (∀ᶠ i in l, IsZero (x i)) ∨ (∀ᶠ i in l, IsZero (y i)) → IsZero (item f x y)) :
    ∃ g : Dir (Stem l A) (Stem l B) T, Nonempty (edge l g ≅ f) := by
  obtain ⟨k,⟨e⟩⟩ := right (l := l) f (fun x y z => h x y (Or.inr z))
  obtain ⟨g,⟨r⟩⟩ := (project_verdier l A).desc k
    (fun x z => Diag.isZero_of_ob fun y =>
      (h x (tuple y) (Or.inl z)).of_iso (stair e x (tuple y)))
  exact ⟨g,⟨(((project l B).enh.pre T).post _).h.mapIso r ≪≫ e⟩⟩

abbrev margins (f : ∀ i, Dir (A i) (B i) (C i)) (i) : Dir (pi A) (pi B) (C i) :=
  preR (preL (f i) (piProj A i)) (piProj B i)

lemma harvest [RoofLaw] [∀ i, Stable (A i)] [∀ i, Stable (B i)] [∀ i, Stable (C i)]
    (l : Filter I) (f : ∀ i, Dir (A i) (B i) (C i)) :
    ∃ (g : Dir (Stem l A) (Stem l B) (Stem l C)) (k : Dir (pi A) (pi B) (pi C)),
      Nonempty (edge l g ≅ post k (project l C)) ∧
      ∀ i, Nonempty (post k (piProj C i) ≅ margins f i) := by
  obtain ⟨k,h⟩ := gather (margins f)
  suffices ∃ g, Nonempty (edge (A := A) (B := B) l g ≅ post k (project l C)) from
    this.imp fun _ n => ⟨k,n,h⟩
  apply both
  intro x y z
  rw [zero_iff]
  have leg (i) : (item k x y) i ≅ item (f i) (x i) (y i) :=
    stair (h i).some x y
  rcases z with z | z
  · refine z.mono fun i t => ?_
    have a : IsZero (item (f i) (x i) (y i)) := by
      have b := (f i).h.map_isZero t
      exact (vert (K := (B i).bar) (C i) (y i)).h.map_isZero b
    exact a.of_iso (leg i)
  · refine z.mono fun i t => ?_
    exact (((f i).ob (x i)).h.map_isZero t).of_iso (leg i)

end Director
end OAI.NumberTheory.Langlands.DG.Stem
