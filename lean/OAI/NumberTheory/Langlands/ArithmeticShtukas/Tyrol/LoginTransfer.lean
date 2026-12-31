module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Booth
public import OAI.NumberTheory.Langlands.DG.Graph.Rep.SpanBox
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee
import OAI.NumberTheory.Langlands.DG.Graph.Rep.SpanExtend

/-!
# Transferring login for target gates

To check out through a journey, we want to transfer a generator match for
a realization. For the inverse of a strict movement, we'll use a resolution
on paid generators at login, obtained from a horizontal resolution in
the paid box. Through the realization in the target this gives a resolution
on bare generators, allowing us to check on a smaller presentation.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol

open LatticeModifications DG Graph.Rep _root_.CategoryTheory

section Graph

variable {G H J K : Graph} {A B : DGCat.{0}} {u : H.Map G}

/-- Resolution at login: restrict the vertical coordinate then unbox. -/
public lemma resolves_login (y : (G.box J).Rep A.Obj)
    (r : ∃ q, (y.curry q).Resolves u) (t : K.Map J) :
    (y.pre ((Graph.Map.id _).box t)).Resolves (u.box (.id _)) := by
  obtain ⟨q,h⟩ := r
  have : (preF (C := A.Obj) t).Additive := ⟨hom_ext (fun _ => rfl)⟩
  exact resolves_box (q.pre (.id _) t) (h.post (preF t))

private lemma descend {x : G.Rep A.Obj} {y : G.Rep B.Obj}
    (F : A.Obj ⥤ B.Obj) [F.Additive] [F.ReflectsIsomorphisms]
    (faith : ∀ i j, Function.Injective (F.map (X := x.obj i) (Y := x.obj j)))
    (p : x.post F ≅ y) (r : y.Resolves u) :
    x.Resolves u := by
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨j,s,h⟩ := r.cover i
    obtain ⟨f,hf,e⟩ := (h.iso p.symm).of_post F
    have : IsIso (F.map f) := by rw [e]; infer_instance
    have := isIso_of_reflects_iso f F
    exact ⟨j,asIso f,hf⟩
  · intro i j f hf
    obtain ⟨g,hg,e⟩ := Span.of_post (X := x.pre u) F
      ((r.full ((hf.post F).iso p)).iso (isoPre p.symm u))
    convert hg using 1
    symm
    apply faith (u.obj i) (u.obj j)
    rw [e]
    change (isoAt p (u.obj i)).hom ≫
      ((isoAt p (u.obj i)).inv ≫ _ ≫ (isoAt p (u.obj j)).hom) ≫
      (isoAt p (u.obj j)).inv = _
    simp

end Graph

namespace Booth

open Lab Wall

variable {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ] {Q : Counter S σ}
  {X Y : Booth Q}

/-- Generator match in the backward direction, given one on restriction.
We want a generator match after moving back by the bare inverse
then continuing by `k`. We compare this to a priced realization
`j` for the leg in question. -/
public lemma match_backward [CanvasLaw] [CastLaw] {n : ℕ}
    (y : Y.Valid n) {f : X.bare.C ⟶ Y.bare.C} [IsIso f]
    {i : X.scene.seed.Map Y.scene.seed}
    (e : (X.scene.gen .direct).post f.h ≅ (Y.scene.gen .direct).pre i)
    (r : Y.seed.Resolves i)
    {V : Venue (orthant σ)} {k : X.bare.C ⟶ V.C} {j : Y.bare.C ⟶ V.C}
    {u : Y.paid.C ⟶ V.C}
    (a : Y.scene.At .direct V.P.price (Y.seed.post u.h) 1 j)
    (small : (X.scene.gen .direct).post k.h ≅
      (X.scene.gen .direct).post (f ≫ j).h) :
    Nonempty ((Y.scene.gen .direct).post (inv f ≫ k).h ≅ Y.seed.post u.h) := by
  obtain ⟨p⟩ := a.gen
  have := (a.shows (Scene.tube_nonempty (orthant σ)).choose_spec).reflectsIsomorphisms
  have t : (Y.scene.gen .direct).Resolves i :=
    descend j.h ((y.polished.valid.tiny _).faithful a.runs) p (r.post u.h)
  let crop (d : Y.bare.C ⟶ V.C) :
      (X.scene.gen .direct).post (f ≫ d).h ≅ ((Y.scene.gen .direct).pre i).post d.h :=
    postIso _ (f.hComp d) ≪≫ isoPost e d.h
  let b := crop (inv f ≫ k)
  rw [IsIso.hom_inv_id_assoc] at b
  obtain ⟨c,_⟩ := t.post_extend_iso (b.symm ≪≫ small ≪≫ crop j)
  exact ⟨c ≪≫ p⟩

end Booth
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol
