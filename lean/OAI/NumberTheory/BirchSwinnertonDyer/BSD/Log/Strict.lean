module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.BaseChange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Opposite

/-!
# Strict change of coefficients with a spectator

A useful strengthening of the Log tensor-change comparison.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log
open CategoryTheory

universe v w
variable {R : Type v} {R' : Type w} [Ring R] [Ring R'] {I : Type}
variable (f : R →+* R')

private lemma charge {m n m' n' : Shape} (x : Matrix m n R) (y : Matrix m' n' R) :
    (mkron x y).map f = mkron (x.map f) (y.map f) :=
  Matrix.ext fun _ _ => map_mul f _ _

private lemma raw_eq {X Y : Raw R} (hn : X.n = Y.n) (he : HEq X.proj Y.proj) : X = Y := by
  obtain ⟨n,e,h,a⟩ := X
  obtain ⟨m,d,g,z⟩ := Y
  cases hn
  have hd : e = d := by
    funext ⟨⟩
    exact eq_of_heq he
  cases hd
  rfl

variable {L : Plot R} {b : Budget I} {S T U : I → Subring R}

private lemma vp_ext {X Y : VP L b S} (h : X.raw = Y.raw)
    (lic : ∀ {J} (r : J → I) c le p q, (∀ j, HEq (p j) (q j)) →
      (X.license r c le p ↔ Y.license r c le q)) : X = Y := by
  obtain ⟨x,xs,xl,x1,x2,x3,x4⟩ := X
  obtain ⟨y,ys,yl,y1,y2,y3,y4⟩ := Y
  cases h
  have eq : @xl = @yl := by
    funext J r c le p
    exact propext (lic r c le p p (fun _ => HEq.refl _))
  cases eq
  rfl

private lemma vp_arrow {X Y X' Y' : VP L b S} {f : X ⟶ Y} {g : X' ⟶ Y'} (h : X = X') (k : Y = Y')
    (hf : ∀ i, HEq (f.raw i).matrix (g.raw i).matrix) : HEq f g := by
  cases h; cases k
  exact heq_of_eq (VP.Hom.ext fun i => Proj.Hom.ext_matrix (eq_of_heq (hf i)))
variable {L' : Plot R'} (F : PlotHom L L')
variable {S' T' U' : I → Subring R'}
variable (hs : ∀ i z, z ∈ S i → F.f z ∈ S' i) (ht : ∀ i z, z ∈ T i → F.f z ∈ T' i)
variable (hu : ∀ i z, z ∈ U i → F.f z ∈ U' i)
variable (h : ∀ i, Cross (S i) (T i) (U i)) (h' : ∀ i, Cross (S' i) (T' i) (U' i))
variable (X : VP L b S) (Y : VP L b T)

private lemma raw (i) :
    ((F.vp hu).obj ((VP.tensor h).obj X Y)).raw i =
      ((VP.tensor h').obj ((F.vp hs).obj X) ((F.vp ht).obj Y)).raw i :=
  raw_eq rfl (heq_of_eq (charge F.f (X.raw i).proj (Y.raw i).proj))

section
variable {J : Type} {r : J → I} {c} {le : (b.comp r).Le c}

include hu in
private lemma pair {p q} (hp : X.license r c le p) (hq : Y.license r c le q)
    (j : J) (hp') (hq') :
    HEq ((Presentation.tensor (X := X.overObj _) (Y := Y.overObj _)
        (h (r j)) (p j) (q j) (X.supported hp j) (Y.supported hq j)).baseChange F.f)
      (Presentation.tensor (X := ((F.vp hs).obj X).overObj _)
        (Y := ((F.vp ht).obj Y).overObj _)
        (h' (r j)) ((p j).baseChange F.f) ((q j).baseChange F.f) hp' hq') := by
  exact Presentation.heq (raw F hs ht hu h h' X Y (r j)) _ _ rfl
    (heq_of_eq (charge F.f (p j).i.matrix (q j).i.matrix))
    (heq_of_eq (charge F.f (p j).p.matrix (q j).p.matrix))
end

private lemma obj :
    (F.vp hu).obj ((VP.tensor h).obj X Y) =
      (VP.tensor h').obj ((F.vp hs).obj X) ((F.vp ht).obj Y) := by
  refine vp_ext (funext (raw F hs ht hu h h' X Y)) ?_
  intro J r c le x y e
  rw [F.license_iff]
  constructor
  · rintro ⟨_,⟨p,q,hp,hq,rfl⟩,rfl⟩
    refine ⟨_,_,(F.license_iff ..).mpr ⟨_,hp,rfl⟩,(F.license_iff ..).mpr ⟨_,hq,rfl⟩,?_⟩
    funext j
    exact eq_of_heq ((e j).symm.trans (pair F hs ht hu h h' X Y hp hq j _ _))
  · rintro ⟨p',q',hp',hq',rfl⟩
    obtain ⟨p,hp,rfl⟩ := (F.license_iff ..).mp hp'
    obtain ⟨q,hq,rfl⟩ := (F.license_iff ..).mp hq'
    refine ⟨_,⟨_,_,hp,hq,rfl⟩,?_⟩
    funext j
    exact eq_of_heq ((e j).trans (pair F hs ht hu h h' X Y hp hq j _ _).symm)
theorem PlotHom.strict_tensor_right :
    (VP.tensor h).right Y ⋙ F.vp hu =
      F.vp hs ⋙ (VP.tensor h').right ((F.vp ht).obj Y) := by
  have t := fun X => obj F hs ht hu h h' X Y
  refine Functor.hext t (fun _ _ f => vp_arrow (t _) (t _) ?_)
  intro i
  exact heq_of_eq (charge F.f (f.raw i).matrix (Y.raw i).proj)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log
