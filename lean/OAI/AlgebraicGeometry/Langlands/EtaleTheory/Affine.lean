module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Grassy
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Derived
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cx.Fiber
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Localization
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Dense
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.RingSpec
import OAI.NumberTheory.Langlands.AG.SpaceScheme

/-!
# Infinitesimal cohomology on affines
-/

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory

variable {R : Type} [CommRing R]

private lemma transfer {M N P M' N' P' : Ab}
    {f : M →+ N} {g : N →+ P} {f' : M' →+ N'} {g' : N' →+ P'}
    {a : M →+ M'} {b : N →+ N'} {c : P →+ P'}
    (ha : Function.Bijective a) (hb : Function.Bijective b) (hc : Function.Bijective c)
    (fab : ∀ x, b (f x) = f' (a x)) (gbc : ∀ x, c (g x) = g' (b x))
    (s : ShortExact f' g') : ShortExact f g where
  inj _ _ h := ha.1 (s.inj (by rw [← fab,← fab,h]))
  exact y := by
    rw [← hc.1.eq_iff,map_zero,gbc,s.exact]
    exact ⟨fun ⟨x,h⟩ ↦ by
      obtain ⟨x,rfl⟩ := ha.2 x
      exact ⟨x,hb.1 ((fab x).trans h)⟩,
      by rintro ⟨x,rfl⟩; exact ⟨_,(fab x).symm⟩⟩
  surj y := by
    obtain ⟨x,h⟩ := s.surj (c y)
    obtain ⟨x,rfl⟩ := hb.2 x
    exact ⟨x,hc.1 ((gbc x).trans h)⟩


public lemma Coeff.zar_middle [Concrete] {M N P : Coeff (spec R)}
    (f : M.Hom N) (g : N.Hom P)
    (s : ∀ {A : Type} [CommRing A] (x : R →+* A),
      Cx.SES (f.app (sp x)) (g.app (sp x)))
    (hm : M.ZarGrass) (hp : P.ZarGrass) : N.ZarGrass := by
  intro A _ x
  let a := f.pull (sp x)
  let b := g.pull (sp x)
  have h : LocalSES zariski a b := by
    apply localSES_zar
    intro B _ u _
    obtain ⟨y,rfl⟩ := spec.sp_surjective u
    exact s (y.comp x)
  exact (s x).qi_middle h.R (a.R_unit _) (b.R_unit _) (hm x) (hp x)

public lemma AffCoeff.zar_middle [Concrete] {M N P : AffCoeff R}
    (f : M.Hom N) (g : N.Hom P)
    (s : ∀ {A : Type} [CommRing A] (x : R →+* A), Cx.SES (f.app x) (g.app x))
    (hm : M.extend.ZarGrass) (hp : P.extend.ZarGrass) : N.extend.ZarGrass := by
  refine Coeff.zar_middle f.extend g.extend ?_ hm hp
  intro A _ x i
  exact transfer (M.ev_bijective x i) (N.ev_bijective x i) (P.ev_bijective x i)
    (fun y ↦ congrArg (fun w ↦ w.f i y) (f.ev x))
    (fun y ↦ congrArg (fun w ↦ w.f i y) (g.ev x))
    (s x i)

namespace Inf

variable (s : R) (d : ℕ)

lemma zarGr (H : GrassyAPI) : (gr s d).extend.ZarGrass :=
  H.affCoh (gr s d) fun i ↦ ⟨{
    act x := action s d x i
    linear x u := transport_action s d x (u.comp x) u (fun _ ↦ rfl) i
    loc x a := localization s d x _ _ (fun _ ↦ rfl) a (Frac.away a) i
  }⟩

lemma zar [Concrete] (H : GrassyAPI) : (coeff s d).extend.ZarGrass := by
  induction d with
  | zero =>
    apply H.affTerm
    intro i
    have {A : Type} [CommRing A] (x : R →+* A) :
        Subsingleton (((coeff s 0).val x).X i) :=
      ⟨fun _ _ ↦ (entry s 0 x i).injective (Subsingleton.elim ..)⟩
    exact ⟨{
      act _ := {
        toFun := fun _ ↦ 0
        map_one' := AddMonoidHom.ext fun _ ↦ Subsingleton.elim ..
        map_zero' := rfl
        map_mul' _ _ := (zero_mul _).symm
        map_add' _ _ := (zero_add _).symm
      }
      linear _ _ _ _ := Subsingleton.elim ..
      loc _ _ := ⟨fun _ ↦ ⟨0,0,Subsingleton.elim ..⟩, fun _ _ ↦ ⟨0, Subsingleton.elim ..⟩⟩
    }⟩
  | succ d ih =>
    exact AffCoeff.zar_middle (injectGr s d) (dropGr s d) (ses s d) (zarGr s d H) ih

public theorem affine [Concrete] (H : GrassyAPI) : AffineAPI := by
  intro R A _ _ s d x
  apply (zar s d H x).comp
  apply Cx.Hom.qi_of_bijective
  exact fun i ↦ ⟨Function.LeftInverse.injective ((coeff s d).ev_inj x i),
    Function.RightInverse.surjective ((coeff s d).inj_ev x i)⟩

end Inf
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
