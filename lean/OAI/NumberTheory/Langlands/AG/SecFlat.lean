module

public import OAI.NumberTheory.Langlands.AG.Presentation
public import OAI.NumberTheory.Langlands.AG.FpqcDesc
public import OAI.NumberTheory.Langlands.AG.QC.SecModel
public import OAI.Algebra.Langlands.Res
import OAI.NumberTheory.Langlands.IsBC.Res
import OAI.NumberTheory.Langlands.IsBCExact

/-!
# Flat base change for sections

For X with a short presentation over Spec A, formation of sections of QC modules
commutes with flat base change. Indeed sections are a kernel of a difference
morphism of finite products given by the presentation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open Algebra.Langlands

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {W X Y Z : Space k}

variable {A B : CommAlgCat.{0} k} {M : QC X}

namespace ShortPresentation

variable (P : ShortPresentation X)

lemma exists_sec (m : ∀ i, M.obj (P.x i).pt)
    (h : ∀ ⦃i j⦄ (d : P.J i j), M.map _ (P.a d).w (m i) = M.map _ (P.b d).w (m j)) :
    ∃ s : M.Sec, ∀ i, s.eval (P.x i).pt = m i := by
  refine Exists.imp ?_ (QC.exists_sec (M := M)
    (fun {A} x n => ∃ i r, ∃ e : X.map r (P.x i).pt = x, M.map r e (m i) = n)
    ?_ ?_ ?_)
  · exact fun s hs i => hs _ ⟨i, 𝟙 _, X.map_id _, M.map_id ..⟩
  · rintro A B x y φ w _ ⟨i, r, e, rfl⟩
    exact ⟨i, r ≫ φ, by rw [X.map_comp, e, w], (M.map_map ..).symm⟩
  · rintro A x _ _ ⟨i, r, e, rfl⟩ ⟨j, s, e', rfl⟩
    refine QC.eq_of_fLocal ((P.pair i j r s (e.trans e'.symm)).mono ?_)
    rintro B φ ⟨d, t, ha, hb⟩
    have w : X.map t (P.z d).pt = X.map φ x := by
      rw [← (P.a d).w, ← X.map_comp, ha, X.map_comp, e]
    have E := congrArg (M.map t w) (h d)
    rw [M.map_map, M.map_map] at E ⊢
    exact (QC.map_congr ha.symm).trans (E.trans (QC.map_congr hb))
  · intro A x
    refine (P.joint x).mono ?_
    rintro B φ ⟨i, r, e⟩
    exact ⟨_, i, r, e, rfl⟩

lemma sec_ext {s t : M.Sec} (h : ∀ i, s.eval (P.x i).pt = t.eval (P.x i).pt) :
    s = t := by
  refine P.joint.sec_ext fun i => QC.Sec.ext fun _ φ => ?_
  exact (s.naturality φ rfl).symm.trans
    ((congrArg (M.map φ rfl) (h i)).trans (t.naturality φ rfl))

end ShortPresentation

namespace QC

/-- Value at a parameter restricted to the base ring. -/
abbrev AtBase (f : X ⟶ Spec A) (M : QC X) (x : Param X) :=
  Res (show A ⟶ x.R from f.app x.pt).hom.toRingHom (M.obj x.pt)

def atBaseMap (f : X ⟶ Spec A) (M : QC X) {x y : Param X} (a : x ⟶ y) :
    AtBase f M x →ₗ[A] AtBase f M y :=
  Res.map (by
    have e : (show A ⟶ x.R from f.app x.pt) ≫ a.φ = f.app y.pt :=
      (f.naturality _ _).symm.trans (congrArg f.app a.w)
    exact congrArg (fun α => α.hom.toRingHom) e)
    (M.mapL _ a.w)

end QC

namespace ShortPresentation

open QC
variable (P : ShortPresentation X) {f : X ⟶ Spec A}

/-- Difference map enforcing compatibility on overlaps -/
def diff (f : X ⟶ Spec A) (M : QC X) :
    (∀ i, AtBase f M (P.x i)) →ₗ[A] (∀ d : P.Jtot, AtBase f M (P.ztot d)) :=
  let pr i : (∀ i, AtBase f M (P.x i)) →ₗ[A] AtBase f M (P.x i) := LinearMap.proj i
  LinearMap.pi fun d =>
    (atBaseMap f M (P.a d.2.2)).comp (pr _) -
    (atBaseMap f M (P.b d.2.2)).comp (pr _)

lemma diff_apply (m : ∀ i, AtBase f M (P.x i)) {i j} (d : P.J i j) :
    P.diff f M m ⟨i, j, d⟩ =
      atBaseMap f M (P.a d) (m i) - atBaseMap f M (P.b d) (m j) := rfl

variable (S : SecModel f M)

/-- Evaluation map -/
def eval : S.P →ₗ[A] (∀ i, AtBase f M (P.x i)) :=
  LinearMap.pi fun i => Res.lift (S.eval (P.x i).pt)

lemma injective : Function.Injective (P.eval S) :=
  fun _ _ h => S.sec.injective (P.sec_ext (congrFun h))

lemma exact : Function.Exact (P.eval S) (P.diff f M) := by
  intro m
  constructor
  · intro h
    have H (i j) (d : P.J i j) :
        atBaseMap f M (P.a d) (m i) = atBaseMap f M (P.b d) (m j) :=
      sub_eq_zero.mp (congrFun h ⟨i, j, d⟩)
    obtain ⟨s, hs⟩ := P.exists_sec (M := M) m H
    exact ⟨S.sec.symm s, funext fun i => (S.eval_of_sec _ s).trans (hs i)⟩
  · rintro ⟨p, rfl⟩
    refine funext ?_
    rintro ⟨i, j, d⟩
    rw [diff_apply]
    exact sub_eq_zero.mpr ((S.map_eval _ (P.a d).w p).trans (S.map_eval _ (P.b d).w p).symm)

end ShortPresentation

namespace QC

open Langlands

variable {f : X ⟶ Spec A} {g : Y ⟶ Spec B} {u : Y ⟶ X} {φ : A ⟶ B}
variable (sq : IsPullback u g f (Spec.map φ)) (D : Param.Base u)

def atBaseBC (sq : IsPullback u g f (Spec.map φ)) (D : Param.Base u)
    (M : QC X) (x : Param X) :
    AtBase f M x →ₛₗ[φ.hom.toRingHom] AtBase g ((pull u).obj M) (D.obj x) :=
  Res.map (congrArg (·.hom) (D.pushout sq x).cr.w) (M.mapL _ (D.w x))

lemma isBC_atBaseBC (M : QC X) (x : Param X) : IsBC (atBaseBC sq D M x) :=
  IsBC.res (D.pushout sq x).cr (M.isBC _ (D.w x))

lemma atBaseBC_natural {x y : Param X} (a : x ⟶ y) (m : AtBase f M x) :
    atBaseBC sq D M y (atBaseMap f M a m) =
      atBaseMap g ((pull u).obj M) (D.map a) (atBaseBC sq D M x m) := by
  have w : X.map (D.map a).φ (u.app (D.obj x).pt) = u.app (D.obj y).pt := by
    rw [← u.naturality, (D.map a).w]
  change M.map _ (D.w y) (M.map _ a.w m) = M.map _ w (M.map _ (D.w x) m)
  erw [M.map_map, M.map_map]
  exact map_congr (D.naturality a).symm

/-- Flat base change of sections. -/
lemma SecModel.isBC_restrict (S : SecModel f M) (T : SecModel g ((pull u).obj M))
    (sq : IsPullback u g f (Spec.map φ)) (flat : φ.hom.toRingHom.Flat)
    (P : ShortPresentation X) :
    IsBC (S.restrict T sq.w) := by
  obtain ⟨D⟩ := Param.Base.nonempty sq
  refine IsBC.of_left_exact
    (IsBC.piMap (fun i => isBC_atBaseBC sq D M (P.x i)))
    (IsBC.piMap (fun d => isBC_atBaseBC sq D M (P.ztot d))) flat
    (P.exact S) (P.injective S)
    ((P.base D).exact T) ((P.base D).injective T) ?_ ?_
  · intro p
    funext i
    exact (S.map_eval _ (D.w (P.x i)) p).trans (S.eval_restrict T sq.w _ p).symm
  · intro m
    refine funext ?_
    rintro ⟨i, j, d⟩
    exact (map_sub (atBaseBC sq D M (P.z d))
      (atBaseMap f M (P.a d) (m i)) (atBaseMap f M (P.b d) (m j))).trans
      (congrArg₂ (· - ·) (atBaseBC_natural sq D (P.a d) (m i))
        (atBaseBC_natural sq D (P.b d) (m j)))

end QC
end OAI.NumberTheory.Langlands.AG
