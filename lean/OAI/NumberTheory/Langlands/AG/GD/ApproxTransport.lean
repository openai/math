module

public import OAI.NumberTheory.Langlands.AG.GD.Approximate
public import OAI.NumberTheory.Langlands.AG.GD.Composition
public import OAI.NumberTheory.Langlands.AG.QC.FrameGeometry

/-!
# Approximability is invariant under strict isomorphisms
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG


namespace GD

open Langlands

open Space

section
variable {k : Type} [CommRing k] {X Y Z : Space k} {G : GD X} {H : GD Y}
  {f : X ⟶ Y}

private lemma bij (f : X ⟶ Y) [IsIso f] {A} :
    Function.Bijective (fun x : X A => f.app x) :=
  (isIso_iff_bijective f).mp inferInstance _

private lemma back (f : X ⟶ Y) [IsIso f] {A} (y : Y A) :
    f.app ((CategoryTheory.inv f).app y) = y :=
  hom_inv_app (asIso f) y

def Map.backIso (u : Map G H f) [IsIso f] [IsIso u.arr] :
    Map H G (CategoryTheory.inv f) where
  arr := CategoryTheory.inv u.arr
  src a := by
    refine (bij f).1 ?_
    simp only [← u.src,back]
  tgt a := by
    refine (bij f).1 ?_
    simp only [← u.tgt,back]
  comp a b h := by
    refine (bij u.arr).1 ?_
    simp only [back,u.comp]

private lemma pu {f g : X ⟶ Y} (e : f = g) (u : Map G H f) (v : Map G H g)
    (e' : u.arr = v.arr) : EQC.pull u = EQC.pull v := by
  subst g
  cases u; cases v; cases e'; rfl

lemma Map.backIso_unpull (u : Map G H f) [IsIso f] [IsIso u.arr] (M : EQC G) :
    (EQC.pull u).obj ((EQC.pull u.backIso).obj M) = M := by
  change (EQC.pull (u.trans u.backIso)).obj M = M
  rw [pu (IsIso.hom_inv_id _) _ (refl G) (IsIso.hom_inv_id _)]
  rfl

/-- Restrict an action safely along an object isomorphism. -/
def Action.viaBase {q : Z ⟶ Y} (P : H.Action q)
    (u : Map G H f) [IsIso f] (m : Z ⟶ X)
    (e : ∀ {A} (z : Z A), f.app (m.app z) = q.app z) : G.Action m where
  act a z h := P.act (u.arr.app a) z (by rw [u.src,h,e])
  app_act a z h := by exact (bij f).1 <| (e _).trans <| (P.app_act ..).trans (u.tgt a)
  act_map φ a z h := (P.act_congr (u.arr.naturality ..) rfl).trans <|
    P.act_map _ _ _ (by rw [u.src,h,e])
  act_id x z h := (P.act_congr (u.map_id ..) rfl).trans <|
    P.act_id _ _ (by rw [← u.map_id, u.src,h,e])
  act_comp a b z h h' := (P.act_congr (u.comp _ _ h) rfl).trans <|
    P.act_comp _ _ _ _ (by rw [u.src,h',e])

lemma framesPull_equivariant (u : Map G H f) (M : EQC H) (n : ℕ) :
    (((EQC.pull u).obj M).framesAction n).Equivariant (M.framesAction n) u
      (QC.framesPull f M.val n) where
  over _ := rfl
  act _ z h := M.framesGo_eq ((QC.framesPull f M.val n).app z) ((Edge.push ⟨h,rfl⟩ u)) _

end

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
variable {X Y Z : Space k} {G : GD X} {H : GD Y} {f : X ⟶ Y}

lemma Free.viaBase {q : Z ⟶ Y} {P : H.Action q} (h : Free p P.gd)
    (u : Map G H f) [IsIso f] [IsIso u.arr] (m : Z ⟶ X)
    (e : ∀ {A} (z : Z A), f.app (m.app z) = q.app z) :
    Free p (P.viaBase u m e).gd := by
  obtain ⟨W,hW,d,t,hs,hz,s⟩ := h
  refine ⟨W,hW,d,t,hs,hz,?_⟩
  let ι {A} (a : (P.viaBase u m e).gd.arr A) : P.gd.arr A :=
    ⟨(u.arr.app a.val.1, a.val.2),by rw [u.src,a.2,e]⟩
  apply isPullback_of_app
  · ext A a; exact s.w_app (ι a)
  · intro A a b ea eb
    have eq : ι a = ι b := s.app_ext ea eb
    exact Subtype.ext (Prod.ext ((bij _).1 (congrArg (·.val.1) eq)) ea)
  · intro A x y eq
    obtain ⟨⟨⟨b,x⟩,hb⟩,rfl,rfl⟩ := s.exists_app x y eq
    obtain ⟨a,rfl⟩ := (bij u.arr).2 b
    exact ⟨⟨(a,x), (bij f).1 <| (u.src a).symm.trans <| hb.trans (e x).symm⟩,rfl,rfl⟩

lemma FreeSmooth.of_iso {M : EQC H} {n : ℕ} (h : FreeSmooth p M n)
    (u : Map G H f) [IsIso f] [IsIso u.arr] :
    FreeSmooth p ((EQC.pull u).obj M) n := by
  obtain ⟨Z,hZ,rZ,b,P,hb,eb,hP⟩ := h
  let N := (EQC.pull u).obj M
  let d : N.val.frames n ⟶ M.val.frames n := QC.framesPull f M.val n
  have : IsIso d := (QC.framesPull_isPullback f M.val n).isIso_fst_of_isIso
  let c := b ≫ CategoryTheory.inv d
  let m := c ≫ N.val.framesProj n
  have ce {A} (z : Z A) : d.app (c.app z) = b.app z := back d _
  have me {A} (z : Z A) : f.app (m.app z) = (b ≫ M.val.framesProj n).app z :=
    congrArg (M.val.framesProj n).app (ce z)
  refine ⟨Z,hZ,rZ,c,P.viaBase u m me,hb.comp (.of_isIso p _),⟨fun _ => rfl,?_⟩,
    hP.viaBase u m me⟩
  intro A a z he
  apply (bij d).1
  refine (ce _).trans <| Eq.trans ?_ ((framesPull_equivariant u M n).act a _ he).symm
  exact (eb.act (u.arr.app a) z ((u.src _).trans <|
    (congrArg _ he).trans (me z))).trans ((M.framesAction n).act_congr rfl (ce z).symm)

lemma Approximate.of_iso {M : EQC H} (h : Approximate p M)
    (u : Map G H f) [IsIso f] [IsIso u.arr] :
    Approximate p ((EQC.pull u).obj M) := by
  obtain ⟨⟨r,hr⟩,h⟩ := h
  refine ⟨⟨r,hr.pull f⟩,fun L n => ?_⟩
  rw [← u.backIso_unpull L.sheaf]
  exact (h (L.pull u.backIso) n).of_iso u

lemma Approximable.of_iso (u : Map G H f) [IsIso f] [IsIso u.arr]
    (h : Approximable p H) : Approximable p G := by
  obtain ⟨M,h⟩ := h
  exact ⟨_,h.of_iso u⟩

lemma Approximable.iff (u : Map G H f) [IsIso f] [IsIso u.arr] :
    Approximable p G ↔ Approximable p H := by
  have : IsIso u.backIso.arr := inferInstanceAs (IsIso (CategoryTheory.inv u.arr))
  exact ⟨.of_iso u.backIso,.of_iso u⟩

end GD
end OAI.NumberTheory.Langlands.AG
