module

public import OAI.NumberTheory.Langlands.SagePigment
public import OAI.NumberTheory.Langlands.AG.EQC

/-! # Character frames over compatible pairs of points -/

@[expose] public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X Y Z : Space k}

section
open QC
variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    [PerfectLocal p X]

private lemma sec_ext {M : QC X} (s t : M.Sec)
    (e : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A), s.eval x = t.eval x) :
    s = t := by
  apply (Sec.ofHomEquiv M).symm.injective
  change s.hom = t.hom
  exact perfect_ext p (fun _ _ _ _ => by simp [e])

private lemma sec_of_witness (M : QC X)
    (R : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A), M.obj x → Prop)
    (ex : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A), ∃! m, R x m)
    (nat : ∀ {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
        (φ : A ⟶ B) (x : X A) (m), R x m → R (X.map φ x) (M.map φ rfl m)) :
    ∃ s : M.Sec, ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A), R x (s.eval x) := by
  choose m hm using (fun A h x => (@ex A h x).exists)
  have mn {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
      (φ : A ⟶ B) (x : X A) :
      M.map φ rfl (m _ _ x) = m _ _ (X.map φ x) :=
    (ex _).unique (nat φ x _ (hm ..)) (hm ..)
  obtain ⟨j,e⟩ := exists_perfectHom p (M := unit X) (N := M)
    (fun {A} _ x => LinearMap.toSpanSingleton A _ (m _ _ x)) (by
      intro A B _ _ x y φ h a
      subst y
      rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, M.map_smul',mn])
  refine ⟨Sec.ofHom j, fun x => ?_⟩
  change R x (j.app x (1 : _))
  rw [e,LinearMap.toSpanSingleton_apply, one_smul]
  exact hm ..

end

namespace EQC
open Space

variable {G : GD X} {H : GD Y} {J : GD Z} {f : X ⟶ Z} {g : Y ⟶ Z}
  (F : G.Map J f) (D : H.Map J g)

namespace Mix

def left : pb F.arr D.arr ⟶ pb f g := pb.lift (pb.fst .. ≫ G.src) (pb.snd .. ≫ H.src)
  (Space.hom_ext fun _ a =>
    (F.src _).symm.trans ((congrArg J.src.app a.2).trans (D.src _)))

def right : pb F.arr D.arr ⟶ pb f g := pb.lift (pb.fst .. ≫ G.tgt) (pb.snd .. ≫ H.tgt)
  (Space.hom_ext fun _ a =>
    (F.tgt _).symm.trans ((congrArg J.tgt.app a.2).trans (D.tgt _)))

end Mix

open Mix

structure Blend (χ : G.Char) (M : EQC H) where
  sec : ((QC.pull (pb.snd f g)).obj M.val).Sec
  bij : IsIso sec.hom
  shift {A} (a : pb F.arr D.arr A) :
    M.act (a := a.val.2) ⟨rfl,rfl⟩ (sec.eval ((left F D).app a)) =
      χ.fn a.val.1 • sec.eval ((right F D).app a)

variable {F D} {χ : G.Char} {M : EQC H}
    {U : Space k} {I : GD U} {p : U ⟶ X} {q : U ⟶ Y}
    (S : I.Map G p) (T : I.Map H q)
    (h : p ≫ f = q ≫ g)
    (b : S.arr ≫ F.arr = T.arr ≫ D.arr)
    (w : Blend F D χ M)

/-- Specialization to any compatible pair of maps. -/
def Blend.pigment : Pigment ((pull T).obj M)
    (fun a => (χ.unit (S.arr.app a)).unit) where
  toSec := w.sec.pull (pb.lift p q h)
  bij x := by
    have := w.bij
    exact w.sec.hom.app_bijective ((pb.lift p q h).app x)
  shift := by
    intro A x y a e
    let z := (pb.lift S.arr T.arr b).app a
    have general {x y : pb f g A}
        (l : (left F D).app z = x) (r : (right F D).app z = y) (he) :
        M.act (a := z.val.2) he (w.sec.eval x) = χ.fn z.val.1 • w.sec.eval y :=
      by subst x y; exact w.shift z
    exact general (x := (pb.lift p q h).app x) (y := (pb.lift p q h).app y)
      (Subtype.ext (Prod.ext (e.push S).src (e.push T).src))
      (Subtype.ext (Prod.ext (e.push S).tgt (e.push T).tgt))
      (e.push T)

section

variable {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

variable (F D χ M) in
structure Dye (p : ℕ) where
  test {A : CommAlgCat.{0} k} [PerfectRing A p]
    (x : pb f g A) : M.val.obj x.val.2 → Prop
  witness {A : CommAlgCat.{0} k} [PerfectRing A p] (x : pb f g A) : ∃! v, test x v
  natural {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
    (φ : A ⟶ B) (x : pb f g A) (v) : test x v →
      test ((pb f g).map φ x) (M.val.map φ rfl v)
  bij {A : CommAlgCat.{0} k} [PerfectRing A p] (x : pb f g A) (v) :
    test x v → Function.Bijective (fun a : A => a • v)
  transport {A : CommAlgCat.{0} k} [PerfectRing A p] (a : pb F.arr D.arr A) (v w) :
    test ((left F D).app a) v → test ((right F D).app a) w →
      M.act (a := a.val.2) ⟨rfl,rfl⟩ v = χ.fn a.val.1 • w

variable [PerfectLocal p (pb f g)] [PerfectLocal p (pb F.arr D.arr)]

lemma Dye.blend (d : Dye F D χ M p) :
    ∃ w : Blend F D χ M,
      ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (x : pb f g A),
        d.test x (w.sec.eval x) := by
  obtain ⟨s,hs⟩ := sec_of_witness p ((QC.pull (pb.snd f g)).obj M.val)
    d.test d.witness d.natural
  refine ⟨⟨s, QC.isIso_of_perfect p _ (fun _ _ x => d.bij x _ (hs _)), ?_⟩, hs⟩
  let N := (QC.pull (pb.snd F.arr D.arr ≫ H.tgt)).obj M.val
  let l : N.Sec := (s.pull (left F D)).map ((QC.pull (pb.snd ..)).map M.transportHom)
  let t : N.Sec := s.pull (right F D)
  let r : N.Sec := {
    eval a := χ.fn a.val.1 • t.eval a
    naturality := by
      rintro A B x y φ rfl
      rw [N.map_smul',χ.map,t.naturality]
      rfl
  }
  have e : l = r := sec_ext p l r fun _ => d.transport _ _ _ (hs _) (hs _)
  exact fun _ a => congrArg (·.eval a) e

end
end OAI.NumberTheory.Langlands.AG.EQC
