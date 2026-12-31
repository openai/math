module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Scene.Cart
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Sound
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Pad
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Dress
import OAI.NumberTheory.Langlands.AG.MorphismsBasic

/-! # Flat transport of affine scene certificate -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Scene

open CategoryTheory NumberTheory.Langlands.AG

variable {K : Type} [Field K] {Y Y' : Over (spec K)}

def Printed (S : Scene Y) : Prop :=
  ∃ (ι : Type 1) (_ : Finite ι) (P : Skin ι S.B), P.fam.Cover zariski ∧
    ∃ d e, ((S.patch P).ink d e).ClearRow

variable {ι : Type 1} {S : Scene Y} {T : Scene Y'} {f : Y' ⟶ Y} {n : ℕ}

lemma Printed.pass [Entree] (h : S.Printed) (I) : S.Pass I := by
  obtain ⟨_,_,P,g,d,e,c⟩ := h
  exact sound_pass I ⟨g,fun w => (d.atW w).affine⟩
    ⟨g.pull S.j.left,fun w => (e.atW w).affine⟩ (Skin.Arrow.ink_clear c I)

lemma Printed.aff (h : S.Printed) : IsAffine Y.left := by
  obtain ⟨_,_,_,_,d,_⟩ := h
  exact (d.atW Fin.elim0).affine

lemma liftPB {B E : Over (spec K)} {P : Skin ι B} {π : B ⟶ Y}
    {p : E ⟶ Y'} {j : E ⟶ B} (s : PB p j f π) (w : Fin n → ι) :
    PB ((P.pull j).land p w) ((P.lift π p j f s.comm.symm).obj w) f (P.land π w) := by
  cases n
  · change IsPullback (𝟙 _) f.left f.left (𝟙 _)
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  · exact (P.fam.pull_isPullback j.left w).flip.paste_horiz s

def word (S : Scene Y) (P : Skin ι S.B) (w : Fin n → ι) : Scene Y where
  X := S.X
  B := P.cloth S.π w
  E := (P.pull S.j).cloth S.p w
  i := S.i
  π := P.land S.π w
  j := (S.patch P).obj w
  p := (P.pull S.j).land S.p w
  pb := (liftPB S.pb.flip w).flip

namespace Cart

variable (t : Cart S T f) (P : Skin ι S.B)

def arrow := P.lift S.π T.π t.b f t.total.comm.symm

def wc (w : Fin n → ι) :
    Cart (S.word P w) (T.word (P.pull t.b) w) f where
  x := t.x
  b := (t.arrow P).obj w
  center := t.center
  total := liftPB t.total w

lemma last : PB (T.j ≫ T.π) t.e f (S.j ≫ S.π) :=
  t.ej.paste_horiz t.total

end Cart

/-- Horizontal base change of Z→Y. -/
structure Stretch (f : Y' ⟶ Y) where
  Z : Over (spec K)
  Z' : Over (spec K)
  q : Z ⟶ Y
  q' : Z' ⟶ Y'
  g : Z' ⟶ Z
  pb : PB q' g f q
  a : Die Z
  a' : Die Z'

structure Roller (f : Y' ⟶ Y) (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] where
  pad (s : Stretch f) : Pad R M s.a.Ω s.a'.Ω
  with_pad (s t) (i : t.Z ⟶ s.Z) (i' : t.Z' ⟶ s.Z') :
    i ≫ s.q = t.q → i' ≫ s.q' = t.q' → i' ≫ s.g = t.g ≫ i →
    Pad.With (pad s) (pad t) (s.a.bar t.a i).toAddMonoidHom (s.a'.bar t.a' i').toAddMonoidHom

namespace Roller

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [Module.Flat R M]

lemma lift [Finite ι] (r : Roller f R M) (t : Cart S T f) {P : Skin ι S.B} {d e}
    (h : ((S.patch P).ink d e).ClearRow)
    (d' e') : ((T.patch (P.pull t.b)).ink d' e').ClearRow := by
  let b {n} (w : Fin n → ι) : Stretch f :=
    ⟨_,_,_,_,_,(t.wc P w).total,d.atW w,d'.atW w⟩
  let c {n} (w : Fin n → ι) : Stretch f :=
    ⟨_,_,_,_,_,(t.wc P w).last,e.atW w,e'.atW w⟩
  let left (n) : Pad R M (d.row.X n) (d'.row.X n) :=
    Pad.pi (fun w => r.pad (b w))
  let right (n) : Pad R M (e.row.X n) (e'.row.X n) :=
    Pad.pi (fun w => r.pad (c w))
  refine Pad.clear left right ?_ (Pad.alt (X:=d.allΩ) (X':=d'.allΩ) left ?_) h
  · intro n
    let aux (w : Fin n → ι) := r.with_pad (b w) (c w) _ _ rfl rfl (t.wc P w).ej.comm
    exact ⟨fun a x => funext fun w => (aux w).act a (x w),
      fun a x => funext fun w => (aux w).add a (x w)⟩
  · intro m n α
    let aux (w : Fin n → ι) := r.with_pad (b (w ∘ α)) (b w)
      _ _ (P.face_land S.π α w) ((P.pull t.b).face_land T.π α w)
      ((t.arrow P).obj_face α w).symm
    exact ⟨fun a x => funext fun w => (aux w).act a (x _),
      fun a x => funext fun w => (aux w).add a (x _)⟩

lemma printed (r : Roller f R M) (t : Cart S T f) (h : S.Printed)
    (u : IsAffine Y'.left) : T.Printed := by
  have a := h.aff
  obtain ⟨ι,fι,P,g,d,e,h⟩ := h
  refine ⟨ι,fι,P.pull t.b,g.pull _,⟨fun w => ?_⟩,⟨fun w => ?_⟩,r.lift t h _ _⟩
  · exact (Die.exists_of (.of_pullback (t.wc P w).total u (d.atW w).affine a)).some
  · exact (Die.exists_of (.of_pullback (t.wc P w).last u (e.atW w).affine a)).some

end Roller
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Scene
