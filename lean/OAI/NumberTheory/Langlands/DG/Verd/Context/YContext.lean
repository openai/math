module

public import OAI.NumberTheory.Langlands.DG.Verd.NullTiny
public import OAI.NumberTheory.Langlands.Roofs
public import OAI.NumberTheory.Langlands.TriCat.Thick

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Verd

open _root_.CategoryTheory Limits DGCat Vec _root_.OAI.NumberTheory.Langlands.DG.Left Arity

variable {C D : DGCat.{0}}

variable {M N : DGCat.{1}}
variable [Stable C] [Stable D] [Stable M]

variable (F : Strict C.op M) (G : Strict D.op N) (R : Strict N M)
variable (P : C.Obj → Prop) (q : C.Obj ⥤ D.Obj)
variable (u : ∀ X : C.Obj, F.h.obj X.op ⟶ R.h.obj (G.h.obj (q.obj X).op))

structure Context : Prop where
  thick : C.triCat.Thick P
  exact : TriCat.Exact (C := C.triCat) (D := D.triCat) q
  kills (X) : P X → IsZero (q.obj X)
  compact (X) : F.h.essImage X → FinSupp X
  cover (Y) : (∀ X, P X → Orth (F.h.obj X.op) Y) → R.h.essImage Y
  natural {X Y} (f : X ⟶ Y) :
    F.h.map (C.opHom f) ≫ u X = u Y ≫ R.h.map (G.h.map (D.opHom (q.map f)))
  universal (X : C.Obj) (Z : N.Obj) :
    Function.Bijective (fun g : G.h.obj (q.obj X).op ⟶ Z => u X ≫ R.h.map g)

variable {F G R P q u}

namespace Context

variable (c : Context F G R P q u)
include c

variable [R.h.Full] [R.h.Faithful]

theorem ess (X) (Y) (h : R.h.essImage Y) :
    Function.Bijective (fun f : _ ⟶ Y => u X ≫ f) := by
  obtain ⟨Z,⟨e⟩⟩ := h
  let A := G.h.obj (q.obj X).op
  have k : Function.Bijective (fun g : A ⟶ Z => R.h.map g ≫ e.hom) :=
    e.homToEquiv.bijective.comp
      (show Function.Bijective (fun g : A ⟶ Z => R.h.map g) from
        ⟨R.h.map_injective,R.h.map_surjective⟩)
  apply (k.of_comp_iff _).mp
  convert! e.homToEquiv.bijective.comp (c.universal X Z) using 1
  exact funext (fun _ => (Category.assoc ..).symm)

variable [HasCoproducts.{0} M.Obj] [F.h.Full]

omit [R.h.Full] [R.h.Faithful] in
theorem factor {Y} (h : ∀ Z, R.h.essImage Z → Subsingleton (Y ⟶ Z))
    {X : C.Obj} (f : F.h.obj X.op ⟶ Y) :
    ∃ T, P T ∧ ∃ a : T ⟶ X, ∃ b, F.h.map (C.opHom a) ≫ b = f :=
  factor_op c.thick.toStable F c.compact (fun Z hz => h Z (c.cover Z hz)) f

variable [Stable N]

theorem kernel [F.h.Faithful] (X) : IsZero (q.obj X) ↔ P X := by
  refine ⟨?_,c.kills X⟩
  intro z
  have z' : IsZero (q.obj X).op :=
    (IsZero.iff_id_eq_zero _).mpr (show 𝟙 (q.obj X) = 0 from
      (IsZero.iff_id_eq_zero _).mp z)
  have h (Y) (e : R.h.essImage Y) : Subsingleton (F.h.obj X.op ⟶ Y) := by
    constructor
    intro f g
    obtain ⟨f,rfl⟩ := (c.ess X Y e).2 f
    obtain ⟨g,rfl⟩ := (c.ess X Y e).2 g
    rw [(R.exact.isZero (G.exact.isZero z')).eq_of_src f g]
  obtain ⟨T,pT,a,b,e⟩ := c.factor h (𝟙 _)
  obtain ⟨b,rfl⟩ := F.h.map_surjective b
  refine c.thick.retract ⟨C.unopHom b,a,?_⟩ pT
  rw [← F.h.map_comp,← F.h.map_id X.op] at e
  exact (C.unopHom_comp (C.opHom a) b).symm.trans
    (congrArg C.unopHom (F.h.map_injective e))

theorem cospan [G.h.Faithful] : HasCospans q := by
  intro X Y f
  obtain ⟨B,j,d⟩ := M.triCat.cone (u X)
  have h := (d.lorth_cone R.exact.stable_essImage).mpr (c.ess X)
  let g := u Y ≫ R.h.map (G.h.map (D.opHom f))
  obtain ⟨T,pT,a,b,e⟩ := c.factor
    (fun Z hz => ⟨fun _ _ => (h Z hz _).trans (h Z hz _).symm⟩) (g ≫ j)
  obtain ⟨Z,t,s⟩ := C.triCat.cone a
  obtain ⟨k,hk⟩ := d.lift (k := F.h.map (C.opHom t) ≫ g) (by
    rw [Category.assoc,← e,← Category.assoc,← F.h.map_comp,
      ← C.opHom_comp,s.comp,C.opHom_zero,F.h.map_zero,zero_comp])
  obtain ⟨k,rfl⟩ := F.h.map_surjective k
  refine ⟨Z,t,C.unopHom k,(c.exact s).iso₂ (c.kills T pT),?_⟩
  suffices D.opHom (f ≫ q.map t) = D.opHom (q.map (C.unopHom k)) from this
  apply G.h.map_injective
  apply (c.universal Z _).1
  dsimp only
  rw [D.opHom_comp,G.h.map_comp,R.h.map_comp,← Category.assoc, ← c.natural,
    ← c.natural,C.opHom_unopHom,hk,Category.assoc]

end Context

end Verd
end OAI.NumberTheory.Langlands.DG
