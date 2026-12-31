module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.TestShell
public import OAI.NumberTheory.Langlands.CutsRealization
public import OAI.NumberTheory.Langlands.DensityExtension
import OAI.NumberTheory.Langlands.DensityLength
import OAI.NumberTheory.Langlands.RawPP.Closed.PPClosedBasic
import OAI.NumberTheory.Langlands.ProtoAdd.Bundle
import OAI.NumberTheory.Langlands.Sq.SqBasic

/-! Existence of shells via predicate system realization. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open scoped Ac
open Spindle

variable {C D : Ac} [Abel C] [Abel D] {X : C} {Y : D} {F : AF C D}


open Spindle

private theorem ok {s t v : EReal} (h : v ≤ s+t) (hv : v ≠ ⊥) :
    s ≠ ⊥ ∧ t ≠ ⊥ := by
  constructor
  · rintro rfl
    exact hv (by simpa using h)
  · rintro rfl
    exact hv (by simpa using h)

private theorem both {s t : EReal} (h : s ≠ ⊥) (k : t ≠ ⊥) : s+t ≠ ⊥ := by
  simp [h,k]

private def finites (P : ProtoAdd C) : P.gen.pp.Closed where
  mem {x} U := P.d x.2 U ≠ ⊥
  top {x} := P.d_top_ne_bot _
  bot {x} := (P.d_bot _).symm ▸ (show (0:EReal) ≠ ⊥ by simp)
  sup h k := (ok (P.d_super ..) (both h k)).1
  inf h k := (ok (P.d_super ..) (both h k)).2
  map f _ h := (ok (ProtoAdd.Intg.push f.property _) h).1
  pre f _ h := (ok (ProtoAdd.Intg.pull f.property _)
    (both (P.d_top_ne_bot _) h)).2


universe u

private theorem measure_on {B C D : Ac} [Abel C] [Abel D] [Measured D]
    (g : AF B C) (d : g.SubquotDense)
    (f : AF C D) (hf : f.Exact)
    (inj : ∀ X, Function.Injective (f.sub (X := g X))) :
    ∃ _ : Measured C, TightAF f := by
  let l : Length C ℝ := {
    toFun X := len D (f X)
    zero := (len D).isZero (f.map_isZero (IsZeroA.zero _))
    nonneg _ := (len D).nonneg _
    add h := (len D).add (hf h)
  }
  have lk {X} (U : Sb X) : (len D).sb (f.sub U) = l.sb U :=
    (len D).rk_monic (hf.map_monic U.incl_monic)
  have faith : l.Faithful := by
    apply d.length_faithful
    intro X U V h
    rw [← lk,← lk]
    exact (len_faithful D).sb_strictMono _
      (lt_of_le_of_ne (f.sub_mono h.le) (fun e => h.ne (inj X e)))
  let : Measured C := ⟨l,faith⟩
  exact ⟨inferInstance,⟨hf,fun _ => rfl⟩⟩

private theorem proto_on [HasRealizations.{u}] [HasDenseExtensions.{u}]
    {D : Ac.{u}} [Abel D] [Measured D] (P : ProtoAdd D) :
    ∃ (C : Ac.{u}) (_ : Abel C) (_ : Measured C)
      (g : AF P.B C) (f : AF C D) (e : AI (g.seq f) P.gen),
      TightAF f ∧ g.SubquotDense ∧ ∀ (X : P.B) (U : Sb X.1),
        P.d X.2 U ≠ ⊥ ↔ ∃ V, (e.app X).hom.push (f.sub V) = U := by
  let S := finites P
  obtain ⟨C,_,g,⟨R⟩⟩ := S.pp.exists_realization
  obtain ⟨f,hf,e,h⟩ := R.dense.exists_extension (S.incl.comp R.inv)
  have eq {X} (V : Sb (g X)) :
      (e.app X).hom.push (f.sub V) = S.incl (R.read V) := h _
  have inj (X) : Function.Injective (f.sub (X := g X)) := by
    intro U V he
    refine (R.cutIso X).symm.injective ?_
    apply S.incl_injective
    change S.incl (R.read U) = S.incl (R.read V)
    rw [← eq, ← eq, he]
  obtain ⟨_,tight⟩ := measure_on g R.dense f hf inj
  refine ⟨C,inferInstance,inferInstance,g,f,e,tight,R.dense,fun X U => ?_⟩
  constructor
  · intro k
    exact ⟨R.cut ⟨U,k⟩, by erw [eq,R.read_cut]; rfl⟩
  · rintro ⟨V,rfl⟩
    rw [eq]
    exact (R.read V).property

namespace Schedule

variable {a : (c : Col) → Sb (c.eval Y) → EReal}
  (h : Schedule a) (g : AF h.proto.B C)

private def obj (c : Col) : h.proto.B := ⟨_, Batch.here c⟩

private def gview :
    ∀ c, Lens g (obj h c) (c.eval (g (obj h .one)))
  | .one => ⟨.refl _⟩
  | .zero => Lens.zero g
  | .plus c d => (gview c).plus (gview d)

variable (f : AF C D) (e : AI (g.seq f) h.proto.gen)

private def eval (c : Col) : Lens (g.seq f) (obj h c) (c.eval Y) :=
  ⟨e.app (obj h c)⟩


omit [Abel C] in
private theorem eval_plus (c d : Col) :
    eval h g f e (.plus c d) = (eval h g f e c).plus (eval h g f e d) := by
  apply Lens.ext
  apply IsoA.ext
  apply bip.ext_in
  · conv_rhs => erw [← Lens.send_fst (eval h g f e c) (eval h g f e d), Lens.commute]
    exact (e.natural (bip.fst (X := obj h c) (Y := obj h d))).symm
  · conv_rhs => erw [← Lens.send_snd (eval h g f e c) (eval h g f e d),Lens.commute]
    exact (e.natural (bip.snd (X := obj h c) (Y := obj h d))).symm

private def eye : Lens f (g (obj h .one)) Y := ⟨(eval h g f e .one).i⟩

omit [Abel C] in
private theorem compare (c : Col) :
    (gview h g c).seq ((eye h g f e).col c) = eval h g f e c := by
  induction c with
  | zero =>
    apply Lens.ext
    apply IsoA.ext
    exact ((IsZeroA.zero D).eq_to _).trans ((IsZeroA.zero D).eq_to _).symm
  | one =>
    apply Lens.ext
    apply IsoA.ext
    change f.map (aid _) ≫ₐ _ = _
    rw [AF.map_aid,Mor.aid_seq]
    rfl
  | plus c d l r =>
    rw [Lens.col,gview]
    erw [Lens.seq_plus,l,r,← eval_plus]

private theorem cuts (hf : f.Exact) (c : Col) (V : Sb (g (obj h c))) :
    (e.app (obj h c)).hom.push (f.sub V) =
      ((eye h g f e).col c).cut ((gview h g c).i.sub V) := by
  change (eval h g f e c).i.hom.push (f.sub V) =
    ((eye h g f e).col c).cut ((gview h g c).i.hom.push V)
  rw [← compare, Lens.cut,hf.sub_push, ← Mor.seq_push]
  rfl

private theorem dense (d : g.SubquotDense) (Z : C) :
    ∃ c : Col, Nonempty (Sq (c.eval (g (obj h .one))) Z) := by
  obtain ⟨⟨A,b⟩,U,i,p,hi,hp⟩ := d Z
  change Batch Y A at b
  cases b with
  | here c =>
    exact ⟨c,⟨Sq.span (i ≫ₐ (gview h g c).i.hom) p (hi.seq (gview h g c).i.hom_monic) hp⟩⟩

end Schedule

open Schedule

/-- Existence of a shell realizing every finite-fee cut. -/
public theorem Schedule.exists_shell {D : Ac.{u}} [Abel D] [Measured D]
    [HasRealizations.{u}] [HasDenseExtensions.{u}]
    {Y : D} {a : (c : Col) → Sb (c.eval Y) → EReal} (h : Schedule a) :
    ∃ (C : Ac.{u}) (_ : Abel C) (_ : Measured C) (f : AF C D)
      (X : C) (x : Lens f X Y), Shell x (fun c U => a c U ≠ ⊥) := by
  obtain ⟨C,_,_,g,f,e,t,d,r⟩ := proto_on h.proto
  refine ⟨C,inferInstance,inferInstance,f,_,eye h g f e,t,?_,dense h g d⟩
  intro c U
  refine (r (obj h c) U).trans ⟨?_,?_⟩
  · rintro ⟨V,rfl⟩
    exact ⟨_,(cuts h g f e t.exact c V).symm⟩
  · rintro ⟨W,rfl⟩
    obtain ⟨V,rfl⟩ := (gview h g c).i.sub.surjective W
    exact ⟨V,cuts h g f e t.exact c V⟩

public theorem shellAPI [HasRealizations.{u}] [HasDenseExtensions.{u}] :
    ShellAPI.{u} where
  has h := h.exists_shell

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
