module

public import OAI.NumberTheory.BSD.C06.PLim.Basic
public import OAI.NumberTheory.BSD.C06.Lex.Biprod
public import OAI.NumberTheory.BSD.C06.Lex.Pre
public import OAI.NumberTheory.BSD.C06.Lex.Sec
public import OAI.NumberTheory.BSD.C06.Lex.Cogen
import OAI.NumberTheory.BSD.C06.Lex.Inj
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Admission from cogenerators, and precomposition
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport
open BSD BSD.AG

variable {ι : Type*} {C : ι → Stage} {D : Stage} {P : Transport C D}
variable {S T : LexChart}
variable {F G : ∀ i, LexMod S (C i)} {f g : LexMod S D}

theorem LAdm.pre (h : P.LAdm F) (p : LexChart.Pre T S) :
    P.LAdm fun i => (F i).pre p :=
  fun U => h (p.obj U)

namespace LLink

variable (l : P.LLink F f) (m : P.LLink G g)
variable (p : LexChart.Pre T S)

@[implicit_reducible]
def pre : P.LLink (fun i => (F i).pre p) (f.pre p) where
  app U := l.app (p.obj U)
  rel_map U V a := l.rel_map _ _ (p.map U V a)

theorem pre_app (U : T.Obj) : (l.pre p).app U = l.app (p.obj U) := rfl

variable {l m}

theorem relHom.pre {A a} (r : l.relHom m A a) :
    (l.pre p).relHom (m.pre p) (fun i => (A i).pre p) (a.pre p) :=
  fun _ => r _

theorem relIso.pre {A a} (r : l.relIso m A a) :
    (l.pre p).relIso (m.pre p) (fun i => (A i).pre p) (a.pre p) :=
  fun _ => r _

variable (l) {p} {q : LexChart.Pre T S}

theorem rel_preMap (h : p.Hom q) :
    (l.pre p).relHom (l.pre q) (fun i => (F i).preMap h) (f.preMap h) :=
  fun _ => l.rel_map ..

theorem rel_preIso (e : p.Iso q) :
    (l.pre p).relIso (l.pre q) (fun i => (F i).preIso e) (f.preIso e) :=
  l.rel_preMap e.hom

end LLink

section
variable [P.Exact]

private theorem admit_via_inj {X Y : ∀ i, (C i).Obj}
    (f : ∀ i, X i ⟶ₒ Y i) (hf : ∀ i, Function.Injective (f i))
    (hy : P.adm Y) : P.adm X :=
  P.adm_iso (P.adm_sub hy (fun i => (f i).range)) fun i => ((f i).subIso (hf i) rfl).symm

variable {κ : Type*}

theorem LAdm.of_cogen {U : κ → S.Obj}
    (cog : LexMod.Cogen U)
    (h : ∀ j, P.adm fun i => (F i).obj (U j)) : P.LAdm F := by
  intro V
  obtain ⟨j,n,g,hg⟩ := cog V.vb
  let B : Fin n → S.Obj := fun _ => U j
  apply admit_via_inj (fun i => (F i).map V (.ofVB _) g) (fun i => (F i).map_inj _ _ hg)
  exact P.adm_iso
    (P.adm_pi (A := fun k i => (F i).obj (B k)) fun _ => h j)
    fun i => ((F i).piObjIso B).symm

theorem LAdm.of_vb_cogen {B : κ → VB S.X}
    (cog : VB.Cogen B)
    (h : ∀ j, P.adm fun i => (F i).on (B j)) : P.LAdm F :=
  LAdm.of_cogen (U := fun j => .ofVB (B j)) cog h

end

/-! ## Detection -/

namespace LLink

variable {κ : Type*} [LexCogenAPI] {U : κ → S.Obj}
variable (cog : LexMod.Cogen U) {l : P.LLink F f} {m : P.LLink G g}
include cog

theorem relHom.of_cogen {A : ∀ i, (F i).Hom (G i)} {a : f.Hom g}
    (r : ∀ j, (l.app (U j)).relHom (m.app (U j)) (fun i => (A i).app (U j)) (a.app (U j))) :
    l.relHom m A a := by
  have e : a = l.map m A :=
    LexMod.Hom.cogen_ext _ cog fun j => (r j).unique (l.relMap m A _)
  rw [e]
  exact l.relMap m A

theorem relIso.of_cogen {A : ∀ i, (F i).Iso (G i)} {a : f.Iso g}
    (r : ∀ j, (l.app (U j)).relIso (m.app (U j)) (fun i => (A i).app (U j)) (a.app (U j))) :
    l.relIso m A a :=
  relHom.of_cogen cog (A := fun i => (A i).hom) (a := a.hom) r

theorem ext_cogen {p : P.LLink F f} (e : ∀ j, l.app (U j) = p.app (U j)) : l = p :=
  eq_of_rel_id (relHom.of_cogen cog fun j => by rw [e j]; exact (p.app _).rel_id)

end LLink

end OAI.NumberTheory.ShaFiniteness.Stage.Transport
