module

public import OAI.NumberTheory.BSD.C06.Lex.Lax
public import OAI.NumberTheory.BSD.C06.Lex.Scalars

/-!
# Basic properties of lexification

Universal arrows (`LaxMap.Universal`) and comparison; the chosen
`F.lexify P` and `F.lexUnit P`; `Hom.lexify`, `Iso.lexify`.

* `GoodLexification`: lexifies with injective unit, bijective on acyclics.
* `Respectful`: a condition of exactness of `P` at images by `F`, to
  facilitate construction via a site in later files.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.LexMod
open AG ShaFiniteness ShaFiniteness.Stage

variable {S T : LexChart} {C D E : Stage}

section
variable (F : LexMod S C) (P : AddFun C D)

/-- Good unit property. -/
structure GoodLexification : Prop where
  lexifies : F.Lexifies P
  injective (U : S.Obj) : Function.Injective ((F.lexUnit P).app U)
  bijective (U : S.Obj) : F.Acyclic U.vb → Function.Bijective ((F.lexUnit P).app U)

/-- `P ∘ F` respects subbundle injections and acyclic-left sequences. -/
structure Respectful : Prop where
  injective (U V : S.Obj) {f : U.vb ⟶ᵥ V.vb} :
    f.Inj → Function.Injective (P.map (F.map U V f))
  short (U V W : S.Obj) : F.Acyclic U.vb →
    ∀ {f : U.vb ⟶ᵥ V.vb} {g : V.vb ⟶ᵥ W.vb}, VB.SES f g →
      (P.map (F.map U V f)).Short (P.map (F.map V W g))

end

-- Invertibility criterion used here.
theorem app_bijective_of_inverse {F G : LexMod S C} {e : F.Hom G} {r : G.Hom F}
    (h : r.comp e = F.id) (k : e.comp r = G.id) (U) : Function.Bijective (e.app U) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨r.app U,
     fun x => DFunLike.congr_fun (congrArg (fun e => e.app U) h) x,
     fun x => DFunLike.congr_fun (congrArg (fun e => e.app U) k) x⟩

variable {P : AddFun C D} {F F' F'' : LexMod S C} {G H J : LexMod S D}

namespace LaxMap

variable (l : LaxMap P F G)

abbrev «on» (A : VB S.X) : P.obj (F.on A) ⟶ₒ G.on A := l.app _

theorem naturality_hom {A B} (f : A ⟶ᵥ B) :
    (l.on B).comp (P.map (F.hom f)) = (G.hom f).comp (l.on A) :=
  l.naturality _ _ _

theorem naturality_apply (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) (x) :
    l.app V (P.map (F.map U V f) x) = G.map U V f (l.app U x) :=
  DFunLike.congr_fun (l.naturality _ _ _) x

theorem post_post (a : G.Hom H) (b : H.Hom J) :
    (l.post a).post b = l.post (b.comp a) := rfl

@[simp] theorem post_id : l.post G.id = l := rfl

def pre (q : LexChart.Pre T S) : LaxMap P (F.pre q) (G.pre q) :=
  ⟨fun U => l.app (q.obj U), fun _ _ _ => l.naturality _ _ _⟩

def preHom (a : F'.Hom F) : LaxMap P F' G where
  app U := (l.app U).comp (P.map (a.app U))
  naturality U V f := by
    rw [Obj.Hom.assoc, ← P.map_comp, a.naturality, P.map_comp, ← Obj.Hom.assoc, l.naturality]
    rfl

@[simp] theorem preHom_app (a : F'.Hom F) (U) :
    (l.preHom a).app U = (l.app U).comp (P.map (a.app U)) := rfl

theorem preHom_post (a : F'.Hom F) (b : G.Hom H) :
    (l.preHom a).post b = (l.post b).preHom a := rfl

theorem preHom_preHom (a : F'.Hom F) (b : F''.Hom F') :
    (l.preHom a).preHom b = l.preHom (a.comp b) :=
  ext fun U => by rw [preHom_app, preHom_app, preHom_app, Hom.comp_app, P.map_comp, Obj.Hom.assoc]

@[simp] theorem preHom_id : l.preHom F.id = l :=
  ext fun U => by simp

def pull {P' : AddFun C D} (e : P'.NatTrans P) : LaxMap P' F G where
  app U := (l.app U).comp (e.app (F.obj U))
  naturality U V f := by
    rw [Obj.Hom.assoc, e.naturality, ← Obj.Hom.assoc, l.naturality, Obj.Hom.assoc]

def comp {Q : AddFun D E} {K : LexMod S E}
    (m : LaxMap Q G K) (l : LaxMap P F G) : LaxMap (Q.comp P) F K where
  app U := (m.app U).comp (Q.map (l.app U))
  naturality U V f := by
    rw [Obj.Hom.assoc]
    change (m.app V).comp ((Q.map _).comp (Q.map (P.map _))) = _
    rw [← Q.map_comp, l.naturality, Q.map_comp, ← Obj.Hom.assoc, m.naturality, Obj.Hom.assoc]

namespace Universal

variable {l} (hl : l.Universal) {m : LaxMap P F H}

def desc (hl : l.Universal) (m : LaxMap P F H) : G.Hom H :=
  ((hl H).surjective m).choose

theorem post_desc : l.post (hl.desc m) = m :=
  ((hl H).surjective m).choose_spec

theorem desc_app (m : LaxMap P F H) (U) :
    ((hl.desc m).app U).comp (l.app U) = m.app U :=
  congrArg (fun k => k.app U) (hl.post_desc (m := m))

theorem desc_inv (hm : m.Universal) :
    (hm.desc l).comp (hl.desc m) = G.id := by
  apply (hl G).injective
  rw [← post_post, post_desc, post_desc, post_id]

def iso (hl : l.Universal) (hm : m.Universal) : G.Iso H :=
  (hl.desc m).iso (app_bijective_of_inverse (hl.desc_inv hm) (hm.desc_inv hl))

theorem iso_hom (hm : m.Universal) : (hl.iso hm).hom = hl.desc m := rfl

theorem iso_app (hm : m.Universal) (U) :
    ((hl.iso hm).app U).hom.comp (l.app U) = m.app U :=
  hl.desc_app m U

include hl

theorem lexifies : F.Lexifies P := ⟨G,l,hl⟩

/-- Universal arrow is invariant under source isomorphisms. -/
theorem preHom (e : F'.Iso F) : (l.preHom e.hom).Universal := by
  intro J
  constructor
  · intro a b h
    apply (hl J).injective
    have := congrArg (fun m : LaxMap P F' J => m.preHom e.symm.hom) h
    simpa only [preHom_post, preHom_preHom, Iso.hom_comp_symm_hom, preHom_id] using this
  · intro o
    obtain ⟨a,ha⟩ := (hl J).surjective (o.preHom e.symm.hom)
    exact ⟨a, by rw [preHom_post, ha, preHom_preHom, Iso.symm_hom_comp_hom, preHom_id]⟩

end Universal
end LaxMap

theorem Iso.lexifies (e : F.Iso F') (h : F.Lexifies P) : F'.Lexifies P :=
  (h.universal.preHom e.symm).lexifies

theorem Iso.lexifies_iff (e : F.Iso F') : F.Lexifies P ↔ F'.Lexifies P :=
  ⟨e.lexifies, e.symm.lexifies⟩

section functorial

theorem lexify_of_not (h : ¬F.Lexifies P) : F.lexify P = 0 := by
  rw [lexify, lexData, dite_eq_right h]

theorem lexify_subsingleton (h : ¬F.Lexifies P) (U : S.Obj) :
    Subsingleton ((F.lexify P).obj U) := by
  rw [lexify_of_not h]
  infer_instance

/-- Extensionality out of a (possibly totalized) lexification. -/
theorem lexify_ext {a b : (F.lexify P).Hom G}
    (h : F.Lexifies P → ∀ U,
      (a.app U).comp ((F.lexUnit P).app U) = (b.app U).comp ((F.lexUnit P).app U)) :
    a = b := by
  by_cases k : F.Lexifies P
  · exact (k.universal G).injective (LaxMap.ext (h k))
  · ext U x
    have := lexify_subsingleton k U
    rw [show x = 0 from Subsingleton.elim _ _, _root_.map_zero, _root_.map_zero]

open scoped Classical in
/-- Factor through a lexification; zero if not existent. -/
def lexDesc (l : LaxMap P F G) : (F.lexify P).Hom G :=
  if h : F.Lexifies P then h.universal.desc l else 0

theorem Lexifies.lexDesc_app (h : F.Lexifies P) (l : LaxMap P F G) (U) :
    ((lexDesc l).app U).comp ((F.lexUnit P).app U) = l.app U := by
  rw [lexDesc, dite_eq_left h]
  exact h.universal.desc_app ..

/-- Map on lexifications (totalized). -/
def Hom.lexify (e : F.Hom F') (P : AddFun C D) :
    (F.lexify P).Hom (F'.lexify P) :=
  lexDesc ((F'.lexUnit P).preHom e)

theorem Hom.lexify_app_comp (e : F.Hom F') (h : F.Lexifies P) (U) :
    ((e.lexify P).app U).comp ((F.lexUnit P).app U) =
      ((F'.lexUnit P).app U).comp (P.map (e.app U)) :=
  h.lexDesc_app ((F'.lexUnit P).preHom e) U

theorem Hom.lexify_app_apply (e : F.Hom F') (h : F.Lexifies P) (U) (x) :
    (e.lexify P).app U ((F.lexUnit P).app U x) =
      (F'.lexUnit P).app U (P.map (e.app U) x) :=
  DFunLike.congr_fun (e.lexify_app_comp h U) x

theorem id_lexify (F : LexMod S C) (P : AddFun C D) :
    F.id.lexify P = (F.lexify P).id :=
  lexify_ext fun h U => by rw [Hom.lexify_app_comp _ h]; simp

theorem Hom.comp_lexify (d : F'.Hom F'') (e : F.Hom F') (h' : F'.Lexifies P) :
    (d.comp e).lexify P = (d.lexify P).comp (e.lexify P) :=
  lexify_ext fun h U => by
    rw [comp_app, Obj.Hom.assoc, lexify_app_comp e h, ← Obj.Hom.assoc, lexify_app_comp d h',
      lexify_app_comp _ h, comp_app, P.map_comp, Obj.Hom.assoc]

theorem Hom.add_lexify (e d : F.Hom F') (P : AddFun C D) :
    (e + d).lexify P = e.lexify P + d.lexify P :=
  lexify_ext fun h U => by
    rw [lexify_app_comp _ h, add_app, add_app, Obj.Hom.add_comp, lexify_app_comp _ h,
      lexify_app_comp _ h, P.map_add, Obj.Hom.comp_add]

def lexifyAdd (F F' : LexMod S C) (P : AddFun C D) :
    F.Hom F' →+ (F.lexify P).Hom (F'.lexify P) :=
  .mk' (Hom.lexify · P) (fun e d => e.add_lexify d P)

theorem Hom.zero_lexify (F F' : LexMod S C) (P : AddFun C D) :
    (0 : F.Hom F').lexify P = 0 :=
  (F.lexifyAdd F' P).map_zero

variable (P)

theorem Hom.comp_iso_lexify (d : F'.Hom F'') (e : F.Iso F') :
    (d.comp e.hom).lexify P = (d.lexify P).comp (e.hom.lexify P) :=
  lexify_ext fun h _ => by rw [d.comp_lexify _ (e.lexifies h)]

/-- Map on lexifications. Works in the failure case too by invariance
of existence under isomorphism and totalization by zero. -/
def Iso.lexify (e : F.Iso F') : (F.lexify P).Iso (F'.lexify P) :=
  (e.hom.lexify P).iso (app_bijective_of_inverse (r := e.symm.hom.lexify P)
    (by rw [← Hom.comp_iso_lexify, e.symm_hom_comp_hom, id_lexify])
    (by rw [← Hom.comp_iso_lexify, e.hom_comp_symm_hom, id_lexify]))

theorem Iso.lexify_hom (e : F.Iso F') : (e.lexify P).hom = e.hom.lexify P := rfl

theorem Iso.refl_lexify (F : LexMod S C) :
    (Iso.refl F).lexify P = .refl _ :=
  Iso.hom_injective (id_lexify F P)

theorem Iso.trans_lexify (e : F.Iso F') (d : F'.Iso F'') :
    (e.trans d).lexify P = (e.lexify P).trans (d.lexify P) :=
  Iso.hom_injective (Hom.comp_iso_lexify P d.hom e)

theorem Iso.symm_lexify (e : F.Iso F') :
    e.symm.lexify P = (e.lexify P).symm := by
  apply Iso.hom_injective
  have h : (e.lexify P).hom.comp (e.symm.lexify P).hom = (F'.lexify P).id := by
    rw [← trans_hom, ← trans_lexify, symm_trans, refl_lexify, refl_hom]
  have k := congrArg ((e.lexify P).symm.hom.comp ·) h
  rwa [← Hom.assoc, symm_hom_comp_hom] at k

end functorial

section linearity
variable {K : Type} [CommRing K] [Over K S.X]
variable {s : C.Scalars K} {t : D.Scalars K}

theorem IsLinear.lexify (h : F.IsLinear s) (hp : P.Linear s t) :
    (F.lexify P).IsLinear t := by
  apply isLinear_iff.mpr
  refine RingHom.ext fun a => lexify_ext fun _ U => ?_
  rw [scalarInt_app, scalarExt_app, ← (F.lexUnit P).naturality, h.map_scalar,
    hp.map_scalar, t.comm]

end linearity

section leftExact
variable [P.LExact]

def LaxMap.toHom (l : LaxMap P F G) : (F.push P).Hom G :=
  ⟨l.app, l.naturality⟩

def LaxMap.ofHom (e : (F.push P).Hom G) : LaxMap P F G :=
  ⟨e.app, e.naturality⟩

def pushUnit (F : LexMod S C) (P : AddFun C D) [P.LExact] : LaxMap P F (F.push P) :=
  .ofHom (F.push P).id

theorem universal_pushUnit (F : LexMod S C) (P : AddFun C D) [P.LExact] :
    (F.pushUnit P).Universal :=
  fun _ => Function.bijective_iff_has_inverse.mpr ⟨LaxMap.toHom, fun _ => rfl, fun _ => rfl⟩

theorem lexifies_of_lexact (F : LexMod S C) (P : AddFun C D) [P.LExact] :
    F.Lexifies P :=
  (F.universal_pushUnit P).lexifies

theorem lexUnit_bijective_of_lexact
    (F : LexMod S C) (P : AddFun C D) [P.LExact] (U) :
    Function.Bijective ((F.lexUnit P).app U) := by
  have hl := F.universal_pushUnit P
  have hm := (F.lexifies_of_lexact P).universal
  rw [← hl.iso_app hm U]
  exact ((hl.iso hm).app U).bijective

def linkLexify (F : LexMod S C) (P : AddFun C D) [P.LExact] : Link P F (F.lexify P) :=
  (F.lexUnit P).toHom.iso (F.lexUnit_bijective_of_lexact P)

theorem linkLexify_app (F : LexMod S C) (P : AddFun C D) [P.LExact] (U) :
    ((F.linkLexify P).app U).hom = (F.lexUnit P).app U := rfl

theorem linkLexify_rel (P : AddFun C D) [P.LExact] (e : F.Hom F') :
    (F.linkLexify P).relHom (F'.linkLexify P) e (e.lexify P) :=
  fun U => (AddFun.Link.relHom_iff _ _).mpr
    (e.lexify_app_comp (F.lexifies_of_lexact P) U).symm

theorem goodLexification_of_lexact (F : LexMod S C) (P : AddFun C D) [P.LExact] :
    F.GoodLexification P :=
  ⟨F.lexifies_of_lexact P, fun U => (F.lexUnit_bijective_of_lexact P U).injective,
   fun U _ => F.lexUnit_bijective_of_lexact P U⟩

end leftExact

end OAI.NumberTheory.BSD.LexMod
