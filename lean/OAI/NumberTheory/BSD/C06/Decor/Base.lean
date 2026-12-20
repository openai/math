module

public import OAI.NumberTheory.BSD.C06.Decor.Propagation
public import OAI.NumberTheory.BSD.C06.Decor.Extends
public import OAI.NumberTheory.BSD.C12.Amp.VB
import OAI.NumberTheory.BSD.C06.Lex.Inj
import OAI.NumberTheory.BSD.C12.Amp.Subquot
import OAI.NumberTheory.BSD.C06.Lex.Basic
import OAI.NumberTheory.BSD.C06.Lex.Push
import OAI.NumberTheory.BSD.Cat.ExactCriteria

public section

open OAI.NumberTheory.ShaFiniteness Stage Function

namespace OAI.NumberTheory.BSD.LexMod

open AG

variable {S : LexChart} {C D : Stage} {F G H : LexMod S C}

section

theorem PropLaw.of_line {P} (hP : PropLaw F G P)
    (t : F.Hom G) (h : S.X.HasLines) (L : Line S.X)
    (ht : P _ _ (t.on L.vb)) (U : S.Obj) : P U U (t.app U) := by
  obtain ⟨V,ι,_,_,i,p,hi,hp⟩ := h.subquot U.vb L
  exact hP.of_subquot t (fun _ => .ofVB L.vb) (fun _ => ht) U hi hp

private theorem zeroLaw (hF : F.Exact) : PropLaw F G (fun _ _ a => a = 0) where
  zero _ _ := rfl
  add := by rintro _ _ _ _ rfl rfl; exact zero_add _
  pre := by rintro _ _ _ _ _ rfl; simp
  post := by rintro _ _ _ _ _ rfl; simp
  cancel_pre U V W _ _ hg ha := (Obj.Hom.cancel_right (hF.map_surj U V hg)).mp ha
  cancel_post U V W _ _ hf ha :=
    (Obj.Hom.cancel_left (G.map_inj V W hf)).mp (by simpa using ha)

namespace Hom

theorem ext_line {t t' : F.Hom G} (h : S.X.HasLines) (hF : F.Exact) (L : Line S.X)
    (e : t.on L.vb = t'.on L.vb) : t = t' :=
  ext fun U => sub_eq_zero.mp ((zeroLaw hF).of_line (t-t') h L (sub_eq_zero.mpr e) U)

theorem ext_base {t t' : F.Hom G} (h : S.X.HasLines) (hF : F.Exact)
    (e : t.base = t'.base) : t = t' :=
  ext_line h hF 0 e

theorem idem_iff_base (t : F.Hom F) (h : S.X.HasLines) (hF : F.Exact) :
    t.Idem ↔ t.base.comp t.base = t.base :=
  ⟨Idem.base, fun e => ext_base h hF e⟩

theorem extend_base_eq (t : F.Hom G) (h : S.X.HasLines) (hF : F.Exact) :
    F.extend G t.base = t :=
  ext_base h hF t.base_extends.extend_base

end Hom

theorem Iso.ext_base {e e' : F.Iso G} (h : S.X.HasLines) (hF : F.Exact)
    (he : e.base = e'.base) : e = e' :=
  hom_injective (Hom.ext_base h hF (congrArg Obj.Iso.hom he))

end

theorem Extends.map {f : F.base ⟶ₒ G.base} (hf : F.Extends G f)
    (P : AddFun C D) [P.LExact] :
    (F.push P).Extends (G.push P) (P.map f) := by
  obtain ⟨t,rfl⟩ := hf
  exact (t.push P).base_extends

section

variable (P : AddFun C D) [P.Exact] [P.Faithful]
variable {X Y Z : C.Obj}

private theorem range_cancel_post {g : Y ⟶ₒ Z} (hg : Injective g)
    {a : P.obj X ⟶ₒ P.obj Y} (ha : ∃ b, P.map b = (P.map g).comp a) :
    ∃ b, P.map b = a := by
  obtain ⟨b,hb⟩ := ha
  have k : g.LExact g.range.proj := ⟨hg, g.rexact_range.exact⟩
  have z : g.range.proj.comp b = 0 := by
    apply P.injective_map
    rw [P.map_comp, hb, ← Obj.Hom.assoc, ← P.map_comp, k.exact.comp_zero,
      P.map_zero, P.map_zero, Obj.Hom.zero_comp]
  refine ⟨k.lift b z, (Obj.Hom.cancel_left (P.map_injective hg)).mp ?_⟩
  rw [← P.map_comp, k.comp_lift, hb]

private theorem range_cancel_pre {f : X ⟶ₒ Y} (hf : Surjective f)
    {a : P.obj Y ⟶ₒ P.obj Z} (ha : ∃ b, P.map b = a.comp (P.map f)) :
    ∃ b, P.map b = a := by
  obtain ⟨b,hb⟩ := ha
  have k : f.ker.incl.RExact f := ⟨f.lexact_ker.exact, hf⟩
  have z : b.comp f.ker.incl = 0 := by
    apply P.injective_map
    rw [P.map_comp, hb, Obj.Hom.assoc, ← P.map_comp, k.exact.comp_zero,
      P.map_zero, P.map_zero, Obj.Hom.comp_zero]
  refine ⟨k.desc b z, (Obj.Hom.cancel_right (P.map_surjective hf)).mp ?_⟩
  rw [← P.map_comp, k.desc_comp, hb]

private theorem rangeLaw (hF : F.Exact) :
    PropLaw (F.push P) (G.push P) (fun _ _ a => ∃ b, P.map b = a) where
  zero _ _ := ⟨0,P.map_zero⟩
  add := by rintro _ _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨_,P.map_add a b⟩
  pre := by rintro U V W f _ ⟨a,rfl⟩; exact ⟨_,P.map_comp a (F.map U V f)⟩
  post := by rintro U V W f _ ⟨a,rfl⟩; exact ⟨_,P.map_comp (G.map V W f) a⟩
  cancel_post U V W g _ hg := range_cancel_post P (G.map_inj V W hg)
  cancel_pre U V W f _ hf := range_cancel_pre P (hF.map_surj U V hf)

theorem extends_map_iff (h : S.X.HasLines) (hF : F.Exact) (f : F.base ⟶ₒ G.base) :
    (F.push P).Extends (G.push P) (P.map f) ↔ F.Extends G f := by
  constructor
  · rintro ⟨t,ht⟩
    choose a ha using (rangeLaw P hF).of_line t h 0 ⟨f,ht.symm⟩
    refine ⟨⟨a,?_⟩,?_⟩
    · intro U V g
      apply P.injective_map
      rw [P.map_comp, P.map_comp, ha, ha]
      exact t.naturality U V g
    · exact P.injective_map ((ha _).trans ht)
  · exact fun hf => hf.map P

end

theorem Iso.extends_iff {F' G' : LexMod S C} (e : F.Iso F') (d : G.Iso G')
    (f : F.base ⟶ₒ G.base) :
    F'.Extends G' (d.base.hom.comp (f.comp e.base.symm.hom)) ↔ F.Extends G f := by
  constructor
  · intro h
    have hd : G'.Extends G d.base.symm.hom := d.symm.base_extends
    have h' := hd.comp (h.comp e.base_extends)
    rw [Obj.Hom.assoc, Obj.Hom.assoc, Obj.Iso.symm_hom_comp, Obj.Hom.comp_id,
      ← Obj.Hom.assoc, Obj.Iso.symm_hom_comp, Obj.Hom.id_comp] at h'
    exact h'
  · exact fun h => d.base_extends.comp (h.comp e.symm.base_extends)

theorem Link.extends_map_iff {P : AddFun C D} [P.Exact] [P.Faithful]
    {F' G' : LexMod S D} (l : Link P F F') (m : Link P G G')
    (h : S.X.HasLines) (hF : F.Exact) (f : F.base ⟶ₒ G.base) :
    F'.Extends G' ((l.link _).map (m.link _) f) ↔ F.Extends G f :=
  (Iso.extends_iff l m (P.map f)).trans (LexMod.extends_map_iff P h hF f)

end OAI.NumberTheory.BSD.LexMod
