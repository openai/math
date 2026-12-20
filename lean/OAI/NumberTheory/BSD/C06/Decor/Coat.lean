module

public import OAI.NumberTheory.BSD.C06.Decor.IntegralCogen
public import OAI.NumberTheory.BSD.C06.Decor.StrictOps
public import OAI.NumberTheory.BSD.C06.Lex.Biprod
import OAI.NumberTheory.BSD.AG.VB.Subquot
import OAI.NumberTheory.BSD.Cat.ExactCriteria

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD
open AG

variable {S : LexChart} {A : AC} {F : LexMod S A.G}

section pi

variable {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → S.Obj)

private abbrev entries := fun i => (u i).vb
private abbrev total : S.Obj := .ofVB (VB.pi (entries u))

private theorem pi_inv_single (F : LexMod S A.G) (i : ι) :
    (F.piObjIso u).symm.hom.comp (single _ i) =
      F.map (u i) (total u) (VB.single (entries u) i) := by
  ext x
  apply (F.piObjIso u).injective
  rw [Obj.Hom.comp_apply, Iso.hom_apply, Iso.apply_symm_apply]
  funext j
  rw [F.piObjIso_apply, ← F.map_comp_apply]
  by_cases h : j = i
  · subst j; rw [VB.proj_single, F.map_id]; simp
  · rw [VB.proj_single_of_ne _ h, F.map_zero]
    simp [h]

public theorem BLex.Form.transport_piObjIso (m : BLex.Form A F) (u : ι → S.Obj) :
    (m.on (VB.pi (fun i => (u i).vb))).transport (F.piObjIso u) =
      AC.Form.pi (fun i => m.obj (u i)) := by
  rw [AC.Form.transport_eq_iff, AC.Form.integral_pi_iff,
    AC.Form.pi_integral_iff]
  exact ⟨fun i => m.map_integral (total u) (u i) (VB.proj _ i),
    fun i => pi_inv_single u F i ▸ m.map_integral (u i) (total u) (VB.single (entries u) i)⟩

namespace AC.Decor

variable {D : A.Decor} [D.Lawful]

private noncomputable def sumMark (x : ∀ i, D.Mark (F.obj (u i))) :
    D.Mark (F.obj (total u)) :=
  (Mark.pi x).transport (F.piObjIso u).symm

variable (x : ∀ i, D.Mark (F.obj (u i)))

private theorem form_sumMark {m : BLex.Form A F}
    (hm : ∀ i, (x i).form = m.obj (u i)) :
    (sumMark u x).form = m.obj (total u) := by
  simp only [sumMark, Mark.form_transport, Mark.form_pi, hm,
    ← m.transport_piObjIso u, Form.transport_transport_symm]

private theorem push_sumMark {E : A.Decor} [E.Lawful] (p : D.Push E) [p.Lawful] :
    p.map (sumMark u x) = sumMark u (fun i => p.map (x i)) := by
  rw [sumMark, p.map_transport, p.map_pi]
  rfl

private theorem to_sumMark (U : S.Obj) (y : D.Mark (F.obj U))
    (f : U.vb ⟶ᵥ (total u).vb)
    (h : ∀ i, y.Allows (x i) (F.map U (u i) ((VB.proj _ i).comp f))) :
    y.Allows (sumMark u x) (F.map U (total u) f) := by
  rw [sumMark, Mark.allows_transport_iff, Iso.symm_symm, Mark.allows_pi_iff]
  intro i
  specialize h i
  rw [F.map_comp U (total u) (u i)] at h
  exact h

private theorem from_sumMark (U : S.Obj) (y : D.Mark (F.obj U))
    (f : (total u).vb ⟶ᵥ U.vb)
    (h : ∀ i, (x i).Allows y (F.map (u i) U (f.comp (VB.single (entries u) i)))) :
    (sumMark u x).Allows y (F.map (total u) U f) := by
  rw [sumMark, Mark.transport_allows_iff, Mark.pi_allows_iff]
  intro i
  rw [Hom.assoc, pi_inv_single, ← F.map_comp]
  exact h i

end AC.Decor
end pi

namespace AC.Decor

variable {I : Type*} {D : A.Decor} [D.Lawful]

section existence

private structure Setup (m : BLex.Form A F) (I : Type*) (D : A.Decor) where
  b : I → S.Obj
  mark : ∀ i, D.Mark (F.obj (b i))
  cogen : LexMod.Cogen b
  form : ∀ i, (mark i).form = m.obj (b i)
  allows : ∀ i j f, (mark i).Allows (mark j) (F.map (b i) (b j) f)

namespace Setup

variable {m : BLex.Form A F} (s : Setup m I D)

private structure Pass (U : S.Obj) (x : D.Mark (F.obj U)) : Prop where
  form : x.form = m.obj U
  allows : ∀ i f, x.Allows (s.mark i) (F.map U (s.b i) f)

private structure Target (U : S.Obj) (x : D.Mark (F.obj U)) : Prop
    extends s.Pass U x where
  receive : ∀ V (y : D.Mark (F.obj V)), s.Pass V y →
    ∀ f, y.Allows x (F.map V U f)

omit [D.Lawful] in
private theorem target (i : I) : s.Target (s.b i) (s.mark i) where
  form := s.form i
  allows := s.allows i
  receive _ _ h := h.allows i

private theorem target_sum {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → S.Obj)
    (hx : ∀ i, ∃ x, s.Target (u i) x) :
    ∃ z, s.Target (total u) z := by
  choose x h using hx
  refine ⟨sumMark u x, {
    form := form_sumMark u x fun i => (h i).form
    allows j f := from_sumMark u x _ _ f fun i => (h i).allows j _
    receive V y hy f := to_sumMark u x V y f fun i => (h i).receive V y hy _
  }⟩

private theorem target_embed (U : VB S.X) :
    ∃ (V : S.Obj) (y : D.Mark (F.obj V)) (i : U ⟶ᵥ V.vb), s.Target V y ∧ i.Inj := by
  obtain ⟨j,n,i,hi⟩ := s.cogen U
  obtain ⟨z,hz⟩ := s.target_sum (fun _ : Fin n => s.b j) fun _ => ⟨_,s.target j⟩
  exact ⟨_,z,i,hz,hi⟩

variable {s}

private theorem upgrade (U : S.Obj) {x} (hx : s.Pass U x) :
    s.Target U x where
  toPass := hx
  receive V y hy f := by
    obtain ⟨W,z,i,hz,hi⟩ := s.target_embed U.vb
    have e : x.form.Embeds z.form (F.map U W i) := by
      rw [hx.form, hz.form]
      exact m.embeds_map U W hi
    apply (hz.receive U x hx i).cancel_mono e
    rw [← F.map_comp]
    exact hz.receive V y hy _

private theorem unique (U : S.Obj) {x x'} (hx : s.Pass U x) (hx' : s.Pass U x') : x = x' := by
  refine Mark.eq_of_form_of_allows (hx.form.trans hx'.form.symm) ?_
  rw [← F.map_id]
  exact (upgrade U hx').receive U x hx _

variable (U : S.Obj) (h : m.Acyclic U.vb)
include h

private theorem kernel {V : S.Obj} {y} (hy : s.Target V y)
    {i : U.vb ⟶ᵥ V.vb} (hi : i.Inj) :
    ∃ x : D.Mark (F.obj U), x.form = m.obj U ∧ x.Allows y (F.map U V i) := by
  obtain ⟨Q,p,hp⟩ := hi.coker
  let Q' : S.Obj := .ofVB Q
  obtain ⟨W,z,j,hz,hj⟩ := s.target_embed Q
  have hj' := m.embeds_map Q' W hj
  have hd : y.form.IsStrict z.form (F.map V W (j.comp p)) := by
    rw [hy.form, hz.form, F.map_comp V Q' W, hj'.strict_comp_iff]
    exact (h.map_projects V Q' hp).strict
  have ex : (F.map U V i).LExact (F.map V W (j.comp p)) := by
    have e := F.map_ses U V Q' hp
    rw [F.map_comp V Q' W]
    exact ⟨e.injective, (Obj.Hom.exact_comp_left hj'.injective).mpr e.exact⟩
  obtain ⟨x,a,he⟩ := (hz.receive V y hy.toPass _).exists_ker hd ex
  rw [hy.form] at he
  exact ⟨x,he.eq (m.embeds_map U V hi),a⟩

variable (s)

private theorem exists_pass : ∃ x, s.Pass U x := by
  obtain ⟨V,y,i,hy,hi⟩ := s.target_embed U.vb
  obtain ⟨x,hx,a⟩ := kernel U h hy hi
  refine ⟨x,hx,?_⟩
  intro j f
  -- Joint embedding by i and f.
  let u : Bool → S.Obj := fun
    | false => V
    | true => s.b j
  let W := total u
  let g : ∀ k, U.vb ⟶ᵥ (u k).vb
    | false => i
    | true => f
  let p : W.vb ⟶ᵥ V.vb := VB.proj (entries u) false
  let q : W.vb ⟶ᵥ (s.b j).vb := VB.proj (entries u) true
  let r : U.vb ⟶ᵥ W.vb := VB.Hom.pi g
  have ep : p.comp r = i := VB.proj_pi g false
  have eq : q.comp r = f := VB.proj_pi g true
  have hr : r.Inj := VB.Hom.Inj.of_comp (g := p) (by rwa [ep])
  obtain ⟨z,hz⟩ := s.target_sum u (by rintro (_|_); exact ⟨_,hy⟩; exact ⟨_,s.target j⟩)
  obtain ⟨x',hx',a'⟩ := kernel U h hz hr
  have e : x = x' := by
    symm
    refine Mark.eq_of_form_of_allows (hx'.trans hx.symm) ?_
    apply a.cancel_mono (by rw [hx,hy.form]; exact m.embeds_map U V hi)
    rw [Obj.Hom.comp_id, ← ep, F.map_comp U W V]
    exact (hy.receive W z hz.toPass p).comp a'
  rw [e, ← eq, F.map_comp U W (s.b j)]
  exact (hz.allows j q).comp a'

end Setup

public theorem Coat.exists_of_cogen (m : BLex.Form A F) {b : I → S.Obj}
    (hb : LexMod.Cogen b) (x : ∀ i, D.Mark (F.obj (b i)))
    (hx : ∀ i, (x i).form = m.obj (b i))
    (ha : ∀ i j f, (x i).Allows (x j) (F.map (b i) (b j) f)) :
    ∃ c : D.Coat m, ∀ i h, c.obj (b i) h = x i := by
  let s : Setup m I D := ⟨b,x,hb,hx,ha⟩
  choose y hy using fun U h => s.exists_pass U h
  exact ⟨{
    obj := y
    form_obj U h := (hy U h).form
    map_allows U V h k := (Setup.upgrade V (hy V k)).receive U _ (hy U h)
  }, fun i h => Setup.unique _ (hy _ h) (s.target i).toPass⟩

public theorem Lift.exists_of_cogen {m : BLex.Form A F} (hm : m.Exact)
    {b : I → S.Obj} (hb : LexMod.Cogen b) (x : ∀ i, D.Mark (F.obj (b i)))
    (hx : ∀ i, (x i).form = m.obj (b i))
    (ha : ∀ i j f, (x i).Allows (x j) (F.map (b i) (b j) f)) :
    ∃ d : D.Lift F, d.form = m ∧ ∀ i, d.obj (b i) = x i := by
  obtain ⟨c,hc⟩ := Coat.exists_of_cogen m hb x hx ha
  exact ⟨c.lift hm,c.form_lift hm, fun i => hc i _⟩

end existence

namespace Coat

variable {m : BLex.Form A F} (c : D.Coat m)
variable {E : A.Decor} [E.Lawful] (p : D.Push E) [p.Lawful]
variable {b : I → S.Obj} (hb : LexMod.Cogen b)
    (ha : ∀ i, m.Acyclic (b i).vb)

private theorem pushed
    {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → S.Obj)
    (hu : ∀ i, m.Acyclic (u i).vb) (U : S.Obj) (h : m.Acyclic U.vb)
    {f : U.vb ⟶ᵥ (total u).vb} (hf : f.Inj) :
    let x := p.map (c.obj U h)
    let y := sumMark u fun i => p.map (c.obj (u i) (hu i))
    x.Allows y (F.map U (total u) f) ∧
    x.form.Embeds y.form (F.map U (total u) f) := by
  let z := fun i => c.obj (u i) (hu i)
  have a := to_sumMark u z U (c.obj U h) f (fun i => c.map_allows ..)
  dsimp only
  rw [← push_sumMark]
  refine ⟨p.allows a,p.embeds a ?_⟩
  rw [c.form_obj, form_sumMark u z (fun _ => c.form_obj ..)]
  exact m.embeds_map _ _ hf

include hb

/-- Agreement of a form with pushing a coat is detected on
cogenerators in the acyclic locus. -/
public theorem push_form_eq_of_cogen (n : BLex.Form A F)
    (he : ∀ i, (p.map (c.obj (b i) (ha i))).form = n.obj (b i))
    (U : S.Obj) (h : m.Acyclic U.vb) :
    (p.map (c.obj U h)).form = n.obj U := by
  obtain ⟨i,k,f,hf⟩ := hb U.vb
  let u : Fin k → S.Obj := fun _ => b i
  have e := (c.pushed p u (fun _ => ha i) U h hf).2
  rw [form_sumMark u _ (fun _ => he i)] at e
  exact e.eq (n.embeds_map _ _ hf)

public theorem push_eq_of_cogen
    {D' : A.Decor} [D'.Lawful] {m' : BLex.Form A F} (c' : D'.Coat m')
    (p' : D'.Push E) [p'.Lawful] (ha' : ∀ i, m'.Acyclic (b i).vb)
    (he : ∀ i, p.map (c.obj (b i) (ha i)) = p'.map (c'.obj (b i) (ha' i)))
    (U : S.Obj) (h : m.Acyclic U.vb) (h' : m'.Acyclic U.vb) :
    p.map (c.obj U h) = p'.map (c'.obj U h') := by
  obtain ⟨i,k,f,hf⟩ := hb U.vb
  let u : Fin k → S.Obj := fun _ => b i
  obtain ⟨a,e⟩ := c.pushed p u (fun _ => ha i) U h hf
  obtain ⟨a',e'⟩ := c'.pushed p' u (fun _ => ha' i) U h' hf
  have eq : (fun j => p.map (c.obj (u j) (ha i))) =
      (fun j => p'.map (c'.obj (u j) (ha' i))) :=
    funext fun _ => he i
  rw [eq] at a e
  exact Mark.eq_of_embeds a e a' e'

public theorem ext_cogen {c c' : D.Coat m}
    (he : ∀ i, c.obj (b i) (ha i) = c'.obj (b i) (ha i)) :
    c = c' :=
  ext fun U h => c.push_eq_of_cogen (.id D) hb ha c' (.id D) ha he U h h

end Coat
end AC.Decor
end OAI.NumberTheory.BSD
