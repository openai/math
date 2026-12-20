module
public import OAI.NumberTheory.BSD.RADCOM.C06.PP.TensorDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
public import OAI.NumberTheory.BSD.RADCOM.C06.PP.Raw
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Spec
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Fork

/-!
# PP categories: passage to abelization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.PP

open OAI.NumberTheory.HeckeWeil.AR Sheet

variable {Q : Shape} {C D E R : Sheet}

namespace Generators
open Ob Arr Slice Abel

/- Adapted from Cat/Abel/Natural (arbitrary transformations instead of isos). -/

structure Law (j : C.Map D) (H K : D.Map E) [H.PP] [K.PP]
    (a : C.Ob → E.Arr) : Prop where
  on (X) : j.Dom X → (a X :ₒ H.ob (j.ob X) ⟶ K.ob (j.ob X))
  natural (f : C.Arr) : j.Dom f.src → j.Dom f.tgt →
    K.arr (j.arr f) ⊚ a f.src = a f.tgt ⊚ H.arr (j.arr f)
  cuts (X) : j.Dom X → ∀ U, U ≤ (j.ob X).full →
    (a X).map (H.cut U) ≤ K.cut U

variable {j : C.Map D} {H K : D.Map E} [H.Total] [K.Total] [H.PP] [K.PP]

variable {a : C.Ob → E.Arr} (h : Law j H K a)
include h

private lemma atPresentation (P : Presentation j) :
    ∃ g, Over (H.slice P.toSlice) (K.slice P.toSlice) (a P.X) g := by
  refine Span.exists_over ⟨P.valid.map H, P.valid.map K, ?_, ?_, ?_⟩
  · rw [H.host_slice, K.host_slice, P.host_eq]
    exact h.on _ P.dom
  · rw [P.valid.lo_map H, P.valid.lo_map K]
    exact h.cuts _ P.dom _ (P.host_eq ▸ P.valid.lo_le)
  · rw [P.valid.hi_map H, P.valid.hi_map K]
    exact h.cuts _ P.dom _ (P.host_eq ▸ P.valid.hi_le)

private lemma natural_induced {P Q : Presentation j} {f} (hf : P.Induced Q f) {b c}
    (hb : Over (H.slice P.toSlice) (K.slice P.toSlice) (a P.X) b)
    (hc : Over (H.slice Q.toSlice) (K.slice Q.toSlice) (a Q.X) c) :
    K.arr f ⊚ b = c ⊚ H.arr f := by
  obtain ⟨u,hu,o⟩ := hf
  have e := h.natural u (hu.src ▸ P.dom) (hu.tgt ▸ Q.dom)
  rw [hu.src, hu.tgt] at e
  have lhs := (o.map K).comp hb
  rw [e] at lhs
  exact lhs.unique (hc.comp (o.map H))

private lemma natural_local [D.Reg] {P Q : Presentation j} {f} (hf : f :ₒ P.obj ⟶ Q.obj)
    {b c} (hb : Over (H.slice P.toSlice) (K.slice P.toSlice) (a P.X) b)
    (hc : Over (H.slice Q.toSlice) (K.slice Q.toSlice) (a Q.X) c) :
    K.arr f ⊚ b = c ⊚ H.arr f := by
  obtain ⟨R,e,l,r⟩ := Presentation.fork hf
  obtain ⟨g,hg⟩ := atPresentation h R
  have t : g.tgt = K.ob P.obj := hg.obj.tgt.trans (congrArg K.ob e)
  have eq := natural_induced h l hg hb
  rw [H.arr_idT, K.arr_idT, id_comp t, comp_id (show b.src = H.ob P.obj from hb.obj.src)] at eq
  exact eq ▸ natural_induced h r hg hc

lemma extend [D.Reg] [j.Spans] :
    ∃ η : H.Trans K, ∀ X, j.Dom X → η.app (j.ob X) = a X := by
  choose P ep using Presentation.exists_obj j
  choose b hb using fun Y => atPresentation h (P Y)
  have on (Y) : b Y :ₒ H.ob Y ⟶ K.ob Y := by
    have e := (hb Y).obj
    rw [H.obj_slice, K.obj_slice, ep] at e
    exact e
  let η : H.Trans K := {
    dom := fun _ => K.dom_all _
    app := b
    on := on
    natural' := fun f _ _ =>
      natural_local h ⟨(ep _).symm,(ep _).symm⟩ (hb f.src) (hb f.tgt) }
  refine ⟨η, ?_⟩
  intro X d
  have ax : Over (H.slice (Presentation.gen d).toSlice) (K.slice (Presentation.gen d).toSlice)
      (a (Presentation.gen d).X) (a X) := by
    change Over (H.slice (j.ob X).whole) (K.slice (j.ob X).whole) (a X) (a X)
    rw [H.slice_whole (H.dom_all _), K.slice_whole (K.dom_all _)]
    exact over_whole (h.on _ d)
  have eq := natural_local h (f := (j.ob X).id) ⟨(ep _).symm,rfl⟩ (hb (j.ob X)) ax
  rw [K.arr_idT, H.arr_idT, id_comp (on _).tgt, comp_id (h.on _ d).src] at eq
  exact eq

end Generators


namespace Generated
variable {c : Rep Q C} (g : Generated c)
    (j : C.Map D) [j.Total] [j.PP] [j.Spans]
    {F G : D.Map E} [F.Total] [G.Total] [F.PP] [G.PP]

include g

lemma trans_abel [D.Reg] [j.Embeds]
    {m} (h : ((c.map j).map F).Hom ((c.map j).map G) m) :
    ∃ η : F.Trans G, ∀ x, η.app ((c.map j).ob x) = m x := by
  obtain ⟨θ,a⟩ := g.trans (F := F.comp j) (G := G.comp j) h
  have l : Generators.Law j F G θ.app := {
    on X _ := θ.on X
    natural f _ _ := θ.natural' f (by simp) (by simp)
    cuts X d U hu := by
      obtain ⟨V,hv,rfl⟩ := Map.CutSurj.cut_surj X d U hu
      exact g.pres θ X (by simp) V hv
  }
  obtain ⟨η,t⟩ := Generators.extend l
  exact ⟨η,fun x => (t _ (by simp)).trans (a x)⟩

omit [j.PP] in
lemma trans_ext_abel [AbelTheory]
    {η θ : F.Trans G} (h : ∀ x, η.app ((c.map j).ob x) = θ.app ((c.map j).ob x)) :
    η = θ := by
  have e : η.pre j = θ.pre j := g.trans_ext h
  exact AbelTheory.trans_ext j fun X _ => congrArg (fun t => t.app X) e

end Generated

def times (k : ℝ) (q : C.Charge) : C.Charge where
  eval U := k * q U
  zero := by rw [q.zero, mul_zero]
  val U V := by rw [← mul_add, q.val, mul_add]
  map f U hu := by rw [← mul_add, q.map f hu]

lemma Rep.Valid.pres_cost [C.Length] [D.Length] {c : Rep Q C} (h : c.Valid) (F : C.Map D)
    [F.Total] [F.PP] [F.LengthPreserving] (t) :
    (c.map F).cost t = c.cost t := by
  rw [h.cost_map_cut F 1, one_mul]
  intro _ _ hu
  rw [one_mul]; exact F.len_cut (by simp) hu

namespace Raw

variable [AbelTheory] [C.Length] [D.Ab] [D.Length] {c : Rep Q C}
    (j : C.Map D) [j.Total] [j.PP] [j.Spans] [j.Embeds] [j.LengthPreserving]

lemma factor [E.Length] (g : Generated c) (F : D.Map E) [F.Total] [F.PP]
    {k} (h : ∀ t, ((c.map j).map F).cost t = k * c.cost t)
    (A : D.Ob) : (F.ob A).rk = k * A.rk := by
  have t : F.pullCharge (Length.charge E) = times k (Length.charge D) := by
    apply (AbelTheory.charge j (times k (Length.charge C))).unique
    · intro X U d hu
      rw [F.pullCharge_apply _ (j.cut_le_fullT hu)]
      exact g.scale (F := F.comp j) h hu
    · intro X U d hu
      exact congrArg (k * ·) (j.len_cut d hu)
  have a := F.obj_pullCharge (Length.charge E) A
  rw [t] at a
  exact a.symm

lemma free [R.Length] [j.StrictAdd] {e : Rep Q R} (h : Raw e c)
    (inj : Function.Injective j.ob) : Free e (c.map j) where
  valid := h.valid.map _
  cost t := (h.valid.pres_cost _ t).trans (h.cost t)
  spans S := by
    obtain ⟨A,_,P,i,p,t⟩ := j.presents S
    obtain ⟨X,rfl⟩ := h.bij.2 A
    have o (Y) : (c.map j).obj Y = j.ob (c.obj Y) := by
      induction Y with
      | leaf => simp
      | plus _ _ ih jh => rw [Rep.obj, ih, jh, Rep.obj, j.ob_plusT]
    exact ⟨X,P,i,p,by rw [o]; exact t⟩
  extend {E} _ _ _ {d} v k costs := by
    have l : Scales c d k := ⟨h.valid, v, fun t => by rw [costs, h.cost]⟩
    obtain ⟨G,_,_,_,rfl⟩ := h.extend l
    obtain ⟨F,ft,fp,t⟩ := AbelTheory.extend j G inj.injOn (by simp)
    have r : (c.map j).map F = c.map G := by
      apply Rep.ext
      · funext x; exact t.ob _ (by simp)
      · funext x y p; exact t.arr _ (by simp) (by simp)
    exact ⟨F,ft,fp,r,factor j h.toGenerated F fun t => r ▸ l.cost t⟩
  trans _ _ := h.toGenerated.trans_abel j
  trans_ext := h.toGenerated.trans_ext_abel j

end Raw

lemma Braid.Strict.map [Monoid Q.Lane] {M : Braid Q}
    [C.Tensor] [D.Tensor] {c : Rep Q C} (s : M.Strict c)
    (j : C.Map D) [j.Total] [j.Sym] [j.StrictMul] :
    M.Strict (c.map j) where
  one := by rw [Rep.map_ob, s.one, j.ob_one]
  mul _ _ := by simp [s.mul, j.ob_mulT]
  left _ _ _ _ := by rw [Rep.map_arr, s.left, j.arr_mulT, j.arr_idT]; rfl
  right _ _ := by rw [Rep.map_arr, s.right, j.arr_mulT, j.arr_idT]; rfl
  swap _ _ := by rw [Rep.map_arr, s.swap, j.arr_swapT]; rfl

variable [AbelTheory] [R.Length] {e : Rep Q R}

section
variable [C.Length] [C.Ranked] {c : Rep Q C}

lemma Raw.abel (h : Raw e c) :
    ∃ (B : Sheet) (_ : B.Ab) (_ : B.Length) (_ : B.Ranked)
      (j : C.Map B) (_ : j.Total) (_ : j.PP) (_ : j.LengthPreserving),
      Free e (c.map j) := by
  obtain ⟨B,ab,j,t,p,_,_,_,i⟩ := AbelTheory.abel C
  obtain ⟨l,pres⟩ := AbelTheory.length j
  exact ⟨B,ab,l, AbelTheory.ranked j,j,t,p,pres,h.free j i⟩

lemma Raw.result [Monoid Q.Lane] {M : Braid Q}
    (h : Raw e c) [C.Tensor] [C.Rectangle] [C.PureRects] [C.ProductLength]
    (s : M.Strict c) :
    ∃ (B : Sheet) (_ : B.Ab) (_ : B.Length) (_ : B.Ranked)
      (_ : B.Tensor) (_ : B.Rectangle) (_ : B.Biexact) (_ : B.ProductLength)
      (b : Rep Q B), Free e b ∧ M.Strict b := by
  obtain ⟨B,ab,t,r,_,j,_,_,_,_,_,_,_,_,_,i,exact'⟩ := AbelTheory.tensor C
  have be := exact' inferInstance
  obtain ⟨l,_⟩ := AbelTheory.length j
  exact ⟨B,ab,l, AbelTheory.ranked j,t,r,be, AbelTheory.product_length j,
    c.map j, h.free j i, s.map j⟩

end

lemma free [R.Ranked] (h : e.Valid) (z : ∃ x, (e.ob x).rk = 0) :
    ∃ (B : Sheet) (_ : B.Ab) (_ : B.Length) (_ : B.Ranked) (b : Rep Q B), Free e b := by
  obtain ⟨C,_,_,c,k⟩ := raw h z
  obtain ⟨B,ab,l,r,j,_,_,_,t⟩ := k.abel
  exact ⟨B,ab,l,r,c.map j,t⟩

end OAI.NumberTheory.BSD.RADCOM.C06.PP
