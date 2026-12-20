module
public import OAI.NumberTheory.BSD.RADCOM.C03.Strict.Add
public import OAI.NumberTheory.BSD.RADCOM.Cat.Relabel
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Reflection

/-!
# Relabeling on normalized labels

Construct the new sheet, equivalence back, and roof; prove the
comparison and renaming principles. Here we only need the pointwise
action (`generic`) of the new generic-fiber functor.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.SF
open Sheet Sheet.Ob Sheet.Arr


theorem bot_of_mono {C : Sheet} {X Y} {f : C.Arr}
    (t : f :ₒ X ⟶ Y) (m : f.Mono) (h : Y.full = ⊥) : X.full = ⊥ := by
  have z : f.map X.full ≤ Y.full := by wt
  rw [h, le_bot_iff, ← f.map_bot] at z
  exact (m.map_inj (by wt) bot_le).mp z

namespace New
open Label

variable (W : Coh) [Std W]

def relabel : W.C.Relabel (Label W) where
  ob x := x.l.src
  zero := 0
  plus x y := x ⊞ y
  split := Label.addator
  full_zero := by
    obtain ⟨f,h⟩ := cmp_zero (W := W)
    exact bot_of_mono h.on h.iso.mono (by simp)
  on_split _ _ := by wt
  iso_split _ _ := by wt

def D : Sheet := (relabel W).sheet
def J : (D W).Map W.C := (relabel W).F

instance : (J W).Total := inferInstanceAs (relabel W).F.Total
instance : (J W).PP := inferInstanceAs (relabel W).F.PP


instance : (J W).IsEquiv := by
  apply (relabel W).isEquiv
  intro Y
  obtain ⟨x,f,h⟩ := exists_label (W.η.link Y)
  exact ⟨x,f,⟨h.on.src, by rwₒ [h.on.tgt,Map.src_link]⟩,h.iso⟩

variable {W}

def lab (X : (D W).Ob) : Label W := X
def obj (x : Label W) : (D W).Ob := x

theorem lab_obj (x : Label W) : lab (obj x) = x := rfl
theorem obj_lab (X : (D W).Ob) : obj (lab X) = X := rfl

variable (X Y : (D W).Ob)

theorem lab_add : lab (X ⊞ Y) = lab X ⊞ lab Y := rfl
@[wt] theorem J_ob : (J W).ob X = (lab X).l.src := rfl

theorem J_fst :
    (J W).arr (X.fst Y) =
    (lab X).l.src.fst (lab Y).l.src ⊚ addator (lab X) (lab Y) :=
  (relabel W).F_fst X Y

theorem J_snd :
    (J W).arr (X.snd Y) =
    (lab X).l.src.snd (lab Y).l.src ⊚ addator (lab X) (lab Y) :=
  (relabel W).F_snd X Y


theorem J_addator : (J W).addator X Y = addator (lab X) (lab Y) := by
  apply tgt_plus_ext (X := (J W).ob X) (Y := (J W).ob Y) (by wt) (by wt)
  · rw [Map.fst_addator, J_fst, J_ob, J_ob]
  · rw [Map.snd_addator, J_snd, J_ob, J_ob]

def roof : (D W).Arr := (J W).liftArr (obj (lab X).top) X (lab X).p

@[wt] theorem src_roof : (roof X).src = obj (lab X).top := Map.src_liftArr ..
@[wt] theorem tgt_roof : (roof X).tgt = X := Map.tgt_liftArr ..

theorem J_roof : (J W).arr (roof X) = (lab X).p :=
  (J W).arr_liftArr (by wt) (by wt) (lab X).on

theorem roof_src : W.Bundle ((J W).ob (roof X).src) := by
  rw [src_roof, J_ob, lab_obj]
  exact (lab X).bundle_top

theorem roof_epi : (roof X).Epi := by
  rwₒ [← (J W).epi_arr_iff, J_roof]
  exact (lab X).epi

theorem roof_id (b : W.Bundle ((J W).ob X)) : roof X = X.id := by
  rw [J_ob] at b
  have : obj (lab X).top = X := by rw [top_eq b, obj_lab]
  apply Map.Faithful.inj (F := J W) (by wt) (by wt) (by wt)
  rwₒ [J_roof,p_eq b,Map.arr_id,J_ob]


theorem roof_add : roof (X ⊞ Y) = roof X ⊞ roof Y := by
  obtain ⟨e,s⟩ := Label.roof_add (lab X) (lab Y)
  have : obj (lab (X ⊞ Y)).top = obj (lab X).top ⊞ obj (lab Y).top := congrArg obj e
  apply Map.Faithful.inj (F := J W) (by wt) (by wt) (by wt)
  have h := (J W).addator_plus (f := roof X) (g := roof Y) (by wt) (by wt) (by wt) (by wt)
  rw [tgt_roof, tgt_roof] at h
  apply ((J W).iso_addator (X := X) (Y := Y) (by wt) (by wt)).mono.cancel
    (by wt) (by wt)
  rw [h, J_roof, J_roof, J_roof, J_addator, J_addator, src_roof, src_roof, lab_add,
    lab_obj, lab_obj, s]

def generic (f : (D W).Arr) : W.G.Arr :=
  (lab f.src).l.arr (lab f.tgt).l ((J W).arr f)

theorem generic_fst :
    generic (X.fst Y) = (lab X).l.tgt.fst (lab Y).l.tgt := by
  have c := cmp_addator (lab X) (lab Y)
  rwₒ [generic, J_fst, src_fst, tgt_fst, lab_add,
    Map.Link.arr_comp _ _ _ c.on, Map.Link.arr_fst, c.eq, c.tgt, comp_id]


theorem generic_snd :
    generic (X.snd Y) = (lab X).l.tgt.snd (lab Y).l.tgt := by
  have c := cmp_addator (lab X) (lab Y)
  rwₒ [generic, J_snd, src_snd, tgt_snd, lab_add,
    Map.Link.arr_comp _ _ _ c.on, Map.Link.arr_snd, c.eq, c.tgt, comp_id]

theorem generic_zero : (lab (0 : (D W).Ob)).l.tgt = 0 := by
  obtain ⟨f,h⟩ := cmp_zero (W := W)
  exact h.tgt.trans (Map.Link.tgt_zero _)

theorem compare {f : (D W).Arr} (i : f.Iso)
    (g : generic f = (lab f.src).l.tgt.id)
    (q : ¬W.Bundle ((J W).ob f.src) → f ⊚ roof f.src = roof f.tgt) :
    f = f.src.id := by
  have c : Comp (lab f.src).l (lab f.tgt).l ((J W).arr f) := ⟨by wt, by wt, g⟩
  obtain ⟨e,s⟩ := Label.compare c (fun nb => by
    have h := q nb
    constructor
    · simpa only [src_comp, src_roof, lab_obj] using
        congrArg (fun a => lab a.src) h
    · rwₒ [← J_roof, ← Map.arr_comp, h, J_roof])
  have : f.src = f.tgt := congrArg obj e
  apply Map.Faithful.inj (F := J W) (by wt) (by wt) (by wt)
  rwₒ [s, Map.arr_id,J_ob]


theorem rename {p : (D W).Arr} {i : W.G.Arr}
    (e : p.Epi) (b : W.Bundle ((J W).ob p.src))
    (hi : i.Iso) (s : i.src = (lab p.tgt).l.tgt) :
    ∃ f : (D W).Arr, f.src = p.tgt ∧ f.Iso ∧ generic f = i ∧
      (¬W.Bundle ((J W).ob p.tgt) → f ⊚ p = roof f.tgt) := by
  let m : W.η.Link := ⟨(lab p.tgt).l.src, i.tgt, by wt,
    i ⊚ (lab p.tgt).l.iso, by wt, by wt⟩
  have ms : m.src = (lab p.tgt).l.src := rfl
  obtain ⟨x,k,c,r⟩ := Label.rename m (lab p.src) ((J W).arr p)
    (by wt) b (by wt)
  have t := c.inv.on
  obtain ⟨f,u,h⟩ := (J W).arr_surj (X := p.tgt) (Y := obj x) (by wt) (by wt)
    (g := k.inv) (by rw [J_ob,J_ob,lab_obj,← ms]; exact t)
  refine ⟨f,u.src,?_,?_,?_⟩
  · rwₒ [← (J W).iso_arr_iff, h]
    exact c.inv.iso
  · rw [generic, h, u.src, u.tgt, lab_obj]
    exact Map.Link.arr_eq _ _ (by wt) s c.inv.iso_sq.symm

  · intro nb
    obtain ⟨a,q⟩ := r nb
    have : obj (lab f.tgt).top = p.src := by rw [u.tgt,lab_obj,a,obj_lab]
    apply Map.Faithful.inj (F := J W) (by wt) (by wt) (by wt)
    have tk := c.on
    rwₒ [Map.arr_comp,h,← q,← comp_assoc,c.iso.inv_comp,id_comp,J_roof,u.tgt,lab_obj]

end New
end OAI.NumberTheory.BSD.RADCOM.Coh.SF
