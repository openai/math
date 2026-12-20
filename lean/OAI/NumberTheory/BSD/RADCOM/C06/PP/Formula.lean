module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Display
public import OAI.NumberTheory.BSD.RADCOM.Cat.Hom
public import OAI.NumberTheory.BSD.RADCOM.Cat.ImageAdd
public import OAI.NumberTheory.BSD.RADCOM.C06.PP.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

/-!
# Normal forms for PP cut formulas and price comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.PP

open OAI.NumberTheory.HeckeWeil.AR Sheet

variable {Q : Shape} {X Y Z : Tree Q} {C D : Sheet} {e : Rep Q C}

namespace Wire

def pair (f : Wire X Y) (g : Wire X Z) : Wire X (.plus Y Z) :=
  .add (.comp (.inl ..) f) (.comp (.inr ..) g)

def copair (f : Wire X Z) (g : Wire Y Z) : Wire (.plus X Y) Z :=
  .add (.comp f (.fst ..)) (.comp g (.snd ..))

def plus {W} (f : Wire X Y) (g : Wire Z W) : Wire (.plus X Z) (.plus Y W) :=
  .pair (.comp f (.fst ..)) (.comp g (.snd ..))

end Wire

namespace Rep.Valid
variable (h : e.Valid)
include h

lemma pair (f : Wire X Y) (g : Wire X Z) :
    e.eval (f.pair g) = (e.eval f).pair (e.eval g) := by
  simp [Wire.pair, Arr.pair, (h.eval _).tgt]

lemma copair (f : Wire X Z) (g : Wire Y Z) :
    e.eval (f.copair g) = (e.eval f).copair (e.eval g) := by
  simp [Wire.copair, Arr.copair, (h.eval _).src]

lemma plusEval {W} (f : Wire X Y) (g : Wire Z W) :
    e.eval (f.plus g) = e.eval f ⊞ e.eval g := by
  simp [Wire.plus, h.pair, Arr.plus_eq_pair, (h.eval _).src]

end Rep.Valid

lemma pb {A B Z : C.Ob} {f g : C.Arr} {V : C.Cut} (hf : f :ₒ A ⟶ Z)
    (hg : g :ₒ B ⟶ Z) (U : C.Cut) (hv : V ≤ B.full) :
    (A.fst B).map
      ((f ⊚ A.fst B - g ⊚ A.snd B).ker ⊓ A.box B U V) =
      f.comap (g.map V) ⊓ U := by
  have p : (f ⊚ A.fst B).Par (g ⊚ A.snd B) := by simp [hf.tgt, hg.tgt]
  ext x
  simp only [Arr.mem_map, Cut.mem_inf, Arr.mem_ker, Ob.mem_box, Arr.mem_comap,
    Arr.sub_apply p, Arr.comp_apply, sub_eq_zero, Arr.src_sub, Arr.src_comp,
    Ob.src_fst, hf.src]
  constructor
  · rintro ⟨w, ⟨⟨_, h⟩, _, h₁, h₂⟩, rfl⟩
    exact ⟨⟨A.fst_mem .., _, h₂, h.symm⟩, h₁⟩
  · rintro ⟨⟨hx,y,hy,h⟩,h₁⟩
    refine ⟨A.zip B x y, ?_⟩
    simp [Ob.id_apply hx, Ob.id_apply (Cut.mem_of_le hv hy), h, hy, h₁]

structure Formula (X : Tree Q) where
  src : Tree Q
  tgt : Tree Q
  out : Wire src X
  eqn : Wire src tgt

namespace Formula

/-- The image of a kernel. -/
def val (e : Rep Q C) (u : Formula X) : C.Cut :=
  (e.eval u.out).map (e.eval u.eqn).ker

def top (X : Tree Q) : Formula X := ⟨_, X, .id _, .zero ..⟩
def bot (X : Tree Q) : Formula X := ⟨_, X, .id _, .id _⟩

def map (f : Wire X Y) (u : Formula X) : Formula Y :=
  ⟨_,_, .comp f u.out, u.eqn⟩

def sup (u v : Formula X) : Formula X :=
  ⟨_,_, u.out.copair v.out, u.eqn.plus v.eqn⟩

def box (u : Formula X) (v : Formula Y) : Formula (.plus X Y) :=
  ⟨_,_, u.out.plus v.out, u.eqn.plus v.eqn⟩

def comap (f : Wire X Y) (v : Formula Y) : Formula X :=
  ⟨_,_, .fst _ v.src, .pair (.add (.comp f (.fst ..))
    (.neg (.comp v.out (.snd ..)))) (.plus (.zero X X) v.eqn)⟩

def inf (u v : Formula X) : Formula X :=
  (u.box v).comap (.pair (.id _) (.id _))

lemma val_top (e : Rep Q C) (X) : (top X).val e = (e.obj X).full := by
  simp [val, top]

lemma val_bot (e : Rep Q C) (X) : (bot X).val e = ⊥ := by
  simp [val, bot]

lemma val_map (e : Rep Q C) (f : Wire X Y) (u : Formula X) :
    (map f u).val e = (e.eval f).map (u.val e) := by
  simp [val, map, Arr.map_comp]

variable (h : e.Valid)
include h

lemma inner (u : Formula X) : u.val e ≤ (e.obj X).full := by
  rw [← (h.eval u.out).tgt]
  exact Arr.map_le_full ..

lemma val_sup (u v : Formula X) : (sup u v).val e = u.val e ⊔ v.val e := by
  simp only [val, sup, h.copair, h.plusEval, Arr.ker_plus, (h.eval _).src]
  exact Arr.map_copair_box (h.eval _).src (h.eval _).src
    ((h.eval _).tgt.trans (h.eval _).tgt.symm) ..

lemma val_box (u : Formula X) (v : Formula Y) :
    (box u v).val e = (e.obj X).box (e.obj Y) (u.val e) (v.val e) := by
  simp only [val, box, h.plusEval, Arr.ker_plus, (h.eval _).src]
  exact (h.eval _).map_plus_box (h.eval _) ..

lemma val_comap (f : Wire X Y) (v : Formula Y) :
    (comap f v).val e = (e.eval f).comap (v.val e) := by
  simp only [val, comap, h.pair, h.plusEval, Rep.eval]
  rw [Arr.ker_pair (by simp [(h.eval _).src]), Arr.ker_plus,
    Ob.src_zero, (h.eval _).src, Ob.ker_zero]
  have l : (e.eval v.eqn).ker ≤ (e.obj v.src).full :=
    (h.eval _).src ▸ Arr.ker_le_full _
  exact (pb (h.eval f) (h.eval v.out) (e.obj X).full l).trans
    (inf_eq_left.mpr ((h.eval _).src ▸ Arr.comap_le_full ..))

lemma val_inf (u v : Formula X) : (inf u v).val e = u.val e ⊓ v.val e := by
  rw [inf, val_comap h, val_box h, h.pair, Rep.eval,
    Arr.comap_pair_box (by simp) (by simp) rfl, Ob.comap_id, Ob.comap_id,
    inf_eq_left.mpr (u.inner h), inf_eq_left.mpr (v.inner h)]

lemma len_val [C.Length] (u : Formula X) :
    len (u.val e) = e.cost ⟨_,_,u.eqn.pair u.out⟩ - e.cost ⟨_,_,u.eqn⟩ := by
  simp only [Rep.cost, h.pair]
  have hs := (h.eval u.eqn).src.trans (h.eval u.out).src.symm
  have g := ((e.eval u.eqn).pair (e.eval u.out)).len_add_ker
  rw [Arr.src_pair, Arr.ker_pair hs] at g
  rw [val, Arr.len_map (by rw [← hs]; exact Arr.ker_le_full _), gap]
  linarith only [g, (e.eval u.eqn).len_add_ker]

end Formula

/-- Prices scale. -/
structure Scales [C.Length] [D.Length] (e : Rep Q C) (d : Rep Q D)
    (k : ℝ) : Prop where
  src : e.Valid
  tgt : d.Valid
  cost (t) : d.cost t = k * e.cost t

namespace Scales
variable [C.Length] [D.Length] {d : Rep Q D} {k} (h : Scales e d k)
include h

lemma size (u : Formula X) : len (u.val d) = k * len (u.val e) := by
  rw [u.len_val h.tgt, u.len_val h.src, h.cost, h.cost, mul_sub]

variable [D.Ranked]

lemma mono {u v : Formula X} (l : u.val e ≤ v.val e) : u.val d ≤ v.val d := by
  apply inf_eq_left.mp
  refine le_antisymm inf_le_left (by
    by_contra n
    have z : len (u.val d ⊓ v.val d) < len (u.val d) :=
      Ranked.strict (lt_of_le_not_ge inf_le_left n)
    apply z.ne
    rw [← Formula.val_inf h.tgt, h.size, h.size, Formula.val_inf h.src, inf_eq_left.mpr l])

lemma cut {u v : Formula X} (l : u.val e = v.val e) : u.val d = v.val d :=
  (h.mono l.le).antisymm (h.mono l.ge)

lemma wire {f g : Wire X Y} (l : e.eval f = e.eval g) : d.eval f = d.eval g := by
  have z := h.cost ⟨_,_, f.add g.neg⟩
  simp only [Rep.cost, Rep.eval, l, Arr.add_neg_arr, Ob.len_zero, mul_zero] at z
  have p := (h.tgt.eval f).par (h.tgt.eval g)
  exact Arr.ext p.src p.tgt fun x => sub_eq_zero.mp
    ((Arr.sub_apply p x).symm.trans (Arr.congr_apply (Arr.len_eq_zero.mp z) x))

end Scales

namespace Syntax
open Builder

abbrev Obj (Q : Shape) := ULift.{1} (Tree Q)

variable (e) in
def arrows (A B : Obj Q) : AddSubgroup ((e.obj A.down).Hom (e.obj B.down)) where
  carrier := { f | f.arr ∈ Set.range (e.eval (X := A.down) (Y := B.down)) }
  zero_mem' := ⟨.zero .., by simp⟩
  add_mem' := by
    rintro _ _ ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p.add q, by simp [hp,hq]⟩
  neg_mem' := by
    rintro _ ⟨p,hp⟩
    exact ⟨p.neg, by simp [hp]⟩

abbrev Hom (e : Rep Q C) (A B : Obj Q) := ↥(arrows e A B)

variable (h : e.Valid) {A B T : Obj Q}

def quote (p : Wire X Y) : Hom e (.up X) (.up Y) :=
  ⟨⟨e.eval p, h.eval p⟩, p, rfl⟩

def comp (f : Hom e B T) (g : Hom e A B) : Hom e A T :=
  ⟨f.val.comp g.val, by
    obtain ⟨p,hp⟩ := f.property
    obtain ⟨q,hq⟩ := g.property
    exact ⟨p.comp q, by simp [hp,hq]⟩⟩

lemma hom_ext {f g : Hom e A B} (l : f.val.arr = g.val.arr) : f = g :=
  Subtype.ext (Ob.Hom.ext l)

lemma arr_quote (p : Wire X Y) : (quote h p).val.arr = e.eval p := rfl

lemma arr_comp (f : Hom e B T) (g : Hom e A B) :
    (comp f g).val.arr = f.val.arr ⊚ g.val.arr := rfl

@[instance_reducible] def preadd (h : e.Valid) : Preadd (Obj Q) (Hom e) where
  id _ := quote h (.id _)
  comp := comp
  plus A B := .up (.plus A.down B.down)
  inl _ _ := quote h (.inl ..)
  inr _ _ := quote h (.inr ..)
  fst _ _ := quote h (.fst ..)
  snd _ _ := quote h (.snd ..)
  id_comp _ := hom_ext (by simp [arr_comp, arr_quote, Arr.id_comp])
  comp_id _ := hom_ext (by simp [arr_comp, arr_quote, Arr.comp_id])
  comp_assoc _ _ _ := hom_ext (Arr.comp_assoc ..)
  comp_add _ _ _ := hom_ext (Arr.comp_add _ (Ob.Hom.par ..))
  add_comp _ _ _ := hom_ext (Arr.add_comp (Ob.Hom.par ..) _)
  fst_inl _ _ := hom_ext (by simp [arr_comp, arr_quote])
  fst_inr _ _ := hom_ext (by simp [arr_comp, arr_quote])
  snd_inl _ _ := hom_ext (by simp [arr_comp, arr_quote])
  snd_inr _ _ := hom_ext (by simp [arr_comp, arr_quote])
  biprod _ _ := hom_ext (by
    change (comp _ _).val.arr + (comp _ _).val.arr = _
    simp [arr_comp, arr_quote, Arr.inl_fst_add_inr_snd])

def Sub (_h : e.Valid) (A : Obj Q) := { U : C.Cut // ∃ u : Formula A.down, u.val e = U }

instance : Lattice (Sub h A) := by
  apply Subtype.lattice
  · rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨_, u.val_sup h v⟩
  · rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨_, u.val_inf h v⟩

lemma inner {h : e.Valid} (U : Sub h A) : U.val ≤ (e.obj A.down).full := by
  obtain ⟨u,hu⟩ := U.property
  rw [← hu]
  exact u.inner h

instance : BoundedOrder (Sub h A) where
  top := ⟨_, _, Formula.val_top e _⟩
  bot := ⟨_, _, Formula.val_bot e _⟩
  le_top := inner
  bot_le _ := bot_le (α := C.Cut)

@[instance_reducible] def seed (h : e.Valid) : Seed (preadd h) (Sub h) where
  map f U := ⟨f.val.arr.map U.val, by
    obtain ⟨p,hp⟩ := f.property
    obtain ⟨u,hu⟩ := U.property
    exact ⟨.map p u, by rw [Formula.val_map, hp, hu]⟩⟩
  comap f U := ⟨f.val.arr.comap U.val, by
    obtain ⟨p,hp⟩ := f.property
    obtain ⟨u,hu⟩ := U.property
    exact ⟨.comap p u, by rw [Formula.val_comap h, hp, hu]⟩⟩
  gc f U _ := Arr.map_le_iff_le_comap (by rw [Ob.Hom.src_arr]; exact inner U)
  map_id U := Subtype.ext (show (e.eval (.id _)).map U.val = U.val by
    rw [Rep.eval, Ob.map_id, inf_eq_left.mpr (inner U)])
  map_comp _ _ _ := Subtype.ext (Arr.map_comp ..)
  map_zero _ _ _ := Subtype.ext (Ob.map_zero_arr ..)
  map_sub _ _ _ := Arr.map_sub_le ..

lemma weakPB : (seed h).WeakPB := by
  intro A B T f g U V hx
  let p := quote h (.fst A.down B.down)
  let q := quote h (.snd A.down B.down)
  let r := comp f p - comp g q
  let W : Sub h (.up (.plus A.down B.down)) :=
    ⟨(e.obj A.down).box (e.obj B.down) U.val V.val, by
      obtain ⟨u,hu⟩ := U.property
      obtain ⟨v,hv⟩ := V.property
      exact ⟨.box u v, by rw [Formula.val_box h, hu, hv]⟩⟩
  refine ⟨_, p, q, (seed h).comap r ⊥ ⊓ W, Subtype.ext ?_, ?_, ?_⟩
  · change (e.eval (.fst ..)).map
      ((f.val.arr ⊚ e.eval (.fst ..) - g.val.arr ⊚ e.eval (.snd ..)).ker ⊓
      (e.obj A.down).box (e.obj B.down) U.val V.val) = U.val
    rw [Rep.eval, Rep.eval, pb f.val.on g.val.on _ (inner V)]
    have γ := ((seed h).gc f U ((seed h).map g V)).mp hx
    exact inf_eq_right.mpr γ
  · refine (show q.val.arr.map _ ≤ V.val from (q.val.arr.map_mono
      (inf_le_right (b := W.val))).trans ?_)
    change (e.eval (.snd ..)).map ((e.obj A.down).box (e.obj B.down) U.val V.val) ≤ _
    rw [Rep.eval, Ob.map_snd_box]
    exact inf_le_left
  · exact bot_unique (((seed h).gc ..).mpr inf_le_left)

section Interpret
variable [C.Length] [D.Length] [D.Ranked] (d : Rep Q D)

def arr (f : Hom e A B) : D.Arr :=
  d.eval (show ∃ p, e.eval (X := A.down) (Y := B.down) p = f.val.arr from f.property).choose

def cut {h : e.Valid} (U : Sub h A) : D.Cut := U.property.choose.val d

variable {d} {k} (l : Scales e d k)
include l

lemma arr_eq {f : Hom e A B} {p : Wire A.down B.down} (hp : e.eval p = f.val.arr) :
    arr d f = d.eval p :=
  l.wire ((Exists.choose_spec f.property).trans hp.symm)

lemma cut_eq {U : Sub l.src A} {u : Formula A.down} (hu : u.val e = U.val) :
    cut d U = u.val d :=
  l.cut (U.property.choose_spec.trans hu.symm)

lemma eval_quote (p : Wire X Y) : arr d (quote l.src p) = d.eval p := arr_eq l rfl

@[instance_reducible] def display : (seed l.src).Display D where
  obj A := d.obj A.down
  arr := arr d
  cut := cut d
  arr_on _ := l.tgt.eval _
  arr_id _ := (eval_quote l _).trans (by rw [Rep.eval])
  arr_comp g f := by
    obtain ⟨p,hp⟩ := g.property
    obtain ⟨q,hq⟩ := f.property
    rw [arr_eq l hp, arr_eq l hq, ← Rep.eval]
    exact arr_eq l (by rw [Rep.eval, hp, hq]; rfl)
  arr_add f g := by
    obtain ⟨p,hp⟩ := f.property
    obtain ⟨q,hq⟩ := g.property
    rw [arr_eq l hp, arr_eq l hq, ← Rep.eval]
    exact arr_eq l (by rw [Rep.eval, hp, hq]; rfl)
  cut_top _ := (cut_eq l (Formula.val_top e _)).trans (Formula.val_top d _)
  cut_bot _ := (cut_eq l (Formula.val_bot e _)).trans (Formula.val_bot d _)
  cut_inf U V := by
    obtain ⟨u,hu⟩ := U.property
    obtain ⟨v,hv⟩ := V.property
    rw [cut_eq l hu, cut_eq l hv, ← Formula.val_inf l.tgt]
    exact cut_eq l (by rw [Formula.val_inf l.src, hu, hv]; rfl)
  cut_map f U := by
    obtain ⟨p,hp⟩ := f.property
    obtain ⟨u,hu⟩ := U.property
    rw [cut_eq l hu, arr_eq l hp, ← Formula.val_map]
    exact cut_eq l (by rw [Formula.val_map, hp, hu]; rfl)
  cut_comap f U := by
    obtain ⟨p,hp⟩ := f.property
    obtain ⟨u,hu⟩ := U.property
    rw [cut_eq l hu, arr_eq l hp, ← Formula.val_comap l.tgt]
    exact cut_eq l (by rw [Formula.val_comap l.src, hp, hu]; rfl)

lemma strict : (display l).Strict where
  obj_plus A B := show d.obj (.plus A.down B.down) = _ by rw [Rep.obj]; rfl
  arr_inl _ _ := (eval_quote l _).trans (by rw [Rep.eval]; rfl)
  arr_inr _ _ := (eval_quote l _).trans (by rw [Rep.eval]; rfl)
  arr_fst _ _ := (eval_quote l _).trans (by rw [Rep.eval]; rfl)
  arr_snd _ _ := (eval_quote l _).trans (by rw [Rep.eval]; rfl)

end Interpret

end Syntax

end OAI.NumberTheory.BSD.RADCOM.C06.PP
