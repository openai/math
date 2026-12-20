module
public import OAI.NumberTheory.BSD.RADCOM.C03.Strict.Alias
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Exact

/-!
# Tensor on normalized labels

To verify splitting coherences we use singers (comparisons on
payload and, if payload nonzero, a matching comparison on the
roof). Singers multiply even in the case of forgetting a proposed
roof in normalization, thanks to two observations:
1. if a product is nonzero, so are both factors;
2. if a product is nonzero and a bundle, so are both factors.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.SF
open Sheet Sheet.Ob Sheet.Arr

variable {W : Coh}

theorem Comp.mul {l m n p : W.η.Link} {f g : W.C.Arr}
    (h : Comp l m f) (k : Comp n p g) :
    Comp (l * n) (m * p) (f * g) := by
  have t := h.on
  have s := k.on
  exact ⟨by wt, h.iso.mul k.iso, by rw [Map.Link.arr_mul _ _ _ _ t s,
    h.eq,k.eq,Map.Link.tgt_mul,id_mul]⟩

namespace Label

structure Singer (x : Label W) (m n : W.η.Link) (p f : W.C.Arr) : Prop where
  cmp : Comp x.l m f
  on : p :ₒ n.src ⟶ m.src
  roof : m.src.full ≠ ⊥ → ∃ g,
    Comp x.top.l n g ∧ f ⊚ x.p = p ⊚ g

theorem sing (x : Label W) : Singer x x.l x.top.l x.p x.l.src.id :=
  ⟨Comp.refl _,by wt,fun _ => ⟨_,Comp.refl _,by rwₒ [id_comp,comp_id]⟩⟩

variable [Std W]


theorem Singer.unique {x y : Label W} {m n : W.η.Link} {p f g : W.C.Arr}
    (h : Singer x m n p f) (k : Singer y m n p g) :
    x = y ∧ f = g := by
  apply comp_unique h.cmp k.cmp
  intro nb
  have ne : m.src.full ≠ ⊥ := fun e => nb (Std.of_zero e)
  obtain ⟨a,ha,e⟩ := h.roof ne
  obtain ⟨b,hb,t⟩ := k.roof ne
  obtain ⟨s,rfl⟩ := comp_unique ha hb
    (fun u => (u (ha.bundle.mp x.bundle_top)).elim)
  exact ⟨s,e.trans t.symm⟩

instance : One (Label W) := ⟨(exists_label (W := W) 1).choose⟩

def unit : W.C.Arr := (exists_label (W := W) 1).choose_spec.choose

theorem cmp_unit : Comp (1 : Label W).l 1 unit :=
  (exists_label _).choose_spec.choose_spec

theorem bundle_one : W.Bundle (1 : Label W).l.src :=
  cmp_unit.bundle.mpr (by rw [Map.Link.src_one]; exact W.bundle_one)

theorem sing_one : Singer (1 : Label W) 1 1 1 unit := by
  refine ⟨cmp_unit,by wt,fun _ => ⟨unit,?_,?_⟩⟩
  · rw [top_eq bundle_one]
    exact cmp_unit
  · have t := (cmp_unit (W := W)).on
    rwₒ [p_eq bundle_one,comp_id,one_comp]


variable (x y : Label W)

def mulSolution : Solution (x.l * y.l) (x.top.l * y.top.l) (x.p * y.p) :=
  solution _ _ _ (by wt) (x.epi.mul y.epi) <| by
    rw [Map.Link.src_mul]
    exact x.bundle_top.mul y.bundle_top

instance : Mul (Label W) := ⟨fun x y => (mulSolution x y).x⟩

def split := (mulSolution x y).f

theorem cmp_split : Comp (x * y).l (x.l * y.l) (split x y) :=
  (mulSolution x y).cmp

@[wt] theorem src_split : (split x y).src = (x * y).l.src := (cmp_split x y).on.src
@[wt] theorem tgt_split : (split x y).tgt = x.l.src * y.l.src :=
  (cmp_split x y).on.tgt.trans (Map.Link.src_mul ..)

theorem roof_mul (nb : ¬W.Bundle (x * y).l.src) :
    (x * y).top = x.top * y.top ∧
    split x y ⊚ (x * y).p = x.p * y.p ⊚ split x.top y.top :=
  (mulSolution x y).roof nb _ _ (cmp_split ..)

theorem roof_mul_ne (ne : (x.l.src * y.l.src).full ≠ ⊥) :
    (x * y).top = x.top * y.top ∧
    split x y ⊚ (x * y).p = x.p * y.p ⊚ split x.top y.top := by
  by_cases b : W.Bundle (x * y).l.src
  · have h := (cmp_split x y).bundle.mp b
    rw [Map.Link.src_mul] at h
    obtain ⟨hx,hy⟩ := Std.of_mul h ne

    rwₒ [top_eq b,top_eq hx,top_eq hy,p_eq b,p_eq hx,p_eq hy,← id_mul,comp_id,id_comp]
    exact ⟨rfl,rfl⟩
  exact roof_mul x y b

theorem sing_split :
    Singer (x * y) (x.l * y.l) (x.top.l * y.top.l) (x.p * y.p) (split x y) := by
  refine ⟨cmp_split ..,by wt,fun ne => ?_⟩
  rw [Map.Link.src_mul] at ne
  obtain ⟨e,s⟩ := roof_mul_ne x y ne
  rw [e]
  exact ⟨_,cmp_split ..,s⟩

theorem Singer.mul {x y : Label W} {m n m' n' : W.η.Link} {p f q g : W.C.Arr}
    (h : Singer x m n p f) (k : Singer y m' n' q g) :
    Singer (x * y) (m * m') (n * n') (p * q) (f * g ⊚ split x y) := by
  have tp := h.on
  have tq := k.on
  have c := h.cmp.mul k.cmp
  refine ⟨(cmp_split ..).trans c, by wt, fun ne => ?_⟩
  obtain ⟨w,a,s⟩ := (sing_split x y).roof (fun e => ne <|
    bot_of_mono c.inv.on c.inv.iso.mono e)
  rw [Map.Link.src_mul] at ne
  obtain ⟨u,b,t⟩ := h.roof (fun e => ne (full_mul_of_bot_left e _))
  obtain ⟨v,d,r⟩ := k.roof (fun e => ne (full_mul_of_bot_right _ e))

  refine ⟨_,a.trans (b.mul d),?_⟩
  have tf := h.cmp.on
  have tg := k.cmp.on
  have tu := b.on
  have tv := d.on
  rwₒ [comp_assoc, s, ← comp_assoc, ← comp_mul_comp, t, r, comp_mul_comp, comp_assoc]

theorem unit_left :
    1 * x = x ∧ unit * x.l.src.id ⊚ split 1 x = x.l.src.id := by
  have h := sing_one.mul (sing x)
  rw [one_mul, one_mul, one_mul] at h
  exact h.unique (sing x)

theorem unit_right :
    x * 1 = x ∧ x.l.src.id * unit ⊚ split x 1 = x.l.src.id := by
  have h := (sing x).mul sing_one
  rw [mul_one, mul_one, mul_one] at h
  exact h.unique (sing x)

theorem assoc (z : Label W) :
    x * y * z = x * (y * z) ∧
    split x y * z.l.src.id ⊚ split (x * y) z =
      x.l.src.id * split y z ⊚ split x (y * z) := by
  have h := (sing_split x y).mul (sing z)
  rw [mul_assoc,mul_assoc,mul_assoc] at h
  exact h.unique ((sing x).mul (sing_split y z))

instance : Monoid (Label W) where
  one_mul x := (unit_left x).1
  mul_one x := (unit_right x).1
  mul_assoc x y z := (assoc x y z).1

end Label


namespace New

variable (W) [Std W]

@[instance_reducible] def monoid : Monoid (D W).Ob :=
  inferInstanceAs (Monoid (Label W))

section
attribute [local instance] monoid

def splits : Map.Splits (J W).Dom (J W).ob where
  dom_one := by wt
  dom_mul _ _ := by wt
  unit := Label.unit
  split X Y := Label.split (lab X) (lab Y)
  unit_on := ⟨Label.cmp_unit.on.src,
    Label.cmp_unit.on.tgt.trans (Map.Link.src_one ..)⟩
  split_on X Y := ⟨Label.src_split .., Label.tgt_split ..⟩
  unit_iso := Label.cmp_unit.iso
  split_iso _ _ _ _ := (Label.cmp_split ..).iso
  split_one_mul X _ := (Label.unit_left (lab X)).2
  split_mul_one X _ := (Label.unit_right (lab X)).2
  split_assoc X Y Z _ _ _ := (Label.assoc (lab X) (lab Y) (lab Z)).2

end
end New

end OAI.NumberTheory.BSD.RADCOM.Coh.SF
