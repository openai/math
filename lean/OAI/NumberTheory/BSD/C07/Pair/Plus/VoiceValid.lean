module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.Voice
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Width
public import OAI.NumberTheory.BSD.Cat.Mat.Defs
public import OAI.NumberTheory.BSD.AG.Marks.Defs

/-!
# Valid Voices and Duets

We act at all pairs of rational weights in the domain (including
backwards arrows). The basic pencil uses `markZ², markX`.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07

variable {C : Stage}

-- Avoid slow instance searches with Kalg.
attribute [-instance] IntermediateField.instSMulSubtypeMem IntermediateField.instModuleSubtypeMem

namespace Voice

variable {X Y Z : ℚ → C.Obj}

def Pencil (v : Voice X) (s t : MarkVal) (a b c : ℚ) : Prop :=
  ((v.op a b s).prod (v.op a b t)).Short ((- v.op b c t).desc (v.op b c s))

structure Valid (v : Voice X) (E : Geo) (K : C.Scalars Kalg) (z : Axis) (p : Set ℚ) : Prop where
  div : z.div = true
  nonempty : p.Nonempty
  upper : IsUpperSet p
  one {a} (ha : a ∈ p) : v.op a a 1 = (X a).id
  add {a b} {s t} (ha : a ∈ p) (hb : b ∈ p)
    (hs : s ∈ marks E (z.w (b-a))) (ht : t ∈ marks E (z.w (b-a))) :
    v.op a b (s+t) = v.op a b s + v.op a b t
  smul {a b} {s} (ha : a ∈ p) (hb : b ∈ p) (r : Kalg) (hs : s ∈ marks E (z.w (b-a))) :
    v.op a b (r • s) = K.act r (v.op a b s)
  mul {a b c} {s t} (ha : a ∈ p) (hb : b ∈ p) (hc : c ∈ p)
    (ht : t ∈ marks E (z.w (c-b))) (hs : s ∈ marks E (z.w (b-a))) :
    v.op a c (t*s) = (v.op b c t).comp (v.op a b s)
  basic {a} (ha : a ∈ p) : v.Pencil (markZ E z ^ 2) (markX E z) a (a+2) (a+2+2)

/-- Intertwining on a specified domain. -/
def Intertwines (v : Voice X) (w : Voice Y) (E : Geo) (z : Axis) (p : Set ℚ)
    (f : ∀ d, X d ⟶ₒ Y d) : Prop :=
  ∀ ⦃a⦄, a ∈ p → ∀ ⦃b⦄, b ∈ p → ∀ ⦃s⦄, s ∈ marks E (z.w (b-a)) →
    (f b).comp (v.op a b s) = (w.op a b s).comp (f a)

variable {E : Geo} {K : C.Scalars Kalg} {z : Axis} {p p' : Set ℚ}
variable {v : Voice X}

theorem Valid.mono (hv : v.Valid E K z p) (ne : p'.Nonempty) (up : IsUpperSet p') (h : p' ⊆ p) :
    v.Valid E K z p' where
  div := hv.div
  nonempty := ne
  upper := up
  one ha := hv.one (h ha)
  add ha hb hs ht := hv.add (h ha) (h hb) hs ht
  smul ha hb r hs := hv.smul (h ha) (h hb) r hs
  mul ha hb hc ht hs := hv.mul (h ha) (h hb) (h hc) ht hs
  basic ha := hv.basic (h ha)

theorem Valid.zero (hv : v.Valid E K z p) {a b} (ha : a ∈ p) (hb : b ∈ p) :
    v.op a b 0 = 0 :=
  left_eq_add.mp (by simpa only [add_zero] using hv.add ha hb (Submodule.zero_mem _) (Submodule.zero_mem _))

theorem Valid.neg (hv : v.Valid E K z p) {a b} (ha : a ∈ p) (hb : b ∈ p)
    {s} (hs : s ∈ marks E (z.w (b-a))) :
    v.op a b (-s) = -v.op a b s := by
  apply eq_neg_of_add_eq_zero_left
  rw [← hv.add ha hb ((marks _ _).neg_mem hs) hs, neg_add_cancel, hv.zero ha hb]

variable {w : Voice Y} {t : Voice Z}
variable {f : ∀ d, X d ⟶ₒ Y d} {g : ∀ d, Y d ⟶ₒ Z d}

theorem Intertwines.refl : v.Intertwines v E z p (fun d => (X d).id) :=
  fun _ _ _ _ _ _ => rfl

theorem Intertwines.comp (hg : w.Intertwines t E z p g) (hf : v.Intertwines w E z p f) :
    v.Intertwines t E z p (fun d => (g d).comp (f d)) := by
  intro a ha b hb s hs
  rw [Obj.Hom.assoc, hf ha hb hs, ← Obj.Hom.assoc, hg ha hb hs, Obj.Hom.assoc]

theorem Intertwines.mono (hf : v.Intertwines w E z p f) (h : p' ⊆ p) :
    v.Intertwines w E z p' f :=
  fun _ ha _ hb _ hs => hf (h ha) (h hb) hs

theorem Intertwines.congr (hf : v.Intertwines w E z p f) {f'} (h : ∀ d ∈ p, f d = f' d) :
    v.Intertwines w E z p f' := by
  intro a ha b hb s hs
  rw [← h a ha, ← h b hb]
  exact hf ha hb hs

theorem Pencil.shift_iff (v : Voice X) (r s t a b c) :
    (v.shift r).Pencil s t a b c ↔ v.Pencil s t (a+r) (b+r) (c+r) :=
  .rfl

theorem Valid.shift (hv : v.Valid E K z p) (r : ℚ) :
    (v.shift r).Valid E K z {d | d+r ∈ p} where
  div := hv.div
  nonempty := by
    obtain ⟨d,hd⟩ := hv.nonempty
    exact ⟨d-r, show d-r+r ∈ p by rwa [sub_add_cancel]⟩
  upper _ _ h := hv.upper (add_le_add_left h r)
  one ha := hv.one ha
  add ha hb hs ht := hv.add ha hb (by rwa [add_sub_add_right_eq_sub]) (by rwa [add_sub_add_right_eq_sub])
  smul ha hb q hs := hv.smul ha hb q (by rwa [add_sub_add_right_eq_sub])
  mul ha hb hc ht hs := hv.mul ha hb hc (by rwa [add_sub_add_right_eq_sub]) (by rwa [add_sub_add_right_eq_sub])
  basic {a} ha := by
    rw [Pencil.shift_iff, add_right_comm (a+2), add_right_comm a]
    exact hv.basic ha

end Voice

namespace Duet

variable {X Y Z : ℚ → ℚ → C.Obj}

/-- A pair of valid commuting actions. The axes can even be equal.
For promotion to a pencil module, require distinct axes. -/
structure Valid (u : Duet X) (E : Geo) (K : C.Scalars Kalg) (x z : Axis) (p q : Set ℚ) : Prop where
  pne : p.Nonempty
  qne : q.Nonempty
  a {e} (he : e ∈ q) : (u.a e).Valid E K x p
  b {d} (hd : d ∈ p) : (u.b d).Valid E K z q
  comm {d d' e e'} {s t} (hd : d ∈ p) (hd' : d' ∈ p) (he : e ∈ q) (he' : e' ∈ q)
    (hs : s ∈ marks E (x.w (d'-d))) (ht : t ∈ marks E (z.w (e'-e))) :
    ((u.a e').op d d' s).comp ((u.b d).op e e' t) =
      ((u.b d').op e e' t).comp ((u.a e).op d d' s)

structure Intertwines (u : Duet X) (v : Duet Y) (E : Geo) (x z : Axis) (p q : Set ℚ)
    (f : ∀ d e, X d e ⟶ₒ Y d e) : Prop where
  a {e} (he : e ∈ q) : (u.a e).Intertwines (v.a e) E x p (fun d => f d e)
  b {d} (hd : d ∈ p) : (u.b d).Intertwines (v.b d) E z q (f d)

variable {E : Geo} {K : C.Scalars Kalg} {x z : Axis} {p q p' q' : Set ℚ}
variable {u : Duet X}

namespace Valid

theorem swap (h : u.Valid E K x z p q) : u.swap.Valid E K z x q p where
  pne := h.qne
  qne := h.pne
  a he := h.b he
  b hd := h.a hd
  comm hd hd' he he' hs ht := (h.comm he he' hd hd' ht hs).symm

theorem inter_a (h : u.Valid E K x z p q) {d d'} (hd : d ∈ p) (hd' : d' ∈ p)
    {s} (hs : s ∈ marks E (x.w (d'-d))) :
    (u.b d).Intertwines (u.b d') E z q (fun e => (u.a e).op d d' s) := by
  intro e he e' he' _ ht
  exact h.comm hd hd' he he' hs ht

theorem inter_b (h : u.Valid E K x z p q) {e e'} (he : e ∈ q) (he' : e' ∈ q)
    {t} (ht : t ∈ marks E (z.w (e'-e))) :
    (u.a e).Intertwines (u.a e') E x p (fun d => (u.b d).op e e' t) :=
  h.swap.inter_a he he' ht

theorem x_div (h : u.Valid E K x z p q) : x.div = true :=
  (h.a h.qne.choose_spec).div

theorem z_div (h : u.Valid E K x z p q) : z.div = true := h.swap.x_div

theorem pup (h : u.Valid E K x z p q) : IsUpperSet p :=
  (h.a h.qne.choose_spec).upper

theorem qup (h : u.Valid E K x z p q) : IsUpperSet q := h.swap.pup

theorem mono (h : u.Valid E K x z p q)
    (pne : p'.Nonempty) (pup : IsUpperSet p') (hp : p' ⊆ p)
    (qne : q'.Nonempty) (qup : IsUpperSet q') (hq : q' ⊆ q) :
    u.Valid E K x z p' q' where
  pne := pne
  qne := qne
  a he := (h.a (hq he)).mono pne pup hp
  b hd := (h.b (hp hd)).mono qne qup hq
  comm hd hd' he he' hs ht := h.comm (hp hd) (hp hd') (hq he) (hq he') hs ht

end Valid

variable {v : Duet Y} {w : Duet Z}
variable {f : ∀ d e, X d e ⟶ₒ Y d e} {g : ∀ d e, Y d e ⟶ₒ Z d e}

namespace Intertwines

theorem refl : u.Intertwines u E x z p q (fun d e => (X d e).id) where
  a _ := .refl
  b _ := .refl

theorem comp (hg : v.Intertwines w E x z p q g) (hf : u.Intertwines v E x z p q f) :
    u.Intertwines w E x z p q (fun d e => (g d e).comp (f d e)) where
  a he := (hg.a he).comp (hf.a he)
  b hd := (hg.b hd).comp (hf.b hd)

theorem mono (hf : u.Intertwines v E x z p q f) (hp : p' ⊆ p) (hq : q' ⊆ q) :
    u.Intertwines v E x z p' q' f where
  a he := (hf.a (hq he)).mono hp
  b hd := (hf.b (hp hd)).mono hq

theorem congr (hf : u.Intertwines v E x z p q f) {f' : ∀ d e, X d e ⟶ₒ Y d e}
    (h : ∀ d ∈ p, ∀ e ∈ q, f d e = f' d e) :
    u.Intertwines v E x z p q f' where
  a he := (hf.a he).congr fun _ hd => h _ hd _ he
  b hd := (hf.b hd).congr fun _ he => h _ hd _ he

theorem swap (hf : u.Intertwines v E x z p q f) :
    u.swap.Intertwines v.swap E z x q p (fun e d => f d e) where
  a hd := hf.b hd
  b he := hf.a he

end Intertwines

end Duet
end OAI.NumberTheory.BSD.C07
