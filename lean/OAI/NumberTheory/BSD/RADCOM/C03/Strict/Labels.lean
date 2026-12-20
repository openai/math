module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Link

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.SF
open Sheet Sheet.Ob Sheet.Arr

variable (W : Coh)

/-- Bundle facts we need for strictification (collected as an
interface to minimize imports in the construction). -/
class Std : Prop where
  sub {X Y} {f : W.C.Arr} (h : f :ₒ X ⟶ Y) : f.Mono → W.Bundle Y → W.Bundle X
  faithful {f g : W.C.Arr} :
    f.Par g → W.Bundle f.tgt → W.η.arr f = W.η.arr g → f = g
  plus (X Y) : W.Bundle (X ⊞ Y) ↔ W.Bundle X ∧ W.Bundle Y
  of_zero {X : W.C.Ob} : X.full = ⊥ → W.Bundle X
  of_mul {X Y} : W.Bundle (X * Y) → (X * Y).full ≠ ⊥ → W.Bundle X ∧ W.Bundle Y

variable {W}


theorem bundle_iso [Std W] {X Y} {f : W.C.Arr}
    (h : f :ₒ X ⟶ Y) (i : f.Iso) : W.Bundle X ↔ W.Bundle Y :=
  ⟨Std.sub (by wt) i.inv.mono, Std.sub h i.mono⟩

/-- Comparison iso between links: image identity under link transport. -/
structure Comp (l m : W.η.Link) (f : W.C.Arr) : Prop where
  on : f :ₒ l.src ⟶ m.src
  iso : f.Iso
  eq : l.arr m f = l.tgt.id

namespace Comp

variable {l m n : W.η.Link} {f g : W.C.Arr}

theorem refl (l : W.η.Link) : Comp l l l.src.id :=
  ⟨by wt, by wt, by simp⟩

theorem tgt (h : Comp l m f) : l.tgt = m.tgt := by
  simpa using congrArg Arr.tgt h.eq.symm

theorem inv (h : Comp l m f) : Comp m l f.inv := by
  have t := h.on
  refine ⟨by wt, h.iso.inv, ?_⟩
  rw [Map.Link.arr_inv _ _ t h.iso, h.eq, h.tgt]
  exact Iso.inv_eq_of_right (by wt) (by wt) (by simp)

theorem trans (h : Comp l m f) (k : Comp m n g) : Comp l n (g ⊚ f) := by
  have t := h.on
  have s := k.on
  have i := h.iso
  have j := k.iso
  exact ⟨by wt, by wt, by rw [Map.Link.arr_comp _ _ _ t s, k.eq, h.eq, h.tgt]; simp⟩

theorem bundle [Std W] (h : Comp l m f) : W.Bundle l.src ↔ W.Bundle m.src :=
  bundle_iso h.on h.iso


theorem iso_sq (h : Comp l m f) : m.iso ⊚ W.η.arr f = l.iso := by
  rw [← l.arr_iso m h.on.src, h.eq, id_comp (by wt)]

theorem unique [Std W] (h : Comp l m f) (k : Comp l m g)
    (b : W.Bundle m.src) : f = g := by
  have t := h.on
  have s := k.on
  refine Std.faithful (by wt) (by rw [t.tgt]; exact b) ?_
  exact m.isIso.mono.cancel (by wt) (by wt) (h.iso_sq.trans k.iso_sq.symm)

end Comp

section Normal

variable {α : Type*} {r : α → α → Prop}

/-- A preferred representative of the equivalence class. -/
def Normal (r : α → α → Prop) (a : α) : Prop :=
  have : Nonempty α := ⟨a⟩
  a = Classical.epsilon (r a)

theorem exists_normal (hr : Equivalence r) (a : α) :
    ∃ b, Normal r b ∧ r b a := by
  let : Nonempty α := ⟨a⟩
  let b := Classical.epsilon (r a)
  have h : r a b := Classical.epsilon_spec ⟨a, hr.refl a⟩
  refine ⟨b, ?_, hr.symm h⟩
  unfold Normal
  have : r b = r a := funext fun _ => propext ⟨hr.trans h, hr.trans (hr.symm h)⟩
  rw [this]


theorem normal_unique (hr : Equivalence r) {a b : α}
    (ha : Normal r a) (hb : Normal r b) (h : r a b) : a = b := by
  let : Nonempty α := ⟨a⟩
  change a = Classical.epsilon (r a) at ha
  change b = Classical.epsilon (r b) at hb
  have : r b = r a := funext fun _ => propext ⟨hr.trans h, hr.trans (hr.symm h)⟩
  rw [this] at hb
  exact ha.trans hb.symm

end Normal

def Alias (l m : W.η.Link) : Prop := ∃ f, Comp l m f

theorem alias_equiv : Equivalence (Alias (W := W)) where
  refl l := ⟨_, Comp.refl l⟩
  symm := by rintro _ _ ⟨_,h⟩; exact ⟨_, h.inv⟩
  trans := by rintro _ _ _ ⟨_,h⟩ ⟨_,k⟩; exact ⟨_, h.trans k⟩


variable (W)

/-- Request. -/
structure Req where
  l : W.η.Link
  P : W.η.Link
  p : W.C.Arr
  on : p :ₒ P.src ⟶ l.src
  epi : p.Epi
  bundle : W.Bundle P.src
  normalP : Normal Alias P
  trivial : W.Bundle l.src → P = l ∧ p = l.src.id

variable {W}

/-- Equivalence of requests. -/
def Req.rel (x y : Req W) : Prop :=
  x.P = y.P ∧ ∃ f, Comp x.l y.l f ∧ f ⊚ x.p = y.p

theorem Req.equiv : Equivalence (Req.rel (W := W)) where
  refl x := ⟨rfl, _, Comp.refl x.l, id_comp x.on.tgt⟩
  symm := by
    rintro x y ⟨e,f,h,g⟩
    refine ⟨e.symm, _, h.inv, ?_⟩
    rw [← g, ← comp_assoc, h.iso.inv_comp, h.on.src, id_comp x.on.tgt]
  trans := by
    rintro x y z ⟨e,f,h,g⟩ ⟨e',f',h',g'⟩
    exact ⟨e.trans e', _, h.trans h', by rw [comp_assoc, g, g']⟩

variable (W)

structure Label extends Req W where
  normal : ¬W.Bundle l.src → Normal Req.rel toReq

namespace Label
variable {W}


def base (m : W.η.Link) (b : W.Bundle m.src) (h : Normal Alias m) : Label W where
  l := m
  P := m
  p := m.src.id
  on := by wt
  epi := by wt
  bundle := b
  normalP := h
  trivial := fun _ => ⟨rfl,rfl⟩
  normal nb := (nb b).elim

variable {x y : Label W} {f : W.C.Arr}

/-- Roof domain label. -/
def top (x : Label W) : Label W := base x.P x.bundle x.normalP

@[wt] theorem src_p (x : Label W) : x.p.src = x.top.l.src := x.on.src
@[wt] theorem tgt_p (x : Label W) : x.p.tgt = x.l.src := x.on.tgt
theorem bundle_top (x : Label W) : W.Bundle x.top.l.src := x.bundle

theorem ext (hl : x.l = y.l) (hP : x.P = y.P) (hp : x.p = y.p) : x = y := by
  rcases x with ⟨⟨⟩,_⟩
  rcases y with ⟨⟨⟩,_⟩
  cases hl; cases hP; cases hp
  rfl

theorem ext_bundle (bx : W.Bundle x.l.src) (hl : x.l = y.l) : x = y := by
  have hx := x.trivial bx
  have hy := y.trivial (by rwa [← hl])
  exact ext hl (by rw [hx.1, hy.1, hl]) (by rw [hx.2, hy.2, hl])

theorem top_eq (bx : W.Bundle x.l.src) : x.top = x :=
  ext_bundle x.bundle_top (x.trivial bx).1

theorem p_eq (bx : W.Bundle x.l.src) : x.p = x.l.src.id := (x.trivial bx).2


theorem normal_bundle (bx : W.Bundle x.l.src) : Normal Alias x.l := by
  rw [← (x.trivial bx).1]
  exact x.normalP

variable [Std W]

theorem compare_bundle (bx : W.Bundle x.l.src) (h : Comp x.l y.l f) :
    x = y ∧ f = x.l.src.id := by
  have : x = y := ext_bundle bx <| normal_unique alias_equiv
    (normal_bundle bx) (normal_bundle (h.bundle.mp bx)) ⟨_,h⟩
  subst y
  exact ⟨rfl, h.unique (Comp.refl _) bx⟩

theorem compare (h : Comp x.l y.l f)
    (s : ¬W.Bundle x.l.src → x.top = y.top ∧ f ⊚ x.p = y.p) :
    x = y ∧ f = x.l.src.id := by
  by_cases b : W.Bundle x.l.src
  · exact compare_bundle b h
  obtain ⟨e,g⟩ := s b
  have he : x.toReq = y.toReq :=
    normal_unique Req.equiv (x.normal b) (y.normal (h.bundle.not.mp b))
      ⟨congrArg (fun z => z.l) e, _, h, g⟩
  have : x = y := by cases x; cases y; cases he; rfl
  subst y
  have t := h.on
  exact ⟨rfl, x.epi.cancel (by wt) (by wt) (g.trans (id_comp x.on.tgt).symm)⟩

theorem exists_bundle (m : W.η.Link) (b : W.Bundle m.src) :
    ∃ (x : Label W), ∃ f, Comp x.l m f := by
  obtain ⟨n,h,_,g⟩ := exists_normal alias_equiv m
  exact ⟨base n (g.bundle.mpr b) h, _, g⟩


theorem rename (m : W.η.Link) (z : Label W) (p : W.C.Arr)
    (t : p :ₒ z.l.src ⟶ m.src) (b : W.Bundle z.l.src) (e : p.Epi) :
    ∃ x : Label W, ∃ f, Comp x.l m f ∧
      (¬W.Bundle m.src → x.top = z ∧ f ⊚ x.p = p) := by
  by_cases h : W.Bundle m.src
  · obtain ⟨x,_,g⟩ := exists_bundle m h
    exact ⟨x,_,g,fun nb => (nb h).elim⟩
  let r : Req W := ⟨m,z.l,p,t,e,b,normal_bundle b,fun hm => (h hm).elim⟩
  obtain ⟨r',n,u,f,g,s⟩ := exists_normal Req.equiv r
  exact ⟨⟨r',fun _ => n⟩,f,g,fun _ => ⟨ext_bundle r'.bundle u,s⟩⟩

theorem exists_label (m : W.η.Link) : ∃ x : Label W, ∃ f, Comp x.l m f := by
  obtain ⟨p,t,b,e⟩ := W.exists_cover m.src
  obtain ⟨z,f,h⟩ := exists_bundle (W.η.link p.src) (by rwₒ [Map.src_link]; exact b)
  have s := h.on
  have i := h.iso
  obtain ⟨x,_,g,_⟩ := rename m z (p ⊚ f) (by wt)
    (h.bundle.mpr (by rwₒ [Map.src_link]; exact b)) (by wt)
  exact ⟨x,_,g⟩


theorem comp_unique {m : W.η.Link} {g : W.C.Arr}
    (h : Comp x.l m f) (k : Comp y.l m g)
    (s : ¬W.Bundle m.src → x.top = y.top ∧ f ⊚ x.p = g ⊚ y.p) :
    x = y ∧ f = g := by
  have hf := h.on
  have hg := k.on
  obtain ⟨e,q⟩ := compare (x := x) (y := y) (h.trans k.inv) (by
    intro nb
    obtain ⟨u,v⟩ := s (h.bundle.not.mp nb)
    exact ⟨u, by rwₒ [comp_assoc, v, ← comp_assoc, k.iso.inv_comp, id_comp]⟩)
  refine ⟨e, ?_⟩
  calc
    f = g ⊚ g.inv ⊚ f := by rwₒ [← comp_assoc, k.iso.comp_inv, id_comp]
    _ = g := by rwₒ [q, e, comp_id]

end Label

end OAI.NumberTheory.BSD.RADCOM.Coh.SF
