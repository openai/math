module
public import OAI.NumberTheory.Langlands.BlochKato.Price.Bay.Turn

/-!
# Optic algebra
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Bay

open scoped Ac

variable {O : Type} [CommRing O] {A : Site O}
variable {D : Deck A} {M : Dock D}
variable {p q r p' q' r' : D.C}

/-- Optics have two-sided local units of this form. -/
structure Housed (o : Opt D) (p : D.C) : Prop where
  left : plug (twin D (peb p) (peb p)) o = o
  right : plug o (twin D (peb p) (peb p)) = o

lemma Housed.mono {o : Opt D} (h : Housed o p) (e : Below p q) : Housed o q where
  left := by rw [← h.left,← plug_plug,twin_plug,e.1,e.2]
  right := by rw [← h.right,plug_plug,twin_plug,e.2,e.1]

lemma houses (o : Opt D) : ∃ p, Housed o p := by
  obtain ⟨p,q,h⟩ := has_shape o
  obtain ⟨r,hp,hq⟩ := together p q
  have hl := plug_fix (h.raise hp hq)
  have : ∃ s : D.C, plug o (twin D (peb s) (peb s)) = o := by
    obtain ⟨_,x,y,rfl⟩ := h
    obtain ⟨e,he,⟨_,hx⟩,hy,_⟩ := A.units (raw x) y.val
    obtain ⟨s,rfl⟩ := D.all he
    exact ⟨s,by rw [plug_box_twin, show before (peb s) x = x from out_ext hx,
      show after (peb s) y = y from Subtype.ext hy]⟩
  obtain ⟨s,hr⟩ := this
  obtain ⟨w,rw,sw⟩ := together r s
  refine ⟨w,?_,?_⟩
  · rw [← hl,← plug_plug,twin_plug,rw.1,rw.2]
  · rw [← hr,plug_plug,twin_plug,sw.2,sw.1]

section
local instance : NonUnitalRing (Opt D) where
  mul x y := plug x y
  mul_assoc := plug_plug
  left_distrib x y z := map_add (plug x) y z
  right_distrib x y z := map_add (plug.flip z) x y
  zero_mul x := map_zero (plug.flip x)
  mul_zero x := map_zero (plug x)

local instance : IsScalarTower O (Opt D) (Opt D) :=
  ⟨fun c x y => map_smul (plug.flip y) c x⟩

local instance : SMulCommClass O (Opt D) (Opt D) :=
  ⟨fun c x y => (map_smul (plug x) c y).symm⟩

lemma twin_obj (D : Deck A) {a b : A.R} (ha : A.Obj a) (hb : A.Obj b) :
    plug (twin D a b) (twin D a b) = twin D a b := by
  rw [twin_plug,A.idem ha,A.idem hb]

def opticDraft (D : Deck A) : Draft O where
  R := Opt D
  Obj x := x*x=x
  obj_zero := zero_mul _
  idem h := h
  obj_add hx hy e f := by rw [add_mul,mul_add,mul_add,hx,hy,e,f,add_zero,zero_add]
  units x y := by
    obtain ⟨p,hp⟩ := houses x
    obtain ⟨q,hq⟩ := houses y
    obtain ⟨r,a,b⟩ := together p q
    exact ⟨_,twin_obj D (D.obj r) (D.obj r),
      ⟨(hp.mono a).left,(hp.mono a).right⟩,(hq.mono b).left,(hq.mono b).right⟩
  e := twin D A.e A.e
  t := weave
  tt := plug_weave
  obj_e := twin_obj D A.obj_e A.obj_e
  obj_t hx hy := (plug_weave ..).trans (congrArg₂ (fun a b => weave a b) hx hy)
  te := by rw [twin_weave,A.te]

end

structure Runs (o : Opt D) (a b c d : A.R) : Prop where
  src₁ : A.Obj a
  src₂ : A.Obj b
  tgt₁ : A.Obj c
  tgt₂ : A.Obj d
  left : plug (twin D c d) o = o
  right : plug o (twin D a b) = o

lemma Runs.rep {o : Opt D} {a b c d : A.R} (h : Runs o a b c d) :
    ∃ (p q r : D.C) (x : Out (reg D) (p ⊗ₒ r)) (y : In (q ⊗ₒ r)),
      peb p = c ∧ peb q = d ∧ box x y = o ∧ raw x * a = raw x ∧ b * y.val = y.val := by
  obtain ⟨p,rfl⟩ := D.all h.tgt₁
  obtain ⟨q,rfl⟩ := D.all h.tgt₂
  have sh := shape_plug o p q
  rw [h.left] at sh
  obtain ⟨r,x,y,e⟩ := sh
  refine ⟨p,q,r,before a x,after b y,rfl,rfl,?_,?_,?_⟩
  · rw [← plug_box_twin,e,h.right]
  · rw [before_val,mul_assoc,A.idem h.src₁]
  · rw [after_val,← mul_assoc,A.idem h.src₂]

variable {I : Type}

abbrev Form.opt (s : Form I) (o : I → Opt D) := s.play (extend (reg D)) o

lemma Form.right (s : Form I) {o : I → Opt D} {a b c d : I → A.R}
    (h : ∀ i, Runs (o i) (a i) (b i) (c i) (d i)) :
    plug (s.opt o) (twin D (s.arrow A a) (s.arrow A b)) = s.opt o := by
  induction s with
  | nil => exact twin_obj D A.obj_e A.obj_e
  | leaf i => exact (h i).right
  | join u v hu hv =>
    change plug (weave (u.opt o) (v.opt o))
      (twin D (A.t (u.arrow A a) (v.arrow A a)) (A.t (u.arrow A b) (v.arrow A b))) = _
    rw [← twin_weave,plug_weave,hu,hv]
    rfl

namespace Turn

variable {o : I → Opt D} {a b c d : I → A.R}

lemma rotate (g : Turn I) (h : ∀ i, Runs (o i) (a i) (b i) (c i) (d i)) :
    plug (plug (twin D (g.go A c) (g.undo A d)) (g.src.opt o))
        (twin D (g.undo A a) (g.go A b)) = g.tgt.opt o := by
  rw [plug_twin_far]
  choose p q r x y hp hq he hx hy using fun i => (h i).rep
  rw [← funext hp,← funext hq,← funext he]
  refine g.transport x y (back D _) b ?_ hy
  exact g.square (fun i => peb (p i ⊗ₒ r i)) (fun i => raw (x i)) a
    (fun i => ends (x i)) hx

theorem natural (g : Turn I) (h : ∀ i, Runs (o i) (a i) (b i) (c i) (d i)) :
    plug (twin D (g.go A c) (g.undo A d)) (g.src.opt o) =
      plug (g.tgt.opt o) (twin D (g.go A a) (g.undo A b)) := by
  rw [← g.rotate h,plug_plug,twin_plug,(g.between A).gf,(g.between A).gf,
    show a*a=a from funext (fun i => A.idem (h i).src₁),
    show b*b=b from funext (fun i => A.idem (h i).src₂),
    plug_plug,g.src.right h]
