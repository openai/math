module

public import OAI.NumberTheory.BSD.C03.Form.Basic

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC

variable {A : AC}

namespace Form

variable {X Y : A.G.Obj}

/-- Integral with saturated image. Characterized here using degree. -/
structure IsStrict (L : A.Form X) (M : A.Form Y) (f : X ⟶ₒ Y) : Prop where
  integral : L.Integral M f
  balance : L.deg f.ker + M.deg f.range = ↑L.mass

/-- Admissible monomorphism. -/
structure Embeds (L : A.Form X) (M : A.Form Y) (f : X ⟶ₒ Y) : Prop where
  strict : L.IsStrict M f
  injective : Function.Injective f

/-- Admissible epimorphism. -/
structure Projects (L : A.Form X) (M : A.Form Y) (f : X ⟶ₒ Y) : Prop where
  strict : L.IsStrict M f
  surjective : Function.Surjective f

end Form

/-- Raw decoration data. See the class `D.Lawful` for the laws.

To keep the proof dependency graph shallow this is split off; clients can
define their concrete `D` and let proving the laws wait for another file. -/
structure Decor (A : AC) where
  Raw (X : A.G.Obj) : Type 2
  form {X : A.G.Obj} (d : Raw X) : A.Form X
  Good {X Y : A.G.Obj} (d : Raw X) (e : Raw Y) : (X ⟶ₒ Y) → Prop

namespace Decor

variable (D : A.Decor)

/-- Laws on raw decorations.

`transport`: data follows an isomorphism that changes generic fiber.

`ker` and `coker`: only the good strict arrows have their
kernels and cokernels guaranteed.

`cancel_mono`: can test an arrow by composing with a good admissible
monomorphism. In particular an isometry which is good is good both ways.

`cancel_epi`: similarly in the other direction. -/
class Lawful : Prop where
  integral {X Y : A.G.Obj} {d : D.Raw X} {e : D.Raw Y} {f} :
    D.Good d e f → (D.form d).Integral (D.form e) f
  good_id {X : A.G.Obj} (d : D.Raw X) : D.Good d d X.id
  good_comp {X Y Z : A.G.Obj} {d : D.Raw X} {e : D.Raw Y} {k : D.Raw Z} {g f} :
    D.Good e k g → D.Good d e f → D.Good d k (g.comp f)
  good_zero {X Y : A.G.Obj} (d : D.Raw X) (e : D.Raw Y) : D.Good d e 0
  good_sub {X Y : A.G.Obj} {d : D.Raw X} {e : D.Raw Y} {f g} :
    D.Good d e f → D.Good d e g → D.Good d e (f - g)
  transport {X Y : A.G.Obj} (d : D.Raw X) (i : X ≅ₒ Y) :
    ∃ e, D.Good d e i.hom ∧ D.Good e d i.symm.hom
  zero (X : A.G.Obj) : Subsingleton X → Nonempty (D.Raw X)
  prod {X Y : A.G.Obj} (d : D.Raw X) (e : D.Raw Y) :
    ∃ k : D.Raw (X ×ₒ Y),
      D.Good k d (X.fst Y) ∧ D.Good k e (X.snd Y) ∧
      D.Good d k (X.inl Y) ∧ D.Good e k (X.inr Y)
  ker {X Y : A.G.Obj} {d : D.Raw X} {e : D.Raw Y} {f} :
    D.Good d e f → (D.form d).IsStrict (D.form e) f →
    ∃ k, D.Good k d f.ker.incl ∧ (D.form k).Embeds (D.form d) f.ker.incl
  coker {X Y : A.G.Obj} {d : D.Raw X} {e : D.Raw Y} {f} :
    D.Good d e f → (D.form d).IsStrict (D.form e) f →
    ∃ k, D.Good e k f.range.proj ∧ (D.form e).Projects (D.form k) f.range.proj
  cancel_mono {X Y Z : A.G.Obj} {d : D.Raw X} {e : D.Raw Y} {k : D.Raw Z} {g f} :
    D.Good e k g → (D.form e).Embeds (D.form k) g →
    D.Good d k (g.comp f) → D.Good d e f
  cancel_epi {X Y Z : A.G.Obj} {d : D.Raw X} {e : D.Raw Y} {k : D.Raw Z} {g f} :
    D.Good d e f → (D.form d).Projects (D.form e) f →
    D.Good d k (g.comp f) → D.Good e k g

/-- Decoration modulo isomorphism over the identity on a fixed generic fiber.

Here and below use `Quot` so the data can be stated without threading
lawfulness proofs through all clients. -/
def Mark (X : A.G.Obj) : Type 2 :=
  Quot fun d e => D.Good d e X.id ∧ D.Good e d X.id

variable {X Y : A.G.Obj}

def mark (d : D.Raw X) : D.Mark X := Quot.mk _ d

namespace Mark
variable {D}

def raw (x : D.Mark X) : D.Raw X := Quot.out x

def form (x : D.Mark X) : A.Form X := D.form x.raw

def Allows (x : D.Mark X) (y : D.Mark Y) (f : X ⟶ₒ Y) : Prop := D.Good x.raw y.raw f

@[simp] theorem mark_raw (x : D.Mark X) : D.mark x.raw = x := Quot.out_eq _

end Mark

variable {Z : A.G.Obj}

theorem mark_eq_of_good_id {d e : D.Raw X}
    (h : D.Good d e X.id) (k : D.Good e d X.id) : D.mark d = D.mark e :=
  Quot.sound ⟨h,k⟩

variable [D.Lawful]

namespace Good

variable {D}

theorem integral {d : D.Raw X} {e : D.Raw Y} {f}
    (h : D.Good d e f) : (D.form d).Integral (D.form e) f :=
  Lawful.integral h

theorem id (d : D.Raw X) : D.Good d d X.id := Lawful.good_id d

theorem comp {d : D.Raw X} {e : D.Raw Y} {k : D.Raw Z} {g f}
    (hg : D.Good e k g) (hf : D.Good d e f) : D.Good d k (g.comp f) :=
  Lawful.good_comp hg hf

theorem zero (d : D.Raw X) (e : D.Raw Y) : D.Good d e 0 :=
  Lawful.good_zero d e

theorem sub {d : D.Raw X} {e : D.Raw Y} {f g}
    (hf : D.Good d e f) (hg : D.Good d e g) : D.Good d e (f - g) :=
  Lawful.good_sub hf hg

theorem neg {d : D.Raw X} {e : D.Raw Y} {f}
    (hf : D.Good d e f) : D.Good d e (-f) := by
  simpa using (zero _ _).sub hf

theorem add {d : D.Raw X} {e : D.Raw Y} {f g}
    (hf : D.Good d e f) (hg : D.Good d e g) : D.Good d e (f + g) := by
  simpa using hf.sub hg.neg

end Good

theorem good_id_of_mark_eq {d e : D.Raw X} (h : D.mark d = D.mark e) : D.Good d e X.id := by
  let s : Setoid (D.Raw X) := {
    r d e := D.Good d e X.id ∧ D.Good e d X.id
    iseqv := {
      refl d := ⟨Good.id d, Good.id d⟩
      symm h := ⟨h.2, h.1⟩
      trans h g := ⟨g.1.comp h.1, h.2.comp g.2⟩
    }
  }
  exact (show s.r d e from @Quotient.exact _ s d e h).1

theorem mark_eq_iff (d e : D.Raw X) :
    D.mark d = D.mark e ↔ D.Good d e X.id ∧ D.Good e d X.id :=
  ⟨fun h => ⟨D.good_id_of_mark_eq h,D.good_id_of_mark_eq h.symm⟩,
   fun h => D.mark_eq_of_good_id h.1 h.2⟩

theorem good_raw_mark (d : D.Raw X) : D.Good d (D.mark d).raw X.id :=
  D.good_id_of_mark_eq (Mark.mark_raw _).symm

theorem good_raw_mark' (d : D.Raw X) : D.Good (D.mark d).raw d X.id :=
  D.good_id_of_mark_eq (Mark.mark_raw _)

@[simp] theorem form_mark (d : D.Raw X) : (D.mark d).form = D.form d :=
  Form.eq_of_integral (D.good_raw_mark' d).integral (D.good_raw_mark d).integral

@[simp] theorem allows_mark (d : D.Raw X) (e : D.Raw Y) (f : X ⟶ₒ Y) :
    (D.mark d).Allows (D.mark e) f ↔ D.Good d e f := by
  unfold Mark.Allows
  exact ⟨fun h => (D.good_raw_mark' _).comp (h.comp (D.good_raw_mark _)),
    fun h => (D.good_raw_mark _).comp (h.comp (D.good_raw_mark' _))⟩

namespace Good
variable {D}

theorem allows {d : D.Raw X} {e : D.Raw Y} {f : X ⟶ₒ Y}
    (h : D.Good d e f) : (D.mark d).Allows (D.mark e) f :=
  (D.allows_mark _ _ _).mpr h
end Good

namespace Mark

variable {D} {x : D.Mark X} {y : D.Mark Y} {z : D.Mark Z} {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z}

namespace Allows

omit [D.Lawful] in
theorem good (h : x.Allows y f) : D.Good x.raw y.raw f := h

theorem integral (h : x.Allows y f) : x.form.Integral y.form f :=
  h.good.integral

theorem id (x : D.Mark X) : x.Allows x X.id :=
  Good.id _

theorem comp (hg : y.Allows z g) (hf : x.Allows y f) : x.Allows z (g.comp f) :=
  hg.good.comp hf.good

theorem zero (x : D.Mark X) (y : D.Mark Y) : x.Allows y 0 :=
  Good.zero _ _

theorem sub {g} (hf : x.Allows y f) (hg : x.Allows y g) : x.Allows y (f - g) :=
  hf.good.sub hg.good

theorem neg (hf : x.Allows y f) : x.Allows y (-f) :=
  hf.good.neg

theorem add {g} (hf : x.Allows y f) (hg : x.Allows y g) : x.Allows y (f + g) :=
  hf.good.add hg.good

theorem cancel_mono (hg : y.Allows z g) (hm : y.form.Embeds z.form g)
    (h : x.Allows z (g.comp f)) : x.Allows y f :=
  Lawful.cancel_mono hg.good hm h.good

theorem cancel_epi (hf : x.Allows y f) (he : x.form.Projects y.form f)
    (h : x.Allows z (g.comp f)) : y.Allows z g :=
  Lawful.cancel_epi hf.good he h.good

end Allows

omit [D.Lawful] in
theorem eq_of_allows {x y : D.Mark X} (h : x.Allows y X.id) (k : y.Allows x X.id) : x = y := by
  rw [← mark_raw x, ← mark_raw y]
  exact D.mark_eq_of_good_id h k

instance : PartialOrder (D.Mark X) where
  le x y := x.Allows y X.id
  le_refl := Allows.id
  le_trans _ _ _ h g := Allows.comp g h
  le_antisymm _ _ := eq_of_allows

theorem le_def (x y : D.Mark X) : x ≤ y ↔ x.Allows y X.id := Iff.rfl

theorem form_mono : Monotone (form : D.Mark X → A.Form X) :=
  fun _ _ h => Allows.integral h

end Mark

end Decor

namespace Decor

/-- An exact operation on decorations which doesn't move the generic fiber
(but may change the form). As above, the laws are separated. -/
structure Push (D E : A.Decor) where
  map {X : A.G.Obj} : D.Mark X → E.Mark X

namespace Push
variable {D E : A.Decor} {X Y : A.G.Obj}

@[ext] theorem ext {p q : D.Push E} (h : ∀ {X} (x : D.Mark X), p.map x = q.map x) :
    p = q := by
  cases p; cases q; congr
  exact funext fun _ => funext h

/-- `Push` is a functor preserving strictness of arrows. -/
class Lawful (p : D.Push E) : Prop where
  map_allows : ∀ {X Y : A.G.Obj} {x : D.Mark X} {y : D.Mark Y} {f : X ⟶ₒ Y},
    x.Allows y f → (p.map x).Allows (p.map y) f
  map_strict : ∀ {X Y : A.G.Obj} {x : D.Mark X} {y : D.Mark Y} {f : X ⟶ₒ Y},
    x.Allows y f → x.form.IsStrict y.form f →
    (p.map x).form.IsStrict (p.map y).form f

theorem allows (p : D.Push E) [p.Lawful] {x : D.Mark X} {y : D.Mark Y}
    {f} (h : x.Allows y f) : (p.map x).Allows (p.map y) f :=
  Lawful.map_allows h

theorem strict (p : D.Push E) [p.Lawful] {x : D.Mark X} {y : D.Mark Y}
    {f} (h : x.Allows y f) (hs : x.form.IsStrict y.form f) :
    (p.map x).form.IsStrict (p.map y).form f :=
  Lawful.map_strict h hs

section raw

variable (g : ∀ {X}, D.Raw X → E.Raw X)

/-- Construct a push by giving it first on raw decorations. -/
def ofRaw : D.Push E where
  map x := E.mark (g x.raw)

variable (hg : ∀ {X Y} {d : D.Raw X} {e : D.Raw Y} {f},
  D.Good d e f → E.Good (g d) (g e) f)

include hg

theorem lawful_ofRaw [E.Lawful]
    (hs : ∀ {X Y} {d : D.Raw X} {e : D.Raw Y} {f},
      D.Good d e f → (D.form d).IsStrict (D.form e) f →
      (E.form (g d)).IsStrict (E.form (g e)) f) :
    (ofRaw g).Lawful where
  map_allows h := (hg h.good).allows
  map_strict := by
    intro X Y x y f h h'
    simpa only [ofRaw, form_mark] using hs h.good h'

theorem ofRaw_mark [D.Lawful] (d : D.Raw X) :
    (ofRaw g).map (D.mark d) = E.mark (g d) :=
  E.mark_eq_of_good_id (hg (D.good_raw_mark' d)) (hg (D.good_raw_mark d))

end raw

end Push
end Decor

end OAI.NumberTheory.BSD.AC
