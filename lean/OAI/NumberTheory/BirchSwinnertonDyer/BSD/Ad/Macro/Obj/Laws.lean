module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Data
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Obj.Internal.Internal

/-!
# Macro lens: core laws

This is the interface for working with objects and their representatives;
the geometry and rank calculus do not directly depend on the
implementation of the quotient.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Filter Filter

namespace BSD.Ad.Macro.Obj

variable {I : Type} {e : Macro I}
variable {X Y Z : I → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
variable [∀ i, AddCommGroup (Z i)] [∀ i, Finite (Z i)]

variable (x x' : e.Obj X) (y : e.Obj Y) (z : e.Obj Z)

lemma defect_nonneg (f : Wire X Y) : 0 ≤ x.defect f y := by
  exact Internal.defect_nonneg x y f

lemma defect_congr {f g : Wire X Y} (h : e.Same f g) :
    x.defect f y = x.defect g y := by
  exact Internal.defect_congr x y h

lemma defect_comp (f : Wire X Y) (g : Wire Y Z) :
    x.defect (g.comp f) z ≤ x.defect f y + y.defect g z := by
  exact Internal.defect_comp x y z f g

@[simp] lemma defect_zero : x.defect 0 y = 0 := by
  exact Internal.defect_zero x y

lemma id_arrow : x.Arrow (Wire.id X) x := by
  exact Internal.id_arrow x

lemma neg_arrow : x.Arrow (-Wire.id X) x := by
  exact Internal.neg_arrow x

lemma antisymm {x x' : e.Obj X} : x ≤ x' → x' ≤ x → x = x' := by
  exact Internal.antisymm

lemma D_sub : x.D x' - x'.D x = x.len - x'.len := by
  exact Internal.D_sub x x'

lemma defect_pair (f : Wire X Y) (g : Wire X Z) :
    x.defect (f.pair g) (y.tensor z) ≤ x.defect f y + x.defect g z := by
  exact Internal.defect_pair x y z f g

lemma defect_tensor (f : Wire (Pair X Y) Z) :
    (x.tensor y).defect f z ≤ x.defect (f.comp Wire.inl) z + y.defect (f.comp Wire.inr) z := by
  exact Internal.defect_tensor x y z f

lemma len_tensor : (x.tensor y).len = x.len + y.len := by
  exact Internal.len_tensor x y

lemma defect_shift (f : Wire X Y) (t : ℝ) :
    (x.shift t).defect f (y.shift t) = x.defect f y := by
  exact Internal.defect_shift x y f t

@[simp] lemma shift_zero : x.shift 0 = x := by
  exact Internal.shift_zero x

lemma shift_shift (s t : ℝ) : (x.shift s).shift t = x.shift (s+t) := by
  exact Internal.shift_shift x s t

lemma len_shift (t : ℝ) : (x.shift t).len = x.len + t • e.span X := by
  exact Internal.len_shift x t

lemma D_convex (a b : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    x.D (x'.shift ((1-t)*a + t*b)) ≤ (1-t) • x.D (x'.shift a) + t • x.D (x'.shift b) := by
  exact Internal.D_convex x x' a b ht

lemma exists_caps : ∃ a b, x.Caps a b := by
  exact Internal.exists_caps x

lemma d2_nonneg : 0 ≤ x.d2 x' := by
  exact Internal.d2_nonneg x x'

@[simp] lemma d2_self : x.d2 x = 0 := by
  exact Internal.d2_self x

lemma d2_comm : x.d2 x' = x'.d2 x := by
  exact Internal.d2_comm x x'

lemma d2_shift_left (t : ℝ) :
    (x.shift t).d2 x' = x.d2 x' + (2*t) • (x.len - x'.len) + t^2 • e.span X := by
  exact Internal.d2_shift_left x x' t

lemma d2_tensor (y' : e.Obj Y) :
    (x.tensor y).d2 (x'.tensor y') = x.d2 x' + y.d2 y' := by
  exact Internal.d2_tensor x x' y y'

lemma d2_quad (u v : e.Obj X) :
    x.d2 x' + u.d2 v ≤ x.d2 u + x'.d2 u + x.d2 v + x'.d2 v := by
  exact Internal.d2_quad x x' u v

lemma d2_triangle (u : e.Obj X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a*b) • x.d2 x' ≤ a • x.d2 u + b • u.d2 x' := by
  exact Internal.d2_triangle x x' u ha hb hab

lemma defect_out {q : Wire X Y} (hq : e.Surj q) (g : Wire Y Z) :
    (x.out q).defect g z = x.defect (g.comp q) z := by
  exact Internal.defect_out x z hq g

lemma defect_ins {j : Wire Y Z} (hj : e.Inj j) (f : Wire X Y) :
    x.defect f (z.ins j) = x.defect (j.comp f) z := by
  exact Internal.defect_ins x z hj f

lemma len_ses {j : Wire Y X} {q : Wire X Z} (h : e.SES j q) :
    (x.ins j).len + (x.out q).len = x.len := by
  exact Internal.len_ses x h

lemma d2_ses {j : Wire Y X} {q : Wire X Z} (h : e.SES j q) :
    (x.ins j).d2 (x'.ins j) + (x.out q).d2 (x'.out q) ≤ x.d2 x' := by
  exact Internal.d2_ses x x' h

lemma anchor_arrow (e : Macro I) (f : Wire X Y) {a b : ℝ} (h : b ≤ a) :
    (e.anchor X a).Arrow f (e.anchor Y b) := by
  exact Internal.anchor_arrow e f h

lemma anchor_shift (e : Macro I) (X : I → Type) [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    (a t : ℝ) : (e.anchor X a).shift t = e.anchor X (a+t) := by
  exact Internal.anchor_shift e X a t

lemma len_anchor (e : Macro I) (X : I → Type) [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    (a : ℝ) : (e.anchor X a).len = a • e.span X := by
  exact Internal.len_anchor e X a

lemma anchor_out {q : Wire X Y} (hq : e.Surj q) (a : ℝ) :
    (e.anchor X a).out q = e.anchor Y a := by
  exact Internal.anchor_out hq a

lemma anchor_ins {j : Wire Y X} (hj : e.Inj j) (a : ℝ) :
    (e.anchor X a).ins j = e.anchor Y a := by
  exact Internal.anchor_ins hj a

/-! Representative interface -/

lemma rep_flock : x.Rep x.flock := by
  exact Internal.rep_flock x

lemma rep_anchor (e : Macro I) (X : I → Type) [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    (t : ℝ) : (e.anchor X t).Rep (fun i => (e.s i).beacon (X i) t) := by
  exact Internal.rep_anchor e X t

variable {x x' y}
variable {p p' : e.Flock X} {q : e.Flock Y}

lemma Rep.congr (h : x.Rep p) (hh : ∀ᶠ i in e.filter, p i = p' i) : x.Rep p' := by
  exact Internal.Rep.congr h hh

lemma Rep.len (h : x.Rep p) : x.len = e.scale (fun i => (p i).len) := by
  exact Internal.Rep.len h

lemma Rep.d2 (h : x.Rep p) (k : x'.Rep p') :
    x.d2 x' = e.scale (fun i => dist (p i) (p' i) ^ 2) := by
  exact Internal.Rep.d2 h k

lemma Rep.defect (h : x.Rep p) (k : y.Rep q) (f : Wire X Y) :
    x.defect f y = e.scale (fun i => (p i).defect (f i) (q i)) := by
  exact Internal.Rep.defect h k f

lemma Rep.caps (h : x.Rep p) {a b : ℝ} (hc : ∀ᶠ i in e.filter, (p i).Caps a b) :
    x.Caps a b := by
  exact Internal.Rep.caps h hc

lemma Rep.tensor (h : x.Rep p) (k : y.Rep q) :
    (x.tensor y).Rep (fun i => (p i).ten (q i)) := by
  exact Internal.Rep.tensor h k

lemma Rep.shift (h : x.Rep p) (t : ℝ) :
    (x.shift t).Rep (fun i => (p i).shift t) := by
  exact Internal.Rep.shift h t

lemma Rep.head (h : x.Rep p) (Z : I → Type)
    [∀ i, AddCommGroup (Z i)] [∀ i, Finite (Z i)]
    {f : Wire X Y} (hh : ∀ᶠ i in e.filter, ∃ F : Flag (X i) (Y i) (Z i),
      F.proj = f i ∧ (p i).head F.e = q i) :
    (x.out f).Rep q := by
  exact Internal.Rep.head h Z hh

lemma Rep.tail (h : x.Rep p) (Z : I → Type)
    [∀ i, AddCommGroup (Z i)] [∀ i, Finite (Z i)]
    {f : Wire Y X} (hh : ∀ᶠ i in e.filter, ∃ F : Flag (X i) (Z i) (Y i),
      F.incl = f i ∧ (p i).tail F.e = q i) :
    (x.ins f).Rep q := by
  exact Internal.Rep.tail h Z hh

lemma Rep.perm (h : x.Rep p) {f : Wire X Y}
    (hh : ∀ᶠ i in e.filter, ∃ e' : X i ≃ Y i, (∀ a, e' a = f i a) ∧ (p i).perm e' = q i) :
    (x.out f).Rep q := by
  exact Internal.Rep.perm h hh

end BSD.Ad.Macro.Obj

end OAI.NumberTheory.BirchSwinnertonDyer
