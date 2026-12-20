module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Comp
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Basic

/-!
# Diagonal strong extension

`D : L.Const` gives a strong extension with constant links on
generic objects and bundles. More generally `L.Diag F` for a family
of strong extensions from a fixed source. Use `D.link`, `D.blink`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet Filter

universe u
variable {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {W : ι → Coh} {V Z : Coh}
variable [Z.Strict] [∀ i, (W i).Strict] [V.Strict]
variable (L : Ultra U W V) (F : ∀ i, Z.Strong (W i))

/-- Generic links for a diagonal map. -/
structure DiagLaw (g : Z.G.Map V.G) [g.PP] (l : Z.G.Ob → L.g.UPLink) : Prop where
  src (X) : (l X).src = fun i => (F i).g.ob X
  tgt (X) : (l X).tgt = g.ob X
  arr {X Y f} (hf : f :ₒ X ⟶ Y) :
    (l X).Arr (l Y) (fun i => (F i).g.arr f) (g.arr f)
  cut {X A} (h : A ≤ X.full) : (l X).Cut (fun i => (F i).g.cut A) (g.cut A)
  one : l 1 = 1
  mul (X Y) : l (X * Y) = l X * l Y
  plus (X Y) : l (X ⊞ Y) = (l X).plus (l Y)

/-- Diagonal extension. Use `link` not `l` (definitional typing). -/
structure Diag extends Z.Strong V where
  l : Z.G.Ob → L.g.UPLink
  law : L.DiagLaw F g l
  passes {A} : Z.Bundle A →
    L.Pass (fun i => (F i).c.ob A) (l (Z.η.ob A)) (c.ob A)

/-- Extension by constants. -/
abbrev Const (L : Ultra U (fun _ => Z) V) := L.Diag (fun _ => Strong.id Z)

variable {L F}
namespace Diag
variable (D : L.Diag F)

/-- The generic link for a diagonal extension. -/
def link (X : Z.G.Ob) : L.g.UPLink where
  src i := (F i).g.ob X
  tgt := D.g.ob X
  fits := D.law.src X ▸ (D.l X).fits
  dom := L.g.dom_all _
  iso := (D.l X).iso
  iso_on := by rw [← D.law.src, ← D.law.tgt]; exact (D.l X).iso_on
  isIso := (D.l X).isIso

@[simp] theorem src_link (X) : (D.link X).src = fun i => (F i).g.ob X := rfl
@[simp] theorem tgt_link (X) : (D.link X).tgt = D.g.ob X := rfl

theorem l_eq_link : D.l = D.link :=
  funext fun X => Sheet.Map.UPLink.ext (D.law.src X) rfl

theorem diagLaw : L.DiagLaw F D.g D.link := D.l_eq_link ▸ D.law

theorem link_arr {X Y f} (hf : f :ₒ X ⟶ Y) :
    (D.link X).Arr (D.link Y) (fun i => (F i).g.arr f) (D.g.arr f) :=
  D.diagLaw.arr hf
theorem link_cut {X A} (h : A ≤ X.full) :
    (D.link X).Cut (fun i => (F i).g.cut A) (D.g.cut A) :=
  D.diagLaw.cut h

@[simp] theorem link_one : D.link 1 = 1 := D.diagLaw.one
@[simp] theorem link_mul (X Y) : D.link (X * Y) = D.link X * D.link Y := D.diagLaw.mul ..
@[simp] theorem link_plus (X Y) :
    D.link (X ⊞ Y) = (D.link X).plus (D.link Y) := D.diagLaw.plus ..

/-- The bundle link for a diagonal extension. -/
def blink {A} (h : Z.Bundle A) : L.BLink where
  src i := (F i).c.ob A
  tgt := D.c.ob A
  g := D.link (Z.η.ob A)
  pass := D.l_eq_link ▸ D.passes h

@[simp] theorem src_blink {A} (h : Z.Bundle A) : (D.blink h).src = fun i => (F i).c.ob A := rfl
@[simp] theorem tgt_blink {A} (h : Z.Bundle A) : (D.blink h).tgt = D.c.ob A := rfl
@[simp] theorem g_blink {A} (h : Z.Bundle A) : (D.blink h).g = D.link (Z.η.ob A) := rfl

theorem blink_arr {A B f} (ha : Z.Bundle A) (hb : Z.Bundle B) (hf : f :ₒ A ⟶ B) :
    (D.blink ha).Arr (D.blink hb) (fun i => (F i).c.arr f) (D.c.arr f) where
  host := .of_forall fun i => (F i).c.arr_on hf
  on := D.c.arr_on hf
  eta := by
    simp only [g_blink, Coh.Map.eta_arr]
    exact D.link_arr (Z.η.arr_on hf)

@[simp] theorem link_zero : D.link 0 = 0 := by
  have hs : (D.link 0).src = (0 : L.g.UPLink).src := funext fun i => (F i).g.ob_zero
  apply Sheet.Map.UPLink.ext_link hs
  rw [Sheet.Map.UPLink.toLink_zero]
  apply Sheet.Map.Link.eq_zero _ D.g.ob_zero
  rw [Sheet.Map.UPLink.src_toLink, hs, Sheet.Map.UPLink.src_zero, UP.ob_zero]

@[simp] theorem blink_zero : D.blink Z.bundle_zero = 0 :=
  BLink.ext (funext fun i => (F i).c.ob_zero) D.c.ob_zero (by simp [Z.η.ob_zero])

@[simp] theorem blink_one : D.blink Z.bundle_one = 1 :=
  BLink.ext (funext fun i => (F i).c.ob_one) D.c.ob_one (by simp [Z.η.ob_one])

theorem blink_plus {A B} (ha : Z.Bundle A) (hb : Z.Bundle B) :
    D.blink (ha.plus hb) = (D.blink ha).plus (D.blink hb) :=
  BLink.ext (funext fun i => (F i).c.ob_plusT ..) (D.c.ob_plusT ..) (by simp [Z.η.ob_plusT])

theorem blink_mul {A B} (ha : Z.Bundle A) (hb : Z.Bundle B) :
    D.blink (ha.mul hb) = D.blink ha * D.blink hb := by
  apply BLink.ext
  · funext i; exact (F i).c.ob_mul ((F i).c.dom_all A) ((F i).c.dom_all B)
  · exact D.c.ob_mul (D.c.dom_all A) (D.c.dom_all B)
  · simp [Z.η.ob_mul (Z.η.dom_all A) (Z.η.dom_all B)]

variable {Z' : Coh} [Z'.Strict]

/-- Precompose a diagonal extension. -/
def precomp (H : Z'.Strong Z) : L.Diag (fun i => (F i).comp H) where
  toStrong := D.toStrong.comp H
  l X := D.link (H.g.ob X)
  law := {
    src _ := rfl
    tgt _ := rfl
    arr hf := D.link_arr (H.g.arr_on hf)
    cut {X A} h := D.link_cut (show H.g.cut A ≤ (H.g.ob X).full from by
      rw [← H.g.cut_full (H.g.dom_all _)]
      exact H.g.cut_mono h)
    one := by rw [H.g.ob_one, D.link_one]
    mul X Y := by rw [H.g.ob_mul (H.g.dom_all X) (H.g.dom_all Y), D.link_mul]
    plus X Y := by rw [H.g.ob_plusT, D.link_plus] }
  passes {A} h := by
    rw [← H.eta_ob]
    exact (D.blink (H.bundle h)).pass

theorem precomp_toStrong (H : Z'.Strong Z) :
    (D.precomp H).toStrong = D.toStrong.comp H := rfl

theorem precomp_link (H : Z'.Strong Z) (X) :
    (D.precomp H).link X = D.link (H.g.ob X) := rfl

theorem precomp_blink (H : Z'.Strong Z) {A} (h : Z'.Bundle A) :
    (D.precomp H).blink h = D.blink (H.bundle h) :=
  BLink.ext rfl rfl (by simp only [g_blink, D.precomp_link, H.eta_ob])

end Diag

namespace Const
variable {L : Ultra U (fun _ => Z) V} (D : L.Const)

theorem const_arr {X Y f} (hf : f :ₒ X ⟶ Y) :
    (D.link X).Arr (D.link Y) (fun _ => f) (D.g.arr f) := D.link_arr hf
theorem const_cut {X A} (h : A ≤ X.full) :
    (D.link X).Cut (fun _ => A) (D.g.cut A) := D.link_cut h

theorem const_blink {A B f} (ha : Z.Bundle A) (hb : Z.Bundle B) (hf : f :ₒ A ⟶ B) :
    (D.blink ha).Arr (D.blink hb) (fun _ => f) (D.c.arr f) := D.blink_arr ha hb hf

end Const

end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Limit
open Sheet
universe u

/-- Service to construct diagonal extensions. -/
class DiagTheory : Prop where
  nonempty {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι} [FreeUl U]
    {W : ι → Coh} {V Z : Coh} [∀ i, (W i).Core] [V.Core] [Z.Core]
    (L : Limit U W V) (F : ∀ i, Z.Strong (W i)) :
    Nonempty (L.Diag F)
  given {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι} [FreeUl U]
    {W : ι → Coh} {V Z : Coh} [∀ i, (W i).Core] [V.Core] [Z.Core]
    (L : Limit U W V) {F : ∀ i, Z.Strong (W i)}
    {g : Z.G.Map V.G} [g.Total] [g.PP] [g.Sym] [g.Strict] {l} :
    L.DiagLaw F g l → ∃ D : L.Diag F, D.Over g ∧ D.link = l

variable {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι} [FreeUl U]
    {W : ι → Coh} {V Z : Coh} [∀ i, (W i).Core] [V.Core] [Z.Core] [DiagTheory.{u}]

def diag (L : Limit U W V) (F : ∀ i, Z.Strong (W i)) : L.Diag F :=
  (DiagTheory.nonempty L F).some

def const (L : Limit U (fun _ => Z) V) : L.Const :=
  L.diag _

end OAI.NumberTheory.BSD.RADCOM.Coh.Limit
