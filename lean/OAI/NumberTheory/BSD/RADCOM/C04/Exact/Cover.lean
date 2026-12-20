module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.TableLink
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.BArr
public import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.Ops

/-!
# Operations on covered diagrams
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet Filter

variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh}
variable {L : Ultra U W V}

namespace BBind

def ofLink (a : L.BLink)
    {A : ∀ i, (W i).C.Ob} {B : V.C.Ob}
    (hs : a.src = A) (ht : a.tgt = B)
    (hg : a.g.src = fun i => (W i).η.ob (A i)) : L.BBind A B :=
  .mk' _ hg (by subst A B; exact a.pass)

@[simp] theorem link_ofLink (a : L.BLink)
    {A : ∀ i, (W i).C.Ob} {B : V.C.Ob}
    (hs : a.src = A) (ht : a.tgt = B)
    (hg : a.g.src = fun i => (W i).η.ob (A i)) :
    (ofLink a hs ht hg).link = a := by
  apply BLink.ext hs.symm ht.symm
  simp only [ofLink, link_mk']

end BBind

variable {N : Net}
namespace Cover
variable {X : ∀ i, (W i).C.Table N} {Y : V.C.Table N}

section
variable (p : N.V → L.BLink)
  (hs : ∀ j, (p j).src = fun i => (X i).obj j)
  (ht : ∀ j, (p j).tgt = Y.obj j)
  (hg : ∀ j, (p j).g.src = fun i => (W i).η.ob ((X i).obj j))
  (he : ∀ e, (p (N.src e)).Arr (p (N.tgt e)) (fun i => (X i).arr e) (Y.arr e))

include he

def mk' : L.Cover X Y where
  bind j := .ofLink (p j) (hs j) (ht j) (hg j)
  edge e := by simpa only [BBind.link_ofLink] using he e

@[simp] theorem pt_mk' (j) : (mk' p hs ht hg he).pt j = p j := by
  simp only [pt, mk', BBind.link_ofLink]
end

variable {X' : ∀ i, (W i).C.Table N} {Y' : V.C.Table N}
  (a : L.Cover X Y)

def retype (hs : X = X') (ht : Y = Y') : L.Cover X' Y' := ht ▸ hs ▸ a

@[simp] theorem pt_retype (hs : X = X') (ht : Y = Y') (j) :
    (a.retype hs ht).pt j = a.pt j := by
  subst X' Y'; rfl

variable (b : L.Cover X' Y')

def hom (f : ∀ i, N.V → (W i).C.Arr) (j : N.V) : V.C.Arr :=
  (a.pt j).arr (b.pt j) (fun i => f i j)

section
variable [L.BundleLaws] {f : ∀ i, N.V → (W i).C.Arr}

theorem arr_hom (hf : ∀ᶠ i in U, (X i).IsHom (X' i) (f i)) (j) :
    (a.pt j).Arr (b.pt j) (fun i => f i j) (a.hom b f j) :=
  (a.pt j).arr_self (b.pt j) (hf.mono fun _ h => h.on j)

theorem isHom_hom (hf : ∀ᶠ i in U, (X i).IsHom (X' i) (f i)) :
    Y.IsHom Y' (a.hom b f) where
  on j := (a.arr_hom b hf j).on
  comm e :=
    ((a.arr_hom b hf _).comp (a.arr e)).eq_of
      ((b.arr e).comp (a.arr_hom b hf _)) (hf.mono fun _ h => h.comm e)
end

variable [∀ i, (W i).Strict] [V.Strict]

def plus : L.Cover (fun i => X i ⊞ X' i) (Y ⊞ Y') :=
  .mk' (fun j => (a.pt j).plus (b.pt j))
    (fun _ => rfl) (fun _ => rfl)
    (fun _ => funext fun i => ((W i).η.ob_plusT ..).symm)
    (fun e => (a.arr e).plus (b.arr e))

@[simp] theorem pt_plus (j) : (a.plus b).pt j = (a.pt j).plus (b.pt j) := by simp [plus]

omit [V.Strict] in
def zero (L : Ultra U W V) (N : Net) : L.Cover (N := N) 0 0 :=
  .mk' (fun _ => 0)
    (fun _ => rfl) (fun _ => rfl)
    (fun _ => funext fun i => (W i).η.ob_zero.symm)
    (fun _ => BLink.Arr.id 0)

omit [V.Strict] in
@[simp] theorem pt_zero (j) : (zero L N).pt j = 0 := by simp [zero]

variable {A : ∀ i, (W i).C.Ob} {B : V.C.Ob}

def right (u : L.BBind A B) :
    L.Cover (fun i => (X i).right (A i)) (Y.right B) :=
  .mk' (fun j => a.pt j * u.link)
    (fun _ => rfl) (fun _ => rfl)
    (fun _ => funext fun i => ((W i).η.ob_mulT ..).symm)
    (fun e => (a.arr e).mul (BLink.Arr.id u.link))

@[simp] theorem pt_right (u : L.BBind A B) (j) :
    (a.right u).pt j = a.pt j * u.link := by simp [right]

def left (u : L.BBind A B) :
    L.Cover (fun i => (X i).left (A i)) (Y.left B) :=
  .mk' (fun j => u.link * a.pt j)
    (fun _ => rfl) (fun _ => rfl)
    (fun _ => funext fun i => ((W i).η.ob_mulT ..).symm)
    (fun e => (BLink.Arr.id u.link).mul (a.arr e))

@[simp] theorem pt_left (u : L.BBind A B) (j) :
    (a.left u).pt j = u.link * a.pt j := by simp [left]

end Cover
end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
