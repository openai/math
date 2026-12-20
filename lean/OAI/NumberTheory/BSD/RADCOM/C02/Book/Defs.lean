module
public import OAI.NumberTheory.BSD.RADCOM.C02.Book.Page
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohDefs
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.SheetFlag

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

open BookData Sheet OAI.NumberTheory.HeckeWeil AR Information

variable (W : Coh) [W.Metric]

/-- All level cuts rational of degree zero. -/
def BookClear (A : W.C.Ob) (x : (W.η.ob A).Flag) : Prop :=
  ∀ t : ℝ, W.Reg A (x.atCut t) ∧ W.deg A (x.atCut t) = 0

/-- A compatible system of actions and balanced readings on binary objects. -/
structure Book where
  bit : W.C.Ob
  neutral : W.Neutral bit
  rank : W.r bit = 1
  /-- Action of label permutations by integral isomorphisms. -/
  perm {n} : Equiv.Perm (Wire n) → W.C.Arr
  perm_on {n} (g : Equiv.Perm (Wire n)) :
    perm g :ₒ bit ^ n ⟶ bit ^ n
  perm_iso {n} (g : Equiv.Perm (Wire n)) :
    (perm g).Iso
  perm_refl (n) :
    perm (Equiv.refl (Wire n)) = (bit ^ n).id
  perm_trans {n} (g f : Equiv.Perm (Wire n)) :
    perm (g.trans f) = perm f ⊚ perm g
  perm_par {n m k} (h : n + m = k) (g : Equiv.Perm (Wire n)) (f : Equiv.Perm (Wire m)) :
    perm (Wire.par h g f) = perm g * perm f
  perm_swap {n m k} (h : n + m = k) (h' : m + n = k) :
    perm (Wire.swap h h') = (bit ^ n).swap (bit ^ m)
  page (n) : Page (Wire n) (W.η.ob (bit ^ n)).Flag (W.BookClear (bit ^ n))
  perm_read {n} {α : Type} (g : Equiv.Perm (Wire n)) {f : Wire n → α}
      (hf : Uniform f) (t : ℝ) :
    (W.η.arr (perm g)).map (((page n).read (f ∘ g)).atCut t) =
      ((page n).read f).atCut t
  read_pad {n m k} {α : Type} (h : n + m = k) {f : Wire n → α}
      (hf : Uniform f) (t : ℝ) :
    ((page k).read (Wire.pad h f)).atCut t =
      ((page n).read f).atCut t * (W.η.ob (bit ^ m)).full

def Bookable : Prop := Nonempty W.Book

end OAI.NumberTheory.BSD.RADCOM.Coh
