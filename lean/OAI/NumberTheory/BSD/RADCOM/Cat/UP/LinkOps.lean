module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor

/-!
# Additive and tensor constructors on ultraproduct links
-/

@[expose] public section
noncomputable section
open Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink

variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}
variable [Small.{1} ι] [UPTheory]

open Sheet.UP
variable {D : Sheet} {F : (UP U C).Map D}

attribute [wt] dom fits isIso

@[simp, wt] theorem src_iso (l : F.UPLink) :
    l.iso.src = F.ob (UP.ob U l.src) := l.iso_on.src
@[simp, wt] theorem tgt_iso (l : F.UPLink) :
    l.iso.tgt = l.tgt := l.iso_on.tgt

@[ext] theorem ext {l m : F.UPLink} (h : l.src = m.src) (e : l.iso = m.iso) :
    l = m := by
  have k : l.tgt = m.tgt := by simpa only [tgt_iso] using congrArg Sheet.Arr.tgt e
  cases l; cases m
  cases h; cases k; cases e
  rfl

@[simp, wt] theorem src_toLink (l : F.UPLink) : l.toLink.src = UP.ob U l.src := rfl
@[simp, wt] theorem tgt_toLink (l : F.UPLink) : l.toLink.tgt = l.tgt := rfl
@[simp] theorem iso_toLink (l : F.UPLink) : l.toLink.iso = l.iso := rfl

theorem ext_link {l m : F.UPLink} (h : l.src = m.src) (e : l.toLink = m.toLink) :
    l = m := ext h (congrArg Link.iso e)

@[simp, wt] theorem src_ofLink (l : F.Link) (hx : Fits U X) (he) :
    (ofLink l hx he).src = X := rfl

@[simp, wt] theorem tgt_ofLink (l : F.Link) (hx : Fits U X) (he) :
    (ofLink l hx he).tgt = l.tgt := rfl

@[simp] theorem toLink_ofLink (l : F.Link) (hx : Fits U X) (he) :
    (ofLink l hx he).toLink = l :=
  Link.ext he rfl

instance : Zero F.UPLink :=
  ⟨ofLink 0 fits_zero (UP.ob_zero U C)⟩

instance : Inhabited F.UPLink := ⟨0⟩

@[simp, wt] theorem src_zero : (0 : F.UPLink).src = fun _ => 0 := rfl
@[simp, wt] theorem tgt_zero : (0 : F.UPLink).tgt = 0 := rfl
@[simp] theorem toLink_zero : (0 : F.UPLink).toLink = 0 :=
  toLink_ofLink ..

def plus (l m : F.UPLink) : F.UPLink :=
  ofLink (l.toLink ⊞ m.toLink) (l.fits.plus m.fits) (UP.ob_plus l.fits m.fits)

@[simp, wt] theorem src_plus (l m : F.UPLink) :
    (l.plus m).src = fun i => l.src i ⊞ m.src i := rfl
@[simp, wt] theorem tgt_plus (l m : F.UPLink) :
    (l.plus m).tgt = l.tgt ⊞ m.tgt := rfl
@[simp] theorem toLink_plus (l m : F.UPLink) :
    (l.plus m).toLink = l.toLink ⊞ m.toLink :=
  toLink_ofLink ..

theorem toLink_surjective : Function.Surjective (toLink (F := F)) := by
  intro l
  obtain ⟨X, h, e⟩ := ob_lift l.src
  exact ⟨_, toLink_ofLink l h e⟩

theorem tgt_surjective [F.EssSurj] : Function.Surjective (tgt (F := F)) := by
  intro x
  obtain ⟨l, e⟩ := EssSurj.ess_surj (F := F) x
  obtain ⟨m, rfl⟩ := toLink_surjective l
  exact ⟨m, e⟩

section
variable (F) [F.Total]

/-- Canonical link for a fitting family. -/
def _root_.OAI.NumberTheory.BSD.RADCOM.Sheet.Map.upLink (h : Fits U X) : F.UPLink :=
  ⟨X, F.ob (UP.ob U X), h, F.dom_all _, (F.ob _).id, ⟨rfl,rfl⟩, Ob.iso_id _⟩

@[simp, wt] theorem src_upLink (h : Fits U X) : (F.upLink h).src = X := rfl
@[simp, wt] theorem tgt_upLink (h : Fits U X) :
    (F.upLink h).tgt = F.ob (UP.ob U X) := rfl
@[simp] theorem iso_upLink (h : Fits U X) :
    (F.upLink h).iso = (F.ob (UP.ob U X)).id := rfl

end

variable [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]
variable [∀ i, (C i).Reg] [D.Tensor] [F.Sym]

instance : One F.UPLink := ⟨ofLink 1 fits_one (UP.ob_one U C)⟩

instance : Mul F.UPLink :=
  ⟨fun l m => ofLink (l.toLink * m.toLink) (l.fits.mul m.fits) (UP.ob_mul l.fits m.fits)⟩

@[simp, wt] theorem src_one : (1 : F.UPLink).src = fun _ => 1 := rfl
@[simp, wt] theorem tgt_one : (1 : F.UPLink).tgt = 1 := rfl
@[simp] theorem toLink_one : (1 : F.UPLink).toLink = 1 := toLink_ofLink ..

@[simp, wt] theorem src_mul (l m : F.UPLink) :
    (l*m).src = fun i => l.src i * m.src i := rfl
@[simp, wt] theorem tgt_mul (l m : F.UPLink) :
    (l*m).tgt = l.tgt * m.tgt := rfl
@[simp] theorem toLink_mul (l m : F.UPLink) :
    (l*m).toLink = l.toLink * m.toLink := toLink_ofLink ..

instance : Monoid F.UPLink where
  one_mul l := ext_link (by simp) (by simp)
  mul_one l := ext_link (by simp) (by simp)
  mul_assoc l m n := ext_link (by simp [mul_assoc]) (by simp [mul_assoc])

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink
