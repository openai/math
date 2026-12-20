module
public import OAI.NumberTheory.BSD.Central.Deck.Plot
public import OAI.NumberTheory.BSD.Cat.Neutral.Strong
public import OAI.NumberTheory.BSD.Cat.LinkPre
public import OAI.NumberTheory.BSD.Cat.Mat.Defs
import OAI.NumberTheory.BSD.Cat.SquareTensor
import OAI.NumberTheory.BSD.Cat.Neutral.NMapPi

/-!
# Ambient expansion through a plot

For a family of low clear objects, a choice of images through
both extensions, used for the ambient of a mask. This also gives a
composite link from low clear to high generic. The latter will be
used as the left link in a composite outer square.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10
open ShaFiniteness Stage Obj

variable {G : PhaseGroup} {A D : Deck G} {I : Type}

structure Reach (p : A.Plot D) (a : I → A.A.N.Obj) where
  b : I → p.B.A.N.Obj
  d : I → D.A.N.Obj
  e (i) : p.e.F.N.Link (a i) (b i)
  z (i) : p.z.F.N.Link (b i) (d i)

namespace Reach

instance (p : A.Plot D) (a : I → A.A.N.Obj) : Nonempty (Reach p a) :=
  ⟨⟨_,_,fun _ => p.e.F.N.root _, fun _ => p.z.F.N.root _⟩⟩

variable {p : A.Plot D} {a a' : I → A.A.N.Obj} (R : Reach p a) (S : Reach p a')

def g (i) : p.z.F.Link (p.B.A.nb (R.b i)) (D.A.nb (R.d i)) :=
  p.z.F.nbLink (R.z i)

def joint (i) : (p.z.F.N.comp p.e.F.N).Link (a i) (R.d i) :=
  (R.z i).comp (R.e i)

def gen (i) : (D.A.nG.comp (p.z.F.N.comp p.e.F.N)).Link (a i) (D.A.nG.obj (R.d i)) :=
  (D.A.nG.root _).comp (R.joint i)

/-- Composite clear expansion, read also by mapping through the
bundle link (for the second extension). -/
theorem gen_cut (i) (U : (a i).Cut) :
    (R.gen i).cut U =
      (R.g i).fiber.cut (p.B.A.nG.cut ((R.e i).cut U)) := by
  rw [gen, joint, AddFun.Link.comp_cut, AddFun.Link.comp_cut,
    D.A.nG.root_cut, D.A.nG_cut, p.B.A.nG_cut]
  exact p.z.F.clearCut_link_cut (R.z i) _

@[implicit_reducible]
def tens : Reach p (fun i => a i ⊗ₒ a' i) where
  b i := R.b i ⊗ₒ S.b i
  d i := R.d i ⊗ₒ S.d i
  e i := (R.e i).tens (S.e i)
  z i := (R.z i).tens (S.z i)

theorem g_tens (i) : (R.tens S).g i = (R.g i).tens (S.g i) :=
  p.z.F.nbLink_tens (R.z i) (S.z i)

theorem joint_tens (i) : (R.tens S).joint i = (R.joint i).tens (S.joint i) :=
  (R.z i).tens_comp (S.z i) (R.e i) (S.e i)

theorem gen_tens (i) : (R.tens S).gen i = (R.gen i).tens (S.gen i) := by
  rw [gen, gen, gen, joint_tens, ← AddFun.Link.tens_comp, D.A.nG_root_tens]
  rfl

section Copies
variable (κ : Type) [Finite κ]

@[implicit_reducible] def copies : Reach p (fun i => A.A.N.copies κ (a i)) where
  b i := p.B.A.N.copies κ (R.b i)
  d i := D.A.N.copies κ (R.d i)
  e i := .pi (fun _ : κ => R.e i)
  z i := .pi (fun _ : κ => R.z i)

theorem g_copies (i) :
    (R.copies κ).g i = AC.Map.Link.pi (fun _ : κ => R.g i) :=
  p.z.F.nbLink_pi (fun _ : κ => R.z i)

theorem joint_copies (i) :
    (R.copies κ).joint i = AddFun.Link.pi (fun _ : κ => R.joint i) :=
  AddFun.Link.pi_comp (fun _ : κ => R.z i) (fun _ => R.e i)

theorem gen_copies (i) :
    (R.copies κ).gen i = AddFun.Link.pi (fun _ : κ => R.gen i) := by
  simp only [gen, joint_copies, ← AddFun.Link.pi_comp, D.A.nG_root_pi]
  rfl

end Copies

structure Rel (v : ∀ i, a i ≅ₒ a' i) (u : ∀ i, R.b i ≅ₒ S.b i)
    (w : ∀ i, R.d i ≅ₒ S.d i) : Prop where
  e (i) : (R.e i).relIso (S.e i) (v i) (u i)
  z (i) : (R.z i).relIso (S.z i) (u i) (w i)

theorem exists_rel (v : ∀ i, a i ≅ₒ a' i) : ∃ u w, R.Rel S v u w :=
  ⟨_,_,fun i => (R.e i).rel_mapIso (S.e i) _, fun i => (R.z i).rel_mapIso (S.z i) _⟩

@[implicit_reducible] def via (v : ∀ i, a i ≅ₒ a' i) : Reach p a' where
  b := R.b
  d := R.d
  e i := (R.e i).pre (v i).symm
  z := R.z

theorem rel_via (v : ∀ i, a i ≅ₒ a' i) :
    R.Rel (R.via v) v (fun _ => .refl _) (fun _ => .refl _) :=
  ⟨fun i => by
    simpa only [Iso.symm_symm, Iso.symm_refl] using! ((R.e i).rel_pre (v i).symm).symm,
    fun i => (R.z i).rel_id⟩

variable {R S} {v : ∀ i, a i ≅ₒ a' i} {u : ∀ i, R.b i ≅ₒ S.b i} {w : ∀ i, R.d i ≅ₒ S.d i}

theorem Rel.gen (h : R.Rel S v u w) (i) :
    (R.gen i).relIso (S.gen i) (v i) (D.A.nG.mapIso (w i)) :=
  ((h.e i).trans_link (h.z i)).trans_link (D.A.nG.root_rel_mapIso _)

theorem Rel.g (h : R.Rel S v u w) (i) :
    (R.g i).fiber.relIso (S.g i).fiber
      (p.B.A.nG.mapIso (u i)) (D.A.nG.mapIso (w i)) :=
  (p.z.F.nbLink_relHom _ _ (h.z i).hom).fiber

end Reach
end OAI.NumberTheory.BSD.C10
