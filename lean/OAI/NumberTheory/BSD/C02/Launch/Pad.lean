module

public import OAI.NumberTheory.BSD.C02.Launch.Base
import OAI.NumberTheory.HeckeWeil.G.Height

/-!
# Spacer factors

Auxiliary devices for passing from array registers to other registers:
embedding a register as a factor; and absorbing a singleton copy. Note that
a singleton copy need not be isomorphic to the unit in the frame. Here we
show that if it can be *absorbed* by a label-preserving gate, then this
absorption also acts as expected on scores and cuts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open HeckeWeil.AR Web

/-- A register embedded as a factor with a spectator. -/
structure Mount {F : Frame} (A B : F) where
  side : F
  gate : A ▣ side ⟶ᵍ B

namespace Mount

variable {F : Frame} {A B C D E : F} {W : Web F}

def pt (e : Mount A B) (x : W A) : W B := e.gate ▷ᵍ (x ⊗ᵍ 0)

@[simp] theorem pt_zero (e : Mount A B) : e.pt (0 : W A) = 0 := by simp [pt]
@[simp] theorem dist_pt (e : Mount A B) (x y : W A) :
    dist (e.pt x) (e.pt y) = dist x y := by simp [pt]

def refl (A : F) : Mount A A := ⟨_, F.unitor A⟩
def second (A B : F) : Mount B (A ▣ B) := ⟨_, F.swap B A⟩

@[simp] theorem refl_pt (x : W A) : (refl A).pt x = x := W.act_unitor x
@[simp] theorem second_pt (y : W B) : (second A B).pt y = 0 ⊗ᵍ y := W.act_swap y (W.o A)

/-- Combine two embeddings along a gate on the target. -/
def combine (e : Mount A C) (f : Mount B D) (g : C ▣ D ⟶ᵍ E) : Mount (A ▣ B) E :=
  ⟨_, F.shuffle A B e.side f.side ≫ᵍ e.gate ⊠ᵍ f.gate ≫ᵍ g⟩

theorem combine_ten (e : Mount A C) (f : Mount B D) (g : C ▣ D ⟶ᵍ E)
    (x : W A) (y : W B) :
    (e.combine f g).pt (x ⊗ᵍ y) = g ▷ᵍ (e.pt x ⊗ᵍ f.pt y) := by
  dsimp [pt, combine]
  rw [← ten_zero _ e.side f.side]
  simp [-ten_zero]

variable [Lat W] (e : Mount A B)

@[simp] theorem len_pt (x : W A) : len (e.pt x) = len x := by simp [pt]
@[simp] theorem pt_inf (x y : W A) : e.pt (x ⊓ y) = e.pt x ⊓ e.pt y := by
  simp [pt, Lat.inf_ten, Lat.act_inf]
@[simp] theorem pt_sup (x y : W A) : e.pt (x ⊔ y) = e.pt x ⊔ e.pt y := by
  simp [pt, Lat.sup_ten, Lat.act_sup]
@[simp] theorem pt_anchor (t : ℝ) : e.pt (anchor t : W A) = anchor t := by
  simp [pt, anchor, Lat.shift_ten, Lat.act_shift]

variable [Conic W]

theorem pt_dil (x : W A) (t : ℝ) : e.pt (dil t x) = dil t (e.pt x) := by
  simp [pt, ← act_dil, ← ten_dil]

variable [AllTight W]

def cut (x : Obj (W A)) : Obj (W B) := objAct e.gate (cylR x e.side)

@[simp] theorem ind_cut (x : Obj (W A)) : ind (e.cut x) = e.pt (ind x) := by
  simp [cut, pt]

@[simp] theorem len_cut (x : Obj (W A)) : len (e.cut x) = len x := by
  rw [← len_ind, ind_cut, len_pt, len_ind]

@[simp] theorem cut_bot : e.cut (⊥ : Obj (W A)) = ⊥ :=
  ind_inj.mp (by rw [ind_cut, ind_bot, pt_zero, ind_bot])

@[simp] theorem cut_top : e.cut (⊤ : Obj (W A)) = ⊤ :=
  ind_inj.mp (by rw [ind_cut, ind_top, pt_anchor, ind_top])

@[simp] theorem cut_inf (x y : Obj (W A)) : e.cut (x ⊓ y) = e.cut x ⊓ e.cut y :=
  ind_inj.mp (by simp [ind_inf])

@[simp] theorem cut_sup (x y : Obj (W A)) : e.cut (x ⊔ y) = e.cut x ⊔ e.cut y :=
  ind_inj.mp (by simp [ind_sup])

@[simp] theorem refl_cut (x : Obj (W A)) : (refl A).cut x = x := ind_inj.mp (by simp)

end Mount

variable {V : Type} {ν : V → ℝ} (S : Stage ν) {A B : S.F}

@[simp] theorem Stage.h_mount (e : Mount A B) (x : S.X A) : S.h (e.pt x) = S.h x := by
  simp [Mount.pt, S.h_act, S.h_ten, S.h_zero]

theorem Bare.R_mount (S : Bare ν) {A B : S.F} (e : Mount A B) (x : S.X A) (v) :
    S.R v (e.pt x) = e.pt (S.R v x) := by simp [Mount.pt, S.R_act, S.R_ten]

end OAI.NumberTheory.HeckeWeil.G

namespace OAI.NumberTheory.BSD.C02
open HeckeWeil AR G

variable {V : Type} {ν : V → ℝ} {S : Stage ν} {G : ShaFiniteness.Stage}

/-- Restrict a realization to a tensor factor. -/
def Pixel.pre {A B : S.F} {X : G.Obj} (p : Pixel S B X) (e : Mount A B) :
    Pixel S A X where
  cut x := p (e.cut x)
  map_bot := by simp
  map_top := by simp
  map_inf x y := by rw [Mount.cut_inf, p.map_inf]
  map_sup x y := by rw [Mount.cut_sup, p.map_sup]
  len_cut x := by simp
  pos := p.pos

@[simp] theorem Pixel.pre_cut {A B : S.F} {X : G.Obj} (p : Pixel S B X) (e : Mount A B) (x) :
    p.pre e x = p (e.cut x) := rfl

namespace LaunchPad

open Web

variable {F : Frame} {A B : F} {W : Web F}

/-- Absorbing dummy coordinates.

A label-preserving absorption is an idempotent isometry, hence identity.
Idempotence uses the ability to fuse two dummies. -/
theorem absorb (g : A ▣ B ⟶ᵍ A) (hg : ∀ ω a b, F.eval g ω (F.pack (a, b)) = a)
    (h : B ▣ B ⟶ᵍ B) (x : W A) : g ▷ᵍ (x ⊗ᵍ 0) = x := by
  have e : g ⊠ᵍ F.id B ≫ᵍ g = F.assoc A B B ≫ᵍ F.id A ⊠ᵍ h ≫ᵍ g := by
    apply F.faithful
    simp only [Frame.forall_pack, Frame.eval_seq, Frame.eval_par, Frame.eval_id,
      Frame.eval_assoc, hg, implies_true]
  have i := congrArg (fun k => k ▷ᵍ ((x ⊗ᵍ 0) ⊗ᵍ 0)) e
  simp at i
  rw [← dist_eq_zero, ← W.dist_ten_r _ _ (W.o B), ← W.dist_act g, i, dist_self]

abbrev nil : Slots := .of Unit

def drop (I : Slots) : (I.prod nil).idx ≃ I := Equiv.prodPUnit _

variable [Copies F] (I : Slots)

/-- Array tensor with a singleton array — no residual gate. -/
theorem absorb_copy (x : W (F.copy I ▣ A)) :
    (F.perm _ I (drop I) ⊠ᵍ F.id _) ▷ᵍ
      (F.shuffle _ _ _ _ ≫ᵍ F.fuse I nil ⊠ᵍ F.id _) ▷ᵍ
        (x ⊗ᵍ W.o (F.copy nil ▣ B)) =
    F.assoc (F.copy I) A B ▷ᵍ (x ⊗ᵍ 0) := by
  let g : ((F.copy I ▣ A) ▣ B) ▣ F.copy nil ⟶ᵍ (F.copy I ▣ A) ▣ B :=
    F.assoc _ _ _ ≫ᵍ F.id _ ⊠ᵍ F.swap _ _ ≫ᵍ
      (F.shuffle _ _ _ _ ≫ᵍ F.fuse _ _ ⊠ᵍ F.id _) ≫ᵍ
      F.perm _ I (drop I) ⊠ᵍ F.id _ ≫ᵍ (F.assoc _ _ _)⁻¹ᵍ
  have hg : ∀ ω a b, F.eval g ω (F.pack (a, b)) = a := by
    intro ω
    simp only [Frame.forall_pack]
    intro i a b n
    obtain ⟨i, rfl⟩ := (F.write I ω).surjective i
    obtain ⟨_, rfl⟩ := (F.write nil ω).surjective n
    simp [g]
    rw [F.eval_fuse, F.eval_perm]
    rfl
  have e := absorb g hg (F.fuse nil nil ≫ᵍ F.perm _ nil (drop nil)) (x ⊗ᵍ 0)
  simpa [g, Web.o] using congrArg (W.act (F.assoc _ _ _)) e

theorem absorb_cut [Lat W] [Conic W] [AllTight W] (x : Obj (W (F.copy I ▣ A))) :
    objAct (F.perm _ I (drop I) ⊠ᵍ F.id _)
      (objAct (F.shuffle _ _ _ _ ≫ᵍ F.fuse I nil ⊠ᵍ F.id _) (cylR x (F.copy nil ▣ B))) =
    objAct (F.assoc _ _ _) (cylR x B) := by
  apply ind_inj.mp
  simp only [ind_objAct, ind_cylR]
  exact absorb_copy I _

/-- Regard a bare register as a one-slot array for cut purposes. -/
abbrev bare (A : F) : Mount A (F.copy nil ▣ A) :=
  Mount.second _ _

variable [Lat W] [Conic W] [AllTight W]

theorem bare_cylR (x : Obj (W A)) (B : F) :
    (bare (A ▣ B)).cut (cylR x B) =
      objAct (F.assoc _ _ _) (cylR ((bare A).cut x) B) := by
  apply ind_inj.mp
  simp [bare]

variable [Blocks W]

theorem ind_bare (x : Obj (W A)) :
    ind ((bare A).cut x) = stack nil (fun _ => ind x) := by
  simp [bare, Blocks.stack_const]

theorem bare_act (x : Obj (W A)) (g : A ⟶ᵍ B) :
    (bare B).cut (objAct g x) = objAct (F.ctrl nil (fun _ => g)) ((bare A).cut x) := by
  apply ind_inj.mp
  rw [ind_bare, ind_objAct, ind_objAct, ind_bare, Blocks.ctrl_stack]

theorem bare_stack (x : I → Obj (W A)) :
    objStack I x =
    objAct (F.perm _ I (drop I) ⊠ᵍ F.id _)
      (objAct (Win.fuse I nil A) (objStack I (fun i => (bare A).cut (x i)))) := by
  apply ind_inj.mp
  simp only [ind_objAct, ind_objStack, ind_bare]
  rw [Win.fuse, Blocks.fuse_stack, Blocks.perm_stack]
  rfl

end LaunchPad
end OAI.NumberTheory.BSD.C02
