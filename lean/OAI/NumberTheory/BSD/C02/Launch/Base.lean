module

public import OAI.NumberTheory.BSD.C02.Cuts
public import OAI.NumberTheory.BSD.C02.Win.Defs
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs
public import OAI.NumberTheory.BSD.Cat.Mat.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02
open HeckeWeil AR G
open ShaFiniteness.Stage.Obj

variable {P : Type} {ν : P → ℝ} {G : ShaFiniteness.Stage}

/-- Length-scaled lattice embedding from the cuts on one register. -/
structure Pixel (S : Stage ν) (a : S.F) (X : G.Obj) where
  cut : Obj (S.X a) → X.Cut
  map_bot : cut ⊥ = ⊥
  map_top : cut ⊤ = ⊤
  map_inf (x y) : cut (x ⊓ y) = cut x ⊓ cut y
  map_sup (x y) : cut (x ⊔ y) = cut x ⊔ cut y
  len_cut (x) : len (cut x) = X.vol * len x
  pos : 0 < X.vol

namespace Pixel
variable {S : Stage ν} {a : S.F} {X : G.Obj}

instance : CoeFun (Pixel S a X) (fun _ => Obj (S.X a) → X.Cut) := ⟨cut⟩

attribute [simp] map_bot map_top len_cut

variable (p : Pixel S a X) (x y : Obj (S.X a))

@[simp] lemma le_iff : p x ≤ p y ↔ x ≤ y := by
  rw [← inf_eq_left, ← inf_eq_left (a := x), ← p.map_inf]
  refine ⟨fun h => eq_of_len_eq inf_le_left ?_, congrArg p⟩
  rw [← mul_right_inj' p.pos.ne', ← p.len_cut, ← p.len_cut, h]

@[simp] lemma eq_iff : p x = p y ↔ x = y := by
  simp only [le_antisymm_iff, le_iff]

lemma mono : Monotone p := fun _ _ h => (p.le_iff ..).mpr h

lemma gap_cut : gap (p x) (p y) = X.vol * gap x y := by
  rw [gap, gap, ← p.map_inf, p.len_cut, p.len_cut, mul_sub]

lemma dist_cut [G.Full] : dist (p x) (p y) = X.vol * dist x y := by
  rw [dist_eq_d1, dist_eq_d1, d1, d1, p.gap_cut, p.gap_cut, mul_add]

end Pixel

/-- Generic realization data. All array operations are on explicit copy products. -/
structure LaunchBase (S : Stage ν) (G : ShaFiniteness.Stage) [G.Tensor] where
  obj : S.F → G.Obj
  gate {a b : S.F} (g : a ⟶ᵍ b) : obj a ≅ₒ obj b
  tens (a b) : obj (a ▣ b) ≅ₒ obj a ⊗ₒ obj b
  unit : obj S.F.unit ≅ₒ G.unit
  gen (a) : Pixel S a (obj a)
  arr (a) (I : Slots) : Pixel S (S.F.copy I ▣ a) (G.copies I (obj a))

  vol_obj (a) : (obj a).vol = 1

  gate_id (a) : (gate (S.F.id a)).hom = (obj a).id
  gate_seq {a b c} (g : a ⟶ᵍ b) (h : b ⟶ᵍ c) :
    (gate (g ≫ᵍ h)).hom = (gate h).hom ∘ₒ (gate g).hom
  naturality {a a' b b'} (f : a ⟶ᵍ a') (g : b ⟶ᵍ b') :
    (tens a' b').hom ∘ₒ (gate (f ⊠ᵍ g)).hom =
      (gate f).hom ⊗ₕ (gate g).hom ∘ₒ (tens a b).hom
  assoc (a b c) :
    (obj a).id ⊗ₕ (tens b c).hom ∘ₒ (tens a (b ▣ c)).hom ∘ₒ (gate (S.F.assoc a b c)).hom =
    ((obj a).assoc (obj b) (obj c)).hom ∘ₒ (tens a b).hom ⊗ₕ (obj c).id ∘ₒ (tens (a ▣ b) c).hom
  swap (a b) :
    (tens b a).hom ∘ₒ (gate (S.F.swap a b)).hom =
      ((obj a).braid (obj b)).hom ∘ₒ (tens a b).hom
  unitor (a) :
    (gate (S.F.unitor a)).hom =
      (obj a).unitRight.hom ∘ₒ (obj a).id ⊗ₕ unit.hom ∘ₒ (tens a S.F.unit).hom

  gen_act {a b} (g : a ⟶ᵍ b) (x) :
    gen b (objAct g x) = (gate g).hom.map (gen a x)
  gen_cylR (a b x) :
    gen (a ▣ b) (cylR x b) = (tens a b).symm.hom.map (gen a x ⊗ₛ ⊤)

  arr_stack (a I x) :
    arr a I (objStack I x) = Cut.pi (fun i => gen a (x i))
  arr_mix [G.Rational] (a I g x) :
    arr a I (objMix I g x) =
      ((obj a).matrix (G.rat.map _) (Win.mat I g)).map (arr a I x)
  arr_block (a) (I J : Slots) (x) :
    arr a (I.prod J) (objAct (Win.fuse I J a) (objStack I x)) =
      (Hom.pi (fun ij => eval _ ij.2 ∘ₒ eval _ ij.1)).map
        (Cut.pi fun i => arr a J (x i))
  arr_perm (a) (I J : Slots) (e : I ≃ J) (x) :
    arr a J (objAct (S.F.perm I J e ⊠ᵍ S.F.id a) x) =
      (Hom.pi (fun j => eval _ (e.symm j))).map (arr a I x)
  arr_ctrl {a b} (I : Slots) (g : I → (a ⟶ᵍ b)) (x) :
    arr b I (objAct (S.F.ctrl I g) x) =
      (Hom.piMap (fun i => (gate (g i)).hom)).map (arr a I x)
  arr_cylR (a b) (I : Slots) (x) :
    arr (a ▣ b) I (objAct (S.F.assoc _ a b) (cylR x b)) =
      (Hom.pi (fun i => (tens a b).symm.hom ∘ₒ eval _ i ⊗ₕ (obj b).id)).map
        (arr a I x ⊗ₛ ⊤)

attribute [simp] LaunchBase.vol_obj

@[simp] theorem LaunchBase.vol_arr
    {S : Stage ν} [G.Tensor] (L : LaunchBase S G) (a : S.F) (I : Slots) :
    (G.copies I (L.obj a)).vol = Fintype.card I := by
  simp [ShaFiniteness.Stage.copies, vol_pi]

end OAI.NumberTheory.BSD.C02
