module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Carries
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Convex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Mix
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Convolution

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad


open H.Row H2 CAT

scoped macro:70 x:term:70 " ⊗ₛ " y:term:71 : term => `(($x).ten $y)
scoped macro:72 e:term:73 " ◂ₛ " x:term:72 : term => `(($x).perm $e)

variable {e : Env} {A B C D : Slot} [Live A] [Live B] [Live C] [Live D]

example (x : Cloud e A) (y : Cloud e B) : Cloud e (B * A) :=
  (Reindex.swap A B) ◂ₛ (x ⊗ₛ y)

/-- A basis change recognized as acting (forward arrow). -/
structure Gate (e : Env) (A B : Slot) [Live A] [Live B] where
  change : BasisChange B A
  ready : e.Ready change

namespace Gate

variable (g : Gate e A B)

/-- Forward operator A → B. -/
def mat : Op B A := g.change.mat

@[ext] theorem ext {g h : Gate e A B} (hm : g.mat = h.mat) : g = h := by
  rcases g with ⟨g,_⟩
  rcases h with ⟨h,_⟩
  have : g = h := BasisChange.ext hm
  subst h
  rfl

@[simps] def refl (A : Slot) [Live A] : Gate e A A := ⟨.refl A, .refl⟩

@[simps] def perm (r : Reindex A B) : Gate e A B := ⟨.perm r, .perm r⟩

@[simps] def symm : Gate e B A := ⟨g.change.symm, g.ready.symm⟩

@[simps] def trans (h : Gate e B C) : Gate e A C :=
  ⟨h.change.mul g.change, h.ready.mul g.ready⟩

@[simps] def kron (h : Gate e C D) : Gate e (A*C) (B*D) :=
  ⟨g.change.kron h.change, g.ready.kron h.ready⟩

@[simp] theorem mat_refl : (refl (e:=e) A).mat = 1 := rfl
@[simp] theorem mat_perm (r : Reindex A B) : (perm (e:=e) r).mat = r.mat ℂ := rfl
@[simp] theorem mat_trans (h : Gate e B C) : (g.trans h).mat = h.mat ◆ g.mat := rfl
@[simp] theorem mat_kron (h : Gate e C D) : (g.kron h).mat = g.mat ⍟ h.mat := rfl

@[simp] theorem symm_symm : g.symm.symm = g := rfl

@[simp] theorem trans_symm : g.trans g.symm = .refl A := ext g.change.im
@[simp] theorem symm_trans : g.symm.trans g = .refl B := ext g.change.mi

@[simp] theorem trans_refl : g.trans (.refl B) = g := by apply ext; simp
@[simp] theorem refl_trans : (refl A).trans g = g := by apply ext; simp
theorem trans_assoc (h : Gate e B C) (k : Gate e C D) :
    (g.trans h).trans k = g.trans (h.trans k) := by apply ext; simp

@[simp] theorem perm_refl : perm (e:=e) (.refl A) = .refl A := by apply ext; simp

theorem perm_symm (r : Reindex A B) : perm (e:=e) r.symm = (perm r).symm := rfl

theorem perm_trans (r : Reindex A B) (s : Reindex B C) :
    perm (e:=e) (r.trans s) = (perm r).trans (perm s) := by apply ext; simp

theorem perm_mul (r : Reindex A B) (s : Reindex C D) :
    perm (e:=e) (r.mul s) = (perm r).kron (perm s) := by apply ext; simp

end Gate

/-- Zero-volume representative in the cloud. -/
def Core (e : Env) (A : Slot) [Live A] : Type 1 :=
  {x : Cloud e A | vol x = 0}

namespace Core

@[ext] theorem ext {x y : Core e A} (h : x.val = y.val) : x = y := Subtype.ext h

@[simp] theorem vol_val (x : Core e A) : vol x.val = 0 := x.property

instance : Zero (Core e A) := ⟨⟨0, vol_zero⟩⟩
instance : Inhabited (Core e A) := ⟨0⟩

@[simp] theorem val_zero : (0 : Core e A).val = 0 := rfl

instance : MetricSpace (Core e A) := by unfold Core; infer_instance

instance : CompleteSpace (Core e A) :=
  (isClosed_eq continuous_vol continuous_const).completeSpace_coe

instance : MixClosed {x : Cloud e A | vol x = 0} :=
  ⟨fun _ h _ _ hx hy => show vol _ = 0 from by rw [vol_mix h, hx, hy]; ring⟩

instance : CAT0 (Core e A) :=
  inferInstanceAs (CAT0 {x : Cloud e A | vol x = 0})

theorem isometry_val : Isometry (fun x : Core e A => x.val) :=
  Isometry.of_dist_eq (fun _ _ ↦ rfl)
@[simp] theorem dist_val (x y : Core e A) : dist x.val y.val = dist x y := rfl

@[simp] theorem val_mix (t : ℝ) (x y : Core e A) :
    (mix t x y).val = mix t x.val y.val := coe_mix _ _ _

def ten (x : Core e A) (y : Core e B) : Core e (A * B) :=
  ⟨x.val ⊗ₛ y.val, by simp⟩

@[simp] theorem val_ten (x : Core e A) (y : Core e B) :
    (x ⊗ₛ y).val = x.val ⊗ₛ y.val := rfl

end Core

namespace Cloud

def core (x : Cloud e A) : Core e A :=
  ⟨shift (-vol x) x, by simp⟩

theorem val_core (x : Cloud e A) : x.core.val = shift (-vol x) x := rfl

@[simp] theorem core_val (x : Core e A) : x.val.core = x :=
  Core.ext (by simp [val_core])

@[simp] theorem core_shift (t : ℝ) (x : Cloud e A) : (shift t x).core = x.core := by
  apply Core.ext
  simp [val_core]

theorem dist_core_sq (x y : Cloud e A) :
    dist x.core y.core ^ 2 = dist x y ^ 2 - (vol x - vol y) ^ 2 := by
  rw [← Core.dist_val, val_core, val_core, dist_sq_shift, dist_sq_shift_right, vol_shift]
  simp only [mass_eq]
  ring

theorem core_lipschitz : LipschitzWith 1 (core (e:=e) (A:=A)) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simp only [NNReal.coe_one, one_mul]
    apply le_of_sq_le_sq _ dist_nonneg
    rw [dist_core_sq]
    exact sub_le_self _ (sq_nonneg _)

end Cloud

namespace Core

/-- Apply the gate and re-center volume. -/
def act (g : Gate e A B) (x : Core e A) : Core e B :=
  (x.val.act g.change).core

/-- Relabeling. -/
def perm (r : Reindex A B) := act (e:=e) (.perm r)

variable (g : Gate e A B)

theorem val_act (x : Core e A) :
    (x.act g).val = shift (-e.drift g.change) (x.val.act g.change) := by
  simp [act, Cloud.val_core, Cloud.vol_act g.ready]

theorem val_act_unitary (h : g.change.Unitary) (x : Core e A) :
    (x.act g).val = x.val.act g.change := by
  simp [act, Cloud.val_core, Cloud.vol_act_unitary h]

@[simp] theorem val_perm (r : Reindex A B) (x : Core e A) :
    (r ◂ₛ x).val = r ◂ₛ x.val :=
  val_act_unitary _ (.perm r) x

@[simp] theorem perm_zero (r : Reindex A B) : r ◂ₛ (0 : Core e A) = 0 := by
  apply Core.ext; simp

theorem act_core (x : Cloud e A) : x.core.act g = (x.act g.change).core := by
  rw [act, Cloud.val_core, Cloud.act_shift g.ready, Cloud.core_shift]

@[simp] theorem act_refl (x : Core e A) : x.act (.refl A) = x := by
  simp [act]

theorem act_trans (h : Gate e B C) (x : Core e A) :
    x.act (g.trans h) = (x.act g).act h := by
  change _ = (x.val.act g.change).core.act h
  rw [act_core, act, Gate.trans_change, Cloud.act_mul h.ready g.ready]

@[simp] theorem act_symm_act (x : Core e A) : (x.act g).act g.symm = x := by
  simp [← act_trans]

@[simp] theorem act_act_symm (y : Core e B) : (y.act g.symm).act g = y := by
  simp [← act_trans]

variable (r : Reindex A B) (x : Core e A) (y : Core e B)

@[simp] theorem perm_refl : (.refl A) ◂ₛ x = x := by
  simp [perm]

theorem perm_trans (s : Reindex B C) :
    r.trans s ◂ₛ x = s ◂ₛ r ◂ₛ x := by
  simp [perm, Gate.perm_trans, act_trans]

@[simp] theorem perm_symm_perm : r.symm ◂ₛ r ◂ₛ x = x := act_symm_act _ _
@[simp] theorem perm_perm_symm : r ◂ₛ r.symm ◂ₛ y = y := act_act_symm _ _

theorem ten_assoc (z : Core e C) :
    (.assoc A B C) ◂ₛ (x ⊗ₛ y ⊗ₛ z) = x ⊗ₛ (y ⊗ₛ z) := by
  apply Core.ext
  simp [Cloud.ten_assoc]

theorem ten_swap : (.swap A B) ◂ₛ (x ⊗ₛ y) = y ⊗ₛ x := by
  apply Core.ext
  simp [Cloud.ten_swap]

theorem ten_unitL :
    (.unitL A) ◂ₛ ((0 : Core e 1) ⊗ₛ x) = x := by
  apply Core.ext
  simp [Cloud.ten_unitL]

@[simp] theorem ten_zero_zero : (0 : Core e A) ⊗ₛ (0 : Core e B) = 0 := by
  apply Core.ext; simp

theorem ten_unitR : (.unitR A) ◂ₛ (x ⊗ₛ (0 : Core e 1)) = x := by
  have h : Reindex.unitR A = (.swap A 1 : Reindex _ _).trans (.unitL A) := rfl
  rw [h, perm_trans, ten_swap, ten_unitL]

@[simp] theorem dist_act (z : Core e A) : dist (x.act g) (z.act g) = dist x z := by
  rw [← dist_val, val_act, val_act, dist_shift_shift, Cloud.dist_act g.ready, dist_val]

theorem isometry_act : Isometry (act g) := Isometry.of_dist_eq (dist_act g)

@[simp] theorem dist_perm (z : Core e A) : dist (r ◂ₛ x) (r ◂ₛ z) = dist x z := dist_act ..

theorem isometry_perm : Isometry (perm (e:=e) r) := Isometry.of_dist_eq (dist_perm r)

theorem core_ten (a : Cloud e A) (b : Cloud e B) :
    (a ⊗ₛ b).core = a.core ⊗ₛ b.core := by
  apply Core.ext
  simp [Cloud.val_core, add_comm]

theorem act_kron (h : Gate e C D) (a : Core e A) (c : Core e C) :
    (a ⊗ₛ c).act (g.kron h) = a.act g ⊗ₛ c.act h := by
  simp [act, Cloud.act_kron g.ready h.ready, core_ten]

theorem perm_mul (s : Reindex C D) (a : Core e A) (c : Core e C) :
    r.mul s ◂ₛ (a ⊗ₛ c) = r ◂ₛ a ⊗ₛ s ◂ₛ c := by
  simp [perm, Gate.perm_mul, act_kron]


@[simp] theorem dist_ten_left (x : Core e A) (y y' : Core e B) :
    dist (x ⊗ₛ y) (x ⊗ₛ y') = dist y y' :=
  Cloud.dist_ten_left x.val y.val y'.val

@[simp] theorem dist_ten_right (x x' : Core e A) (y : Core e B) :
    dist (x ⊗ₛ y) (x' ⊗ₛ y) = dist x x' :=
  Cloud.dist_ten_right x.val x'.val y.val

theorem dist_sq_ten [HasConv e] (x : Core e A) (y : Core e B) (x' : Core e A) (y' : Core e B) :
    dist (x ⊗ₛ y) (x' ⊗ₛ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  rw [← dist_val, val_ten, val_ten, Cloud.dist_sq_ten]
  simp

end Core

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
