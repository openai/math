module
public import OAI.NumberTheory.BSD.C10.Scan.Tens
public import OAI.NumberTheory.BSD.C08.Slot.TransferOps
import OAI.NumberTheory.BSD.C08.Slot.NCut
import OAI.NumberTheory.BSD.C08.Slot.Action
import OAI.NumberTheory.BSD.Cat.LinkCut

/-!
# Cylinder of a mold

`M.slot p` when p picks out a tensor factor X inside neutral Y.
Degree, pressure on cylindrical targets, and absolute moment scale by
the volume of the spectator.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD

namespace AC
open AddFun.Link

variable (A : AC) [A.Tensor] [A.Ntensor] {X Y Z T : A.N.Obj}

theorem nG_slot_of (e : X ⊗ₒ T ≅ₒ Y) :
    A.nG.slot (.of e) =
      Slot.of (S := A.nG.obj T) (A.nG.mapIso e) :=
  relSlot_of (n := A.nG.root T) (by rw [nG_root_tens]; exact A.nG.root_rel_mapIso e)

theorem nG_slot_iso (e : X ≅ₒ Y) : A.nG.slot (.iso e) = .iso (A.nG.mapIso e) :=
  relSlot_iso (A.nG.root_rel_mapIso e)

theorem nG_slot_left (X Y : A.N.Obj) :
    A.nG.slot (.left X Y) = .left (A.nG.obj X) (A.nG.obj Y) := by
  have h := relSlot_left (A.nG.root X) (A.nG.root Y)
  rw [nG_root_tens] at h
  exact h

theorem nG_slot_right (X Y : A.N.Obj) :
    A.nG.slot (.right X Y) = .right (A.nG.obj X) (A.nG.obj Y) := by
  have h := relSlot_right (A.nG.root X) (A.nG.root Y)
  rw [nG_root_tens] at h
  exact h

theorem nG_slot_id (X : A.N.Obj) : A.nG.slot (.id X) = .id (A.nG.obj X) :=
  relSlot_id (A.nG.root X)

theorem nG_slot_comp (q : Slot Y Z) (p : Slot X Y) :
    A.nG.slot (q.comp p) = (A.nG.slot q).comp (A.nG.slot p) :=
  (A.nG.root_rel_slot q).comp (A.nG.root_rel_slot p)

theorem nG_slot_tens (p : Slot X Y) (q : Slot Z T) :
    A.nG.slot (p.tens q) = (A.nG.slot p).tens (A.nG.slot q) := by
  have h := (A.nG.root_rel_slot p).tens (A.nG.root_rel_slot q)
  rw [nG_root_tens, nG_root_tens] at h
  exact h

theorem nG_slot_single {ι : Type*} [Finite ι] (X : ι → A.N.Obj) (i : ι) :
    A.nG.slot (.single X i) = .single (fun i => A.nG.obj (X i)) i := by
  have h := relSlot_single (fun i => A.nG.root (X i)) i
  rw [nG_root_tensor] at h
  exact h

theorem nG_cut_slot (p : Slot X Y) (U : X.Cut) :
    A.nG.cut (p.cut U) = (A.nG.slot p).cut (A.nG.cut U) := by
  rw [← AddFun.root_cut]
  exact (A.nG.root_rel_slot p).cut (A.nG.root_rel_cut U)

theorem nG_slot_backed {p : Slot X Y} (h : p.Backed T) :
    (A.nG.slot p).Backed (A.nG.obj T) :=
  (A.nG.root_rel_slot p).backed (A.nG.root T) h

theorem nG_slot_tensor {ι : Type*} [Finite ι] {X Y : ι → A.N.Obj}
    (p : ∀ i, Slot (X i) (Y i)) :
    A.nG.slot (.tensor p) = .tensor (fun i => A.nG.slot (p i)) := by
  have h := relSlot_tensor (fun i => A.nG.root_rel_slot (p i))
  rw [nG_root_tensor, nG_root_tensor] at h
  exact h

end AC

namespace C10.Mold

variable {G : PhaseGroup} {D : Deck G} {X Y Z T : D.A.N.Obj} (M : Mold D X)

/-- Imposition in a tensor slot. -/
def slot (p : Slot X Y) : Mold D Y := ⟨(D.A.nG.slot p).cut M.cut, M.shift⟩

@[simp] theorem slot_cut (p : Slot X Y) : (M.slot p).cut = (D.A.nG.slot p).cut M.cut := rfl

@[simp] theorem slot_shift (p : Slot X Y) : (M.slot p).shift = M.shift := rfl

@[simp] theorem slot_blank (p : Slot X Y) :
    (blank D X).slot p = blank D Y :=
  Mold.ext (Slot.cut_top _) rfl

theorem slot_comp (q : Slot Y Z) (p : Slot X Y) :
    M.slot (q.comp p) = (M.slot p).slot q :=
  Mold.ext (by simp [AC.nG_slot_comp]) rfl

@[simp] theorem slot_id : M.slot (.id X) = M :=
  Mold.ext (by simp [AC.nG_slot_id]) rfl

theorem slot_iso (e : X ≅ₒ Y) : M.slot (.iso e) = M.via e.hom :=
  Mold.ext (by rw [slot_cut, D.A.nG_slot_iso, Slot.iso_cut]; rfl) rfl

theorem slot_left (Y) : M.slot (.left X Y) = M.cyl Y :=
  Mold.ext (by rw [slot_cut, D.A.nG_slot_left, Slot.left_cut, cyl_cut]) (add_zero _).symm

theorem slot_of (e : X ⊗ₒ T ≅ₒ Y) : M.slot (.of e) = (M.cyl T).via e.hom :=
  Mold.ext (by rw [slot_cut, D.A.nG_slot_of, Slot.of_cut]; rfl) (add_zero _).symm

theorem slot_tens (N : Mold D Z) (p : Slot X Y) (q : Slot Z T) :
    (M.tens N).slot (p.tens q) = (M.slot p).tens (N.slot q) := by
  refine Mold.ext ?_ rfl
  rw [slot_cut, D.A.nG_slot_tens, tens_cut, Slot.tens_cut]
  rfl

section
variable {ι : Type} [Fintype ι] {X Y : ι → D.A.N.Obj} (M : ∀ i, Mold D (X i))

theorem slot_tensor (p : ∀ i, Slot (X i) (Y i)) :
    (tensor M).slot (.tensor p) = tensor (fun i => (M i).slot (p i)) := by
  refine Mold.ext ?_ rfl
  rw [slot_cut, D.A.nG_slot_tensor, tensor_cut, tensor_cut, Slot.tensor_cut]
  rfl

theorem tensor_cut_eq_iInf :
    (tensor M).cut = ⨅ i, (D.A.nG.slot (.single X i)).cut (M i).cut := by
  simp only [D.A.nG_slot_single, tensor_cut]
  exact Slot.tensor_eq_iInf _

end

theorem Good.slot {M : Mold D X} (h : M.Good) (p : Slot X Y) :
    (M.slot p).Good := by
  rw [← p.of_fac, slot_of]
  exact (h.cyl _).via _

theorem Good.tr_slot {M : Mold D X} (h : M.Good) (p : Slot X Y) (z) :
    (M.slot p).tr z = (M.tr z).slot p := by
  rw [← p.of_fac, slot_of, slot_of, (h.cyl _).tr_via, h.tr_cyl]

theorem code_slot (p : Slot X Y) {U} (h : D.Code (D.A.nb X) U) :
    D.Code (D.A.nb Y) ((D.A.nG.slot p).cut U) :=
  (Good.slot (M := ⟨U, 0⟩) h p).code

section zero

private theorem cut_zero_vol (U : (D.A.nG.obj X).Cut) (hx : X.vol = 0) : U = ⊥ := by
  have ht : (⊤ : (D.A.nG.obj X).Cut) = ⊥ := len_eq_zero.mp hx
  exact bot_unique (le_top.trans ht.le)

private theorem d_zero_vol (U) (hx : X.vol = 0) : M.d U = 0 := by
  rw [cut_zero_vol U hx, d_bot]

private theorem W_zero_vol (t p) (hx : X.vol = 0) : M.W t p = 0 := by
  refine le_antisymm ((M.ax.le_nil t p).trans (M.W_le fun U _ _ => ?_)) (M.W_nonneg t p)
  simp [cut_zero_vol U hx]

private theorem scale (p : Slot X Y) (a : ℝ) (ha : X.vol = 0 → a = 0)
    {r} (hv : Y.vol = X.vol * r) : a * p.aux.vol = a * r := by
  rcases eq_or_ne X.vol 0 with hx|hx
  · simp [ha hx]
  · rw [mul_left_cancel₀ hx (p.vol.symm.trans hv)]

end zero

theorem len_slot (p : Slot X Y) {r} (hv : Y.vol = X.vol * r) :
    len (M.slot p).cut = len M.cut * r :=
  ((D.A.nG_slot_backed p.backed_aux).len_cut M.cut).trans
    (scale p _ (fun hx => len_eq_zero.mpr (cut_zero_vol M.cut hx)) hv)

section

variable [Laws]

theorem d_slot (p : Slot X Y) {r} (hv : Y.vol = X.vol * r)
    {U} (h : (D.A.nb X).Good U) :
    (M.slot p).d ((D.A.nG.slot p).cut U) = M.d U * r := by
  rw [← scale p _ (d_zero_vol M U) hv]
  conv_lhs => rw [← p.of_fac]
  rw [slot_of, D.A.nG_slot_of, Slot.of_cut]
  exact (d_via _ p.fac.injective _).trans (d_cyl _ _ h)

variable (h : (D.A.nb X).Good M.cut) (p : Slot X Y) {r} (hv : Y.vol = X.vol * r)
include h hv

theorem W_slot (t) (q : Penalty X.Cut) :
    (M.slot p).W t (q.push p.cut) = M.W t q * r := by
  rw [← scale p _ (W_zero_vol M t q) hv]
  conv_lhs => rw [← p.of_fac]
  rw [slot_of, funext (Slot.of_cut p.fac), ← Penalty.push_push q _ p.fac.hom.map,
    W_via_push _ p.fac.injective, M.W_cyl h]

theorem mom_slot : (M.slot p).mom = M.mom * r := by
  have e := M.W_slot h p hv 0 0
  rw [Penalty.zero_push] at e
  rw [mom, mom, e, slot_cut, M.d_slot p hv h, sub_mul, mul_assoc]

end

end C10.Mold
end OAI.NumberTheory.BSD
