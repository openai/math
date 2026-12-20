module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Cancel

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

variable {C : Sheet}
  {X Y Z : C.Ob} {U V W : C.Cut} {f g h : C.Arr} {x y z : C.El}

namespace Arr

/-- Choose the unique arrow of indicated type satisfying P if unique,
otherwise return zero. -/
def pick (X Y : C.Ob) (P : C.Arr → Prop) : C.Arr := by
  classical
  exact if h : ∃! f, (f :ₒ X ⟶ Y) ∧ P f then h.exists.choose else X.zero Y

theorem pick_on (X Y : C.Ob) (P : C.Arr → Prop) : pick X Y P :ₒ X ⟶ Y := by
  unfold pick
  split
  next h => exact h.exists.choose_spec.1
  exact ⟨rfl,rfl⟩

theorem pick_spec {P : C.Arr → Prop} (h : ∃! f, (f :ₒ X ⟶ Y) ∧ P f) : P (pick X Y P) := by
  unfold pick
  rw [dite_eq_left h]
  exact h.exists.choose_spec.2

/-- Factor f into the source of i, i.e. solve i ⊚ ? = f. -/
def into (f i : C.Arr) : C.Arr :=
  pick f.src i.src (fun g => i ⊚ g = f)

/-- Factor f out of the target of p, i.e. solve ? ⊚ p = f. -/
def outOf (f p : C.Arr) : C.Arr :=
  pick p.tgt f.tgt (fun g => g ⊚ p = f)

/-- Inverse when f is iso. -/
def inv (f : C.Arr) : C.Arr :=
  f.tgt.id.into f

@[simp] theorem src_into (f i : C.Arr) : (f.into i).src = f.src := (pick_on ..).src
@[simp] theorem tgt_into (f i : C.Arr) : (f.into i).tgt = i.src := (pick_on ..).tgt
@[simp] theorem src_outOf (f p : C.Arr) : (f.outOf p).src = p.tgt := (pick_on ..).src
@[simp] theorem tgt_outOf (f p : C.Arr) : (f.outOf p).tgt = f.tgt := (pick_on ..).tgt
@[simp] theorem src_inv (f : C.Arr) : f.inv.src = f.tgt := src_into ..
@[simp] theorem tgt_inv (f : C.Arr) : f.inv.tgt = f.src := tgt_into ..

def subMap [C.Reg] (f : C.Arr) (U V : C.Cut) : C.Arr :=
  (f ⊚ f.src.incl U).into (f.tgt.incl V)

def quotMap [C.Coker] (f : C.Arr) (U V : C.Cut) : C.Arr :=
  (f.tgt.proj V ⊚ f).outOf (f.src.proj U)

@[simp] theorem src_subMap [C.Reg] (f : C.Arr) (U V : C.Cut) :
    (f.subMap U V).src = f.src.sub U := src_into ..
@[simp] theorem tgt_subMap [C.Reg] (f : C.Arr) (U V : C.Cut) :
    (f.subMap U V).tgt = f.tgt.sub V := tgt_into ..
@[simp] theorem src_quotMap [C.Coker] (f : C.Arr) (U V : C.Cut) :
    (f.quotMap U V).src = f.src.quot U := src_outOf ..
@[simp] theorem tgt_quotMap [C.Coker] (f : C.Arr) (U V : C.Cut) :
    (f.quotMap U V).tgt = f.tgt.quot V := tgt_outOf ..

end Arr

namespace Ob
open Arr Cut

section Reg
variable [C.Reg]

@[simp] theorem src_incl (X : C.Ob) (U : C.Cut) : (X.incl U).src = X.sub U := rfl
@[simp] theorem tgt_incl (X : C.Ob) (U : C.Cut) : (X.incl U).tgt = X := Reg.incl_tgt ..

theorem incl_on (X : C.Ob) (U : C.Cut) : X.incl U :ₒ X.sub U ⟶ X :=
  ⟨rfl,tgt_incl ..⟩

@[simp] theorem mono_incl (X : C.Ob) (U : C.Cut) : (X.incl U).Mono := Reg.incl_mono ..

theorem im_incl_inf (X : C.Ob) (U : C.Cut) : (X.incl U).im = U ⊓ X.full := Reg.incl_im ..

theorem im_incl (hu : U ≤ X.full) : (X.incl U).im = U :=
  (im_incl_inf ..).trans (inf_eq_left.mpr hu)

theorem incl_apply_mem (X : C.Ob) (U : C.Cut) (x : C.El) : X.incl U x ∈ U :=
  mem_of_le (by rw [im_incl_inf]; exact inf_le_left) ((X.incl U).apply_mem_im x)

theorem incl_map_le (X : C.Ob) (U V : C.Cut) : (X.incl U).map V ≤ U :=
  map_le_iff.mpr fun _ _ => incl_apply_mem ..

@[simp] theorem incl_inf (X : C.Ob) (U : C.Cut) : X.incl (U ⊓ X.full) = X.incl U := by
  simp [incl]

@[simp] theorem sub_inf (X : C.Ob) (U : C.Cut) : X.sub (U ⊓ X.full) = X.sub U :=
  congrArg Arr.src (incl_inf ..)

theorem le_im_incl_iff :
    W ≤ (X.incl U).im ↔ W ≤ U ∧ W ≤ X.full := by rw [im_incl_inf, le_inf_iff]

@[simp] theorem iso_incl_full (X : C.Ob) : (X.incl X.full).Iso :=
  ⟨mono_incl .., by unfold Epi; rw [im_incl le_rfl,tgt_incl]⟩

end Reg

section Coker
variable [C.Coker]

@[simp] theorem src_proj (X : C.Ob) (U : C.Cut) : (X.proj U).src = X := Coker.proj_src ..
@[simp] theorem tgt_proj (X : C.Ob) (U : C.Cut) : (X.proj U).tgt = X.quot U := rfl

theorem proj_on (X : C.Ob) (U : C.Cut) : X.proj U :ₒ X ⟶ X.quot U :=
  ⟨src_proj ..,rfl⟩

@[simp] theorem epi_proj (X : C.Ob) (U : C.Cut) : (X.proj U).Epi := Coker.proj_epi ..

theorem ker_proj_inf (X : C.Ob) (U : C.Cut) : (X.proj U).ker = U ⊓ X.full := Coker.proj_ker ..

theorem ker_proj (hu : U ≤ X.full) : (X.proj U).ker = U :=
  (ker_proj_inf ..).trans (inf_eq_left.mpr hu)

@[simp] theorem proj_inf (X : C.Ob) (U : C.Cut) : X.proj (U ⊓ X.full) = X.proj U := by
  simp [proj]

@[simp] theorem quot_inf (X : C.Ob) (U : C.Cut) : X.quot (U ⊓ X.full) = X.quot U :=
  congrArg Arr.tgt (proj_inf ..)

theorem proj_eq_zero (hx : x ∈ X.full) :
    X.proj U x = 0 ↔ x ∈ U := by
  have h := (mem_ker (f := X.proj U) (x := x))
  rw [ker_proj_inf, src_proj, mem_inf, and_iff_left hx, and_iff_right hx] at h
  exact h.symm

theorem proj_apply_eq_zero (X : C.Ob) (hx : x ∈ U) : X.proj U x = 0 := by
  rw [← Arr.apply_id (f := X.proj U) (src_proj ..)]
  exact (proj_eq_zero (X.id_mem x)).mpr (id_mem_of_mem X hx)

theorem proj_eq_proj (hx : x ∈ X.full) (hy : y ∈ X.full) :
    X.proj U x = X.proj U y ↔ x - y ∈ U := by
  rw [← sub_eq_zero, ← map_sub, proj_eq_zero (Cut.sub_mem _ hx hy)]

@[simp] theorem map_proj_self (X : C.Ob) (U : C.Cut) : (X.proj U).map U = ⊥ :=
  bot_unique (map_le_iff.mpr fun _ hx => mem_bot.mpr (proj_apply_eq_zero _ hx))

@[simp] theorem iso_proj_bot (X : C.Ob) : (X.proj ⊥).Iso :=
  ⟨ker_proj bot_le,epi_proj ..⟩

end Coker

section
variable [C.Ab]

theorem exact_incl_proj (X : C.Ob) (U : C.Cut) : Exact (X.incl U) (X.proj U) :=
  ⟨by simp, by rw [im_incl_inf,ker_proj_inf]⟩

theorem shortExact (X : C.Ob) (U : C.Cut) : ShortExact (X.incl U) (X.proj U) :=
  ⟨exact_incl_proj ..,mono_incl ..,epi_proj ..⟩

@[simp] theorem proj_comp_incl (X : C.Ob) (U : C.Cut) :
    X.proj U ⊚ X.incl U = (X.sub U).zero (X.quot U) :=
  (X.exact_incl_proj U).comp

@[simp] theorem src_cls (X : C.Ob) (U V : C.Cut) : (X.cls U V).src = X.sub V := src_proj ..
@[simp] theorem tgt_cls (X : C.Ob) (U V : C.Cut) : (X.cls U V).tgt = X.cell U V := rfl
@[simp] theorem epi_cls (X : C.Ob) (U V : C.Cut) : (X.cls U V).Epi := epi_proj ..

theorem ker_cls (X : C.Ob) (U V : C.Cut) :
    (X.cls U V).ker = (X.incl V).comap U :=
  ker_proj (comap_le_full ..)

theorem map_ker_cls (h : U ≤ V) (hv : V ≤ X.full) :
    (X.incl V).map (X.cls U V).ker = U := by
  rw [ker_cls,map_comap_of_le]
  rw [im_incl hv]; exact h

end
end Ob
end OAI.NumberTheory.BSD.RADCOM.Sheet
