module

public import OAI.NumberTheory.BSD.C10.Outer.Blocks
public import OAI.NumberTheory.BSD.C10.Sec.Engine
public import OAI.NumberTheory.BSD.C10.Stage.ConfigPower
public import OAI.NumberTheory.BSD.C10.DSL.Squares
public import OAI.NumberTheory.BSD.C10.Sec.Coherent
public import OAI.NumberTheory.BSD.C08.Slot.Pair

set_option autoImplicit false

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Transport
open scoped OAI.NumberTheory.ShaFiniteness.Stage.Transport.External

namespace OAI.NumberTheory.BSD.C10

/-! ### First factor of a finite cover -/

namespace Config.Cover

variable {P : Palette} {n : ℕ}

def first (n : ℕ) : Unit ↪ Fin (n+1) :=
  ⟨fun _ => 0, fun _ _ _ => rfl⟩

lemma first_rest (n : ℕ) : Partition (first n) (Fin.succEmb n) where
  disjoint _ i := ne_of_eq_of_ne (show first n () = 0 from rfl) i.succ_ne_zero.symm
  cover i := by
    cases i using Fin.cases with
    | zero => exact .inl ⟨(),rfl⟩
    | succ i => exact .inr ⟨i,rfl⟩

variable {C : Fin (n+1) → Config P} {D : Config P}
variable {f : ∀ i, (C i).Hom D} (h : Cover f)

def uncons :
    Block (C 0) D (sigma (.of (Fin n)) fun i => C i.succ) :=
  h.block (first_rest n) (id_unit (C 0)) (cover_inc (.of (Fin n)) fun i => C i.succ)

lemma uncons_toHom : h.uncons.toHom = f 0 :=
  h.block_left (first_rest n) (id_unit (C 0)) (cover_inc (.of (Fin n)) fun i => C i.succ) ()

lemma uncons_rest (i : Fin n) :
    (inc (.of (Fin n)) (fun i => C i.succ) i).trans h.uncons.rest = f i.succ :=
  h.block_right (first_rest n) (id_unit (C 0)) (cover_inc (.of (Fin n)) fun i => C i.succ) i

end Config.Cover

namespace Engine

variable (e : Engine)

/-! ### Construction -/

namespace Cover

variable {n : ℕ}

@[implicit_reducible]
def fold (X : Fin n → e.P.External) : e.P.External :=
  ⟨_, _, .fold fun i => (X i).link⟩

@[implicit_reducible]
def pack (X : Fin n → e.P.External) : e.P.External :=
  ⟨_, _, .pack fun i => (X i).link⟩

def packFoldIso (X : Fin n → e.P.External) : fold e X ≅ₓ pack e X :=
  ⟨_, _, Link.rel_packFoldIso fun i => (X i).link⟩

def splitFold : {n : ℕ} → {C : Fin n → Cfg} → {D : Cfg} → {f : ∀ i, (C i).Hom D} →
    Config.Cover f → (e.sec D ≅ₓ fold e fun i => e.sec (C i))
  | 0, _, _, _, h =>
    (e.rename h.emptyIso).symm.trans e.nil
  | n+1, C, _, _, h =>
    (e.split h.uncons).trans ((External.Iso.refl _).tens
      (splitFold (Config.cover_inc (.of (Fin n)) fun i => C i.succ)))

end Cover

open BSD.Cat in
/-- Splitting a section along a finite cover. -/
def coverIso {I : Type} [Finite I] {C : I → Cfg} {D : Cfg} {f : ∀ i, (C i).Hom D}
    (h : Config.Cover f) : e.sec D ≅ₓ External.tensor fun i => e.sec (C i) :=
  (Cover.splitFold e (h.reindex (enumFin I))).trans (Cover.packFoldIso e _)

/-! ### Slot of a summand -/

variable {A B C X Y : Cfg}

/-- Finite representative slot. -/
def secSlotFin {f : A.Hom B} (hf : f.Separated) (i : Ind) :
    Slot ((e.sec A).fin i) ((e.sec B).fin i) :=
  Slot.of ((e.split hf.block).fin i).symm

variable [e.Coherent] [Slot.Core e.C]

open Slot

lemma split_secSlotFin (b : Block A B X) (i : Ind) :
    (iso ((e.split b).fin i)).comp (e.secSlotFin b.separated i) = left _ _ := by
  obtain ⟨k, hk⟩ := b.separated.block.exists_restIso b rfl
  have g := e.split_rename b.separated.block b (.refl A) (.refl B) k rfl hk.symm
  rw [e.rename_refl, e.rename_refl] at g
  have q := congrArg (fun a => iso (a.fin i)) g
  dsimp only [extproj] at q
  rw [iso_trans, iso_refl, comp_id, iso_trans, iso_tens, iso_refl] at q
  rw [q, secSlotFin, ← iso_comp_left, comp_assoc, iso_comp_symm_assoc, tens_comp_left, comp_id]

lemma split_secSlotFin_rest (b : Block A B X) (i : Ind) :
    (iso ((e.split b).fin i)).comp (e.secSlotFin b.flip.separated i) = right _ _ := by
  have h := e.split_secSlotFin b.flip i
  rw [e.split_flip] at h
  dsimp only [extproj] at h
  rw [iso_trans, comp_assoc] at h
  exact iso_comp_injective _ (h.trans (iso_braid_comp_right _ _).symm)

lemma split_secSlotFin_assoc (b : Block A B X) (i : Ind) {Z : e.C.Obj}
    (p : Slot Z ((e.sec A).fin i)) :
    (iso ((e.split b).fin i)).comp ((e.secSlotFin b.separated i).comp p) =
      (left _ _).comp p := by
  rw [← comp_assoc, split_secSlotFin]

private lemma chain_aux (b : Block A B X) (c : Block B C Y) (i : Ind) :
    e.secSlotFin (b.chain c).separated i =
      (e.secSlotFin c.separated i).comp (e.secSlotFin b.separated i) := by
  have g := e.split_assoc b c (X.sumBlock Y) (b.chain c) rfl rfl rfl
  have q := congrArg (fun a => a.fin i) g
  dsimp only [extproj] at q
  apply iso_comp_injective ((e.split (b.chain c)).fin i)
  apply iso_comp_injective ((Obj.Iso.refl _).tens ((e.split (X.sumBlock Y)).fin i))
  rw [split_secSlotFin]
  conv_lhs => rw [iso_tens, iso_refl, tens_comp_left, comp_id]
  rw [← comp_assoc, ← iso_trans, ← q, iso_trans, iso_trans, iso_tens, comp_assoc, comp_assoc,
    split_secSlotFin_assoc, tens_comp_left_assoc, split_secSlotFin, iso_assoc_comp_ll]
  rfl

lemma secSlotFin_trans {f : A.Hom B} {g : B.Hom C}
    (hf : f.Separated) (hg : g.Separated) (i : Ind) :
    e.secSlotFin (hf.trans hg) i = (e.secSlotFin hg i).comp (e.secSlotFin hf i) :=
  chain_aux e hf.block hg.block i

lemma secSlotFin_iso (k : A.Iso B) (i : Ind) :
    e.secSlotFin k.separated i = iso ((e.rename k).fin i) := by
  have q := congrArg (fun a => a.fin i) (e.split_nil_right k.unitBlock k rfl)
  dsimp only [extproj] at q
  change e.secSlotFin k.unitBlock.separated i = _
  apply iso_comp_injective ((e.split k.unitBlock).fin i)
  apply iso_comp_injective ((Obj.Iso.refl _).tens (e.nil.fin i))
  rw [split_secSlotFin]
  conv_lhs => rw [iso_tens, iso_refl, tens_comp_left, comp_id]
  rw [← iso_trans ((e.rename k).fin i), ← iso_trans, q, iso_unitRight_symm]
  rfl

lemma secSlotFin_id (A : Cfg) (i : Ind) :
    e.secSlotFin (.id A) i = Slot.id _ := by
  have h := e.secSlotFin_iso (.refl A) i
  rw [e.rename_refl] at h
  exact h

omit [e.Coherent] [Slot.Core e.C] in
lemma secSlotFin_congr {f g : A.Hom B} (hf : f.Separated) (hg : g.Separated) (h : f = g)
    (i : Ind) : e.secSlotFin hf i = e.secSlotFin hg i := by cases h; rfl

/-! ### Components of a cover splitting -/

private lemma branch_fst (b : Block A B X) {f : A.Hom B} (hf : f.Separated)
    (h : b.toHom = f) (i : Ind) {Z : e.C.Obj} (s : (e.sec X).fin i ≅ₒ Z) :
    (iso (((e.split b).fin i).trans ((Obj.Iso.refl _).tens s))).comp (e.secSlotFin hf i) =
      left _ _ := by
  rw [iso_trans, iso_tens, iso_refl, comp_assoc, ← secSlotFin_congr e b.separated hf h,
    split_secSlotFin, tens_comp_left, comp_id]

private lemma branch_snd (b : Block A B X) {f : C.Hom X} {g : C.Hom B}
    (hf : f.Separated) (hg : g.Separated) (h : f.trans b.rest = g)
    (i : Ind) {Z : e.C.Obj} (s : (e.sec X).fin i ≅ₒ Z)
    {p : Slot ((e.sec C).fin i) Z}
    (ih : (iso s).comp (e.secSlotFin hf i) = p) :
    (iso (((e.split b).fin i).trans ((Obj.Iso.refl _).tens s))).comp (e.secSlotFin hg i) =
      (right _ _).comp p := by
  rw [iso_trans, iso_tens, iso_refl, comp_assoc,
    ← secSlotFin_congr e (hf.trans b.flip.separated) hg h,
    secSlotFin_trans e hf b.flip.separated, ← comp_assoc (iso _), split_secSlotFin_rest,
    tens_comp_right_assoc, ih]

set_option backward.isDefEq.respectTransparency false in
lemma Cover.splitFold_secSlotFin {n : ℕ} {C : Fin n → Cfg} {D : Cfg} {f : ∀ j, (C j).Hom D}
    (h : Config.Cover f) (j : Fin n) (i : Ind) :
    (iso ((splitFold e h).fin i)).comp (e.secSlotFin (h.separated j) i) =
      singleFold (fun k => (e.sec (C k)).fin i) j := by
  induction n generalizing D with
  | zero => exact j.elim0
  | succ n ih =>
    rw [splitFold, singleFold]
    have tail := Config.cover_inc (.of (Fin n)) (fun k => C k.succ)
    cases j using Fin.cases with
    | zero =>
      rw [Fin.cases_zero]
      exact branch_fst e h.uncons (h.separated 0) h.uncons_toHom i ((splitFold e tail).fin i)
    | succ j =>
      rw [Fin.cases_succ]
      exact branch_snd e h.uncons (tail.separated j) (h.separated j.succ) (h.uncons_rest j)
        i ((splitFold e tail).fin i) (ih tail j)

open BSD.Cat in
lemma coverIso_secSlotFin {I : Type} [Finite I] {C : I → Cfg} {D : Cfg}
    {f : ∀ j, (C j).Hom D} (h : Config.Cover f) (j : I) (i : Ind) :
    (iso ((e.coverIso h).fin i)).comp (e.secSlotFin (h.separated j) i) =
      single (fun k => (e.sec (C k)).fin i) j := by
  obtain ⟨k, rfl⟩ := (enumFin I).surjective j
  have t := h.reindex (enumFin I)
  rw [single_enum]
  change (iso (((Cover.splitFold e t).fin i).trans ((Cover.packFoldIso e _).fin i))).comp
    (e.secSlotFin (t.separated k) i) = _
  rw [iso_trans, comp_assoc, Cover.splitFold_secSlotFin]
  rfl

end Engine
end OAI.NumberTheory.BSD.C10
