module

public import OAI.NumberTheory.Langlands.KraftPack
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Control

/-! # Pointwise gate calculus -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open scoped Ac

variable {I : Type} {c : Clock I}

/-- A pointwise relabeling. -/
structure Relabel (X Y : PureWire c) where
  run : (i : I) → X.idx i ≃ Y.idx i
  matches' : X.Matches Y

variable {X Y Z X' Y' : PureWire c}

def Control.relabel (g : Control X Y) : Relabel (X.tensor Y) (X.tensor Y) :=
  ⟨g.perm, .refl _⟩

namespace Relabel

def refl (X : PureWire c) : Relabel X X := ⟨fun _ => .refl _, .refl _⟩

def trans (p : Relabel X Y) (q : Relabel Y Z) : Relabel X Z :=
  ⟨fun i => (p.run i).trans (q.run i), p.matches'.trans q.matches'⟩

def symm (p : Relabel X Y) : Relabel Y X :=
  ⟨fun i => (p.run i).symm, p.matches'.symm⟩

def ten (p : Relabel X X') (q : Relabel Y Y') : Relabel (X.tensor Y) (X'.tensor Y') :=
  ⟨fun i => (p.run i).prodCongr (q.run i), p.matches'.tensor q.matches'⟩

def assoc (X Y Z : PureWire c) : Relabel ((X.tensor Y).tensor Z) (X.tensor (Y.tensor Z)) :=
  ⟨fun _ => Equiv.prodAssoc .., .of_forall fun _ => add_assoc ..⟩

def swap (X Y : PureWire c) : Relabel (X.tensor Y) (Y.tensor X) :=
  ⟨fun _ => Equiv.prodComm .., .of_forall fun _ => add_comm ..⟩

@[ext] theorem ext {p q : Relabel X Y} (h : ∀ i x, p.run i x = q.run i x) : p = q := by
  cases p; cases q; congr; exact funext fun i => Equiv.ext (h i)

variable {K : Ac} [Tensor K] {F : Frame c K}

def iso (p : Relabel X Y) (h : F.Law) : IsoA (F X) (F Y) :=
  (h.moveIso p.matches' p.run).toIsoA

theorem refl_iso (h : F.Law) : (refl X).iso h = .refl _ :=
  IsoA.ext (h.move_id X)

theorem trans_iso (p : Relabel X Y) (q : Relabel Y Z) (h : F.Law) :
    (p.trans q).iso h = (p.iso h).trans (q.iso h) :=
  IsoA.ext (h.move_seq p.matches' q.matches' (fun i x => p.run i x) (fun i x => q.run i x)).symm

theorem ten_iso (p : Relabel X X') (q : Relabel Y Y') (h : F.Law) :
    (p.ten q).iso h = (h.tensor (h.moveIso p.matches' p.run) (h.moveIso q.matches' q.run)).toIsoA := by
  apply IsoA.ext
  change _ = (F.mul X Y).inv ≫ₐ F.move X X' _ ⊗ₐ F.move Y Y' _ ≫ₐ (F.mul _ _).hom
  rw [h.move_tensor p.matches' q.matches', IsoA.inv_hom_seq]
  rfl

variable [Abel K] [Measured K] [LengthComplete K] (h : F.Valid)

def act (p : Relabel X Y) (f : F.Flag X) : F.Flag Y :=
  carry (p.iso h.toLaw) f

@[simp] theorem refl_act (f : F.Flag X) : (refl X).act h f = f := by
  rw [act, refl_iso, carry_refl]

theorem trans_act (p : Relabel X Y) (q : Relabel Y Z) (f : F.Flag X) :
    (p.trans q).act h f = q.act h (p.act h f) := by
  rw [act, trans_iso, carry_trans]
  rfl

variable (p : Relabel X Y) (f g : F.Flag X)

@[simp] theorem symm_act_act : p.symm.act h (p.act h f) = f :=
  carry_symm_carry (p.iso h.toLaw) f

@[simp] theorem act_symm_act (f : F.Flag Y) : p.act h (p.symm.act h f) = f :=
  carry_carry_symm (p.iso h.toLaw) f

@[simp] theorem act_zero : p.act h 0 = 0 := carry_zero _

theorem act_add : p.act h (f+g) = p.act h f + p.act h g := carry_add ..

theorem act_scale (a : ℝ) : p.act h (f.scale a) = (p.act h f).scale a := carry_scale ..

@[simp] theorem dist_act : dist (p.act h f) (p.act h g) = dist f g := dist_carry ..

@[simp] theorem mean_act : (p.act h f).mean = f.mean := mean_carry ..

@[simp] theorem pair_act : (p.act h f).pair (p.act h g) = f.pair g := pair_carry ..

variable [TensorMeasured K]

@[simp] theorem ten_pack (p : Relabel X X') (q : Relabel Y Y')
    (f : F.Flag X) (g : F.Flag Y) :
    (p.ten q).act h (F.pack _ _ f g) = F.pack _ _ (p.act h f) (q.act h g) := by
  rw [act, ten_iso, h.pack_nat]
  rfl

@[simp] theorem swap_pack (f : F.Flag X) (g : F.Flag Y) :
    (swap X Y).act h (F.pack _ _ f g) = F.pack _ _ g f :=
  h.pack_braid f g

@[simp] theorem assoc_pack (f : F.Flag X) (g : F.Flag Y) (k : F.Flag Z) :
    (assoc X Y Z).act h (F.pack _ _ (F.pack _ _ f g) k) =
      F.pack _ _ f (F.pack _ _ g k) :=
  h.pack_assoc f g k

@[simp] theorem assoc_symm_pack (f : F.Flag X) (g : F.Flag Y) (k : F.Flag Z) :
    (assoc X Y Z).symm.act h (F.pack _ _ f (F.pack _ _ g k)) =
      F.pack _ _ (F.pack _ _ f g) k := by
  rw [← assoc_pack h, symm_act_act]

end Relabel
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
