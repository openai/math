module

public import OAI.NumberTheory.BSD.RADCOM.C14.Atlas.Directed
public import OAI.NumberTheory.BSD.RADCOM.C14.NFlag.Tensor
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Register

/-!
# Atlas of independent registers

`base` assigns registers to addresses. A rack provides boxes (combined
registers) on finite address sets; the boxes are apart. An atlas enhances
this with a rank lattice on which finite supports are dense, the directed
limit of the normalized generic cut lattices.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14
open Sheet OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

structure Rack {W : Coh} {α : Type} [DecidableEq α] (base : α → W.C.Ob) where
  box : Finset α → W.C.Ob
  enter : α → W.C.Back.Arr
  register (s) : W.Register (box s)
  empty : box ∅ = 1
  union {s t} : Disjoint s t → box (s ∪ t) = box s * box t
  apart {s t} : Disjoint s t → (box s).Apart (box t)
  enter_on (i) : enter i :ₒ (base i).back ⟶ (box {i}).back
  enter_iso (i) : (enter i).Iso

attribute [wt] Rack.register

variable {W : Coh} [W.Metric] [W.Strict] [BackAPI]
  {α : Type} [DecidableEq α] {base : α → W.C.Ob}

namespace Rack
variable (R : Rack base) {s t u : Finset α}

omit [W.Metric] [BackAPI] in
theorem extend (h : s ⊆ t) : R.box s * R.box (t \ s) = R.box t := by
  rw [← R.union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset h]

omit [W.Metric] [BackAPI] in
theorem extend_trans (h : s ⊆ t) (k : t ⊆ u) :
    R.box (t \ s) * R.box (u \ t) = R.box (u \ s) := by
  rw [← R.union (Finset.disjoint_sdiff.mono_left Finset.sdiff_subset)]
  congr 1
  ext i
  simp only [Finset.mem_union, Finset.mem_sdiff]
  exact ⟨fun | .inl ⟨a, b⟩ => ⟨k a, b⟩ | .inr ⟨a, b⟩ => ⟨a, fun x => b (h x)⟩,
    fun ⟨a, b⟩ => if c : i ∈ t then .inl ⟨c, b⟩ else .inr ⟨a, c⟩⟩

abbrev Cell (s : Finset α) := NC (W.H (R.box s))

omit [W.Metric] [W.Strict] in
theorem pos (s : Finset α) : 0 < (W.H (R.box s)).rk := by
  rw [W.rk_H]
  exact (R.register s).pos

def up (s t : Finset α) (x : R.Cell s) : R.Cell t :=
  if h : s ⊆ t then NC.rect ((W.H_mul ..).symm.trans (congrArg _ (R.extend h))) x ⊤ else ⊥

omit [W.Metric] in
theorem val_up (h : s ⊆ t) (x : R.Cell s) :
    (R.up s t x).val = x.val * (W.H (R.box (t \ s))).full := by
  rw [up, dite_eq_left h]
  rfl

theorem push_up (h : s ⊆ t) :
    NFlag.Push 1 (R.up s t) (fun f => f.rr (W.H (R.box (t \ s)))) := by
  have lem {X Y Z : W.G.Back.Ob} (pos : 0 < Y.rk) (e : X * Y = Z) :
      NFlag.Push 1 (NC.rect e · ⊤) (fun f => f.rr Y) := by
    subst Z
    exact NFlag.push_rr_one _ pos
  unfold up
  simp only [dite_eq_left h]
  exact lem (R.pos _) _

def dir : RankDir R.Cell where
  up := R.up
  embed h := (R.push_up h).embed
  self s x := NC.ext (by rw [R.val_up (by rfl), Finset.sdiff_self, R.empty, W.H_one,
    Ob.full_one, mul_one])
  trans h k x := NC.ext (by rw [R.val_up k, R.val_up h, mul_assoc, ← Ob.full_mul, ← W.H_mul,
    R.extend_trans h k, R.val_up (h.trans k)])

end Rack

structure Atlas (base : α → W.C.Ob) (M : Type 1) [RankLat M] extends Rack base where
  hor : toRack.dir.Horizon M

end OAI.NumberTheory.BSD.RADCOM.C14
