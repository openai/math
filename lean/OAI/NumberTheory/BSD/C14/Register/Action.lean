module

public import OAI.NumberTheory.BSD.C14.Register.Operator
public import OAI.NumberTheory.BSD.C14.Register.API
import OAI.NumberTheory.BSD.C03.Faithful

/-!
# Gate action on a frame

Canonical integral and generic operators. Exact tensor compatibility,
not merely equality of the actions on cuts in a smaller register.

`f.op g hg` takes `hg : Hosted S g`, defeq `g.On (bitPart S)`. See Hosted
(e.g. `.of_on`). The operator handles the corresponding bank action:
use `(f.handles_op hg).send` or `.lift` (and dmap versions).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C14.Frames
open ShaFiniteness Stage Obj
open scoped Across

variable {A : AC} [A.Tensor] {w : Word A} {F : Frames w}
  {S T : Sites A} {s : Finset ℕ} {g k : Gate}

namespace Generic
variable {X Y : A.G.Obj} (f : F.Generic X S)

/-- Gate operator on a generic frame. -/
def op (g : Gate) (hg : Hosted S g) : X ≅ₒ X :=
  Across.over f.coord.symm (w.op S g hg)

theorem across_coord (hg : Hosted S g) :
    Across f.coord (f.op g hg) (w.op S g hg) := by
  rw [op]
  have h := (Across.send f.coord.symm (w.op S g hg)).symm
  rwa [Iso.symm_symm] at h

theorem op_eq_of_across (hg : Hosted S g) {x}
    (h : Across f.coord x (w.op S g hg)) :
    f.op g hg = x :=
  (f.across_coord hg).symm.unique h.symm

@[simp] theorem op_one :
    f.op 1 (.one S) = Iso.refl _ := by
  apply op_eq_of_across
  rw [Word.op_one]; exact .id _

theorem across_iso (j : F.Generic Y S) (hg : Hosted S g) :
    Across (f.iso j) (f.op g hg) (j.op g hg) :=
  (f.across_coord hg).trans (j.across_coord hg).symm

theorem conjugate_op (j : F.Generic Y S) (hg : Hosted S g) :
    j.iso f ≪≫ₒ f.op g hg ≪≫ₒ f.iso j = j.op g hg := by
  have he : (f.iso j).symm = j.iso f := by rw [iso, iso, Iso.symm_trans, Iso.symm_symm]
  rw [(f.across_iso j hg).eq, ← he, ← Iso.trans_assoc, Iso.symm_trans_self, Iso.refl_trans]

theorem pre_op (e : Y ≅ₒ X) (hg : Hosted S g) :
    (f.pre e).op g hg = e ≪≫ₒ f.op g hg ≪≫ₒ e.symm := by
  have p := (Across.send e.symm (f.op g hg)).symm
  rw [Across.over, Iso.symm_symm] at p
  apply op_eq_of_across
  rw [coord_pre]
  exact p.trans (f.across_coord hg)

theorem cast_op (h : S = T) (hg : Hosted S g) :
    (f.cast h).op g (h ▸ hg) = f.op g hg := by subst T; rw [cast_self]

variable [w.Coherent]

theorem op_mul (hg : Hosted S g) (hk : Hosted S k) :
    f.op (g*k) (hg.mul hk) = f.op k hk ≪≫ₒ f.op g hg := by
  apply op_eq_of_across
  rw [w.op_mul hg hk]
  exact (f.across_coord hk).prod (f.across_coord hg)

theorem tens_op_left (j : F.Generic Y T) (d) (hg : Hosted S g) :
    (f.tens j d).op g (hg.mono Finset.subset_union_left) = f.op g hg ⊗ᵢ Iso.refl _ := by
  apply op_eq_of_across
  rw [coord_tens, Word.pair]
  exact ((f.across_coord hg).tens (.id _)).trans (w.across_op_left d rfl hg)

theorem tens_op_right (j : F.Generic Y T) (d) (hg : Hosted T g) :
    (f.tens j d).op g (hg.mono Finset.subset_union_right) = Iso.refl _ ⊗ᵢ j.op g hg := by
  apply op_eq_of_across
  rw [coord_tens, Word.pair]
  exact ((Across.id _).tens (j.across_coord hg)).trans (w.across_op_right d rfl hg)

theorem rename_op_fixed {r : Rename (Register A)}
    (hr : Set.EqOn r id (bits g.bits : Sites A))
    (hg : Hosted S g) (hg' : Hosted (r.map S) g) :
    (f.rename r).op g hg' = f.op g hg := by
  apply op_eq_of_across
  rw [coord_rename]
  exact (f.across_coord hg).trans (w.across_op_reindex_fixed r rfl hg hg' hr)

theorem rename_op_of_bit {r : Rename (Register A)} (hr : r.bit = 1) (hg : Hosted S g) :
    (f.rename r).op g (hg.move_fixed hr) = f.op g hg := by
  apply op_eq_of_across
  rw [coord_rename]
  exact (f.across_coord hg).trans (w.across_op_reindex_of_bit r hr hg)

end Generic

section
variable [w.Coherent]

theorem op_page_generic (F : Frames w) (hg : g.On s) :
    (F.page s).toGeneric.op g (.of_on hg subset_rfl) = (w.act s g hg).fiber := by
  apply Generic.op_eq_of_across
  rw [coord_page]
  exact w.across_op_page hg

namespace Generic
variable {X Y : A.G.Obj} (f : F.Generic X S)

/-- On cuts, the operator implements the bank action. -/
theorem handles_op (hg : Hosted S g) : f.Handles g (f.op g hg) := by
  have hu := Finset.union_sdiff_of_subset (Hosted.iff_bits.mp hg)
  have d : Disjoint (bits g.bits) (S \ bits g.bits) := Finset.disjoint_sdiff
  let r := (F.frame (S \ bits g.bits)).toGeneric
  let j := (F.page g.bits).toGeneric.tens r d
  have hb : Hosted (bits g.bits : Sites A) g := .of_on g.on_bits subset_rfl
  have hj : j.Handles g (j.op g (hb.mono Finset.subset_union_left)) := by
    unfold j
    rw [tens_op_left _ _ _ hb, op_page_generic _ g.on_bits]
    exact r.handles_page_left g.on_bits d
  have hc : (j.cast hu).Handles g ((j.cast hu).op g hg) := by
    rw [cast_op _ hu (hb.mono Finset.subset_union_left)]
    exact hj.cast hu
  rw [← (j.cast hu).conjugate_op f hg]
  exact hc.transport f

theorem handles_op_left (j : F.Generic Y T) (d) (hg : Hosted S g) :
    (f.tens j d).Handles g (f.op g hg ⊗ᵢ Iso.refl _) := by
  rw [← f.tens_op_left j d hg]
  exact handles_op _ _

theorem handles_op_right (j : F.Generic Y T) (d) (hg : Hosted T g) :
    (f.tens j d).Handles g (Iso.refl _ ⊗ᵢ j.op g hg) := by
  rw [← f.tens_op_right j d hg]
  exact handles_op _ _

end Generic
end

namespace Frame
variable {X Y : A.Bundle} (f : F.Frame X S)

/-- Gate operator on an integral frame. -/
def op (g : Gate) (hg : Hosted S g) : X ≅ᵦ X :=
  (f.real.symm.over (w.real_op hg)).iso

@[simp] theorem op_fiber (hg : Hosted S g) :
    (f.op g hg).fiber = f.toGeneric.op g hg := rfl

@[simp] theorem op_one :
    f.op 1 (.one S) = .refl _ := by
  apply AC.Bundle.Iso.ext_fiber
  rw [op_fiber, Generic.op_one]
  rfl

theorem conjugate_op (j : F.Frame Y S) (hg : Hosted S g) :
    (j.iso f).trans ((f.op g hg).trans (f.iso j)) = j.op g hg := by
  apply AC.Bundle.Iso.ext_fiber
  simp only [AC.Bundle.Iso.trans_fiber, iso_fiber, op_fiber]
  exact Generic.conjugate_op ..

theorem pre_op (e : Y ≅ᵦ X) (hg : Hosted S g) :
    (f.pre e).op g hg = e.trans ((f.op g hg).trans e.symm) := by
  apply AC.Bundle.Iso.ext_fiber
  simp only [op_fiber, toGeneric_pre, AC.Bundle.Iso.trans_fiber, AC.Bundle.Iso.symm_fiber]
  exact Generic.pre_op ..

theorem cast_op (h : S = T) (hg : Hosted S g) :
    (f.cast h).op g (h ▸ hg) = f.op g hg := by subst T; rw [cast_self]

variable [w.Coherent]

theorem handles_op (hg : Hosted S g) : f.Handles g (f.op g hg).fiber := by
  rw [op_fiber]
  exact f.toGeneric.handles_op hg

theorem op_mul (hg : Hosted S g) (hk : Hosted S k) :
    f.op (g*k) (hg.mul hk) = (f.op k hk).trans (f.op g hg) := by
  apply AC.Bundle.Iso.ext_fiber
  simp only [op_fiber, AC.Bundle.Iso.trans_fiber]
  exact Generic.op_mul ..

theorem tens_op_left (j : F.Frame Y T) (d) (hg : Hosted S g) :
    (f.tens j d).op g (hg.mono Finset.subset_union_left) =
      (f.op g hg).tens (.refl _) := by
  apply AC.Bundle.Iso.ext_fiber
  simp only [op_fiber, toGeneric_tens, AC.Bundle.Iso.tens_fiber]
  exact Generic.tens_op_left _ _ _ hg

theorem tens_op_right (j : F.Frame Y T) (d) (hg : Hosted T g) :
    (f.tens j d).op g (hg.mono Finset.subset_union_right) =
      (AC.Bundle.Iso.refl X).tens (j.op g hg) := by
  apply AC.Bundle.Iso.ext_fiber
  simp only [op_fiber, toGeneric_tens, AC.Bundle.Iso.tens_fiber]
  exact Generic.tens_op_right _ _ _ hg

theorem rename_op_fixed {r : Rename (Register A)}
    (hr : Set.EqOn r id (bits g.bits : Sites A))
    (hg : Hosted S g) (hg' : Hosted (r.map S) g) :
    (f.rename r).op g hg' = f.op g hg := by
  apply AC.Bundle.Iso.ext_fiber
  rw [op_fiber, op_fiber, toGeneric_rename, Generic.rename_op_fixed _ hr hg hg']

theorem rename_op_of_bit {r : Rename (Register A)} (hr : r.bit = 1) (hg : Hosted S g) :
    (f.rename r).op g (hg.move_fixed hr) = f.op g hg := by
  apply AC.Bundle.Iso.ext_fiber
  rw [op_fiber, op_fiber, toGeneric_rename, Generic.rename_op_of_bit _ hr hg]

end Frame

theorem op_page [w.Coherent] (F : Frames w) (hg : g.On s) :
    (F.page s).op g (.of_on hg subset_rfl) = w.act s g hg := by
  apply AC.Bundle.Iso.ext_fiber
  rw [Frame.op_fiber]
  exact op_page_generic F hg

end OAI.NumberTheory.BSD.C14.Frames
