module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Sync
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Grow

/-!
# Passive enlargement of printed ideals
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement

open Refinement P2

variable {R : Realization} {p c : Nat.Primes} {z : ℝ} {n : ℕ}
variable {I J : Type}

namespace Wider

variable {s : State p I} {t : State p J} {e : I ↪ J}
variable (k : Wider R e s t) (i j : I)

include k

theorem shaded [DecidableEq I] [DecidableEq J] (U) :
    Wider R e (s.shade i U) (t.shade (e i) U) := by
  refine ⟨fun a => ?_, fun {b} hb => ?_, k.seam⟩
  · simp [k.rim]
  · rw [State.rim_shade, ite_eq_right (show b ≠ e i from fun q => hb ⟨i,q.symm⟩), k.out hb]

theorem bent (E) :
    Wider R e (s.bend i j E) (t.bend (e i) (e j) E) := by
  refine ⟨k.rim, k.out, fun a b => ?_⟩
  classical
  simp only [State.seam_bend, k.live]
  split
  · simp [SeamTuple.pair_apply, k.seam]
  · simp [k.seam]

theorem lit [DecidableEq I] [DecidableEq J]
    {X Y : Fob p} {f} (q : Print X Y f) :
    Wider R e (q.light i j s) (q.light (e i) (e j) t) :=
  ((k.shaded i q.lx).shaded j q.ly).bent i j _

end Wider

namespace Drama

variable [R.World] [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]
variable (A : Drama R z c p n)
variable {B : Block z I} {D : Block z J} {s : State p I} {t : State p J}
variable (e : I ↪ J) (h : B.Sub e D) (k : Wider R e s t)
variable (i j : I) (X Y : Fob p) (f : Prof p)

theorem sync_wider :
    (A.sync B i j X Y f s).push (A.grow e h k).hom =
      A.sync D (e i) (e j) X Y f t := by
  rw [sync, sync, Subobject.push_iSup]
  refine iSup_congr fun q => ?_
  rw [← image_beam, ← image_beam, ← Subobject.image_comp,
    A.grow_naturality e h (k.lit i j q) k _ (q.beam ..), Subobject.image_comp_epi]

theorem sync_narrower :
    (A.sync D (e i) (e j) X Y f t).push (A.grow e h k).inv =
      A.sync B i j X Y f s := by
  rw [← A.sync_wider e h k, ← Subobject.push_comp, Iso.hom_inv_id, Subobject.push_id]

end Drama

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
