module

public import OAI.CategoryTheory.Langlands.TensorUnitCoherence
public import OAI.NumberTheory.Langlands.AbelSbBasic
public import OAI.NumberTheory.Langlands.Active.ActiveMore
public import OAI.NumberTheory.Langlands.TensorPP.Controller

/-!
# Detecting free support by scalar action

Invariance of a subobject under the scalar action detects free support, by innerness.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

noncomputable section
universe u
variable {N C : Ac.{u}} [Tensor N] {F : AF N C}

def Active.dial (A : Active F) (X : N) (f : Mor (F (tUnit N)) (F (tUnit N))) :
    Mor (F X) (F X) :=
  F.map (tRUnit X).inv ≫ₐ A.wl X f ≫ₐ F.map (tRUnit X).hom

namespace TensorPP.Controller

variable [Abel C] {S : Store} {T : TensorPP F.pp.toRawPP}
    (D : T.Controller S) {X : N}

private theorem inner_dial {r} (ht : S.Tiny r) {m} (hm : S.Agree rᶜ m 1)
    (p : Sb (F X)) :
    ∃ u : IsoA (F (tUnit N)) (F (tUnit N)),
      (T.active.dial X u.hom).push p = (D.run m).wireSb p := by
  have un (p : Sb (F X)) :
      (F.map (tRUnit X).hom).push (T.cylSb (tUnit N) p) = p :=
    T.cyl_unit p
  have cv : (F.map (tRUnit X).inv).push p = T.cylSb (tUnit N) p := by
    refine (congrArg _ (un p).symm).trans ?_
    rw [← Mor.seq_push, ← F.map_seq, IsoA.hom_inv, F.map_aid, Mor.aid_push]
  obtain ⟨u, _, h⟩ := D.inner ht hm
  refine ⟨u, ?_⟩
  rw [Active.dial, Mor.seq_push, cv, Mor.seq_push, h, un]

theorem supports_dial (p : Sb (F X))
    (hp : ∀ u, (T.active.dial X u).push p ≤ p) :
    D.Supports ⊥ p := by
  obtain ⟨t, ht, h⟩ := D.tiny p
  have hh (n) : (D.run n).wireSb p = p := by
    obtain ⟨k, l, _, _, ha, hb⟩ := S.extend n ht
    obtain ⟨u, eq⟩ := D.inner_dial (ht.sup (ht.act n)) hb p
    rw [← h ha, ← eq]
    refine le_antisymm (hp _) ?_
    have eid : T.active.dial X u.inv ≫ₐ T.active.dial X u.hom = aid _ := by
      simp only [Active.dial, Mor.seq_assoc]
      rw [← Mor.seq_assoc (F.map (tRUnit X).hom), ← F.map_seq, IsoA.hom_inv, F.map_aid,
        Mor.aid_seq, ← Mor.seq_assoc (T.active.wl _ _), ← Active.wl_seq, IsoA.inv_hom,
        Active.wl_aid, Mor.aid_seq, ← F.map_seq, IsoA.inv_hom, F.map_aid]
    have hh := (T.active.dial X u.hom).push_mono (hp u.inv)
    rwa [← Mor.seq_push, eid, Mor.aid_push] at hh
  exact fun n n' _ => (hh n).trans (hh n').symm

end TensorPP.Controller

namespace Active

open CategoryTheory.Langlands

variable (A : Active F) (f : Mor (F (tUnit N)) (F (tUnit N)))

theorem dial_eq (X : N) :
    F.map (tRUnit X).hom ≫ₐ A.dial X f =
      A.wl X f ≫ₐ F.map (tRUnit X).hom := by
  rw [dial, ← Mor.seq_assoc, ← F.map_seq, IsoA.hom_inv, F.map_aid, Mor.aid_seq]

theorem dial_nat {X Y : N} (g : Mor X Y) :
    F.map g ≫ₐ A.dial Y f = A.dial X f ≫ₐ F.map g := by
  apply (F.map_isIso (tRUnit X).hom_isIso).cancel_left.mp
  rw [← Mor.seq_assoc, ← F.map_seq, ← tRUnit_nat, F.map_seq, Mor.seq_assoc, dial_eq,
    ← Mor.seq_assoc _ (A.dial X f), dial_eq, Mor.seq_assoc, ← F.map_seq,
    ← tRUnit_nat, F.map_seq, ← Mor.seq_assoc (A.wl X f), wl_natural, Mor.seq_assoc]

theorem dial_tensor (X Y : N) : A.dial (X ⊗ₒ Y) f = A.wl X (A.dial Y f) := by
  apply (F.map_isIso (tRUnit _).hom_isIso).cancel_left.mp
  rw [dial_eq, ← tAssoc_tRUnit, F.map_seq, ← Mor.seq_assoc, wl_assoc, Mor.seq_assoc,
    ← A.wl_passive, Mor.seq_assoc, ← A.wl_seq, ← A.dial_eq, A.wl_seq]

theorem dial_wr (X Y : N) : A.dial (X ⊗ₒ Y) f = A.wr (A.dial X f) Y := by
  apply (F.map_isIso (tBraid Y X).hom_isIso).cancel_left.mp
  rw [dial_nat, dial_tensor, wl_braid]

end Active

end
end OAI.NumberTheory.Langlands
