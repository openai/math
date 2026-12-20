module
public import OAI.NumberTheory.BSD.Cat.Ultra.Single
public import OAI.NumberTheory.BSD.Cat.Ultra.Square.Prism

/-!
# Singleton transport for squares and diagonal compatibility
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun
open Obj

variable {A B C D : Stage}

section
variable (F : AddFun A B)

/-- Regard singleton transport as a diagonal embedding. -/
@[implicit_reducible] def accompanies :
    F.transport.Accompanies F (fun _ => id A) where
  app X := (F.root X).transport
  rel_map f := F.root_rel_map f

theorem Link.single_rel_root {X x} (l : F.Link X x) :
    (F.root X).relIso l (.refl _) l.iso := by
  simpa using (F.root X).rel_change l

theorem accompanies_compat {X x} (l : F.Link X x) :
    F.accompanies.Compat (fun _ => .id X) l l.transport :=
  l.single_rel_root F

theorem accompanies_monoidal [A.Tensor] [B.Tensor] [F.Monoidal] :
    F.accompanies.IsMonoidal where
  rel_unit := F.unitLink.single_rel_root F
  rel_tens X Y := by
    have e : ((F.root X).tens (F.root Y)).iso = F.tensIso X Y := by
      change (F.tensIso X Y).trans ((.refl _ : Obj.Iso _ _).tens (.refl _)) = _
      rw [Iso.refl_tens_refl, Iso.trans_refl]
    rw [← e]
    exact Link.single_rel_root F _

end
namespace Square

variable {L : AddFun A C} {R : AddFun B D} {T : AddFun A B} {S : AddFun C D}
variable (σ : Square L R T S)

@[implicit_reducible] def transport :
    Transport.Square (fun _ : Unit => ()) (fun _ => L) R T.transport S.transport where
  adm _ := trivial
  app {X} _ := σ.app (X ())
  naturality _ _ f := σ.naturality (f ())

theorem transport_compat {X : Unit → A.Obj} {x} {Y : Unit → C.Obj} {y}
    {l : ∀ i, L.Link (X i) (Y i)} {r : R.Link x y}
    {t : T.transport.Link X x} {s : S.transport.Link Y y} :
    σ.transport.Compat l r t s ↔ σ.Compat (l ()) r t.desingle s.desingle :=
  ⟨fun h => σ.compat_iff.mpr h.comm.symm, fun h => ⟨h.comm.symm⟩⟩

theorem transport_fits : σ.transport.Fits T.accompanies S.accompanies (fun _ => .refl L) σ where
  rel X := by
    let b : S.Link (L.obj X) (R.obj (T.obj X)) := ((σ.transport.post T.accompanies).app X).desingle
    change b.relHom (S.root (L.obj X)) (L.obj X).id (σ.app X).hom
    have h : σ.Compat (L.root X) (R.root (T.obj X)) (T.root X) b :=
      σ.transport_compat.mp (σ.transport.compat_post T.accompanies X)
    let e : R.obj (T.obj X) ≅ₒ S.obj (L.obj X) := σ.app X
    have k : (S.obj (L.obj X)).id = e.hom ∘ₒ b.iso.hom := by
      apply (Obj.Hom.cancel_right e.surjective).mp
      have h' : (R.obj (T.obj X)).id = b.iso.hom ∘ₒ e.hom := by simpa [AddFun.map_id] using h.comm
      rw [Obj.Hom.id_comp, Obj.Hom.assoc, ← h', Obj.Hom.comp_id]
    exact (b.relHom_iff _).mpr (by rw [S.map_id]; exact k)

variable [A.Tensor] [B.Tensor] [C.Tensor] [D.Tensor]
variable [L.Monoidal] [R.Monoidal] [T.Monoidal] [S.Monoidal]

theorem transport_monoidal (h : σ.IsMonoidal) :
    σ.transport.IsMonoidal where
  unit := σ.transport_compat.mpr (σ.compat_unit h)
  tens v w := σ.transport_compat.mpr
    ((σ.transport_compat.mp v).tens (σ.transport_compat.mp w) h)

end Square
end OAI.NumberTheory.ShaFiniteness.Stage.AddFun
