module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Compare.PressureIso
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Wt
public import OAI.NumberTheory.BSD.RADCOM.C03.Strict.Signature
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Trans

/-!
# Twisting strong morphisms

Adjust across monoidal isomorphisms, returning bundle isos over the
components. The caller can then use `changeG` for definitional coincidence
of generic functors if desired.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Alias

open Sheet Arr Ob

variable {W V : Coh} [W.Strict] [V.Strict]

theorem twist [Strictifier] (F : Strong W V) {g : W.G.Map V.G}
    [g.Total] [g.PP] [g.Sym] [g.Strict]
    (α : F.g.Trans g) (i : α.IsIso) (m : α.Monoidal) :
    ∃ F' : Strong W V, F'.toMap.Over g ∧
      ∀ A, W.Bundle A → V.Isom (F.c.ob A) (F'.c.ob A) (α.app (W.η.ob A)) := by
  have a : CanAdjust F.c g (fun A => α.app (W.η.ob A)) := {
    rk := fun X => by
      have e := (i X (by wt)).rk_eq
      rwₒ [Map.Trans.src_app, Map.Trans.tgt_app, F.rk] at e
      exact e.symm
    bundle := F.bundle
    d := F.d
    on := fun A => by rw [F.eta_ob]; wt
    iso := fun _ => by wt
    natural := fun f => by
      rw [F.eta_arr]
      exact (α.natural_on (by wt) (by wt) (by wt)).symm
    unit := by rwₒ [Map.ob_one, m.app_one, Map.unit_eq_one, Map.arr_one]
    split := fun A B => by
      rwₒ [Map.ob_mul, m.app_mul, Map.split_id, Map.arr_id, Map.ob_mul,
        F.eta_ob, F.eta_ob, comp_id]
  }
  obtain ⟨M, z, h, k, -, e⟩ := Strictifier.adjust a
  have t (A) (a : W.Bundle A) :
      V.Isom (F.c.ob A) (M.c.ob A) (α.app (W.η.ob A)) :=
    V.isom (F.bundle a) (z.on A) (by wt) (e A)
  refine ⟨⟨M, ?_⟩, h, t⟩
  intro A b n p t' nn u
  have hp : p.map M.g.cut =
      (p.map F.g.cut).map (α.app (W.η.ob A)).map := by
    refine Pens.ext rfl ?_
    funext j
    exact (h.cut _).trans (i.respects.map_cut (by wt) (u j)).symm
  rw [hp, (t A b).P_map, F.P_fin b p t' nn u]

end OAI.NumberTheory.BSD.RADCOM.Coh.Alias
