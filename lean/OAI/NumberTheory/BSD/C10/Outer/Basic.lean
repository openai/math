module

public import OAI.NumberTheory.BSD.C10.Outer.Laws
import OAI.NumberTheory.BSD.Cat.LinkCut

/-!
# Basic consequences of outer realization laws

In particular the semantic principle `embed_congr` and the functorialities
with respect to limiting maps and slots. The latter use external graph lifts
for maps, and free choice of external representatives of the target for slots.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Transport
open scoped OAI.NumberTheory.ShaFiniteness.Stage.Transport.External

namespace OAI.NumberTheory.BSD.C10

open HeckeWeil.AR

variable {e : Engine} {Ω : Sample} {M : Stage} [M.Tensor]
  {X : XSystem e Ω} {P : Carrier e.L M}

namespace Outer

variable (O : Outer X P) [O.Good] (s : X.Sel)
  {I J : Idx} {E F : e.P.External}

def embedHom (I : Idx) (E : e.P.External) :
    BoundedLatticeHom (X.Tpl s I E) (P.base I E).Cut where
  toFun := O.embed s
  map_top' := O.embed_top s I E
  map_bot' := O.embed_bot s I E
  map_sup' := O.embed_sup s
  map_inf' := O.embed_inf s

@[simp] theorem embedHom_apply (t : X.Tpl s I E) :
    O.embedHom s I E t = O.embed s t := rfl

theorem embed_mono : Monotone (O.embed s (I := I) (E := E)) :=
  OrderHomClass.monotone (O.embedHom s I E)

variable [M.Full]

theorem embed_le_iff_rho (t u : X.Tpl s I E) :
    O.embed s t ≤ O.embed s u ↔ (X.space s I).rho 0 t = (X.space s I).rho 0 (t ⊓ u) := by
  rw [← gap_eq_zero, gap_eq, ← embed_inf, len_embed, len_embed, sub_eq_zero]

theorem embed_le {t u : X.Tpl s I E}
    (h : ∀ {c} (g : (X.space s I).cfg.Hom c), (t.eval g).lim ≤ (u.eval g).lim) :
    O.embed s t ≤ O.embed s u := by
  rw [embed_le_iff_rho]
  apply Sample.mean_congr
  intro x
  simp only [PConfig.rank, Formula.eval_inf, extproj, inf_eq_left.mpr (h _)]

theorem embed_congr {t u : X.Tpl s I E}
    (h : ∀ {c} (g : (X.space s I).cfg.Hom c), (t.eval g).lim = (u.eval g).lim) :
    O.embed s t = O.embed s u :=
  le_antisymm (O.embed_le s fun g => (h g).le) (O.embed_le s fun g => (h g).ge)

section
open Obj

private theorem graph_map {C : Stage} (A : AddFun e.L C) (f : E.lim ⟶ₒ F.lim)
    (W : (A.obj E.lim).Cut) :
    (A.map (External.graphLiftSnd e.ultra f).lim).map
      ((A.map (External.graphLiftFst e.ultra f).lim).comap W) =
        (A.map f).map W := by
  rw [External.graphLiftSnd_lim_eq, A.map_comp, Hom.comp_map,
    Hom.map_comap_of_surjective
      (A.map_bijective (External.graphLiftFst_lim_bijective e.ultra f)).surjective]

private theorem graph_comap {C : Stage} (A : AddFun e.L C) (f : E.lim ⟶ₒ F.lim)
    (W : (A.obj F.lim).Cut) :
    (A.map (External.graphLiftFst e.ultra f).lim).map
      ((A.map (External.graphLiftSnd e.ultra f).lim).comap W) =
        (A.map f).comap W := by
  rw [External.graphLiftSnd_lim_eq, A.map_comp, Hom.comp_comap,
    Hom.map_comap_of_surjective
      (A.map_bijective (External.graphLiftFst_lim_bijective e.ultra f)).surjective]

theorem embed_mapLim (f : E.lim ⟶ₒ F.lim) (t : X.Tpl s I E) :
    O.embed s (E := F) (t.mapLim ((X.ampPow s I).lim.id ⊗ₕ f)) =
      (P.map I f).map (O.embed s t) := by
  let a := External.graphLiftFst e.ultra f
  let b := External.graphLiftSnd e.ultra f
  calc
    _ = O.embed s ((t.comap ((X.ampPow s I).id ⊗ₕₓ a)).map ((X.ampPow s I).id ⊗ₕₓ b)) := by
      apply O.embed_congr
      intro c g
      rw [Formula.lim_eval_mapLim]
      exact (graph_map ((e.sec c).lim.tensLeft.comp (X.ampPow s I).lim.tensLeft) f
        (t.eval g).lim).symm
    _ = _ := by
      rw [embed_map, embed_comap]
      exact graph_map (P.functor I) f (O.embed s t)

theorem embed_comapLim (f : E.lim ⟶ₒ F.lim) (t : X.Tpl s I F) :
    O.embed s (E := E) (t.comapLim ((X.ampPow s I).lim.id ⊗ₕ f)) =
      (P.map I f).comap (O.embed s t) := by
  let a := External.graphLiftFst e.ultra f
  let b := External.graphLiftSnd e.ultra f
  calc
    _ = O.embed s ((t.comap ((X.ampPow s I).id ⊗ₕₓ b)).map ((X.ampPow s I).id ⊗ₕₓ a)) := by
      apply O.embed_congr
      intro c g
      rw [Formula.lim_eval_comapLim]
      exact (graph_comap ((e.sec c).lim.tensLeft.comp (X.ampPow s I).lim.tensLeft) f
        (t.eval g).lim).symm
    _ = _ := by
      rw [embed_map, embed_comap]
      exact graph_comap (P.functor I) f (O.embed s t)

end

private theorem externalize (p : Slot E.lim F.lim) :
    ∃ (y : Ind → e.C.Obj) (l : e.P.Link y F.lim) (q : E.Slot ⟨y, F.lim, l⟩), q.lim = p := by
  obtain ⟨W, i, rfl⟩ := p.rep
  let S := External.ofLim e.ultra W
  let F' : e.P.External := ⟨(E ⊗ₓ S).fin, F.lim, (E ⊗ₓ S).link.relink i⟩
  let f : E ⊗ₓ S ≅ₓ F' := ⟨_, i, (E ⊗ₓ S).link.rel_relink i⟩
  exact ⟨F'.fin, F'.link, .of f, rfl⟩

theorem embed_relink {y} (l : e.P.Link y E.lim)
    (t : X.Tpl s I E) (u : X.Tpl s I ⟨y, E.lim, l⟩)
    (h : ∀ {c} (g : (X.space s I).cfg.Hom c), (t.eval g).lim = (u.eval g).lim) :
    O.embed s t = O.embed s u := by
  let f : (⟨y, E.lim, l⟩ : e.P.External).lim ⟶ₒ E.lim := E.lim.id
  calc
    _ = O.embed s (E := E) (u.mapLim ((X.ampPow s I).lim.id ⊗ₕ f)) := by
      apply O.embed_congr
      intro c g
      rw [Formula.lim_eval_mapLim]
      dsimp only [f]
      erw [Obj.id_tens_id, Obj.id_tens_id, Obj.Hom.id_map]
      exact h g
    _ = _ := by
      rw [O.embed_mapLim (F := E), Carrier.map]
      dsimp only [f]
      rw [AddFun.map_id]
      exact Obj.Hom.id_map _

theorem embed_pushLim (d : I ↪ J) (p : Slot E.lim F.lim) (t : X.Tpl s I E) :
    O.embed s (X.pushLim s d p t) = (P.slot I J d p).cut (O.embed s t) := by
  obtain ⟨y, l, q, rfl⟩ := externalize p
  refine Eq.trans (O.embed_relink s l (X.pushLim s d (F := F) q.lim t)
    ((t.tr ((X.stage s).cfg.inj I J d)).grow ((X.ampInj s d).tens q)) ?_)
    (O.embed_push s d q t)
  intro c g
  rw [XSystem.pushLim, Formula.lim_eval_growLim, Formula.lim_eval_grow, External.Slot.tens_lim]

end Outer
end OAI.NumberTheory.BSD.C10
