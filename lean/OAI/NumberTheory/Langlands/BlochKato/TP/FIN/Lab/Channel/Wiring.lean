module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Channel

/-!
# Commutativity rules
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open Studio Function Local BKF
open scoped LiftChain

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R : Type} [Ring R] {U : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime]

namespace Channel

variable {c q r : Channel U p}

lemma chain_route (i : c.To q) (j : q.To r) :
    (chain j).comp (chain i) = chain (i.trans j) := by
  ext n z
  exact (i n).map_trans (j n) z

lemma route (i : c.To q) (j : q.To r) (z) :
    wire j (wire i z) = wire (i.trans j) z :=
  DFunLike.congr_fun
    ((port_comp p _ _).symm.trans (congrArg (port p) (chain_route i j))) z

open DC

lemma bij_cycles {X Y : DC R} (f : X ⟶d Y) (h : Bijective f.f) :
    Bijective (f.cycles 0) :=
  ⟨fun _ _ e => Subtype.ext (h.1 (congrArg Subtype.val e)),
    fun y => ⟨(f.inv h).cycles 0 y,Subtype.ext (f.f_inv_f h _)⟩⟩

lemma iso (i : c.To q) (j : q.To c) : Bijective (wire i) :=
  ((chain i).cycles 0).L_bijective p fun n => bij_cycles _ ((i n).map_bij (j n))

lemma entrance_bijective (U : Warp R (Paint K)) (p : ℕ) [Fact p.Prime] :
    Bijective (entrance U p) := by
  refine (U.castW ∅ 0).L_bijective p fun n => ?_
  exact (bij_cycles _ ((U.F n).rf_empty_bij _)).comp (U.Wcycles_bijective _ n)


lemma micIn_agree {x y} (i : (booth U p x 0).To c) (j : (booth U p y 0).To c)
    (t : master U p) :
    wire i (micIn U p x t) = wire j (micIn U p y t) := by
  have e : (chain i).comp (U.slotCap _ ∅ 0) = (chain j).comp (U.slotCap _ ∅ 0) := by
    ext n z
    let f := ((U.F n).to_res (Set.empty_subset c.k) 0).trans
      ((U.F n).to_up _ (i n).le)
    exact ((i n).map_slot f z).trans ((j n).map_slot f z).symm
  exact port_square p e (entrance U p t)

end Channel

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
