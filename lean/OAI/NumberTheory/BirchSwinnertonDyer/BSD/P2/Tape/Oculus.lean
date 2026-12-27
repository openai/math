module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Upper
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Shuttle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Gamma
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Exact


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2.Tape
open SharedCat H

variable {A : Arith} {F : Level} {X Y Z : A.C}

variable {p q : Profile} {w : ℝ} {s : Cut X} {T : Tape A}

variable (T) in
lemma pull_wall_coeff (w q) (f : X ⟶ Y) :
    pullCut (T.obj w ◁ f) (T.wall w q Y) = T.shield w q (pullCut f ⊥) := by
  rw [wall, cylL, ← id_tensorHom, pullCut_tensor, pullCut_tensor_bot,
    pullCut_id, bot_tensorCut, bot_sup_eq, pullCut_id, pullCut_top, sup_comm]
  rfl



variable [Shifts A] [H.Good A] [T.Good] [Neutral X] [Neutral Y]

private lemma induced_bot (X : A.C) [Neutral X] (g : Inc F w p q) :
    T.induced w p q (⊥ : Cut X) = T.wall w q X := by
  symm
  refine eq_of_le_of_size_eq (T.wall_le_induced g _) ?_
  rw [(T.core_bot _).size_induced (rational_bot X) g, size_bot, mul_zero, add_zero]

lemma Core.induced_kernel (hs : T.Core F s) (rs : Rational s) (g : Inc F w p q)
    (f : X ⟶ Y) :
    T.induced w p q s ⊓ pullCut (_ ◁ f) (T.wall w q Y) =
      T.induced w p q (s ⊓ pullCut f ⊥) := by
  have c := (clear_bot _).pull f
  have h := hs.inf (T.core_clear F c)
  symm
  apply eq_of_le_of_size_le
  · refine le_inf (inf_le_inf (h.sweep_mono hs inf_le_left w q) le_rfl) ?_
    rw [← induced_bot Y g]
    exact h.maps_induced (T.core_bot F) f inf_le_right w p q
  · rw [T.pull_wall_coeff]
    have z := hs.induced_trace g c _ (T.kernel_antitone w g.reg.nonneg g.le) le_rfl
    have l : T.induced w p q s ≤ T.kernel w p ⊗ₖ ⊤ := inf_le_right
    rw [← T.shield_clip (T.kernel_antitone w g.reg.nonneg g.le),
      ← inf_assoc, inf_eq_left.mpr (inf_le_of_left_le l),
      T.size_kernel_safe g.lo, T.size_kernel_safe g.hi,
      show (w-p.mu)-(w-q.mu) = q.mu-p.mu by ring] at z
    rw [h.size_induced (rs.inf c.rational) g]
    exact z

lemma Core.induced_image (hs : T.Core F s) (rs : Rational s) (g : Inc F w p q)
    (f : X ⟶ Y) :
    pushCut (_ ◁ f) (T.induced w p q s) ⊔ T.wall w q Y =
      T.induced w p q (pushCut f s) := by
  have t := hs.push f
  have c := (clear_bot _).pull f
  have h := hs.inf (T.core_clear F c)
  refine eq_of_le_of_size_eq (sup_le (pushCut_le_iff.mpr
    (hs.maps_induced t f (pushCut_le_iff.mp le_rfl) w p q)) (T.wall_le_induced g _)) ?_
  have e := size_cut_exchange (_ ◁ f) (T.induced w p q s) (T.wall w q Y)
  rw [hs.induced_kernel rs g f, h.size_induced (rs.inf c.rational) g, hs.size_induced rs g] at e
  rw [t.size_induced (rs.push _) g, size_pushCut]
  linarith only [e]

lemma Core.induced_inter (hs : T.Core F s) (rs : Rational s) (g : Inc F w p q)
    (f : X ⟶ Y) (inj : s ⊓ pullCut f ⊥ = ⊥) :
    T.induced w p q s ⊓ pullCut (_ ◁ f) (T.wall w q Y) = T.wall w q X := by
  rw [hs.induced_kernel rs g f, inj, induced_bot X g]

namespace Shuttle

variable (P : T.Shuttle F X)

lemma over_wall (h : Safe F w p) :
    T.Γ w P.s ⊓ pullCut (_ ◁ P.f) (T.wall w p X) =
      T.Γ w P.s ⊓ T.wall w p P.N := by
  refine le_antisymm (le_inf inf_le_left ?_) (inf_le_inf le_rfl (T.maps_wall ..))
  rw [← P.core.induced_inter P.rat h.inc P.f P.inj, induced_zero]
  exact inf_le_inf (T.Γ_le_sweep ..) le_rfl

lemma size_prior (h : Safe F w p) :
    size (P.strand w ⊓ T.wall w p X) = H0 (P.web : A.C) (w - p.mu) := by
  have e := size_cut_exchange (_ ◁ P.f) (T.Γ w P.s) (T.wall w p X)
  rw [← strand, slotMod, P.size_strand, P.over_wall h,
    show size (T.Γ w P.s ⊓ T.wall w p P.N) = _ from P.core.size_Γ_inf_kernel w h.reg.basic,
    P.core.size_Γ, ← P.rat.H0_sat, ← P.rat.H0_sat,
    H0_iso P.iso_web.choose, H0_iso P.iso_web.choose] at e
  linarith only [e]

end Shuttle

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
