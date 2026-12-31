module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Test
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.PreSolution.Valid.Localized

/-!
# First-pass tests via localization
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec

open Filter

variable {ι T : Type} [Fintype ι] {B : T → Plain ι} {eqs : Set (Word T)}

theorem tests_plain (ht : ∀ E ⊆ eqs, E.Finite → HasSpectralTests B E) :
    CanTest (Frame.plain ι) B eqs False := by
  intro D E he hf
  obtain ⟨R,_,s,h,var,van,⟨i,hi⟩,kill,shift⟩ :=
    ht E he hf _ _ (fun v => (D.k v).P) D.Q D.term D.lt
  have packet (v) : s.locVar v ∈ h.model.packet (Frame.plain ι) (D.k v).P :=
    (h.wire _).mpr (h.term_in (D.k v).P.pos.le (D.k v).P.band.hi_pos.le
      (t := .var v) (var v))
  refine ⟨_,_,h.model,
    h.valid (fun j p => kill p j) shift False.elim,
    s.locVar,?_,?_⟩
  · constructor
    · intro v
      specialize packet v
      revert packet
      cases D.k v with
      | rect => exact id
      | bit hb => exact hb.elim
    · intro j
      rw [h.eval_model,Model.packet,h.wire]
      intro g
      apply s.ext
      filter_upwards [g,s.rep_term (D.term j),s.rep_zero,
        PreSolution.large (D.term j).weight] with n gn e z hn
      rw [e] at gn
      rw [e,z]
      apply van
      rwa [Nat.sub_add_cancel hn]
  · exact fun a => h.nz_var hi ((h.model.slice_eq (packet i)).symm.trans (a i))

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec
