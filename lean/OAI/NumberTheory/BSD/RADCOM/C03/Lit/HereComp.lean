module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Here
public import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Comp

/-! # Composition for Here -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

variable {U W V : Coh} [U.Here] [W.Here] [V.Here]

namespace Map

instance : (id W).Here where
  places r := {
    line := fun _ => rfl
    left := W.extended r
    right := W.extended r
    spec := fun _ _ => rfl
  }

instance (G : W.Map V) (F : U.Map W) [G.Here] [F.Here] : (G.comp F).Here where
  places r := {
    line := fun _ => by rw [comp_c_ob, (F.place r).line, (G.place r).line]
    left := U.extended r
    right := V.extended r
    spec := fun {h A X} hn hx => by
      rw [comp_c_cut, comp_c_ob, comp_g_cut, (F.place r).spec hn hx]
      apply (G.place r).spec hn
      refine ⟨F.bundle hx.bundle, ?_⟩
      rw [F.eta_ob, ← F.g.cut_full (F.g.dom_all _)]
      exact F.g.cut_mono hx.le
  }

end Map

namespace Strong

instance : (id W).Here := by
  rw [id_toMap]
  infer_instance

instance (G : W.Strong V) (F : U.Strong W) [G.Here] [F.Here] :
    (G.comp F).Here := by
  rw [comp_toMap]
  infer_instance

end Strong
end OAI.NumberTheory.BSD.RADCOM.Coh
