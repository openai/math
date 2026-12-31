module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Probe
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Pow
public import OAI.NumberTheory.Langlands.BlochKato.TP.Frost
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Stone
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone
import Mathlib.Basic.ENNReal.BigOperators

/-!
## Polishing through powers and probes

Frost uses only wide Stone sections of finite length.
The Probe criterion gives these directly via a window.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open scoped ENNReal

section
variable {R D : Type} [Ring R] [PartialOrder D] (F : Fabric R D)

def wPower (ι : Type) (d : D) : (F.pow ι).W d ≃ₗ[R] (ι → F.W d) where
  toFun x i := ⟨x.val i, x.property.1 i, congrFun x.property.2.1 i, congrFun x.property.2.2 i⟩
  invFun y := ⟨fun i => (y i).val, fun i => (y i).property.1,
    funext (fun i => (y i).property.2.1), funext (fun i => (y i).property.2.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [AddCommGroup D] [IsOrderedAddMonoid D]

private lemma regOne {d : D} (hd : 0 ≤ d) : F.Reg {d} := by
  rintro c (rfl : c = d) L sub non
  have e : L=∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
    non ((Set.mem_singleton_iff.mp (sub hx)) ▸ hx)
  rw [e]
  exact F.monic_empty hd
end

variable {E : Point}
variable {P S B : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
variable {F G : Fabric E.R (Twist P S)} {t : Bed P S B}

theorem Polished.pow (h : F.Polished) (fr : FrostTheorem) (ι : Type) [Finite ι]
    (ha : (F.pow ι).Alit t) : (F.pow ι).Polished := by
  refine fr ha (fun d _ => ⟨?_, ?_⟩)
  · have st : E.Stone (ι → F.W d) := Point.Stone.pi (fun _ => h.stone d)
    exact st.of_bijective (E.equivar_linearMap (F.wPower ι d).toLinearMap) (F.wPower ι d).bijective
  · let := Fintype.ofFinite ι
    rw [E.length_equiv (F.wPower ι d), E.length_pi]
    exact ENNReal.sum_ne_top.mpr (fun _ _ => h.finite d)

theorem Probe.OK.polished {e : ℝ →+o Twist P S} {b : ℝ} {p : Probe F G e b}
    (s : p.OK) (fr : FrostTheorem) (pos : F.Pos) (h : F.Polished) (ha : G.Alit t) :
    G.Polished := by
  refine fr ha (fun d _ => ⟨s.W_stone _ (h.stone _) ?_, ?_⟩)
  · have he : 0 ≤ e (b + b) := by rw [map_add]; exact add_nonneg s.nn s.nn
    have hw := h.slot (Set.finite_singleton _) (F.regOne he) (d + e b + e b)
    exact (hw.stone 0).of_bijective (E.equivar_linearMap _) (pos.slot _ _).bij
  · exact ((s.W_length_le d).trans_lt (h.finite _).lt_top).ne

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
