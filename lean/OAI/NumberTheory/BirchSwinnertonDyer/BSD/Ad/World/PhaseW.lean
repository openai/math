module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.IIDW
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.RawMix
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.EnergyBase

/-! Compatibility with fixed phases and W-solutions. -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World

open CAT RS H.Row

variable {R : Type} [MetricSpace R] [Surface R] [GoodMetric R] [CompactSpace R] [ConnectedSpace R]
  {ι : Type} [Finite ι] [Nonempty ι] (K : Config R ι)
variable {S : World} {X G Y H : Type}
variable [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable [Finite G] [Nonempty G] [Finite H] [Nonempty H]

namespace Neb

variable (z : ι → S.Mix X G)

theorem preserves_pulse (p : Pulse X G) : W.Preserves (pulse (S:=S) p) := by
  rw [show pulse (S:=S) p = _ from funext (pulse_eq p)]
  exact (preserves_rebase _).comp (preserves_act _)

theorem preserves_wave (f : X → MatU G) : W.Preserves (wave (S:=S) f) :=
  preserves_pulse _

theorem preserves_relabel (e : X ≃ Y) (d : G ≃ H) :
    W.Preserves (relabel (S:=S) e d) := by
  refine .of_solve (isometry_relabel e d).continuous ?_
  intros _ _ _ _ _ _ _ _ _ K z r
  apply Neb.ext
  rw [val_relabel, ← val_perm, ← solve_perm]
  exact solve_congr K (fun i => (val_relabel ..).symm) r

theorem preserves_aux : W.Preserves₂ (aux (S:=S) (X:=X) (G:=G) (Y:=Y)) := by
  refine .of_solve isTensor_aux.continuous ?_
  intros _ _ _ _ _ _ _ _ _ K z y r
  apply Neb.ext
  rw [val_aux, Sky.space, Sky.neb_solve, ← val_ten, ← val_perm, ← solve_ten, ← solve_perm]
  exact solve_congr K (fun i => (val_aux ..).symm) r

theorem preserves_enlarge : W.Preserves₂ (enlarge (S:=S) (X:=X) (G:=G) (H:=H)) := by
  refine .of_solve isTensor_enlarge.continuous ?_
  intros _ _ _ _ _ _ _ _ _ K z y r
  apply Neb.ext
  rw [val_enlarge, ← val_ten, ← val_perm, ← solve_ten, ← solve_perm]
  exact solve_congr K (fun i => (val_enlarge ..).symm) r

theorem preserves_couple : W.Preserves₂ (couple (S:=S) (X:=X) (G:=G) (Y:=Y) (H:=H)) := by
  refine .of_solve isTensor_couple.continuous ?_
  intros _ _ _ _ _ _ _ _ _ K z y r
  apply Neb.ext
  rw [val_couple, ← val_ten, ← val_perm, ← solve_ten, ← solve_perm]
  exact solve_congr K (fun i => (val_couple ..).symm) r

theorem j_pulse (p : Pulse X G) :
    W.j K (fun i => (z i).pulse p) = W.j K z :=
  (preserves_pulse p).j_eq (isometry_pulse p) K z

theorem j_wave (f : X → MatU G) :
    W.j K (fun i => (z i).wave f) = W.j K z :=
  j_pulse K z _

theorem j_relabel (e : X ≃ Y) (d : G ≃ H) :
    W.j K (fun i => (z i).relabel e d) = W.j K z :=
  (preserves_relabel e d).j_eq (isometry_relabel e d) K z

theorem j_aux (y : ι → S.Sky Y) :
    W.j K (fun i => (z i).aux (y i)) = W.j K z + W.j K y :=
  preserves_aux.j_eq (fun _ _ _ _ => isTensor_aux.dist_sq ..) K z y

theorem j_enlarge (y : ι → S.Quantum H) :
    W.j K (fun i => (z i).enlarge (y i)) = W.j K z + W.j K y :=
  preserves_enlarge.j_eq (fun _ _ _ _ => isTensor_enlarge.dist_sq ..) K z y

theorem j_couple (w : ι → S.Mix Y H) :
    W.j K (fun i => (z i).couple (w i)) = W.j K z + W.j K w :=
  preserves_couple.j_eq (fun _ _ _ _ => isTensor_couple.dist_sq ..) K z w

end Neb
namespace Sky
open Neb

theorem preserves_fog (G : Type) [Finite G] [Nonempty G] (t : ℝ) :
    W.Preserves (fun x : S.Sky X => x.fog G t) := by
  refine ⟨(isometry_fog G t).continuous, fun {b} hb => ?_⟩
  simp only [Function.comp_def, fog_eq]
  exact Neb.preserves_ten.disk (preserves_neb.disk hb) (W.isDisk_const _)

theorem j_fog (x : ι → S.Sky X) (t : ℝ) :
    W.j K (fun i => (x i).fog G t) = W.j K x :=
  (preserves_fog G t).j_eq (isometry_fog G t) K x

variable {b : ℂ → S.Sky X} (hb : ContinuousOn b W.edge)
variable (t : ℝ) (p : Pulse X G) (f : X → MatU G) (e : X → G → ℂ) (q : X → ℂ)

include hb

theorem fee_center :
    (W.center b).fee t p ≤ Real.circleAverage (fun z => (b z).fee t p) 0 1 := by
  have hc := (isometry_fog G t).continuous.comp_continuousOn hb
  rw [fee, (preserves_fog G t).map_center hb, (preserves_pulse p).map_center hc]
  exact W.center_dist hc ((isometry_pulse p).continuous.comp_continuousOn hc)

theorem cost_center :
    (W.center b).cost t f ≤ Real.circleAverage (fun z => (b z).cost t f) 0 1 :=
  fee_center hb t (.const f)

theorem phase_center :
    (W.center b).phase e ≤ Real.circleAverage (fun z => (b z).phase e) 0 1 :=
  cost_center hb 1 _

theorem test_center :
    (W.center b).test q ≤ Real.circleAverage (fun z => (b z).test q) 0 1 :=
  test_le_of fun _ _ _ w hw => (phase_center hb _).trans
    (Real.circleAverage_mono
      (ContinuousOn.circleIntegrable zero_le_one ((lipschitz_phase _).continuous.comp_continuousOn hb))
      (ContinuousOn.circleIntegrable zero_le_one ((lipschitz_test q).continuous.comp_continuousOn hb))
      (fun z _ => (b z).phase_le_test q w hw))

omit hb

private theorem stable_le {u : S.Sky X → ℝ} (hc : Continuous u)
    (hm : ∀ x y t, t ∈ Set.Icc 0 1 → u (mix t x y) ≤ (1-t)*u x+t*u y)
    (hw : ∀ {b : ℂ → S.Sky X}, ContinuousOn b W.edge →
      u (W.center b) ≤ Real.circleAverage (fun z => u (b z)) 0 1)
    (c : ℝ) : W.Stable {x | u x ≤ c} := by
  refine ⟨isClosed_le hc continuous_const, ?_, ?_⟩
  · constructor
    intro t ht x y hx hy
    simp only [_root_.Set.mem_ofPred_eq] at hx hy
    change u _ ≤ c
    refine (hm x y t ht).trans ((add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hy ht.1)).trans_eq (by ring))
  · intro b hb hu
    change u _ ≤ c
    refine (hw hb).trans ?_
    calc
      _ ≤ Real.circleAverage (fun _ => c) 0 1 :=
        Real.circleAverage_mono
          (ContinuousOn.circleIntegrable zero_le_one (hc.comp_continuousOn hb))
          (continuousOn_const.circleIntegrable')
          (by rw [abs_one]; exact fun _ hz => hu hz)
      _ = c := Real.circleAverage_const ..

theorem stable_fee (c : ℝ) : W.Stable {x : S.Sky X | x.fee t p ≤ c} :=
  stable_le (lipschitz_fee t p).continuous (fun x y _ => x.fee_mix t p y)
    (fun h => fee_center h t p) c

theorem stable_cost (c : ℝ) : W.Stable {x : S.Sky X | x.cost t f ≤ c} :=
  stable_fee t (.const f) c

theorem stable_phase (c : ℝ) : W.Stable {x : S.Sky X | x.phase e ≤ c} :=
  stable_cost 1 _ c

theorem stable_test (c : ℝ) : W.Stable {x : S.Sky X | x.test q ≤ c} :=
  stable_le (lipschitz_test q).continuous (fun x y _ => x.test_mix q y)
    (fun h => test_center h q) c

end Sky
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World
