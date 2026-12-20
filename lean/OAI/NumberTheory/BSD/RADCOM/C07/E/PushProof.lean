module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Push
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Kernel
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Local
public import OAI.NumberTheory.BSD.RADCOM.Pressure.TensorTask
import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Pin
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Ops.Strong
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Ops.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Meets.Tensor
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map
import OAI.NumberTheory.BSD.RADCOM.Cat.Meets.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Rectangle
import OAI.NumberTheory.BSD.RADCOM.C07.E.Slot
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Wt

/-!
# Kernel transport

Nonempty infima in a host are preserved by continuity and pairwise-meet preservation,
hence kernels (even before using maximal-rank identities). To compare costs
we use regularity reflection both for strong maps and for tensor cylinders
(positive-rank neutral spectator), supplied respectively by pinning and
the tensor pressure theorem.
-/

namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF

open Sheet

variable {W V : Coh} [W.Here] [V.Here] {S : GoodSet} {G : QGroup} {F : PhaseRF W S G}

attribute [local wt_fwd] Valid.typing
attribute [local wt] Valid.slotKer_le

section Strong

variable (f : W.Strong V)

private theorem push_cost {A X} (x : W.Host A X) :
    (F.push f).cutCost (f.c.ob A) (f.g.cut X) = F.cutCost A X := by
  have hr := f.reg_iff x.le
  unfold cutCost
  by_cases r : W.Reg A X
  · rw [ite_eq_left r, ite_eq_left (hr.mpr r), f.deg r, f.d, push_fam, f.rho_table]
  · rw [ite_eq_right r, ite_eq_right (hr.not.mpr r)]

private theorem push_iInf {ι : Type} [Nonempty ι] {x : ι → W.G.Cut}
    (X : W.G.Ob) (hx : ∀ i, x i ≤ X.full) :
    f.g.cut (⨅ i, x i) = ⨅ i, f.g.cut (x i) := by
  refine map_iInf_bounded ?_ hx (fun i _ h => f.g.cut_infT h (hx i))
  refine LipschitzOnWith.continuousOn (K := 1) (.of_dist_le_mul fun _ h _ k => ?_)
  simp [f.dist_cut h k]

private theorem push_slot (h : F.Valid) (B w P) :
    (F.push f).slotKer B w P = f.g.cut (F.slotKer B w P) := by
  have : Nonempty (Set.Icc 0 B.h) := ⟨⟨0, le_rfl, B.h_nonneg⟩⟩
  unfold slotKer
  rw [push_iInf f (W.η.ob (F.fam.S B w)) (fun s => by unfold check; wt)]
  refine iInf_congr fun s => ?_
  rwₒ [f.g.cut_kerT, check, check, f.g.arr_compT, ← f.eta_arr]
  rfl

private theorem push_ker (h : F.Valid) (w P) :
    (F.push f).ker w P = f.g.cut (F.ker w P) := by
  unfold ker
  rw [push_iInf f (W.η.ob (F.fam.T w)) (fun B => by wt)]
  refine iInf_congr fun B => ?_
  rwₒ [push_slot f h, f.g.cut_comapT, ← f.eta_arr]
  rfl

variable {F' : PhaseRF V S G}

omit [W.Here] [V.Here] in
private theorem regular_iff (h : ∀ B w P, F'.charge B w P = F.charge B w P) (P) :
    F'.Regular P ↔ F.Regular P := by
  constructor
  · exact fun r => ⟨fun B w => F.charge_ne_top.mp (by rw [← h]; exact r.charge_ne_top B w)⟩
  · exact fun r => ⟨fun B w => F'.charge_ne_top.mp (by rw [h]; exact r.charge_ne_top B w)⟩

omit [W.Here] [V.Here] in
private theorem test_iff (h : ∀ B w P, F'.charge B w P = F.charge B w P) (P) :
    F'.Test P ↔ F.Test P :=
  ⟨fun r => ⟨(regular_iff h P).mp r.regular, r.lsc⟩,
   fun r => ⟨(regular_iff h P).mpr r.regular, r.lsc⟩⟩

omit [W.Here] [V.Here] in
private theorem separates_iff (h : ∀ B w P, F'.charge B w P = F.charge B w P) :
    F'.Separates ↔ F.Separates := by
  unfold Separates
  rw [funext fun B => funext (h B 0)]

private theorem pushLaw [KernelTheory] [EvalTheory] [MoveTheory] [f.Here]
    (v : F.Valid) : F.PushLaw f := by
  have c (B w P) : (F.push f).charge B w P = F.charge B w P := by
    unfold charge
    rw [push_slot f v]
    exact push_cost f (v.k.host_slotKer ..)
  have seed {R} (s : F.Seeded R) : (F.push f).Seeded (R.push f) :=
    ⟨v.push f, v.mobile.push_transport s.transport f, (separates_iff c).mpr s.separates⟩
  have pre {R} (s : F.Prefull R) : (F.push f).Prefull (R.push f) := by
    refine ⟨seed s.toSeeded, s.rotation_haar.push f, s.haar, fun w P => ?_⟩
    rw [push_ker f v, f.len_cut (v.k.host_ker ..).le, s.interpolates, push_fam, f.rho_table]
  exact {
    slotKer := push_slot f v
    ker := push_ker f v
    charge := c
    h w P := by
      unfold PhaseRF.h
      rw [push_ker f v]
      exact push_cost f (v.k.host_ker ..)
    regular := regular_iff c
    test := test_iff c
    separates := separates_iff c
    seeded := seed
    prefull := pre
    ready s := ⟨pre s.toPrefull, s.isRF.map f⟩
  }

end Strong

section Right

variable (A : W.C.Ob)

private theorem right_slot (h : F.Valid) (B w P) :
    (F.right A).slotKer B w P = F.slotKer B w P * (W.η.ob A).full := by
  have : Nonempty (Set.Icc 0 B.h) := ⟨⟨0, le_rfl, B.h_nonneg⟩⟩
  unfold slotKer
  rw [Cut.iInf_mul_cut (X := W.η.ob (F.fam.S B w)) (fun s => by unfold check; wt) le_rfl]
  refine iInf_congr fun s => ?_
  rwₒ [← Arr.ker_mul_id, check, check, Arr.comp_mul_id, ← W.η.arr_idT]
  -- consolidate second factor only
  rwₒ [← W.η.arr_mul, W.η.arr_idT]
  rfl

private theorem right_ker (h : F.Valid) (w P) :
    (F.right A).ker w P = F.ker w P * (W.η.ob A).full := by
  unfold ker
  rw [Cut.iInf_mul_cut (X := W.η.ob (F.fam.T w)) (fun B => by wt) le_rfl]
  refine iInf_congr fun B => ?_
  rwₒ [right_slot A h, ← Arr.comap_mul_id, ← W.η.arr_idT, ← W.η.arr_mul]
  rfl

variable {A} [TensorPressureTheory]

private theorem right_cost (a : W.Neutral A) (p : 0 < W.r A) {B X} (x : W.Host B X) :
    (F.right A).cutCost (B * A) (X * (W.η.ob A).full) = F.cutCost B X := by
  have hr := (x.bundle.facts_mul_full a.bundle x.le).reg_iff p
  unfold cutCost
  by_cases r : W.Reg B X
  · rw [ite_eq_left r, ite_eq_left (hr.mpr r), W.d_mul x.bundle, r.deg_mul_full a.bundle,
      right_fam, Table.ρ_right, a.eq, mul_zero, mul_zero, zero_add, zero_add,
      ← sub_mul, mul_div_mul_right _ _ p.ne']
  · rw [ite_eq_right r, ite_eq_right (hr.not.mpr r)]

private theorem rightLaw [KernelTheory] [EvalTheory] [MoveTheory]
    (v : F.Valid) (a : W.Neutral A) (p : 0 < W.r A) : F.RightLaw A := by
  have c (B w P) : (F.right A).charge B w P = F.charge B w P := by
    unfold charge
    rw [right_slot A v]
    exact right_cost a p (v.k.host_slotKer ..)
  have seed {R} (s : F.Seeded R) : (F.right A).Seeded R :=
    ⟨v.right a p, v.mobile.right_transport s.transport a, (separates_iff c).mpr s.separates⟩
  have pre {R} (s : F.Prefull R) : (F.right A).Prefull R := by
    refine ⟨seed s.toSeeded, s.rotation_haar, s.haar, fun w P => ?_⟩
    rw [right_ker A v, Cut.len_mul (v.k.host_ker ..).le le_rfl, s.interpolates,
      Ob.len_full, W.rk_eta, right_fam, Table.ρ_right, mul_right_comm]
  exact {
    slotKer := right_slot A v
    ker := right_ker A v
    charge := c
    h w P := by
      unfold PhaseRF.h
      rw [right_ker A v]
      exact right_cost a p (v.k.host_ker ..)
    regular := regular_iff c
    test := test_iff c
    separates := separates_iff c
    seeded := seed
    prefull := pre
    ready s := ⟨pre s.toPrefull, s.isRF.right a⟩
  }

end Right

public theorem pushService [EvalTheory] [KernelTheory] [MoveTheory]
    [TensorPressureTheory] : PushThm where
  push h f := pushLaw f h
  right h _ ha hp := rightLaw h ha hp

end OAI.NumberTheory.BSD.RADCOM.PhaseRF
