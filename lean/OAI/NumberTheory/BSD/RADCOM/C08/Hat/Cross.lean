module
public import OAI.NumberTheory.BSD.RADCOM.C08.Hat.Exact
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cross
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Ops.Tensor
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Sum
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.ChargeGap
import OAI.NumberTheory.BSD.RADCOM.C08.Renew.Slice
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Action

/-!
# Crossing compatibility via generation

In reduction, the distance between evaluated cuts and the
target cuts tends to zero with width, by vanishing loss.
Thus crossing compatibility for evaluated cuts implies
compatibility also for targets: the discrepancy for the latter
is constant in width, as seen using another radix.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet Arr OAI.NumberTheory.HeckeWeil.AR Coh Filter Topology
variable {W : Coh} [W.Here]

structure Generated (F : W.C.RF) (P : GoodSet)
    (x : ℝ → W.G.Cut) (y : Box → ℝ → W.G.Cut) : Prop extends F.WeakRF P where
  reg (w) : W.Reg (F.T w) (x w)
  stable (B) : (F.slot B).Stable P (y B)
  sub (B w) : (W.η.arr (F.eval B w)).map (x w) ≤ y B w
  rank (B u) :
    Tendsto (fun w => len ((W.η.arr (F.eval B w)).map (x w))) atTop (𝓝 (len (y B u)))
  loss (B) : Tendsto (fun w => W.cutLoss (F.eval B w) (x w) ⊥) atTop (𝓝 0)

namespace Generated
variable {F : W.C.RF} {P : GoodSet} {x y} (h : Generated F P x y)
    {p : Nat.Primes} (hp : p ∈ P) {d : ℝ} (hd : 0 ≤ d)

local notation "v" => W.place p
local notation "Y" B:max w:max => Place.spec (W.place p) d (F.S B w) (y B w)
local notation "Z" B:max w:max =>
  Arr.map (Place.redArr (W.place p) d (F.eval B w)) (Place.spec (W.place p) d (F.T w) (x w))
include h

theorem length (B u w) : len (y B u) = len (y B w) :=
  tendsto_nhds_unique (h.rank B u) (h.rank B w)

include hd
theorem le_y (B w) : Y B w ≤ ((v).red d (F.S B w)).full :=
  (((h.stable B).reg w).dom v).spec_le hd

theorem le_z (B w) : Z B w ≤ Y B w :=
  ((h.reg w).dom v).map_spec hd (((h.stable B).reg w).dom v)
    (h.valid.eval B w) (h.sub B w)

theorem approx (B) :
    Tendsto (fun w => W.charge.d1 (Z B w) (Y B w)) atTop (𝓝 0) := by
  have t := (h.loss B).add (((h.rank B 0).const_sub (len (y B 0))).const_mul ((v).weight * d))
  rw [sub_self, mul_zero, add_zero] at t
  refine squeeze_zero ?_ ?_ t
  · intro w
    have ly := h.le_y (p := p) hd B w
    exact ((v).tor_red hd _).strict.d1_nonneg ((h.le_z hd B w).trans ly) ly
  intro w
  have a : W.Reg (F.S B w) (y B w) := (h.stable B).reg w
  have o := h.valid.eval B w
  have b := (v).cutDefect_le_loss hd o (h.reg w) a.bundle.reg_bot
  rw [(v).cutDefect_eq d o, (v).spec_bot hd a.bundle, gap_of_ge bot_le, Cut.len_bot, sub_zero, Charge.gap_bot] at b
  rw [Charge.d1_of_le (l := h.le_z hd B w), (a.dom v).charge_spec hd, h.length B 0 w]
  linear_combination b

include hp

theorem mono_rad (B) {q : Nat.Primes} (hq : q ∈ P) (ne : p ≠ q)
    {u w : ℝ} (l : u ≤ w) :
    ((v).redArr d ((F.slot B).rad q u w)).Mono :=
  (h.isoRad hp B hq ne hd l).mono

theorem rad (B) {q : Nat.Primes} (hq : q ∈ P) (ne : p ≠ q)
    {u w : ℝ} (l : u ≤ w) :
    ((v).redArr d ((F.slot B).rad q u w)).map (Y B u) = Y B w :=
  (((h.stable B).reg u).dom v).map_spec_eq hd (((h.stable B).reg w).dom v)
    ((h.valid.slot B).rad q u w) (h.mono_rad hp hd B hq ne l)
    ((h.stable B).map_eq hq l).le (h.length B w u).le

theorem cross {B A} (b : Box.Cross p d B A) (u) :
    (F.cross p d B A u).map (Y B u) = Y A u := by
  have c := h.isCross hp hd b
  have o := c.on
  have le := h.le_y (p := p) hd
  have strict D w := ((v).tor_red hd (F.S D w)).strict
  have pos := (strict A u).d1_nonneg
    (U := (F.cross p d B A u).map (Y B u)) (by wt) (le A u)
  apply ((strict A u).d1_eq_zero (by wt) (le A u)).mp
  have t := (h.approx (p := p) hd B).add (h.approx (p := p) hd A)
  rw [add_zero] at t
  refine le_antisymm (ge_of_tendsto t ?_) pos
  filter_upwards [eventually_ge_atTop u] with w l
  obtain ⟨q,hq,n⟩ := P.exists_mem_ne p
  have val := h.valid
  have oa D : ((v).redArr d ((F.slot D).rad q u w)) :ₒ
      (v).red d (F.S D u) ⟶ (v).red d (F.S D w) :=
    (v).redArr_on d ((val.slot D).rad q u w)
  have m := h.mono_rad hp hd A hq n.symm l
  have eq : W.charge.d1 ((F.cross p d B A w).map (Y B w)) (Y A w) =
      W.charge.d1 ((F.cross p d B A u).map (Y B u)) (Y A u) := by
    rwₒ [← h.rad hp hd B hq n.symm l, ← h.rad hp hd A hq n.symm l,
      ← map_comp, c.rad, map_comp, Charge.d1,
      (strict A u).gap_map_map m, (strict A u).gap_map_map m]
    rfl
  rw [← eq]
  refine ((strict A w).d1_triangle (by wt) (V := Z A w) (by wt) (le A w)).trans
    (add_le_add ?_ le_rfl)
  rwₒ [Charge.d1_comm, ← c.eval, map_comp]
  exact (strict B w).d1_map_le _ (by wt) (le B w)

end Generated
end OAI.NumberTheory.BSD.RADCOM.Renew

namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF.HatBase
open Sheet Arr OAI.NumberTheory.HeckeWeil.AR Coh Renew Filter Topology

set_option linter.unusedSectionVars false

variable [EvalTheory] [ST.UpgradeService]
  [KernelTheory] [PrSlotTheory] [InputThm] [C08.CoreTheory] [C08.SectionTheory]
  [C08.PhasePriceTheory] [C08.SectionDiagTheory] [TensorPressureTheory]
  {W : Coh} [W.Here] [W.Scaled] [W.TorComplete]
  {S : GoodSet} {G : QGroup}
  {R : Rotation (W.evalBase S) G} [R.rotor.Law] [R.rotor.HasTapes]
  {F : PhaseRF W S G} (h : F.HatBase R)
  {A : W.C.Ob} {X : W.G.Cut} (c : R.rotor.action.Code A X)

include h c

theorem generated :
    Generated (F.fam.right A) S (fun w => F.Γ R w A X)
      (fun B w => F.boxHat R B w A X) where
  toWeakRF := h.rf.right c.neutral
  reg w := (h.clear_gamma c w).reg
  stable B := h.stable_box c B
  sub B w := (h.box_gather c B).approx w
  rank B u := (h.box_gather c B).len u
  loss B := by
    have a := (h.exact_hat (h.mark_box B) c 0).2.2
    simp_rw [h.ps.eval_box] at a
    exact a

public theorem cross {p : Nat.Primes} (hp : p ∈ S) {d : ℝ} (hd : 0 ≤ d)
    {B D} (b : Box.Cross p d B D) (w) :
    ((F.fam.right A).cross p d B D w).map
      ((W.place p).spec d (F.fam.S B w * A) (F.boxHat R B w A X)) =
      (W.place p).spec d (F.fam.S D w * A) (F.boxHat R D w A X) :=
  (h.generated c).cross hp hd b w

end OAI.NumberTheory.BSD.RADCOM.PhaseRF.HatBase
