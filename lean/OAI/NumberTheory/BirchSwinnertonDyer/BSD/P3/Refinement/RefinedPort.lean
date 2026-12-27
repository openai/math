module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.JumpOrdinary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.RefineFan
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.EvalPlus

/-! # Transferring window actions to refined frames -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Refinement
open P2 Realization SharedCat TowerEnd
open scoped Cut

variable {R : Realization} [R.World] {z : ℝ}

variable {c q : Nat.Primes} (M : Refinement R z c q) (p : Nat.Primes) (n : ℕ)

variable {I J K : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  [Finite K] [LinearOrder K]
  {x : ℝ}

local notation "P[" B "]" => R.apply (c.val ^ n) (M.palettePlus n (AxBlock.s B))
local notation "r[" I "]" => Atlas.rays I Seam (atlas (RefinedPole q))

lemma setting (B : AxBlock (Axis z) I) :
    Setting r[I] P[B] ((M.fplus n).mat B) :=
  Setting.of_mat ((M.fplus n).isPMat B) (M.probe_palettePlus n _)

section

variable {B : AxBlock (Axis z) I} {C : AxBlock (Axis z) J} {D : AxBlock (Axis z) K}

lemma sound_grow (a : I ↪ J) (h : B.Sub a C) :
    ((M.fplus n).grow a h).Sound r[I] r[J] P[B] P[C] :=
  ⟨M.setting n B, M.setting n C, Twist.inflateMap_rays _ _ _, R.carries_enlarge _⟩

variable (a : I ↪ K) (b : J ↪ K) (h : B.Sub a D) (k : C.Sub b D) (hd : Disjoint B.s C.s)

lemma sound_stack_left {t} (hc : Concentrated ((M.fplus n).mat B) t) :
    (((M.fplus n).stack a b h k hd).left hc).Sound r[J] r[K] P[C] P[D] :=
  ⟨M.setting n C, M.setting n D, Twist.joinMap_left_rays _ _ _ _ _,
    R.carries_dayLeft _ ((M.palettePlus n).mono k.subset) (((M.fplus n).isPMat B).concRepr hc)⟩

lemma sound_stack_right {t} (hc : Concentrated ((M.fplus n).mat C) t) :
    (((M.fplus n).stack a b h k hd).right hc).Sound r[I] r[K] P[B] P[D] :=
  ⟨M.setting n B, M.setting n D, Twist.joinMap_right_rays _ _ _ _ _,
    R.carries_dayRight _ ((M.palettePlus n).mono h.subset) (((M.fplus n).isPMat C).concRepr hc)⟩

end

variable (B : AxBlock (Axis z) I)

/-- Where we receive window operators. -/
def windowPort (i : I) (hi : (B.k i).val = x) :
    R.WindowPort p x ((M.fplus n).mat B) [window p i 1] where
  fee d := Twist.unary i (ordinary _ d)
  transfer := (M.fan_laws n hi).transfer
  add _ _ := by rw [map_add, Twist.unary_add]
  iso hd := hd.isoFee ((M.fplus n).frame B) ((M.fplus n).isSheaf B) i

lemma window_regular (i : I) (d) :
    QSlot.Regular ((M.fplus n).mat B) [window p i d] :=
  ((M.fplus n).frame B).regular_single ((M.fplus n).isSheaf B) _

lemma window_regular₂ (p' : Nat.Primes) {i j : I} (ne : i ≠ j) (d e) :
    QSlot.Regular ((M.fplus n).mat B) [window p i d, window p' j e] :=
  ((M.fplus n).frame B).regular_contact ((M.fplus n).isSheaf B)
    (.unary ne (⟨ordinary _ (Pole.window p d), _root_.map_nonneg _ (_root_.map_nonneg _ d.2)⟩)
      (⟨ordinary _ (Pole.window p' e), _root_.map_nonneg _ (_root_.map_nonneg _ e.2)⟩))


lemma pFan_commSat {i j : I} (ne : i ≠ j) (hi : (B.k i).val = x) {y} (hj : (B.k j).val = y)
    (f : R.pSmall p x) {d} (g : R.OSat y d) :
    CommSat ((M.windowPort p n B i hi).pFan f) (M.fan g n B j) :=
  (M.windowPort p n B i hi).commSat _ (fun _ _ => M.fan_commute _ _ n hi hj ne) f

lemma pFan_comm (p' : Nat.Primes) {i j : I} (ne : i ≠ j) (hi : (B.k i).val = x)
    {y} (hj : (B.k j).val = y) (f : R.pSmall p x) (g : R.pSmall p' y) :
    Comm ((M.windowPort p n B i hi).pFan f) ((M.windowPort p' n B j hj).pFan g) :=
  (M.windowPort p n B i hi).slotAction.comm _
    (fun _ _ _ => M.pFan_commSat p' n B ne.symm hj hi g _) f

variable {B} {C : AxBlock (Axis z) J} {D : AxBlock (Axis z) K}

lemma pFan_grow (a : I ↪ J) (h : B.Sub a C) {i} (hi : (B.k i).val = x) (f : R.pSmall p x) :
    ((M.fplus n).grow a h).TowerRel ((M.windowPort p n B i hi).pFan f)
      ((M.windowPort p n C (a i) ((h.ord.eq i).trans hi)).pFan f) :=
  WindowPort.towerRel _ _ (M.sound_grow n a h) (fun _ _ => M.fan_grow _ n a h hi) _

variable (a : I ↪ K) (b : J ↪ K) (h : B.Sub a D) (k : C.Sub b D) (hd : Disjoint B.s C.s)

lemma pFan_stack_left {t} (hc : Concentrated ((M.fplus n).mat B) t)
    {j} (hj : (C.k j).val = x) (f : R.pSmall p x) :
    (((M.fplus n).stack a b h k hd).left hc).TowerRel ((M.windowPort p n C j hj).pFan f)
      ((M.windowPort p n D (b j) ((k.ord.eq j).trans hj)).pFan f) :=
  WindowPort.towerRel _ _ (M.sound_stack_left n a b h k hd hc)
    (fun _ _ => M.fan_stack_left _ n a b h k hd hj hc) _

lemma pFan_stack_right {t} (hc : Concentrated ((M.fplus n).mat C) t)
    {i} (hi : (B.k i).val = x) (f : R.pSmall p x) :
    (((M.fplus n).stack a b h k hd).right hc).TowerRel ((M.windowPort p n B i hi).pFan f)
      ((M.windowPort p n D (a i) ((h.ord.eq i).trans hi)).pFan f) :=
  WindowPort.towerRel _ _ (M.sound_stack_right n a b h k hd hc)
    (fun _ _ => M.fan_stack_right _ n a b h k hd hi hc) _


lemma sound_agree (B : AxBlock (Axis z) I) :
    (M.agreeTxn n B).Sound ((atlas Pole).rays I Seam) r[I]
      (R.apply _ _) P[B] :=
  ⟨R.setting _ _, M.setting _ _, Twist.ordMap_rays _, R.carries_enlarge _⟩

lemma pFan_agree (B : AxBlock (Axis z) I) {i} (hi : (B.k i).val = x) (f : R.pSmall p x) :
    (M.agreeTxn n B).TowerRel ((R.windowPort p (c.val ^ n) B.ord i hi).pFan f)
      ((M.windowPort p n B i hi).pFan f) :=
  WindowPort.towerRel _ _ (M.sound_agree n B) (fun _ _ => M.fan_agree _ n hi) _

lemma sound_red {m n : ℕ} (h : m ≤ n) (B : AxBlock (Axis z) I) :
    (M.redTxn h B).Sound r[I] r[I] (R.apply _ _) (R.apply _ _) :=
  ⟨M.setting n _, M.setting m _, TMap.Rays.id _, R.carries_baseChange (pow_dvd_pow _ h) _⟩

lemma pFan_red {m n : ℕ} (h : m ≤ n) (B : AxBlock (Axis z) I)
    {i} (hi : (B.k i).val = x) (f : R.pSmall p x) :
    (M.redTxn h B).TowerRel ((M.windowPort p n B i hi).pFan f)
      ((M.windowPort p m B i hi).pFan f) :=
  WindowPort.towerRel _ _ (M.sound_red h B) (fun _ _ => M.fan_red _ h hi) _

end BSD.P3.Refinement

end OAI.NumberTheory.BirchSwinnertonDyer
