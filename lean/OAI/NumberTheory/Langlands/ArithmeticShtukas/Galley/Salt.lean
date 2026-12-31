module

public import OAI.NumberTheory.Langlands.Stock.Step
public import OAI.NumberTheory.Langlands.Stock.Pull
public import OAI.NumberTheory.Langlands.Stock.RankArmor
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Thread

/-!
# Wire inventory at a rank slot

`Salt` for one year; `Brine` for an era. Fixed global wires and storage;
component inventory a raw bench. The passive spool shunts to the large
passive heart ultraproduct, whose Stock accounts for all active arrows.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
open Filter LatticeModifications
open scoped Ac

/-- Annual inventory. -/
structure Salt (K : Ac.{0}) [Tensor K] (S : Store.{0}) where
  H : Ac.{0}
  [abel : Abel H]
  [tenH : Tensor H]
  [meas : Measured H]
  [mten : TensorMeasured H]
  W : Stock H S
  scales : W.F.Scales 1
  N : Ac.{0}
  [tenN : Tensor N]
  [qlin : QLinear N]
  t : TFun N H
  wire : TFun K N
  surj (Y : N) : ∃ X, wire X = Y
  snd : (W.pull t).Sound
  pre : (W.pull t).Prepared

attribute [instance] Salt.abel Salt.tenH Salt.meas Salt.mten Salt.tenN Salt.qlin

variable {K : Ac} [Tensor K] {S : Store}

namespace Salt
variable (x : Salt K S)

@[instance_reducible] def Ws := x.W.pull x.t

instance : x.Ws.Sound := x.snd

instance : x.W.Sound where
  unit := Stock.Sound.unit (W := x.Ws)
  avail r hr := by
    obtain ⟨X, hX⟩ := Stock.Sound.avail (W := x.Ws) r hr
    exact ⟨x.t X, hX⟩
  rich := Stock.Sound.rich (W := x.Ws)
  split := Stock.Sound.split (W := x.Ws)

@[instance_reducible] def armor := x.Ws.armor x.pre

abbrev B : Bench := x.armor.B

theorem len_t (X : x.N) : len x.H (x.t X) = x.B.rank X :=
  (x.scales.len_eq _).symm.trans (x.W.len_eq _)

end Salt

/-- Annual inventory and stock step; the choice of Step can be shared by
different slots. No global stock-step law required for operations. -/
structure Brine (K : Ac.{0}) [Tensor K] (S : Store.{0})
    {I : Type} (U : UFrame I) [Serre.Available.{0}] where
  salt : I → Salt K S
  step : Stock.Step U (fun i => (salt i).W) (fun i => (salt i).scales)

namespace Brine

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable (x : Brine K S U)

abbrev plan := U.ranked fun i => (x.salt i).H
abbrev deck := U.ranked fun i => (x.salt i).W.C
abbrev H := x.plan.cat
abbrev E := x.deck.cat

/-- Storage on the Step. -/
abbrev store (S : Store.{0}) {I : Type} (U : UFrame I) :=
  U.store fun _ => S

abbrev W : Stock x.H (store S U) := x.step.stock

abbrev B (i) := (x.salt i).B

/-- Spool for this era. -/
abbrev Spool := Bench.thread U x.B

abbrev fiber (i) := Bench.fiber U x.B i

@[instance_reducible] def tf (i) : TFun x.Spool (x.salt i).H where
  toAF := (x.fiber i).toAF.seq (x.salt i).t.toAF
  mul X Y := (x.salt i).t.mul (x.fiber i X) (x.fiber i Y)
  unit := (x.salt i).t.unit
  mul_nat f g := (x.salt i).t.mul_nat ((x.fiber i).map f) ((x.fiber i).map g)
  assoc X Y Z := (x.salt i).t.assoc (x.fiber i X) (x.fiber i Y) (x.fiber i Z)
  braid X Y := (x.salt i).t.braid (x.fiber i X) (x.fiber i Y)
  lunit X := (x.salt i).t.lunit (x.fiber i X)
  runit X := (x.salt i).t.runit (x.fiber i X)

/-- Shunt spool wires to the large passive category. -/
@[instance_reducible] def t : TFun x.Spool x.H :=
  x.plan.intoT x.tf fun X => by
    obtain ⟨c, hc⟩ := X.2
    exact ⟨c, hc.mono fun i h => ((x.salt i).len_t (X.1 i)).le.trans h⟩

/-- The active stock restricted to spool wires. -/
@[instance_reducible] def Ws : Stock x.Spool (store S U) := x.W.pull x.t

theorem rank (X : x.Spool) : x.Ws.rank X = Bench.Thread.wt X := by
  change x.W.rank (x.t X) = _
  rw [← x.W.len_eq]
  apply tendsto_nhds_unique (U.ranked_transfers _ (x.Ws.F X))
  exact (Bench.Thread.tendsto X).congr fun i =>
    ((x.salt i).Ws.len_eq (X.1 i)).symm

instance : x.Ws.Sound :=
  x.W.sound_pull x.t fun r hr => by
    obtain ⟨X, hX⟩ := Bench.Thread.width U x.B r hr
    exact ⟨X, (x.rank X).trans hX⟩

theorem t_map {X Y : x.Spool} (f : Mor X Y) :
    x.t.map f = x.plan.map (x.t X) (x.t Y) (fun i => (x.salt i).t.map ((x.fiber i).map f)) :=
  rfl

theorem t_mul (X Y : x.Spool) :
    x.t.mul X Y =
      x.plan.iso (x.t X ⊗ₒ x.t Y) (x.t (X ⊗ₒ Y)) (fun i =>
        (x.salt i).t.mul (X.1 i) (Y.1 i)) := rfl

theorem t_unit :
    x.t.unit =
      x.plan.iso (tUnit x.H) (x.t (tUnit _)) (fun i => (x.salt i).t.unit) := rfl

/-- Cast a family of annual active arrows in the era. -/
def cast (X Y : x.Spool) (f : Bench.Thread.Arr X Y) : x.Ws.arr X Y :=
  x.deck.map (x.Ws.F X) (x.Ws.F Y) f

variable (X Y Z : x.Spool)

theorem cast_surj : Function.Surjective (x.cast X Y) :=
  x.step.map_surjective (x.Ws.F X) (x.Ws.F Y)

theorem cast_seq (f : Bench.Thread.Arr X Y) (g : Bench.Thread.Arr Y Z) :
    x.cast X Z (fun i => f i ≫ₐ g i) = x.cast X Y f ≫ₐ x.cast Y Z g :=
  x.deck.map_seq (x.Ws.F X) (x.Ws.F Y) (x.Ws.F Z) f g

theorem cast_wire (f : Mor X Y) :
    x.cast X Y (Bench.Thread.wire f) = x.Ws.F.map f :=
  (x.step.map (x.t X) (x.t Y) (fun i => (x.salt i).t.map ((x.fiber i).map f))).symm

theorem cast_move (m : I → S.Move) (f : Bench.Thread.Arr X Y) :
    x.cast X Y (fun i => (x.B i).s.move (m i) (f i)) =
      x.Ws.stored.move (U.cls m) (x.cast X Y f) := by
  refine Eq.trans ?_ (x.W.pull_move x.t (x.cast X Y f) (U.cls m)).symm
  refine Eq.trans (x.deck.map_congr _ _ ?_) (x.step.move_map m (x.t X) (x.t Y) f).symm
  exact fun i => (x.salt i).W.pull_move (x.salt i).t _ (m i)

theorem cast_wr (f : Bench.Thread.Arr X Y) :
    x.cast (X ⊗ₒ Z) (Y ⊗ₒ Z) (fun i => (x.B i).A.wr (f i) (Z.1 i)) =
      x.Ws.A.wr (x.cast X Y f) Z := by
  apply (x.W.F.iso (x.t.mul X Z)).hom_isIso.cancel_left.mp
  refine Eq.trans ?_ (x.W.pull_wr x.t (x.cast X Y f) Z)
  simp only [AF.iso_hom, t_mul, ULPlan.iso_hom, cast]
  erw [x.step.map, x.step.map, x.step.wr_map (x.t X) (x.t Y) (x.t Z) f,
    ← ULPlan.map_seq, ← ULPlan.map_seq]
  exact x.deck.map_congr _ _ fun i => ((x.salt i).W.pull_wr (x.salt i).t (f i) (Z.1 i)).symm

theorem cast_wl (f : Bench.Thread.Arr X Y) :
    x.cast (Z ⊗ₒ X) (Z ⊗ₒ Y) (fun i => (x.B i).A.wl (Z.1 i) (f i)) =
      x.Ws.A.wl Z (x.cast X Y f) := by
  apply (x.W.F.iso (x.t.mul Z X)).hom_isIso.cancel_left.mp
  refine Eq.trans ?_ (x.W.pull_wl x.t (x.cast X Y f) Z)
  simp only [AF.iso_hom, t_mul, ULPlan.iso_hom, cast]
  erw [x.step.map, x.step.map, x.step.wl_map (x.t Z) (x.t X) (x.t Y) f,
    ← ULPlan.map_seq, ← ULPlan.map_seq]
  exact x.deck.map_congr _ _ fun i => ((x.salt i).W.pull_wl (x.salt i).t (f i) (Z.1 i)).symm

end Brine

theorem supports_pull {H : Ac} [Tensor H] (W : Stock H S) (T : TFun K H)
    (r : S.Region) {X Y : K} (f : (W.pull T).arr X Y) :
    (W.pull T).stored.Supports r f ↔ W.stored.Supports r f := by
  unfold Stored.Supports
  simp_rw [W.pull_move]

namespace Brine

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
    (x : Brine K S U) (X Y : x.Spool)

theorem supports_cast (t : I → S.Region) (f : Bench.Thread.Arr X Y)
    (h : ∀ᶠ i in U.f, (x.B i).s.Supports (t i) (f i)) :
    x.Ws.stored.Supports (U.cls t) (x.cast X Y f) := by
  apply (supports_pull x.W x.t ..).mpr
  apply x.step.supports_map t (x.t X) (x.t Y) f
  exact h.mono fun i => (supports_pull (x.salt i).W (x.salt i).t ..).mp

theorem lift_supports (t : I → S.Region) (ht : (store S U).Bank (U.cls t))
    (f : x.Ws.arr X Y) (hf : x.Ws.stored.Supports (U.cls t) f) :
    ∃ g : Bench.Thread.Arr X Y,
      (∀ i, (x.B i).s.Supports (t i) (g i)) ∧ x.cast X Y g = f := by
  obtain ⟨g, hg, e⟩ := x.step.lift t ht (x.t X) (x.t Y) f ((supports_pull x.W x.t _ f).mp hf)
  exact ⟨g, fun i => (supports_pull (x.salt i).W (x.salt i).t ..).mpr (hg i), e⟩

end Brine
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

