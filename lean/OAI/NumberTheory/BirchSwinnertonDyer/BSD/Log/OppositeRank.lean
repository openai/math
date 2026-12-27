module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Opposite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Sensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Opposite

/-!
# Opposite rank and sensors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log

open _root_.CategoryTheory CategoryTheory

variable {R S A : Type*} [Ring R] [Ring S]
variable {D : Type*} {C : D → Type*} [∀ i, Category* (C i)] [∀ i, Abelian (C i)]

namespace Anti

variable (a : Anti R S)

@[instance_reducible] def rank (r : Rank R) : Rank S where
  mat x := r.mat (a.symm.tr x)
  nonneg x := r.nonneg _
  eq_zero_iff x := by rw [r.eq_zero_iff, ← a.symm.tr_zero, a.symm.tr_injective.eq_iff]
  add_le x y := by rw [tr_add]; exact r.add_le _ _
  mul_le_left x y := by rw [tr_mul]; exact r.mul_le_right _ _
  mul_le_right x y := by rw [tr_mul]; exact r.mul_le_left _ _
  normalized := by rw [tr_one]; exact r.normalized


lemma rank_scalar (r : Rank R) (x : S) :
    (a.rank r).scalar x = r.scalar (a.symm.e x) := rfl

lemma rank_e (r : Rank R) (x : R) :
    (a.rank r).scalar (a.e x) = r.scalar x := by rw [rank_scalar, a.cancel]

lemma rank_raw (r : Rank R) {X Y : Raw S} (f : X ⟶ Y) :
    (a.rank r).raw f = r.raw (a.symm.raw.map f.op) := rfl

lemma rank_raw_map (r : Rank R) {X Y : Raw R} (f : X ⟶ Y) :
    (a.rank r).raw (a.raw.map f.op) = r.raw f :=
  congrArg r.mat (a.tr_tr f.matrix)

lemma closed {r : Rank R} {U V} (h : a.Maps U V) (hc : r.Closed U) : (a.rank r).Closed V := by
  intro x s hs hd
  refine (h.symm _).mp (hc (fun j => a.symm.e (s j)) (fun j => (h.symm _).mpr (hs j)) ?_)
  simpa only [rank_scalar, map_sub] using hd

@[instance_reducible] def sensors (F : SensorSystem R C) :
    SensorSystem S (fun i => (C i)ᵒᵖ) where
  len i := (F.len i).opp
  eval i := a.symm.raw.rightOp ⋙ (F.eval i).op

lemma measures {F : SensorSystem R C} {r : Rank R} (hm : F.Measures r) :
    (a.sensors F).Measures (a.rank r) := by
  intro X Y f
  rw [rank_raw, ← hm]
  exact iSup_congr fun i => (F.len i).rk_op _

end Anti


namespace LogPair
variable {L : Plot R} {M : Support A R} {K : Plot S} {N : Support A S}
variable (d : LogPair L M K N)

lemma complete {r : Rank R} (hc : Complete L r) : Complete K (d.anti.rank r) := by
  intro I b x hx hstep
  simp only [Anti.rank_scalar, map_sub] at hstep
  obtain ⟨y,hy,he⟩ := hc ((d.symm.tame_iff _ _).mpr hx) hstep
  refine ⟨_, (d.tame_iff b y).mpr hy, ?_⟩
  simpa only [Anti.rank_scalar, map_sub, d.anti.cancel]

end LogPair

abbrev Rank.op (r : Rank R) : Rank Rᵐᵒᵖ := (Anti.op R).rank r

lemma Complete.op {L : Plot R} {r : Rank R} (h : Complete L r) : Complete L.op r.op := by
  intro I b x hx hs
  obtain ⟨y,hy,he⟩ := h (x := fun i => (x i).unop) hx hs
  exact ⟨fun i => MulOpposite.op (y i),hy,he⟩

lemma Rank.Closed.op {r : Rank R} {U : Subring R} (h : r.Closed U) :
    r.op.Closed U.op :=
  (Anti.op R).closed (fun _ => Iff.rfl) h

abbrev SensorSystem.op (F : SensorSystem R C) : SensorSystem Rᵐᵒᵖ (fun i => (C i)ᵒᵖ) :=
  (Anti.op R).sensors F

lemma SensorSystem.Measures.op {F : SensorSystem R C} {r : Rank R} (h : F.Measures r) :
    F.op.Measures r.op := (Anti.op R).measures h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log
