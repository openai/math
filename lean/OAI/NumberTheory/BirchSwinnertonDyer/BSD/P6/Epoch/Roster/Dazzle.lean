module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Cross


@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 BSD.Bound Log

variable {I J K : Type}


namespace P6.Epoch
open P3.Stars Cable

variable {e : Epoch} {s : Finset ℝ} {hs : e.Zone s}
namespace Roster
open Time P6.Phase

variable {k : Unit → Docking} {X Y : e.Roster hs .spark k} {x : ℝ}
variable {z z' : (hs.wx Trial.b.u).T} {w : (hs.wx Trial.b.u).Depth}

open Depth

variable {a : ℝ}

structure Dial (X : e.Roster hs .spark k) (x a : ℝ) : Prop where
  leaf : x ∈ X.leaves
  spans t : 0 < (X.a ()).wind x () t → a ≤ t ∧ t < a+1

abbrev saw (X : e.Roster hs .spark k) (x a : ℝ) (j : ℕ) : Flavor Unit :=
  .saw (X.origin x a) (fun _ => j)


namespace Dial
variable (h : X.Dial x a)

lemma barrier (h : X.Dial x a) : X.Barrier x a := fun _ _ ht => (h.spans _ ht).1

lemma slope : P6.Phase.Range (X.ray h.leaf) (X.origin x a) :=
  X.range _ (fun _ => h.spans)


/-- Joint budget. -/
abbrev purse : Bgt ℕ where
  u := Trial.b.u
  rate j := j + (1:ℝ)
  one_le_rate _ := le_add_of_nonneg_left (Nat.cast_nonneg _)
  roof _ := 1
  one_le_roof _ := le_rfl
  rate_bound := Trial.low.bound.add (ExpLin.const _ _)
  roof_bound := Lin.const _ _

lemma change : Bgt.spark.Change purse (fun _ => ()) := Bgt.change_basic _ (Lin.const _ _)

lemma bulk :
    (X.pull change).Affordable h.leaf (.saw ((X.pull change).origin x a) id) where
  bulk := by
    let H := X.height x ()
    have hH : 0 ≤ H := X.height_nonneg ..
    exact ⟨H+1, by positivity, fun j => mul_le_mul
      (show H ≤ H+1 by linarith) (show (j:ℝ) ≤ j+1 by linarith)
      (Nat.cast_nonneg _) (by positivity)⟩
  suitable r _ _ :=
    ⟨(Trial.low.bound.comp _).mono r.param,fun _ => h.slope ()⟩

lemma cost (j : ℕ) : X.Affordable h.leaf (X.saw x a j) :=
  h.bulk.pull (purse.change_point j)

include h in
lemma crew :
    ∃ Q : ℕ → (X.y ⟶ X.y), Mirror.Cheap Q ∧ ∀ j, X.Reprise h.leaf (X.saw x a j) (Q j) := by
  obtain ⟨f,_,hf⟩ := h.bulk.reprise_exists
  exact ⟨fun j => (PCat.point _ j).map f,
    Mirror.cheap_of_reindex (Poly.refl _) (change.can e s) f rfl,
    fun j => hf.pull (purse.change_point j)⟩


def spin (j : ℕ) : X.y ⟶ X.y := h.crew.choose j

lemma cheap : Mirror.Cheap h.spin := h.crew.choose_spec.1

lemma reprise (j : ℕ) : X.Reprise h.leaf (X.saw x a j) (h.spin j) :=
  h.crew.choose_spec.2 j


lemma natural (M : X.Move Y) (eq : X.root = Y.root) (h' : Y.Dial x a) (j) :
    h.spin j ≫ M.raw = M.raw ≫ h'.spin j := by
  have e : X.saw x a j = Y.saw x a j := by unfold saw origin lag; rw [eq]
  exact Reprise.natural M eq (h.cost j) (e.symm ▸ h'.cost j) (h.reprise j) (e.symm ▸ h'.reprise j)


lemma floor (j) : (h.spin j).floor = X.y.e := by
  obtain ⟨_,u⟩ := (h.cost j).price
  refine ((h.reprise j).models u).floor ((Models.id X).relaxTo u.charge_nonneg) ?_

  exact u.saw_head _ _



lemma initial : X.sun x = h.spin 0 ≫ X.y.time a := by
  obtain ⟨f,_,hf⟩ := (h.barrier.affordable h.leaf).reprise_exists
  have eq : h.spin 0 = f := by
    obtain ⟨_,u,v⟩ := ((h.cost 0).often.and (h.barrier.affordable h.leaf).often).exists
    apply ((h.reprise 0).models u).uniq (hf.models v)
    unfold note Ready.on
    erw [u.saw_zero v]
  rw [eq]
  exact (sun_reprise h.leaf).unique (solar_cost h.leaf) (hf.solar h.barrier)


lemma double (j) (β : Bool)
    (digit : ∀ t, 0 < (X.a ()).wind x () t → (ClockFace.unit a).digit j t = β) :
    h.spin j ≫ h.spin j = h.spin (j+1) ≫ X.y.time β.toNat := by
  obtain ⟨w,u,v⟩ := ((h.cost j).often.and (h.cost (j+1)).often).exists
  have U := (h.reprise j).models u
  have V := (h.reprise (j+1)).models v
  refine (U.comp U).uniq ((V.time _).relax
    (le_add_of_nonneg_right u.charge_nonneg) (arch_add X.trial w w).ge) ?_
  refine u.saw_double v β (fun n t ht => ?_) _ _
  change (ClockFace.unit (a - X.trial.lag x n)).digit j t = _
  rw [← digit _ ((X.trial.ray_times h.leaf n t).mp ht)]
  simp only [ClockFace.digit,ClockFace.unit_lo,sub_sub_eq_add_sub]
  rfl


lemma localRule (M : X.Move Y) (eq : X.root = Y.root) (h' : Y.Dial x a)
    (j) (β : Bool)
    (digit : ∀ t, 0 < (Y.a ()).wind x () t → (ClockFace.unit a).digit j t = β) :
    h.spin j ≫ h.spin j ≫ M.raw = h.spin (j+1) ≫ X.y.time β.toNat ≫ M.raw := by
  rw [h.natural M eq h',← Category.assoc,h.natural M eq h',Category.assoc,
    h'.double j β digit,PCat.time_natural,
    ← Category.assoc,← Category.assoc,← h.natural M eq h']



end Dial

variable (e hs) (l : Docking) (q : ℝ) (A : Short s)


lemma start_dial (hx : A.val.Leaf x) :
    (single e hs l q A).Dial x (Mirror.start A x) := by
  have h := (single_leaf (e := e) (hs := hs) l q A).mpr hx
  obtain ⟨z,hz⟩ := (single e hs l q A).arc h ()
  refine ⟨h,fun t ht => ?_⟩
  let S := {u | 0 < A.val.wind x () u}
  have lo : z ∈ lowerBounds S := fun u hu => (hz u hu).1
  exact ⟨csInf_le (s := S) ⟨_,lo⟩ ht, (hz t ht).2.trans_le
    (add_le_add (le_csInf (s := S) ⟨_,ht⟩ lo) (by norm_num))⟩


abbrev shrinkMove (B : Short s) (z : Slice.Test.Shrink A B) :
    (single e hs l q A).Move (single e hs l q B) :=
  .same z.center (fun _ => z.le) le_rfl


lemma phase_spins (hx : A.val.Leaf x) :
    Mirror.Tracks (e.y hs l q) A x
      (fun B z => (shrinkMove e hs l q A B z).raw)
      (e.phase hs l q A x) := by
  have h := start_dial e hs l q A hx
  refine ⟨h.spin,h.cheap,h.initial,h.floor,?_⟩
  intro j B z β digit
  have h' : (single e hs l q B).Dial x (Mirror.start A x) :=
    ⟨(single_leaf l q B).mpr (z.leaf hx),fun t ht => h.spans t (ht.trans_le (z.wind hx t))⟩
  exact h.localRule (shrinkMove e hs l q A B z) z.center h' j β
    (fun t ht => digit t (subset_tsupport _ ht.ne'))

lemma tracks (hx : A.val.Leaf x) (f : ∀ B : Short s, A ≤ B → (e.y hs l q A ⟶ e.y hs l q B))
    (hf : ∀ B (z : Slice.Test.Shrink A B),
      f B z.le = e.pointRaw hs l (.same z.le z.center le_rfl)) :
    Mirror.Tracks (e.y hs l q) A x (fun B z => f B z.le) (e.phase hs l q A x) := by
  rw [show (fun B (z : Slice.Test.Shrink A B) => f B z.le) = _
    from funext fun B => funext (hf B)]
  exact phase_spins e hs l q A hx

end Roster
end P6.Epoch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
