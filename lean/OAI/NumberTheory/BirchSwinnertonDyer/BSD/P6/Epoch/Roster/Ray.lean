module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Roster.Badge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase.Ready
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Pace

/-!
# Ray geometry

A spoke of a roster gives a short-seam crossing.
Bookkeep the single-edge tray vs full slot; fees.
The time argument of phase in this crossing is physical; add the lag
(log-length difference) to obtain *nominal* time.
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 BSD.Bound Log

variable {I J K : Type}


namespace P6.Epoch
open P3.Stars Cable

variable {e : Epoch} {s : Finset ℝ} {hs : e.Zone s}
variable {b : Bgt I} {c : Bgt J} {r : J → I}
variable {k : I → Docking}
namespace Roster
variable {X Y : e.Roster hs b k} {p : Spend b}
variable {d t d' t' : Rise b.u}

open Time Phase
variable {x : ℝ}


variable (X)

@[instance_reducible]
def ray (hx : x ∈ X.leaves) : Crossing (hs.wx b.u) where
  x := X.lx x hx
  y := X.rx
  ne eq := X.ne_root hx (congrArg Subtype.val eq)
  p := ⟨_,(X.spur_ctrl hx).seam⟩
  nonneg _ := Spoke.seam_nonneg _
  short := (X.spur_ctrl hx).short


lemma ray_cut (hx : x ∈ X.leaves) :
    (X.ray hx).cut = X.edge (X.lx x hx) := by
  refine Subtype.ext (congrArg (LegTwist.pair (X.lx x hx) X.rx) ?_)
  exact Ctrl.ext (funext fun i => (X.lay.seam_apply (X.lx_pose x hx) i).symm)

lemma ray_pull (hx : x ∈ X.leaves) (h : b.Change c r) :
    (X.ray hx).step (hs.step r h.param) = (X.pull h).ray hx := rfl

lemma ray_mem (hx : x ∈ X.leaves) : (X.ray hx).cut ∈ X.ps :=
  X.mem_ps.mpr ⟨x,hx,(X.ray_cut hx).symm⟩

lemma ray_forced (hx : x ∈ X.leaves) : Forced (X.ray hx) X.w X.ps :=
  QSlot.killed_of_subset _ (by simpa using X.ray_mem hx)


lemma ray_match (hx : x ∈ X.leaves) (h : b.Change c r) :
    (hs.step r h.param).MatchTray ((X.ray hx).tray X.w)
      (((X.pull h).ray hx).tray (X.pull h).w) :=
  (X.ray hx).match_tray _ (X.matchTray h).w


lemma free : Free (hs.wx b.u) X.ps := by
  classical
  rw [ps_eq]
  obtain ⟨ne,nd⟩ := List.nodup_cons.mp X.pose.nodup
  refine ⟨X.pose.nodes, fun j => if j = X.pose.root then 0 else 1,
    nd, List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr (fun j hj => ?_))⟩
  have hj' : j ≠ X.pose.root := fun eq => ne (eq ▸ hj)
  refine .edge X.pose.root (by simp [-pose_root,hj']) ?_
  have hm := (X.mem_pose j).mp hj
  rw [show X.edge j = _ from (X.ray_cut hm).symm]
  exact .seam _ (X.ray hm).short


/-- Add to physical time to obtain nominal. -/
def lag (x : ℝ) (i : I) : ℝ :=
  (k i).logLen x - (k i).logLen X.root

lemma lag_lin (hx : x ∈ X.leaves) : Lin b.u (X.lag x) :=
  (X.good.layout _ (X.lx x hx).property).sub (X.good.layout _ X.root_fits)

lemma spur_valid (x i) : (X.spur x i).Valid := Docking.spoke_valid ..


lemma ray_apply (hx : x ∈ X.leaves) (i z) :
    (X.ray hx).p i z = X.spur x i z.g z.t :=
  (X.spur_valid x i).apply z


lemma ray_times (hx : x ∈ X.leaves) (i u) :
    u ∈ ((X.ray hx).p i).times ↔ 0 < (X.a i).wind x () (u + X.lag x i) := by
  have aux : u ∈ ((X.ray hx).p i).times ↔ u ∈ (X.spur x i).times := by
    change (∃ g, 0 < _ ) ↔ _
    simp only [ray_apply]
    rfl
  unfold lag
  rw [aux,← X.vertex i]
  exact Docking.mem_times _


abbrev thick (x : ℝ) (i : I) := (X.spur x i).height

lemma thick_eq (x i) : X.thick x i = X.scale i * X.height x i := X.spur_height x i

lemma height_nonneg (x i) : 0 ≤ X.height x i := (Docking.spoke_valid ..).height_nonneg

lemma arc (hx : x ∈ X.leaves) (i) :
    ∃ z : ℝ, ∀ u, 0 < (X.a i).wind x () u → z ≤ u ∧ u < z + 1/2 := by
  obtain ⟨z,w,hzw,mem⟩ := (X.A i).property.2 x ((X.leaf_iff i x).mpr hx)
  unfold horizon at hzw
  exact ⟨z,fun u hu => ⟨(mem () u hu).1,(mem () u hu).2.trans_lt (by linarith)⟩⟩


lemma ray_thin (hx : x ∈ X.leaves) : Thin (X.ray hx) (X.thick x) := by
  intro i
  refine ⟨fun z => ?_,(X.spur_valid x i).height_nonneg,?_⟩
  · rw [ray_apply]
    exact (X.spur_valid x i).le_height ..
  · obtain ⟨z,h⟩ := X.arc hx i
    refine ⟨z-X.lag x i,z-X.lag x i + 1/2,by linarith,by linarith,?_⟩
    intro u hu
    obtain ⟨h₁,h₂⟩ := h _ ((X.ray_times hx i u).mp hu)
    exact ⟨by linarith,by linarith⟩


/-- Barrier at or below every positive time of the nominal wind. -/
def Barrier (x a : ℝ) : Prop :=
  ∀ i u, 0 < (X.a i).wind x () u → a ≤ u

/-- Physical origin for nominal a. -/
def origin (x a : ℝ) (i : I) : ℝ := a - X.lag x i

lemma range (hx : x ∈ X.leaves) {a : ℝ}
    (h : ∀ i u, 0 < (X.a i).wind x () u → u ∈ Set.Ico a (a+1)) :
    Phase.Range (X.ray hx) (X.origin x a) := by
  intro i u hu
  obtain ⟨h₁,h₂⟩ := h i _ ((X.ray_times hx i u).mp hu)
  unfold origin
  exact ⟨by linarith,by linarith⟩



/-- Physical shift in an exponential from nominal a. -/
abbrev offsetTime (x a : ℝ) := -X.origin x a

lemma offsetTime_zero (x) : X.offsetTime x 0 = X.lag x := by
  ext; simp [offsetTime,origin]


variable {X} {a : ℝ}

lemma Barrier.pull (hx : X.Barrier x a) (h : b.Change c r) :
    (X.pull h).Barrier x a := fun _ => hx _

lemma Barrier.mono (hx : X.Barrier x a) {a'} (le : a' ≤ a) : X.Barrier x a' :=
  fun i u hu => le.trans (hx i u hu)


variable (X p)

lemma suitable_exp (hx : x ∈ X.leaves) (ha : p.bi = false → X.Barrier x a) :
    Suitable p.rail (X.ray hx) (.exp (X.offsetTime x a)) := by
  obtain ⟨C,hC,bill⟩ := X.good.charge
  let D := C+|a|
  have hD : 0 < D := by unfold D; positivity
  have aux (i) : ∃ z : ℝ,
      |z-a| ≤ D*b.roof i ∧ (p.bi = false → a ≤ z) ∧
      ∀ u, 0 < (X.a i).wind x () u → z ≤ u ∧ u < z + 1 := by
    obtain ⟨v,hv⟩ := X.arc hx i
    let e := D*b.roof i
    have he : 0 < e := mul_pos hD (b.roof_pos i)
    let w := if p.bi then a-e else a
    have lo : a-e ≤ w := by unfold w; split <;> linarith
    have hi : w ≤ a+e := by unfold w; split <;> linarith

    refine ⟨max w (min v (a+e)),abs_le.mpr ⟨by linarith [le_max_left w (min v (a+e))],?_⟩,
      fun k => by simp [w,k],?_⟩
    · exact sub_le_iff_le_add'.mpr (max_le hi (min_le_right ..))
    intro u hu
    have hr := (bill i x ((X.leaf_iff i x).mpr hx)).time _ hu
    have wr : |u-a| ≤ e :=
      (abs_sub _ _).trans ((add_le_add hr (le_mul_of_one_le_right
        (abs_nonneg a) (b.one_le_roof i))).trans (add_mul ..).ge)
    obtain ⟨k,t⟩ := hv u hu
    rw [min_eq_left (k.trans (by linarith [(abs_le.mp wr).2]))]
    refine ⟨max_le ?_ k, by linarith [le_max_right w v]⟩
    cases g : p.bi
    · simpa [w,g] using ha g i u hu
    · simp [w,g]; linarith [(abs_le.mp wr).1]
  choose z low bar spans using aux
  let o i := z i-X.lag x i
  have eq : o + X.offsetTime x a = fun i => z i - a := by
    ext; simp only [o,offsetTime,origin,Pi.add_apply,Pi.neg_apply]; ring
  refine ⟨((Lin.const _ a).sub (X.lag_lin hx)).neg,o,?_,?_⟩
  · intro i u hu
    obtain ⟨k,t⟩ := spans i _ ((X.ray_times hx i u).mp hu)
    unfold o
    exact ⟨by linarith,by linarith⟩
  · rw [eq]
    exact ⟨⟨D,hD,low⟩,fun k i => sub_nonneg.mpr (bar i k)⟩


lemma barrier_of (hx : x ∈ X.leaves)
    (h : Suitable p.rail (X.ray hx) (.exp (X.offsetTime x a)))
    (v : p.bi = false) :
    X.Barrier x a := by
  obtain ⟨_,o,span,k⟩ := h
  intro i u hu
  have ho : 0 ≤ o i + -(a - X.lag x i) := k.pos v i
  have hu' := (span i ((X.ray_times hx i (u-X.lag x i)).mpr (by rwa [sub_add_cancel]))).1
  linarith


lemma lag_zero (hx : ∀ i, (k i).logLen x = (k i).logLen X.root) :
    X.lag x = 0 :=
  funext fun i => sub_eq_zero.mpr (hx i)

lemma lag_plate (P : I → Motion.Place) (h : ∀ i, k i = Docking.plate (P i)) (x) :
    X.lag x = 0 :=
  X.lag_zero (by intro i; rw [h]; rfl)

end Roster
end P6.Epoch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
