module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Mound
import OAI.NumberTheory.Langlands.BlochKato.SR.Screen.Leased.StillRig
import OAI.NumberTheory.Langlands.BlochKato.SR.Realign
import OAI.NumberTheory.Langlands.UltraRealization.UltraTheory
import OAI.NumberTheory.Langlands.UltraLimit.UltraComplete
import OAI.NumberTheory.Langlands.UltraCAT0

/-!
# Building a mound
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab _root_.Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

namespace Root.Mk
variable {A : Venue T} (r : Root A) (a : T.R)

abbrev X := UltraLimit T.U.ultra (fun _ => 1) (fun i => r.seat i a)

def R : UltraRealization T.U (X r a) (fun i => T.W i a) :=
  UltraRealization.canonical _ _ _ (fun _ => one_pos)

theorem tracks : Tracks T.U (R r a).rep :=
  fun x y => ((R r a).tendsto_dist x y).congr (fun _ => one_mul _)

theorem full : (R r a).Full :=
  UltraRealization.canonical_full _

theorem seat : (R r a).Realizes (fun i => r.seat i a) 0 :=
  (UltraRealization.canonical_realizes _).mpr UltraLimit.represents_zero

def bare :=
  (R r a).ultraPair 0 (fun i => T.frame i a) (r.level false) (r.level true)

theorem controls (o : Bool) :
    (R r a).Controls (fun i => (T.frame i a).side o) (r.level o) (fun i => r.seat i a) := by
  refine ⟨A.headroom,1,-1,?_⟩
  obtain ⟨m,t⟩ := r.seat_face o a
  filter_upwards [m,t.eventually_const_le (by norm_num : (-1 : ℝ) < 0),
    r.good.toRunning.dust_small.eventually_le_const zero_lt_one] with i hi ti di
  simp only [UltraRealization.value,show (R r a).scale i = 1 from rfl,one_pow,one_mul]
  exact ⟨hi,ti,fun x hx => (r.heart_face o hx).2.trans (add_le_add le_rfl di)⟩

theorem recovers :
    (R r a).RecoversPair (bare r a) (fun i => T.frame i a)
      (r.level false) (r.level true) := by
  let := r.good.rich
  refine UltraRealization.TamePair.recovers ?_ ?_ (full r a)
  · exact ⟨_,seat ..,controls r a false,controls r a true⟩
  · exact ⟨0,Eventually.of_forall fun i =>
      ⟨0,DegreePair.reserve_zero.mp (r.booked.leased.keep_reserve ..),(mul_zero _).le⟩⟩

variable {a} {b c : T.R}

/-- Limit of a contraction. -/
def move (f : ∀ i, T.W i a → T.W i b) (x : X r a) : X r b :=
  Classical.epsilon ((R r b).Realizes (fun i => f i ((R r a).rep x i)))

lemma moves (f : ∀ i, T.W i a → T.W i b)
    (lip : ∀ i x y, dist (f i x) (f i y) ≤ dist x y)
    (small : ∃ C, ∀ᶠ i in T.U.f, dist (f i (r.seat i a)) (r.seat i b) ≤ C)
    {x u} (hx : (R r a).Realizes u x) :
    (R r b).Realizes (fun i => f i (u i)) (move r f x) := by
  have h : (R r b).Realizes (fun i => f i ((R r a).rep x i)) (move r f x) := by
    apply Classical.epsilon_spec
    obtain ⟨C,hC⟩ := small
    have d := (tracks r a).distances ((R r a).realizes_rep x) (seat r a)
    obtain ⟨D,hD⟩ := exists_gt (dist x 0)
    refine ⟨_, (UltraRealization.canonical_realizes _).mpr
      (UltraLimit.represents_mk _ ⟨D + C,?_⟩)⟩
    filter_upwards [hC,d.eventually_le_const hD] with i hi hi'
    rw [show ((1:NNReal):ℝ) = 1 by rfl, one_mul]
    exact (dist_triangle ..).trans (add_le_add ((lip ..).trans hi') hi)
  apply h.iff.mpr
  simp only [show ∀ i, (R r b).scale i = 1 from fun _ => rfl,one_mul]
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => lip ..) (((tracks r a).realizes ..).mp hx)

def sound (o : Bool) (x : X r a) :=
  limUnder T.U.f fun i =>
    A.bass o i ((R r a).rep x i) - A.bass o i ((R r a).rep 0 i)

def arena : Arena T where
  toVenue := A
  g := {
    X := X r
    o := fun _ => 0
    d := fun a => bump (bare r a) (sound r)
    ins := fun j x P => move r (fun i y => T.ins i j y P) x
    drop := fun j => move r (fun i => T.cut i j)
    n := (n:ℝ)^2
  }
  bare := bare r
  warm _ x t := move r (fun _ y => warm y t) x
  rep i _ x := (R r _).rep x i

lemma sees {x : X r a} {u} : (arena r).Sees x u ↔ (R r a).Realizes u x :=
  ((tracks r a).realizes ..).symm

theorem mound : (arena r).Mound r where
  good := r.good
  tracks a := tracks r a
  full a := full r a
  recovers a := ⟨_,_,recovers r a⟩
  music _ := rfl
  recovery a := recovers r a
  slots := rfl
  seat a := (sees r).mpr (seat r a)
  ins {a b c} j P _ _ hx := by
    apply (sees r).mpr
    refine moves r _ (fun _ _ _ => (T.ins_dist_fixed ..).le) ?_ ((sees r).mp hx)
    have d := (r.good.toRunning.chart_dist b P 1).pow 2
    obtain ⟨C,hC⟩ := exists_gt ((Real.sqrt (speed n) * dist P 1)^2)
    refine ⟨Real.sqrt C, ?_⟩
    filter_upwards [d.eventually_le_const hC] with i hi
    apply Real.le_sqrt_of_sq_le
    rw [← r.seat_ins j,T.ins_dist,dist_self]
    simpa using hi
  drop j _ _ hx := by
    apply (sees r).mpr
    refine moves r _ (fun _ => T.cut_dist _ j) ?_ ((sees r).mp hx)
    exact ⟨0,Eventually.of_forall fun i => by rw [r.seat_cut,dist_self]⟩
  warm t _ _ hx := by
    apply (sees r).mpr
    refine moves r _ (fun _ _ _ => (dist_warm ..).le) ?_ ((sees r).mp hx)
    exact ⟨_,Eventually.of_forall fun i =>
      Real.le_sqrt_of_sq_le (r.good.toRunning.warm_reg ..).le⟩

end Root.Mk

public theorem Root.mound {V : Venue T} (r : Root V) :
    ∃ A : Arena T, A.toVenue = V ∧ ∃ r', A.Mound r' :=
  ⟨Mk.arena r,rfl,r,Root.Mk.mound r⟩

end OAI.NumberTheory.Langlands.BlochKato.SR
