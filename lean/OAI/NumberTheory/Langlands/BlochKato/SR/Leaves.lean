module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Cellar
public import OAI.NumberTheory.Langlands.BlochKato.SR.Fasten
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Insertion and deletion at words
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab _root_.Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}
  {b c u v t : T.R} {A : Venue T}

namespace Screen
variable (T) (i : T.I)

abbrev cut (j : Join a b c) (x : T.W i c) := (T.insert i j).trim x

lemma ins_cut (j : Join a b c) (x P) :
    T.cut i j (T.ins i j x P) = x :=
  Tack.trim_merge ..

lemma ins_dist (j : Join a b c) (x y P Q) :
    dist (T.ins i j x P) (T.ins i j y Q)^2 =
      dist x y ^ 2 + dist (T.chart i b P) (T.chart i b Q)^2 :=
  (T.insert i j).dist_merge_sq x (T.chart i b P) y (T.chart i b Q)

lemma ins_dist_fixed (j : Join a b c) (x y P) :
    dist (T.ins i j x P) (T.ins i j y P) = dist x y :=
  (T.insert i j).dist_merge_left (T.chart i b P) x y

lemma cut_dist (j : Join a b c) (x y) :
    dist (T.cut i j x) (T.cut i j y) ≤ dist x y :=
  Tack.dist_trim_le ..

lemma ins_assoc {j : Join a b u} {k : Join u c t}
    {g : Join b c v} {h : Join a v t} (e : j.Assoc k g h) (x P Q) :
    T.ins i k (T.ins i j x P) Q = T.ins i h x (g.block P Q) := by
  rw [T.ins_eq,T.ins_eq,T.ins_eq, Join.block, ← T.clip_merge]
  exact ((fork_assoc _ e).tack _).merge ..

lemma cut_square (p : T.Running) {j : Join a b u} {k : Join u c t}
    {l : Join a c v} {g : Join v b t} (e : j.Square k l g) (x Q) :
    T.cut i g (T.ins i k x Q) = T.ins i l (T.cut i j x) Q := by
  have := p.split i
  exact ((fork_square _ e).tack _).trim ..

theorem insert_quiet (j : Join a b c) :
    QuietOn (T.insert i j) (T.house i false a) (T.house i false c) := by
  intro o p
  have := ((T.clip i j).tack_assoc (T.Y i).lab).merge (T.rig i o p) 0 0
  simpa only [Tack.merge_zero,Tack.merge_prod] using! this.symm

end Screen


variable (j : Join a b c) (i : T.I)

theorem Venue.insert_silent (A : Venue T) (o) :
    Silent (X := T.reg i a) (Y := T.panel i b) (Z := T.reg i c)
      (T.insert i j) (A.honey i a o) (A.honey i c o) :=
  fun _ _ => rfl

namespace Root
variable (r : Root A)

lemma seat_ins : T.ins i j (r.seat i a) 1 = r.seat i c := by
  have h := ((T.clip i j).tack_assoc (T.Y i).lab).merge (r.y i)
    (T.chart i a 1) (T.chart i b 1)
  rw [Tack.merge_prod,Tack.merge_prod] at h
  have e := T.clip_diag i j (fun _ => 0)
  change (T.clip i j).merge
    (T.chart i a (ballQ 0)) (T.chart i b (ballQ 0)) = T.chart i c (ballQ 0) at e
  simp only [ballQ_zero] at e; rwa [e] at h

lemma seat_cut : T.cut i j (r.seat i c) = r.seat i a := by
  rw [← r.seat_ins j i,T.ins_cut]

lemma note_ins (o P) {x} (hx : x ∈ ((T.frame i a).side o).dom)
    (hy : T.chart i b P ∈ ((T.cold i _).side o).dom) :
    T.ins i j x P ∈ ((T.frame i c).side o).dom ∧
      r.note o i (T.ins i j x P) =
        r.note o i x + (T.cold i _).side o (T.chart i b P) := by
  obtain ⟨m,e⟩ := r.good.toRunning.quiet_insert o (T.insert_quiet i j) hx hy
  refine ⟨m, ?_⟩
  unfold note Venue.hum
  rw [T.ins_eq]
  simp_rw [r.good.silent_gauge o (A.insert_silent j i o)]
  linear_combination e

lemma note_cut (p : T.Primed i) (o) {x} (hx : x ∈ ((T.frame i c).side o).dom) :
    T.cut i j x ∈ ((T.frame i a).side o).dom ∧
      r.note o i x ≤ r.note o i (T.cut i j x) := by
  refine ⟨(r.good.toRunning.quiet_trim (X := T.reg i a) (Y := T.panel i b) (Z := T.reg i c)
    o (T.insert_quiet i j) hx).1, ?_⟩
  have e := r.good.residue_shifted o p (T.insert_quiet i j) hx
    (fun _ => (A.insert_silent j i o).residue) 0
  rw [A.shifted_zero,A.shifted_zero] at e
  exact sub_le_sub e le_rfl


lemma note_warm (o) {x} (hx : x ∈ ((T.frame i a).side o).dom)
    {t : ℝ} (ht : 0 ≤ t) :
    warm x t ∈ ((T.frame i a).side o).dom ∧
      r.note o i x + ∑ j ∈ Finset.range (A.s.K+1), stakeW A.s.C j *
        (t + (A.call o i x (radii j + t) - A.call o i x (radii j))) ≤ r.note o i (warm x t) := by
  obtain ⟨m,e⟩ := r.good.toRunning.plain_warm (T.house i false a) o hx t
  rw [Screen.house_bill] at e
  refine ⟨m, ?_⟩
  have g (j) :
      _ = t + (A.call o i x (radii j + t) - A.call o i x (radii j)) :=
    calc A.call o i (warm x t) (radii j) - A.call o i x (radii j)
      _ = _ := by unfold Venue.call; rw [r.good.gauge_warm]; ring
  simp_rw [← g,mul_sub,Finset.sum_sub_distrib]
  unfold note Venue.hum Venue.call
  linear_combination -e + t * r.booked.leased.due_nonneg o i

end Root
end OAI.NumberTheory.Langlands.BlochKato.SR
