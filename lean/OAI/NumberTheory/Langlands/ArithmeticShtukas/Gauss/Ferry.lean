module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Sail.Mark
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.AirNoise
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Heat

/-!
# Crossing the disk

A reach certificate at every duration of a dyadic trajectory, whose
approximate rays on both sides have unit speed, suffices to control
window thresholds at all widths. There is one coupon working for all
such certificates and readings. Its error is measured against each
individual coupon's own mass in that window.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
open EN Lab BT _root_.MeasureTheory

universe u v w
variable {K : LabelKit} {G : Geo K}
variable {I : Type v} {U : Ultrafilter I} {J : Type w} {V : Ultrafilter J}
variable {R : Room.{u} G} {A : Lab K} {H : Hub R U}


structure Gang (K : LabelKit) where
  seat : ℕ → Lab K
  split (n : ℕ) : Gate ((seat (n+1)).prod (seat (n+1))) (seat n)

structure Trip (G : Geo K) (g : Gang K) where
  ray : ℝ → State G (g.seat 0)
  ship : ℝ → ∀ n, State G (g.seat n)

structure Trip.Sound {g : Gang K} (t : Trip G g) (δ : ℝ) : Prop where
  sail : Sail t.ray
  dyad : ∀ s, 0 < s → ∀ n,
    push (g.split n) (t.ship s (n+1) ⊗ₑ t.ship s (n+1)) = t.ship s n
  near : ∀ s, 0 < s → dist (t.ship s 0) (t.ray s) ≤ δ*s

open _root_.Filter

variable {g : Gang K} {x : I → Trip G g} {y : J → Trip G g} {δ : ℝ}

structure Bridge.Ferry {P : Pool G U} (S : Bridge P V)
    (x : I → Trip G g) (y : J → Trip G g) (δ : ℝ) : Prop where
  left : ∀ i, (x i).Sound δ
  right : ∀ j, (y j).Sound δ
  reach : ∀ s, 0 < s → ∀ n,
    S.Reach (fun i => (x i).ship s n) (fun j => (y j).ship s n) ((δ*s)^2)

variable [AptAPI.{max v u}] [AptAPI.{max w u}] {D : Spoke H V}

abbrev convoy (U : Ultrafilter I) (x : I → Trip G g) (s : ℝ) :=
  puff U fun i => (x i).ray s

private abbrev boat (U : Ultrafilter I) (x : I → Trip G g) (s : ℝ) (n : ℕ) :=
  puff U fun i => (x i).ship s n

structure Pilot (H : Hub R U) (x : I → Trip G g) (δ : ℝ) where
  curve : ℝ → Cloud U (State G (g.seat 0))
  sail : Sail curve
  access : ∀ s, H.Has (R.print (curve s))
  near : ∀ s, 0 < s → dist (curve s) (convoy U x s) ≤ 11*δ*s

namespace Bridge.Ferry
variable (f : D.bridge.Ferry x y δ)

section
include f

private lemma zone {s} (hs : 0 < s) (n : ℕ) :
    H.Has (R.print (boat U x s n)) := (f.reach s hs n).has.zone

lemma left_sail : Sail (convoy U x) := Sail.puff U (fun i => (f.left i).sail)

lemma right_sail : Sail (convoy V y) := Sail.puff V (fun i => (f.right i).sail)

end

omit [AptAPI.{max v u}] [AptAPI.{max w u}] in
private lemma boat_near (hx : ∀ i, (x i).Sound δ) {s : ℝ} (hs : 0 < s)
    (l : Light U (fun i => (x i).ship s 0)) : dist (boat U x s 0) (convoy U x s) ≤ δ*s := by
  have l' : Light U (fun i => (x i).ray s) := l.near (δ*s) (.of_forall fun i => (dist_comm ..).trans_le ((hx i).near s hs))
  exact le_of_tendsto (l.dist l') (.of_forall fun i => (hx i).near s hs)

omit [AptAPI.{max v u}] [AptAPI.{max w u}] in
private lemma dyad (hx : ∀ i, (x i).Sound δ) {s : ℝ} (hs : 0 < s)
    (l : ∀ n, Light U (fun i => (x i).ship s n)) :
    R.Low g.split (fun n => R.print (boat U x s n)) := by
  intro n
  change R.move _ (R.pair (R.send _ _) (R.send _ _)) = R.send _ _
  rw [← R.send_pair (l _) (l _), ← R.send_move]
  · simp only [(hx _).dyad s hs]
  · exact (l _).tens (l _)

include f

lemma pilot (d : 0 < δ) (d' : 6*δ < 1) : Nonempty (Pilot H x δ) := by
  obtain ⟨r,s,a,b⟩ := H.sail f.left_sail d.le d' (fun _ hs =>
    ⟨_,f.zone hs 0,boat_near f.left hs (f.reach _ hs 0).has.light⟩)
  exact ⟨⟨r,s,a,b⟩⟩

lemma haze (d : 0 < δ) (p : Pilot H x δ) (i : R.Independent) {s : ℝ} (hs : 0 < s) :
    D.Haze (p.curve s) (convoy V y s) ((14*δ)*s) := by
  have h := f.reach s hs
  have l n := (h n).has.light
  have r n := (h n).light
  refine ⟨_,boat V y s 0,f.zone hs 0,?_,D.variance i
    (dyad f.left hs l) (dyad f.right hs r) (f.zone hs) 0⟩
  have near := (dist_triangle_right (p.curve s) (boat U x s 0) (convoy U x s)).trans
    (add_le_add (p.near s hs) (boat_near f.left hs (l _)))
  have cross : dist (D.sp (R.print (boat U x s 0))) (R.print (boat V y s 0)) ≤ δ*s :=
    (sq_le_sq₀ dist_nonneg (mul_nonneg d.le hs.le)).mp (h 0).sq
  exact (add_le_add (add_le_add near cross) (boat_near f.right hs (r _))).trans_eq (by ring)

lemma land (i : R.Independent) (d : 0 < δ) (p : Pilot H x δ)
    {k M h : ℝ} (hm : Lip k M) (hh : 0 ≤ h) :
    Langlands.gap (R.flag (convoy V y) k h) (D.sp (R.flag p.curve k h)) ≤
      (3*√(14*δ)*M)*(h*chance k) :=
  D.lost p.sail f.right_sail p.access hm (by positivity)
    (fun _ hs => by rw [Real.sq_sqrt (by positivity)]; exact f.haze d p i hs) hh

end Bridge.Ferry
omit [AptAPI.{max v u}] [AptAPI.{max w u}] in
def Hub.pass (H : Hub R U) : Spoke H U where
  sp := id
  drift _ := ⟨fun _ _ e => e, fun _ _ => rfl, fun _ _ => rfl⟩
  short _ _ := le_rfl
  static _ := rfl
  move _ _ _ := rfl
  pair _ _ := rfl

/-- Thus any landing certificate also allows use of 'land' for
the dwellers at the hub themselves, e.g. realization readings. -/
lemma Bridge.Ferry.self (f : D.bridge.Ferry x y δ) : H.pass.bridge.Ferry x x δ where
  left := f.left
  right := f.left
  reach _ hs n := by
    have h := (f.reach _ hs n).has
    refine ⟨h, h.light, ?_⟩
    rw [Spoke.cost]
    simpa [Hub.pass] using sq_nonneg _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
