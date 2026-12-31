module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.RollTrail
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Telescope

/-! Displacement calls from trajectories. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse
open Section Filter Topology
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
  {g : Gap F} {p : Nat.Primes} {x : F} {r : ℝ}
local notation "A" => F.monoCut p
local notation "R" => F.rect p
local notation "H" => F.triangle p

open Fam

structure Berth (g : Gap F) (p : Nat.Primes) (x : F) (Y : ℝ → F) (s r e : ℝ) : Prop where
  film : Film g p x r
  pos : 0 < s
  rolls : F.Rolls p s Y
  sub (t) : Y t ≤ x
  trail : Trail s (fun t => g x (Y t)) r (-e)

def buoy (g : Gap F) (p : Nat.Primes) (x : F) (Y : ℝ → F) (s a : ℝ) :=
  limUnder atTop fun t => s/t * (g (Y t) (F.triangle p s (t+a) x)).toReal

namespace Berth
variable {Y : ℝ → F} {s e : ℝ}
variable (b : Berth g p x Y s r e)
include b

lemma finite (t) : g x (Y t) ≠ ⊤ := by
  obtain ⟨u,hu,h⟩ := ((eventually_ge_atTop t).and b.trail.fin).exists
  exact ((g.anti_right (b.rolls.anti hu)).trans_lt (lt_top_iff_ne_top.mpr h)).ne

private lemma base :
    ∃ u, Trail s (fun t => g (Y t) (H s t x)) 0 u := by
  obtain ⟨z,w,le⟩ := b.film.telescope b.pos (b.rolls.inf (F.rolls_triangle p s x))
    (k := Y 0) (by change g _ (Y 0 ⊓ _) = 0; simp [g.zero (b.sub 0)])
    (b.finite _) le_rfl zero_lt_one
  have k : Packs 0 fun t => g (Y t) (H s t x) :=
    ⟨fun h => by rw [F.triangle_nonpos p s h]; exact g.zero (b.sub _),
     fun ha hb => by simpa only [sub_zero] using b.film.gain_add b.pos b.rolls b.sub ha hb⟩
  obtain ⟨u,_,hu⟩ := Trail.packs_add b.pos k b.trail w <| le.mono fun t l => by
    rw [add_comm, ← g.inf (Y t),g.add (b.sub t) inf_le_left]; exact l
  exact ⟨u,hu⟩

local notation "c" => buoy g p x Y s

lemma call (a) : Trail s (fun t => g (Y t) (H s (t+a) x)) 0 (c a) := by
  have shift : Berth g p x (roll Y a) s r (-(-e+r*(-a))) :=
    ⟨b.film,b.pos,b.rolls.roll a,fun _ => b.sub _,
      by simpa only [roll,sub_eq_add_neg,neg_neg] using b.trail.shift (-a)⟩
  obtain ⟨u,hu⟩ := shift.base
  have h : Trail s (fun t => g (Y t) (H s (t+a) x)) 0 u := by simpa [roll] using hu.shift a
  have eq : c a = u := by
    have := h.limit
    simp only [zero_mul,zero_div,sub_zero] at this
    exact this.limUnder_eq
  exact eq.symm ▸ h

lemma enter (a) :
    Trail s (fun t => g x (Y t ⊓ H s (t+a) x)) r (-e+c a) :=
  ((b.trail.add (b.call a)).cast (add_zero _) rfl).transfer
    (Eventually.of_forall fun t => by dsimp only; rw [← g.add (b.sub _) inf_le_left, g.inf])

lemma floor (a) : max 0 (r*a + e) ≤ c a := by
  have l := ((b.film.intrinsic b.pos).shift a).mono b.pos (b.enter a)
    (Eventually.of_forall fun _ => g.anti_right inf_le_right)
  exact max_le ((b.call a).nonneg b.pos) (by linarith)

variable {a d : ℝ}
lemma through (ha : a ≤ d) :
    Trail s (fun t => g (Y t ⊓ H s (t+a) x) (H s (t+d) x)) 0 (c d - c a) :=
  ((b.call d).drop (b.call a) (Eventually.of_forall fun _ => by
    rw [g.split _ (F.triangle_anti p s (by gcongr : _ + a ≤ _ + d) x),add_comm])).cast (sub_zero _) rfl

lemma call_monotone : Monotone c :=
  fun _ _ h => sub_nonneg.mp ((b.through h).nonneg b.pos)

lemma lips (ha : a ≤ d) : c d-c a ≤ r*(d-a) := by
  have q a : Trail s (fun t => g x (H s (t+a) x)) r (r*a) := by
    simpa using (b.film.intrinsic b.pos).shift a
  have hi : Trail s (fun t => g (H s (t+a) x) (H s (t+d) x)) 0 (r*(d-a)) :=
    ((q d).drop (q a) (Eventually.of_forall fun _ => by rw [add_comm (g _ _), g.add
      (F.triangle_le ..) (F.triangle_anti p s (by gcongr) x)])).cast (sub_self _) (mul_sub ..).symm
  exact (b.through ha).mono b.pos hi (Eventually.of_forall fun _ => g.mono_left inf_le_right)

lemma increment_mono (ha : a ≤ d) {u : ℝ} (hu : 0 ≤ u) :
    c d-c a ≤ c (d+u)-c (a+u) := by
  have h := b.through (add_le_add_left ha u)
  have := h.shift (-u)
  rw [zero_mul,add_zero] at this
  refine (b.through ha).mono b.pos this (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [show (t + -u) + (a+u) = t+a by ring,
      show (t + -u) + (d+u) = t+d by ring]
  exact g.mono_left (inf_le_inf (b.rolls.anti (by linarith)) le_rfl)
