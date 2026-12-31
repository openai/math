module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Aftertaste
public import OAI.NumberTheory.Langlands.BlochKato.SR.RootCalm
import OAI.NumberTheory.Langlands.BlochKato.SR.Printed

/-!
# Through the entire marker factor
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab _root_.Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}
  {i : T.I} {X : ALab finiteKit}

namespace Screen
variable (T : Screen B S) (i : T.I) (a : T.R)

abbrev panel := markers B (T.k i) a
abbrev frame := T.keep false i a

/-- Split off the panel. -/
abbrev shell : Tack (T.Y i).lab (T.panel i a).lab (T.reg i a).lab :=
  Tack.prod _ _

abbrev heart := (T.shell i a).trim (G := (T.E i).X)

theorem shell_quiet : QuietOn (T.shell i a) (T.rig i) (T.house i false a) := by
  intro o p
  rw [shell,Tack.merge_prod]; rfl

end Screen


namespace Venue
variable (A : Venue T) (o : Bool)

/-- Straightened ordinary gauge. -/
abbrev call (i) (x : T.W i a) := A.gauge o (A.honey i a o) x

theorem shell_silent (i a) :
    Silent (X := T.Y i) (Y := T.panel i a) (Z := T.reg i a)
      (T.shell i a) (A.seed i o) (A.honey i a o) := fun _ _ => rfl

end Venue

namespace Root

variable {A : Venue T} (r : Root A)

def face (o : Bool) (i) (x : T.W i a) :=
  (T.frame i a).side o x - r.level o i

/-- Net: centered permanent plus straightened gauge total change. -/
def note (o : Bool) (i) (x : T.W i a) :=
  (T.frame i a).side o x + A.hum o (fun _ => A.honey i a o) x radii - r.base o i

/-- Minus kernel longitude, centered. -/
def stash (i) (x : T.W i a) := lon (r.y i) - lon (T.heart i a x)

theorem seat_heart (i a) : T.heart i a (r.seat i a) = r.y i := by
  simpa only [Screen.shell,Tack.merge_prod] using! (T.shell i a).trim_merge (r.y i) (T.chart i a 1)

theorem seat_stash (i a) : r.stash i (r.seat i a) = 0 := by rw [stash,seat_heart,sub_self]

theorem stash_speed (i) (x y : T.W i a) :
    r.stash i y - r.stash i x ≤ Real.sqrt (mass n m) * dist x y := by
  rw [stash,stash,sub_sub_sub_cancel_left]
  exact (r.good.toRunning.speed_lon ..).trans
    (mul_le_mul_of_nonneg_left ((T.shell i a).dist_trim_le ..) (Real.sqrt_nonneg _))

theorem seat_call (o i a t) :
    A.call o i (r.seat i a) t = A.budJ i o (r.y i) t := by
  simpa only [Screen.shell,Tack.merge_prod] using!
    r.good.silent_gauge o (A.shell_silent o i a) (r.y i) (T.chart i a 1) t

theorem note_face (o i) (x : T.W i a) :
    r.note o i x = r.face o i x + ∑ k ∈ Finset.range (A.s.K+1),
      stakeW A.s.C k * (A.call o i x (radii k) - A.call o i (r.seat i a) (radii k)) := by
  simp_rw [seat_call,mul_sub,Finset.sum_sub_distrib]
  unfold note base face Venue.nectar Venue.hum Venue.budJ Venue.call
  ring

theorem seat_face (o a) :
    (∀ᶠ i in T.U.f, r.seat i a ∈ ((T.frame i a).side o).dom) ∧
    Tendsto (fun i => r.face o i (r.seat i a)) T.U.f (𝓝 0) := by
  have g : ∀ᶠ i in T.U.f, r.seat i a ∈ ((T.frame i a).side o).dom ∧
      (T.cold i _).side o (T.chart i a 1) = r.face o i (r.seat i a) := by
    filter_upwards [r.good.toRunning.side_slope false a 1] with i m
    obtain ⟨h,e⟩ := r.good.toRunning.plain_tens (T.rig i) o (x := r.y i)
      (by cases o; exact (r.mem i).1; exact (r.mem i).2) (m o).mem
    exact ⟨h,(eq_sub_iff_add_eq'.mpr e.symm)⟩
  exact ⟨g.mono (fun _ => And.left),
    (r.good.toRunning.side_tiny false o a 1).congr' (g.mono (fun _ => And.right))⟩

theorem heart_face (o) {x} (hx : x ∈ ((T.frame i a).side o).dom) :
    T.heart i a x ∈ ((T.pot i).side o).dom ∧
      r.face o i x ≤ A.headroom * dist x (r.seat i a) + T.dust i := by
  obtain ⟨m,e⟩ := r.good.toRunning.quiet_trim
    (X := T.Y i) (Y := T.panel i a) (Z := T.reg i a)
    o (T.shell_quiet i a) hx
  refine ⟨m,(sub_le_sub e le_rfl).trans ((r.slope o m).trans ?_)⟩
  rw [← r.seat_heart i a]
  exact add_le_add (mul_le_mul_of_nonneg_left ((T.shell i a).dist_trim_le ..)
    A.headroom_pos.le) le_rfl

variable (p : T.Primed i)

section

variable {x : T.W i a} (hx : x ∈ (T.frame i a).dom)
include hx r

theorem heart_mem : T.heart i a x ∈ (T.pot i).dom :=
  ⟨(r.heart_face false hx.1).1, (r.heart_face true hx.2).1⟩

include p

theorem switch
    (v : Bool → ℕ → T.Vial i (T.reg i a))
    (s : ∀ o k, Residue (T.shell i a) (A.seed i o) (v o k))
    (d) :
    r.note false i x + r.note true i x + r.stash i x +
        ∑ o, ∑ k ∈ Finset.range (A.s.K+1),
          stakeW A.s.C k * (A.gauge o (v o k) x (radii k + d k) + d k - A.call o i x (radii k))
      ≤ A.bank i (T.heart i a x) d - A.bank i (r.y i) 0 := by
  have e (o) := r.good.residue_shifted o p (T.shell_quiet i a)
    (x := x) (by cases o; exact hx.1; exact hx.2) (s o) d
  simp_rw [mul_sub, Finset.sum_sub_distrib, Fintype.sum_bool]
  rw [A.bank_zero]

  have f := e false
  have g := e true
  simp only [Venue.shifted,DegreePair.side] at f g
  simp only [Venue.bank,Venue.pressure, note, stash, base, level, Venue.call, Venue.hum,
    Venue.shifted, DegreePair.mix_one_one,DegreePair.side,Fintype.sum_bool]
  linear_combination f+g

theorem notes_upper :
    r.note false i x + r.note true i x + r.stash i x ≤ T.dust i := by
  have g := r.switch p hx _ (fun o _ => (A.shell_silent o i a).residue) 0
  simp only [Pi.zero_apply,add_zero,Venue.call,sub_self,mul_zero,Finset.sum_const_zero,
    A.bank_zero] at g
  exact g.trans (sub_le_iff_le_add'.mpr (r.upper i _ (r.heart_mem hx)))

end
end Root
end OAI.NumberTheory.Langlands.BlochKato.SR
