module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Loop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.API

/-!
# Clock identification

Recover the interpolation clock from a relative display on two axes.
Then compare operators between relative and absolute.

The phase law is read by any one display, at any precision.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Timepiece.Escapement
open BSDSpec.Timepiece Comb
open SharedCat _root_.CategoryTheory CategoryTheory Limits Filter Topology
attribute [-simp] End.one_def End.mul_def
open P2
open scoped RankMetric
open Tempo

variable {R : Realization} [R.World] {p : Nat.Primes} {z : ℝ}
variable (M : Refinement R z p p) {m n : ℕ} (s : SeatMode p)

private theorem test_trans (h : m ≤ n) (e k Z) :
    ((M.face n s).test e k Z).coeHom ≫ redWire R p h =
    redWire R p h ≫ ((M.face m s).test e k Z).coeHom :=
  Drama.test_of_sky (Drama.skyRed _ h (M.face_bc s h) (Pure.pure 0))
    k k (by simp) Z

variable (n)

theorem ex_phase :
    ∃ S, (M.face n s).ReadsAll S :=
  (M.face n s).exists_readsAll (M.face 1 s)
    (fun e k Z => loop_square (fun h => test_trans M s h e k Z))

/-- The primitive phase resolution, in any of the modes. -/
def dialSpin : Spin len p (W R p n) :=
  (ex_phase M n s).choose

theorem display (e k) :
    Display (M.dialSpin n s) (angle R k) ((M.face n s).test e k) :=
  (ex_phase M n s).choose_spec e k

private def two (I : Type) [Nontrivial I] : Bool ↪ I := by
  classical
  apply Classical.choice
  obtain ⟨x,y,h⟩ := exists_pair_ne I
  exact ⟨⟨(fun b => cond b x y), by rintro (_|_) (_|_) <;> simp [h,h.symm]⟩⟩

private def pair (z : ℝ) : Bool ↪ Axis z :=
  haveI : Infinite (Axis z) := (Set.finite_singleton z).infinite_compl.to_subtype
  two _

theorem dialSpin_red (h : m ≤ n) :
    (M.dialSpin n s).toEvents.Intertwines (M.dialSpin m s).toEvents (redWire R p h) :=
  (M.display n s (pair z) default).intertwines (M.display m s (pair z) default) _
    (test_trans M s h _ _)

/-- Expected absolute primitive phase. -/
def epoch (p : Nat.Primes) : Comb.Phase p :=
  Comb.phase p (depth p)

theorem dialSpin_absolute :
    (M.dialSpin n .absolute).proj {epoch p} = 1 := by
  apply loop_full _ (M.dialSpin 1 .absolute)
  · exact fun U => loop_square (fun h => M.dialSpin_red n .absolute h U)
  · exact measurableSet_singleton _
  obtain ⟨S, h, e⟩ := M.pure
  let P := Carousel.classic p
  let k : Bool → P.K := fun _ => (1 : WeilGroup p)
  suffices M.dialSpin 1 .absolute = S by rw [this]; exact e
  apply (M.display 1 .absolute (pair z) (P.fob ∘ k)).unique
  rw [M.face_absolute, ← Drama.Z_eq_test]
  exact fun Z => h.reads ⟨_, k⟩ Z

private theorem turn_display (e) (a : ℝ) (k) :
    Display (M.dialSpin n s) (angle R k + (a : Comb.Phase p))
      ((M.face n s).test e (fun b => (k b).rot a)) := by
  rw [← angle_rotate]
  exact M.display n s e _

private theorem relative_to (e) {U : Set ℝ} {a : ℝ}
    (h : ∀ x ∈ U, s.time x = a) (k Z) :
    (M.face n s).test e k Z * M.clock n U =
      M.clock n U * (M.face n .relative).test e (fun b => (k b).rot a) Z := by
  refine (Drama.test_of_sky ((M.portrait n (AxBlock.of e)).sky_turn
    (s := .relative) (α := 0) (t := s) (Pure.pure 0)
    (fun _ _ _ => rfl) (fun _ hx _ => h _ hx))
    (fun b => (k b).rot a) k ?_ Z).symm
  intro b
  simp [Fob.rot_rot]

theorem clock_relative (e k Z) :
    (M.clock n).CommutesWith ((M.face n .relative).test e k Z) := by
  intro U
  have := relative_to M n .relative e (U := U) (a := 0) (fun _ _ => rfl) k Z
  simp only [Fob.rot_zero] at this
  exact this.symm

/-- Covariance under the actual rephasing. -/
theorem shift_dialSpin :
    Shift (M.clock n) (M.dialSpin n .relative) (M.dialSpin n .absolute) := by
  obtain ⟨hc, ht⟩ := M.clock_good n
  let e := pair z
  let k : Bool → Fob p := default
  refine shift_of_steps hc ht _ (fun a => turn_display M n .relative e a k)
    (fun _ Z => M.clock_relative n _ _ Z)
    (M.display n .absolute e k)
    (fun i => (M.face n (sketch p i)).test e k)
    (fun Z => Drama.test_tendsto _ e ((M.portrait n _).sky_lim) k Z)
    (fun i => ⟨_, M.display n (sketch p i) e k⟩) (scanTime p)
    (fun ε hε => scanTime_close p hε) ?_
  exact fun i _ _ h => relative_to M n (sketch p i) e h k

/-- The primitive phase in relative coordinates is the expected function of time. -/
theorem dialSpin_relative :
    (M.dialSpin n .relative).toEvents =
      (M.clock n).push _ (start_measurable (epoch p)) :=
  ((M.shift_dialSpin n).normal_iff _).mp (M.dialSpin_absolute n)

/-- Recover time *from any relative display*. -/
theorem clock_from {S : Spin len p (W R p n)} {e k}
    (h : Display S (angle R k) ((M.face n .relative).test e k)) :
    S.toEvents.push _ (solve_measurable (epoch p)) = M.clock n := by
  rw [h.unique (M.display n .relative e k)]
  exact (M.shift_dialSpin n).resolve (M.dialSpin_absolute n)

variable {I : Type} [Fintype I] [LinearOrder I]
variable (B : Block z I)

/-- Time projections act throughout the change of phase. Also applies
to relative primitive projections by `dialSpin_relative`. -/
theorem clock_shows (U) :
    (M.face n .relative).Shows B (M.clock n U) ∧
    (∀ i, (M.face n (sketch p i)).Shows B (M.clock n U)) ∧
    (M.face n .absolute).Shows B (M.clock n U) := by
  let K := M.portrait n B
  have q : ∀ x ∈ U, x ∈ Set.Ico 0 (Phase.period p) →
      (SeatMode.relative (p := p)).time x = 0 := fun _ _ _ => rfl
  have h : (K.view .relative).Sends (K.view .relative) (K.e U) := by
    have w := K.turn q q
    rw [sub_zero] at w
    intro D U' l
    exact (w l).trans_eq ((K.view .relative).position_congr (twistRot_zero _))
  have r : (M.face n .relative).Shows B (M.clock n U) := by
    rw [← K.meter]
    exact (K.link _).induce _ h
  refine ⟨r, fun i => ?_, K.promote r (fun V => (M.clock n).commute V U)⟩
  rw [← K.meter]
  refine (K.link _).induce _ (fun _ _ l => ?_)
  have := (K.view .relative).preserves_rephase K.e (scanTime p i)
    (K.e U) h (fun V => K.e.commute V U) l
  rw [K.rephase] at this
  exact this

variable [Nontrivial I]

theorem commutes_clock {θ} (h : (M.face n .relative).Shows B θ) (E) :
    Commute θ (M.clock n E) := by
  let i : Bool ↪ I := two I
  let e := i.trans B.k
  have hm : (AxBlock.of e).Sub i B :=
    ⟨by rintro _ ⟨b,rfl⟩; exact B.mem (i b), fun _ => rfl⟩
  have hr := h.back hm
  let k : Bool → Fob p := default
  have hs := M.display n .relative e k
  have hc : (M.dialSpin n .relative).toEvents.CommutesWith θ :=
    fun U => (hs.commute θ (fun Z => hr.test k Z) U).symm
  rw [← M.clock_from n hs]
  exact (hc.push _ (solve_measurable _) E).symm

theorem relative_normalize {θ} (h : (M.face n .relative).Shows B θ) :
    (M.face n .absolute).Shows B θ :=
  (M.portrait n B).promote h (fun E => (M.commutes_clock n B h E).symm)

open scoped Track.RootOrder

/-- An operator on the ordinary booth extends even after normalization.
Use with the attunement conclusions in Faces. -/
theorem intrinsic_operator (θ) (h : (hall R p n B.booth).Shows θ) :
    (∀ E, Commute θ (M.clock n E)) ∧
    (M.face n .absolute).Shows B θ :=
  let hr := (M.portrait n B).fromBooth h
  ⟨M.commutes_clock n B hr, M.relative_normalize n B hr⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
