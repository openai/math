module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Slide
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.TurnShift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Movement

/-!
Interpolating ports for damp price.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

open OC Oscillator Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}

variable {W : Weights} {r : Port} {y : Bool → Port}

private theorem slot (hp : CenterPort W r y) (M : Osc p L) {o}
    (ho : o ∉ M.dom) (Z : Signal p L) {d : Penalty} (hd : d o = none) (a low) :
    let st := fun x ↦ (M.insert o x Z).port a
    W.mean (fun i ↦ (st (y i)).time low) = (st r).time low ∧
    ∀ x, W.mean (fun i ↦ (st (y i)).score (d a) low x) = (st r).score (d a) low x := by
  dsimp only
  by_cases h : a = o
  · subst a
    simp only [Osc.insert_port ho,hd]
    exact hp.center low
  · simp only [(insert_off M _ _ h).1, Weights.mean_const]
    exact ⟨trivial,fun _ ↦ trivial⟩

variable (f : Frame s) (M : Osc p L) (o : Var) (Z : Signal p L)
    (d : Penalty) (n : Var → ℕ) (low : Bool)

private abbrev portPose (A : Bundle s) (r x : Port) :
    Pose (f.ports (M.insert o r Z) d n low ⊗ᵦ A) :=
  let U := f.ports (M.insert o x Z) d n low ⊗ᵦ A
  ⟨U.time,U.scores⟩

private theorem centered (A : Bundle s) (hp : CenterPort W r y)
    (ho : o ∉ M.dom) (hd : d o = none) :
    Pose.Centered W.w (fun i ↦ portPose f M o Z d n low A r (y i)) := by
  constructor
  · rintro (a|j)
    · exact (slot hp M ho Z hd a low).1.symm
    · exact (W.mean_const _).symm
  · rintro (a|j)
    · exact Eventually.of_forall fun _ _ ↦ ((slot hp M ho Z hd a low).2 _).symm
    · exact Eventually.of_forall fun _ _ => (W.mean_const _).symm

abbrev allSafe (c : LocalScene p N) (M : Osc p L) (d : Penalty) (T : Stamp c.s p N L) :=
  ∀ q, Safe c M d q T

variable {M o Z d} [Finite L] {c : LocalScene p N} {T : Stamp c.s p N L}

theorem safe [Process] (h : M.Valid) (ht : T.Legal M) (d) : allSafe c M d T :=
  fun _ ↦ Process.valid _ _ _ h ht

variable [Nontrivial N]

theorem slide_convex (hp : CenterPort W r y)
    (ho : o ∉ M.dom) (hd : d o = none)
    (hr : allSafe c (M.insert o r Z) d T)
    (hy : ∀ i, allSafe c (M.insert o (y i) Z) d T)
    (bg) :
    (c.frame.damp c.reader (M.insert o r Z) d T).eval bg ≤
      W.mix (fun i ↦ (c.frame.damp c.reader (M.insert o (y i) Z) d T).eval bg) := by
  simp only [Frame.damp, Probe.eval_iSup]
  refine iSup_le fun q ↦ ?_
  have eq i : c.frame.entries (M.insert o r Z) q T =
      c.frame.entries (M.insert o (y i) Z) q T := by
    funext l t j b a
    unfold Frame.entries Frame.kernel
    rw [extract_port ho (hp.par i).rowFirst]
    rfl
  refine le_trans (c.readerLaw.convex W.w _ _ _ (fun i ↦ (W.pos i).le) W.sum
    (centered c.frame M o Z d q.1 true T.rack.src hp ho hd)
    (centered c.frame M o Z d q.2 false T.rack.dst hp ho hd)
    (current W T.tag) (hr q) (fun i ↦ by rw [eq i]; exact hy i q) bg)
    (W.mix_mono ?_)
  intro i
  rw [eq i]
  exact le_iSup (fun q ↦ (c.frame.cap c.reader (M.insert o (y i) Z) d q T).eval bg) q

theorem slide_le (hp : CenterPort W r y)
    (ho : o ∉ M.dom) (hd : d o = none)
    (hr : allSafe c (M.insert o r Z) d T)
    (hy : ∀ i, allSafe c (M.insert o (y i) Z) d T) :
    c.frame.damp c.reader (M.insert o r Z) d T ≤
      ⨆ i, c.frame.damp c.reader (M.insert o (y i) Z) d T := by
  refine Probe.le_iff.mpr fun bg ↦ ?_
  exact (slide_convex hp ho hd hr hy bg).trans
    (W.mix_le fun i ↦ Probe.eval_mono (le_iSup (fun j ↦ c.frame.damp c.reader (M.insert o (y j) Z) d T) i) _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass
