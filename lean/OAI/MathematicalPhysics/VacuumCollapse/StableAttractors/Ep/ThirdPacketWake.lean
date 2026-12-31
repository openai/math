module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLineResetKit
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketTension -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketHumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

-- internal

/-!
# Memory law for resets

Now put the scale reader into the scale-message input to the drive. This gives
a memory response respecting the lab notion of agreement. See `addDrive_ok`.

More precisely, we prove size, linearity, synchronization and plot control
as needed for the frame gap. Imports the internal single-tick lemmas of
`Tension`. Both the scale reader and the packet reader sample inside the
work region; use size estimates and exact linearity on fields continuous
there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section
open scoped Tactic.Generic

-- begin internal

namespace Axle
open scoped Dominance
open ER Set

section

variable [Epoch]

def response [Cur] (f : TenF) := addDrive f (scaleCoeff f)

structure Reach : Prop where
  shift : Ev (∀ (i : ℤ), MapsTo (· + X.cons (mark i) 0) (work 20) (work 20))
  station : Ev (∀ i, onSensor i ⊆ work 20)

end

theorem reach : Usually Reach := by
  generic e =>
    obtain ⟨C, g⟩ := (demand% rims).point
    have l : 20 ∈ levels := ⟨by norm_num, by norm_num⟩
    have s : Ev (∀ (i : ℤ), MapsTo (· + X.cons (mark i) 0) (work 20) (work 20)) := by
      evt [g] with g
      intro i x hx
      have h := Function.Periodic.zsmul (g.work _ l).echo i x
      rw [← Int.cast_smul_eq_zsmul ℝ, ← X.cons_smul, smul_zero] at h
      exact h.mpr hx
    refine ⟨s, ?_⟩
    obtain ⟨_, _, _, a⟩ := demand% ampSensor_senses
    evt [g, s, a] with g s a
    intro i x hx
    let y := x - X.cons (mark i) 0
    have hy := (g.work _ l).inside y (a.support y hx).2.2.le
    have w := interior_subset (hy (Metric.mem_closedBall_self
      (div_nonneg g.delta.le (zero_le_one.trans g.one_le))))
    simpa only [y, sub_add_cancel] using s i w

variable [Epoch]

def Calm (f : ℋ TenF) := Ev (ContinuousOn f (work 20))

variable {C : ℝ} (R : Run C) (P : Reach)
variable {f g : ℋ TenF} {i : ℋ ℤ}

lemma calm (h : PrintReady f) : Calm f :=
  Ev.forall_imp.mpr fun x hx =>
    (h.low x hx).uc 0 (by simp) |>.mono fun h => h.continuousAt.continuousWithinAt

lemma Calm.zero : Calm (fun _ => 0) := Ev.all continuousOn_const

lemma Calm.add (hf : Calm f) (hg : Calm g) : Calm (f+g) := by
  evt [hf, hg] with a b
  exact a.add b

lemma Calm.sub (hf : Calm f) (hg : Calm g) : Calm (f-g) := by
  evt [hf, hg] with a b
  exact a.sub b

lemma Calm.smul (hf : Calm f) (r : ℋ ℝ) : Calm (r • f) := by
  evt [hf] with a
  exact continuousOn_const.smul a

include P in
lemma Calm.shift (hf : Calm f) (j : ℋ ℤ) : Calm (ER.shift (mark j) f) := by
  evt [P.shift, hf] with s h
  exact h.comp (continuousOn_id.add continuousOn_const) (s j)

include R

variable [Ladder] [IsEar]

lemma Calm.clicks (hf : Calm f) : Ev (ContinuousOn f (clicks i)) := by
  have h : Ev (Axle.clicks i ⊆ work 20) :=
    Ev.forall_imp.mpr fun _ hx => (heard R hx).work
  evt [hf, h] with c h
  exact c.mono h

lemma smul (hf : Calm f) (r : ℋ ℝ) :
    Ev (response (r • f) i = r • response f i) := by
  evt [drive_smul (i := i) (M := scaleCoeff f) (hf.clicks R) r] with e
  rw [response, scaleCoeff_smul]
  exact e

lemma zero : Ev (response 0 i = 0) := by
  have c : Calm 0 := .zero
  simpa only [zero_smul] using smul R (i := i) c 0

omit [Ladder] in
lemma shift (j : ℋ ℤ) :
    Ev (response (ER.shift (mark j) f) i = response f (i+j)) := by
  evt [drive_shift R (i := i) (f := f) (M := scaleCoeff f) j] with e
  rw [response, scaleCoeff_shift]
  exact e

include P

variable [ScaleOK]

lemma add (hf : Calm f) (hg : Calm g) :
    Ev (response (f+g) i = response f i + response g i) := by
  evt [P.station, hf, hg, drive_add R (i := i) (M := scaleCoeff f) (N := scaleCoeff g)
    (hf.clicks R) (hg.clicks R)] with s cf cg e
  have t : scaleCoeff (f+g) = scaleCoeff f + scaleCoeff g :=
    funext fun i => scaleCoeff_add (cf.mono (s i)) (cg.mono (s i))
  rw [response, t]
  exact e

lemma sub (hf : Calm f) (hg : Calm g) :
    Ev (response (f-g) i = response f i - response g i) := by
  evt [add R P (i := i) (hf.sub hg) hg] with e
  rw [sub_add_cancel] at e
  exact eq_sub_of_add_eq e.symm

lemma cost (hf : Calm f) {a d : ℝ} (hd : a+1 ≤ d)
    (h : ∀ x : ℋ (X 4), Ev (x ∈ work 20) → Ev (x 0 ≤ mark i + (Δ+1)) → K.Bd a (f x)) :
    K.Bd d (response f i) := by
  have k : ReadOK i (K.val ^ a) f (scaleCoeff f) := by
    refine ⟨hf.clicks R, fun x hx => ?_, ?_⟩
    · have y := heard R hx
      exact (h x y.work (y.time.mono (fun h => by linarith only [(abs_le.mp h).2]))).dom
    · refine (scaleCoeff_dom (b := K.val ^ a) (fun x hx => (h x ?_ ?_).dom)).trans ?_
      · evt [P.station, hx] with s h
        exact s _ h
      · evt [hx] with h
        refine (onSensor_window h).2.trans ?_
        rw [mark_sub, show mark 1 = Δ by simp [mark]]
        linarith only [Δ_pos]
      · unfold scaleFee
        dominance only
  exact .of_dom ((earn R k).trans (by dominance only [tax_le, hd]))

lemma combo {n : ℕ} {f : ℋ (Fin n → TenF)} (hf : ∀ j, Calm (f j))
    (r : ℋ (Fin n → ℝ)) (s : Finset (Fin n)) :
    Calm (∑ j ∈ s, r j • f j) ∧
      Ev (response (∑ j ∈ s, r j • f j) i = ∑ j ∈ s, r j • response (f j) i) := by
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨.zero, zero R⟩
  | @insert j s h ih =>
    simp only [Finset.sum_insert h]
    have c := (hf j).smul (r j)
    refine ⟨c.add ih.1, ?_⟩
    evt [add R P (i := i) c ih.1, smul R (i := i) (hf j) (r j), ih.2] with a b d
    rw [a, b, d]

-- Work on finite linear combinations across the arc: a bound at each
-- work point implies a (worse) bound on response.

lemma plot {f : ℋ (ℝ → TenF)} (c : ∀ t : ℋ ℝ, K.Bd 0 t → PrintReady (f t))
    (h : (workV 20).Plot .arc f) :
    K.Plot .arc (fun t => response (f t) i) := by
  have sat : Sat (workV 20).has :=
    ⟨fun _ => fun x => x ∈ work 20, fun _ => ⟨fun h _ => h, fun h => h 0⟩⟩
  refine PowerBall.Plot.normed (PowerBall.plot_of_control sat (fun x t => f t x) h
    (fun d => ⟨d-1, ?_⟩))
  intro n t r ht _ hb
  obtain ⟨c1, e⟩ := combo R P (i := i) (f := fun j => f (t j))
    (fun j => calm (c _ (ht j))) r Finset.univ
  refine (cost R P (i := i) c1 (sub_add_cancel d 1).le ?_).congr e
  intro x hx _
  simp only [Finset.sum_apply, Pi.smul_apply]
  exact hb x hx

lemma sync {τ : RefTime} (cf : Calm f) (cg : Calm g)
    (a : τ.Agrees (workV 20) f g) : τ.Sync (response f) (response g) := by
  intro i hi d
  have c := cg.shift P τ.epochs
  have h := cost R P (i := i) (cf.sub c) (sub_add_cancel d 1).le
    (fun x hx ht => a x hx (hi.of_le _ ht) (d-1))
  refine h.congr ?_
  evt [sub R P (i := i) cf c, shift R (i := i) (f := g) τ.epochs] with a b
  rw [a, b]

lemma kit : ResetMap response where
  bd := by
    intro f h i
    refine cost R P (calm h) (a := 0) (by norm_num) (fun x hx _ => ?_)
    refine .of_dom ?_
    have e := h.bd x hx
    change K.g.Dom _ (1 * K.val ^ (0 : ℝ)) at e
    simp only [one_mul] at e
    exact e
  add := by
    intro f g h k i
    refine Scale.Negl.zero.congr ?_
    evt [add R P (i := i) (calm h) (calm k)] with e
    rw [e, sub_self]
  smul := by
    intro f h r _ i
    refine Scale.Negl.zero.congr ?_
    evt [smul R (i := i) (calm h) r] with e
    rw [e, sub_self]
  sync := by
    intro τ f g h k a
    exact sync R P (calm h) (calm k) a
  plot := by
    intro _ h k _
    exact plot R P h k

end Axle

-- end internal

/-- The single-step drive with the scale reading is a reset map. -/
public theorem addDrive_ok : Usually
    (ResetMap (fun h => addDrive h (scaleCoeff h))) := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    have : ScaleOK := demand% scaleOK
    have : IsEar := demand% isEar
    obtain ⟨_, R⟩ := demand% Axle.run
    exact Axle.kit R (demand% Axle.reach)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
