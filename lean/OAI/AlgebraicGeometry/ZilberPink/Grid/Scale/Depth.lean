module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Scale.Walk
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Scales
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.SpacePurity
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.SlowClass
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.SlowClassProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ClampedSpeedsProofs

/-!
LocalScale recursion and absolute orbital bounds.

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.Tuning
open OAI.NumberTheory.Transcendence.PeriodBounds

open Vec
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.Aura.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Diamonds.holds
open scoped SweepEstimates.Aura SweepEstimates.Compass SweepEstimates.Kinetic

variable {e : Engine}

abbrev Tile (e : Engine) := ComplexState e.arena ScaleCap Unit

def depth (p q : ℤ) := (p+q-1).natAbs

def tile (x : Path e) (p q : ℤ) : Tile e :=
  if h : p+q<1 then
    (tile x p (q+1)).normalizedLow (tile x (p+1) q)
  else if h' : p+q>1 then
    (tile x (p-1) q).normalizedHigh (tile x p (q-1))
  else Rig.clip (x p)
termination_by depth p q
decreasing_by all_goals unfold depth; omega

def wave (x : Path e) : LocalScale e.arena :=
  fun i => tile x i.1 i.2

lemma tile_low (x : Path e) {p q : ℤ} (h : p+q<1) :
    tile x p q = (tile x p (q+1)).normalizedLow (tile x (p+1) q) := by
  rw [tile,dite_eq_left h]

lemma tile_high (x : Path e) {p q : ℤ} (h : p+q>1) :
    tile x p q = (tile x (p-1) q).normalizedHigh (tile x p (q-1)) := by
  rw [tile,dite_eq_right h.not_gt,dite_eq_left h]

lemma tile_mid (x : Path e) {p q : ℤ} (h : p+q=1) :
    tile x p q = Rig.clip (x p) := by
  rw [tile,dite_eq_right h.ge.not_gt,dite_eq_right h.le.not_gt]

private lemma mem_more {e : Engine} {S : Set (Tile e)} {x : Tile e} (h : x ∈ S) (d) :
    x ∈ rounds S d := by
  induction d with
  | zero => rw [rounds]; exact h
  | succ d ih => rw [rounds]; exact Or.inl ih

def baseline (x : Path e) : Set (Tile e) := Set.range (fun j => Rig.clip (x j))

private lemma tile_mem (x : Path e) (p q) :
    ∀ d, depth p q ≤ d → tile x p q ∈ rounds (baseline x) d := by
  induction p, q using tile.induct with
  | case1 p q h a b =>
    rw [tile_low x h]
    rintro (_|d) hd
    · unfold depth at hd; omega
    rw [rounds]
    exact Or.inr ⟨true,_,a d (by unfold depth at *; omega),
      _,b d (by unfold depth at *; omega),Or.inl rfl⟩
  | case2 p q _ h a b =>
    rw [tile_high x h]
    rintro (_|d) hd
    · unfold depth at hd; omega
    rw [rounds]
    exact Or.inr ⟨true,_,a d (by unfold depth at *; omega),
      _,b d (by unfold depth at *; omega),Or.inr rfl⟩
  | case3 p q h k =>
    rw [tile_mid x (by omega : p+q=1)]
    exact fun d _ => mem_more (S := baseline x) (x := Rig.clip (x p)) ⟨p,rfl⟩ d

namespace Ellipse
variable {x : Path e} {n : ℕ} (h : Ellipse e n x)
include h

lemma good (p q) : (tile x p q).Localized ∧ (tile x p q).Maxwell := by
  induction p, q using tile.induct with
  | case1 p q lo a b =>
    rw [tile_low x lo]
    exact ⟨StateSpace.localized_dial _ (StateSpace.localized_lowOut a.1 b.1),
      StateSpace.Maxwell_normalizedLow a.2 b.2⟩
  | case2 p q _ hi a b =>
    rw [tile_high x hi]
    exact ⟨StateSpace.localized_dial _ (StateSpace.localized_highOut a.1 b.1),
      StateSpace.Maxwell_normalizedHigh a.2 b.2⟩
  | case3 p q _ _ =>
    rw [tile_mid x (by omega : p+q=1)]
    obtain ⟨a,b⟩ := ready_good (h.ready p)
    exact ⟨StateSpace.localized_sliceLow _ (StateSpace.localized_sliceHigh _ a),
      StateSpace.Maxwell_sliceLow (StateSpace.Maxwell_sliceHigh b _) _⟩

lemma dial (p q) : DilationSpeedBound (tile x p q) 50 := by
  have d := Speed.atA.local_dial (h.good p q).2 (h.good p q).1
  rwa [rig_width,show (100:ℝ)*(1/2)=50 by norm_num] at d

private lemma shear {d p q u v} (a : depth p q ≤ d) (b : depth u v ≤ d) :
    ShearBound (tile x p q) (tile x u v) (16^d * Real.exp (SweepEstimates.load cutoff * e.k)) := by
  have seed : Together (baseline x) (Real.exp (SweepEstimates.load cutoff * e.k)) := by
    refine ⟨by positivity, ?_, ?_⟩
    · rintro _ ⟨i,rfl⟩
      exact StateSpace.Maxwell_sliceLow (StateSpace.Maxwell_sliceHigh (ready_good (h.ready i)).2 _) _
    · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      have s := SweepEstimates.Clamped.shear (h.ready i) (h.ready j) e.fuel.k_one
      exact (MoreSpeed.atA.shear_slice (MoreSpeed.atA.shear_slice s _).2 _).1
  exact (Speed.atA.finite seed d).2.2 _ (tile_mem _ _ _ _ a) _ (tile_mem _ _ _ _ b)

private lemma orbit {I : Type} [Fintype I] [DecidableEq I] (js : I → ℤ × ℤ)
    (d : ℕ) (hd : ∀ i, depth (js i).1 (js i).2 ≤ d) (L : ℕ)
    (hL : max (SweepEstimates.load cutoff) 50 ≤ L) :
    OrbitBound (StateSpace.cfamily (fun i => wave x (js i)))
      ((Fintype.card I:ℝ)^2 * 16^d * Real.exp (L * e.k)) := by
  rw [mul_assoc]
  rw [max_le_iff] at hL
  have dial0 : 50 ≤ 16^d * Real.exp (L * e.k) := by
    refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ (by norm_num)))
    linarith [Real.add_one_le_exp (L * e.k), le_mul_of_one_le_right (Nat.cast_nonneg L) e.fuel.k_one]
  refine Speed.atA.family_of _ (by positivity) (fun _ => (h.good ..).2)
    (fun i => ⟨by positivity,fun s => ((h.dial _ _).2 s).trans
      (mul_le_mul_of_nonneg_right dial0 (abs_nonneg _))⟩) ?_
  intro i j _
  refine MoreSpeed.atA.shear_mono (h.shear (hd i) (hd j)) ?_
  have := zero_le_one.trans e.fuel.k_one
  gcongr
  exact hL.1

lemma edge (p q u v) : Edge (tile x p q) (tile x u v) := by
  obtain ⟨L,hL⟩ := exists_nat_ge (max (SweepEstimates.load cutoff) 50)
  let js : Bool → ℤ × ℤ := fun i => cond i (u,v) (p,q)
  refine ⟨(h.good p q).2,(h.good u v).2,?_⟩
  rw [pair, show pick (tile x p q) (tile x u v) = (fun i => wave x (js i)) by
    funext i; cases i <;> rfl]
  refine ⟨_, h.orbit js (max (depth p q) (depth u v)) ?_ L hL⟩
  rintro (_|_)
  · exact le_max_left ..
  exact le_max_right ..

end Ellipse

theorem orbit : ∃ L : ℕ, ∀ e n x, Ellipse e n x →
    ∀ (I : Type) [Fintype I] [DecidableEq I] (js : I → ℤ × ℤ)
      (d : ℕ), (∀ i, depth (js i).1 (js i).2 ≤ d) →
    OrbitBound (StateSpace.cfamily (fun i => wave x (js i)))
      ((Fintype.card I:ℝ)^2 * 16^d * Real.exp (L * e.k)) :=
  let ⟨L,hL⟩ := exists_nat_ge (max (SweepEstimates.load cutoff) 50)
  ⟨L,fun _ _ _ h _ _ _ js d hd => h.orbit js d hd L hL⟩

end OAI.AlgebraicGeometry.ZilberPink.Grid.Tuning
