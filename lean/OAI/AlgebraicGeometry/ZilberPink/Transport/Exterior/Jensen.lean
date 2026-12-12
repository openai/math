module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Exterior.FiniteBranches
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Probe

/-!
Exterior Jensen lower bound for RMS diagonal. See Orbit. Uses
OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice and HodgeBounds.AnnularComparison (cf annulus rms in PortolanProof).
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Exterior
open OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds AnnularComparison
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit ShiftedLattice CAT TensorArrays Real
open Matrix Equiv Filter _root_.Topology
open MeasureTheory

section rms

private lemma ci {g : Circle → ℝ} (c : Continuous g) : Integrable g OAI.Analysis.Harmonic.circleMeasure :=
  c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma rms {X : Type*} [Lattice X] [Book X] [MetricSpace X] [Priced X]
    (x y : X) {v : Circle → X} (cv : Continuous v) {d F : ℝ} (hd : 0 ≤ d)
    (p : ∀ t, call x y (t+d) ≤ F * ∫ z, call x (v z) t ∂OAI.Analysis.Harmonic.circleMeasure)
    (q : ∀ t, call y x (t+d) ≤ F * ∫ z, call (v z) x t ∂OAI.Analysis.Harmonic.circleMeasure) :
    dist x y ≤ √(F * ∫ z, dist x (v z)^2 ∂OAI.Analysis.Harmonic.circleMeasure) + d := by
  let S := volume.restrict (Set.Ioi (0:ℝ))
  let f w t := 2 * (call x w t + call w x t)
  have e w : dist x w ^ 2 = ∫ t, f w t ∂S := by
    simp [f, S, integral_const_mul, Priced.dist_sq]
  have i w : Integrable (f w) S :=
    ((integrable_call ..).add (integrable_call ..)).const_mul _
  have nn w t : 0 ≤ f w t :=
    mul_nonneg (by norm_num) (add_nonneg (call_nonneg ..) (call_nonneg ..))
  have j : Integrable (Function.uncurry fun z => f (v z)) (circleMeasure.prod S) := by
    have c : Continuous (fun a : Circle × ℝ => f (v a.1) a.2) := by unfold f; fun_prop
    refine (integrable_prod_iff c.aestronglyMeasurable).mpr ⟨.of_forall fun z => i (v z), ?_⟩
    simp_rw [norm_of_nonneg (nn ..), ← e]
    apply ci; fun_prop

  refine (dist_triangle x (clip x y d) y).trans
    (add_le_add (le_sqrt_of_sq_le ?_) (clip_strip x y hd).dist_le)
  simp_rw [e]
  rw [integral_integral_swap j, ← integral_const_mul]
  apply integral_mono_ae (i _) (j.integral_prod_right.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  dsimp only [f, Function.uncurry]
  rw [call_clip_right _ _ _ ht.le, call_clip_left _ _ hd ht.le,
    integral_const_mul, mul_left_comm F, integral_add
      (ci (by fun_prop)) (ci (by fun_prop)), mul_add F]
  exact mul_le_mul_of_nonneg_left (add_le_add (p t) (q t)) (by norm_num)

end rms

variable [Guarded] {F : ThermalInput} {M E S : Safe F.C.mood}
open Rect

/-- Gate exterior at one cloud index, containing both directions. -/
def Sky (B : BlaschkeData) (M E S : Type) [Fintype M] [Fintype E] [Fintype S]
    [DecidableEq M] [DecidableEq E] [DecidableEq S]
    (m : ℕ) (cp : Matrix (Ax M E S) (Ax M E S) ℂ)
    (rim : Circle → Matrix (Ax M E S) (Ax M E S) ℂ) : Prop :=
  ∃ p q : Orbit B M E S, p.power = m ∧ q.power = m ∧
    p.gate B.cp cp ∧ q.gate B.cp cp⁻¹ ∧
    (∀ θ, p.gate (B.halo.turn θ) (rim θ)) ∧
    (∀ θ, q.gate (B.halo.turn θ) (rim θ)⁻¹)

local notation "X" => ax M E S

lemma swap (u : X ⇝ X) (x : Hall F.C X) :
    call x (run (invG u) x) = call (run u x) x := by
  rw [← LatticeAction.call_run (invG u) (run u x), run_inv]

local notation "O" => hallO F.C
/-- Disk echo at one replica count in native units. `move` is actual
gated edge, stable through phase sequences (`follow`). Macro-scale
error is obtained by dividing `τ * B.dark` by the macro unit. -/
lemma echo [FlagTests.PresentationLaws] (law : Strike.Laws)
    {x : Slide F E} (hx : x.Fine) (B : BlaschkeData)
    (cp : ∀ i, GL (X i) ℂ) (perm : ∀ i, Perm (X i))
    (rim : ∀ i, Circle → Matrix (X i) (X i) ℂ)
    (move : Circle → Hall F.C X)
    (cont : Continuous move)
    (follow : ∀ (θ : F.ι → Circle) z, Tendsto θ F.b.U (𝓝 z) →
      ∃ g : X ⇝ X, (∀ i, g.mat i = rim i (θ i)) ∧ run g (lamp M S x.x) = move z)
    (m : F.ι → ℕ)
    (sky : ∀ i, Sky B (M i) (E i) (S i) (m i) (cp i).val (rim i))
    (acc : Accurate F X (fun i => (cp i).val) perm)
    {τ} (t : Tendsto (fun i => F.b.t i * m i) F.b.U (𝓝 τ)) :
    tanShift perm (O M) x.x (O S) ≤
      √(inflation B.cp * ∫ z, dist (lamp M S x.x) (move z)^2 ∂OAI.Analysis.Harmonic.circleMeasure)
      + τ * B.dark := by
  choose p q mp mq p0 q0 p1 q1 using sky
  obtain ⟨g,hg⟩ := Guarded.hatch acc
  rw [← funext hg] at acc
  have nn := ge_of_tendsto' t fun i =>
    mul_nonneg (F.b.t_pos i).le (Nat.cast_nonneg (m i))

  have inv (v : X ⇝ X) i : (invG v).mat i = (v.mat i)⁻¹ :=
    (inv_eq_right_inv (v.forward i)).symm
  apply (Guarded.shift_le acc ..).trans
  let L := lamp M S x.x
  apply rms L (run g L) cont (mul_nonneg nn B.dark_nonneg)
  · intro s
    refine jensen x law hx p (by simpa only [mp]) g
      (fun i => by rw [hg]; exact p0 i) s (fun z => call L (move z) s)
      (by fun_prop) ?_
    intro θ z hz
    obtain ⟨v,hv,e⟩ := follow θ z hz
    exact ⟨v, by rw [e], fun i => by rw [hv]; apply p1⟩
  · intro s
    rw [← swap]
    refine jensen x law hx q (by simpa only [mq]) (invG g)
      (fun i => by rw [inv,hg]; exact q0 i) s (fun z => call (move z) L s)
      (by fun_prop) ?_
    intro θ z hz
    obtain ⟨v,hv,e⟩ := follow θ z hz
    exact ⟨invG v, by rw [swap,e], fun i => by rw [inv,hv]; apply q1⟩

end OAI.AlgebraicGeometry.ZilberPink.Transport.Exterior
