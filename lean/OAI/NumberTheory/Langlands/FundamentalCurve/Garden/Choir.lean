module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Vertical
public import OAI.NumberTheory.Langlands.HeightActionAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Recognize
import OAI.NumberTheory.Langlands.MeanRide
import OAI.NumberTheory.Langlands.RenewalNarrow
import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.FocusProof
import OAI.NumberTheory.Langlands.WireSys.Sub.Intrinsic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleOptimization
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-! # Recognizing a vector -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Garden

open ArithmeticIntersections Arith ED
open scoped Ac

open scoped InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

/-- At invisible cuts the degree field is just bottom (useful when also
reading the data on visible cuts alone). -/
theorem invisible {R : Arith} [R.Coherent] (A : R.Bundle) (X : A.Cut) (h : ¬ A.Visible X) :
    A.d X = ⊥ :=
  Bundle.d_eq_bot.mpr (fun p => h p.visible)

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.NeutralTensor]
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {d : Type} [Fintype d]
variable {F : Parade P L G d}

variable {I : Type} {U : UFrame I}
variable {R₀ : Arith} {P₀ : PrimePlaces R₀} {m₀ : PrimeMotion P₀ G}
variable [R₀.NeutralTensor]
variable {p : Passage U (fun _ => R₀) R}
variable {X : Raise I m₀ false d}

local notation "H" => m.height s false
local notation "V" => m.heightRep s false

variable (p l m s X) in
/-- Conclusion: for every prescribed vector recognizable from reference
pairings at a mark, we have a lift to the code-interval height, intertwining
the orbit. Also records that the height representation is given by translation. -/
structure Recognition : Prop where
  terrain : Terrain l m s
  wire {Y : R.N} (p : R.wires.pred Y) : m.D.sub.mem p ↔ m.sample.Core (R.ofN Y) p
  action {Y : R.N} (p : R.wires.pred Y) (z : TimeGroup G) :
    m.D.eval z p = m.sample.act (R.ofN Y) z p
  visible (A : (m.horiz false).R.Bundle) (Y : A.Cut) :
    ((m.horiz false).realize.bundle A).Visible ((m.horiz false).realize.g.sub Y)
  genuine : (m.scalar s false).IsHeight { «H» := m.height s false, vec := m.D.sub.hvec s false }
  law : m.D.HeightLaw s false
  lift (x) (hx : Width.sq x ∈ realWidths)
      (a : TimeGroup G → s.H) (hc : Continuous a)
      (span : ∀ z, a z ∈ (Submodule.span ℝ
        {v | Reference X p s x v (fun z => ⟪a z, v⟫_ℝ)}).topologicalClosure)
      (norm : ∀ z, ‖a z‖ ^ 2 = z.scale * X.r (Width.sq x)) :
    ∃ v : H, (v : s.H) = a 1 ∧
      ∀ z, a z = (Real.sqrt z.scale : ℂ) • (show H from (V).ρ z⁻¹ v).val

open Filter Topology
open FundamentalCurve.Renewal

private theorem narrow (b : Terrain l m s) :
    ∃ g : ℕ → Profile G, Profile.Narrow g 1 ∧ ∀ n, l.SlotOK 0 (g n) := by
  obtain ⟨A,hA⟩ := (𝓝 (1 : TimeGroup G)).exists_antitone_basis
  choose g reg ok pos mass supp more using fun n =>
    b.prices.narrow_thin b.tape.pos (hA.mem n) zero_lt_one
  exact ⟨g,⟨pos,fun U h => (hA.eventually_subset h).mono fun n => (supp n).trans⟩,ok⟩

private theorem actSetup (b : Terrain l m s) : m.D.HeightSetup s false := by
  let := b.floor.ambient
  exact ⟨inferInstance,b.valid,inferInstance,b.floor.optimizer.D_scales,
    b.floor.optimizer.toAction.D_continuous, b.floor.form⟩

variable [Division.Laws] [PencilExtension.{0}]

private theorem bound (b : Terrain l m s) (r : Spring p l m s X F)
    {w f A x} (hf : l.SlotOK 0 f) (hp : 0 < f.mass)
    (ha : Bouquet m s realWidths F w f A) (hx : Width.sq x ∈ realWidths) :
    ‖m.D.sub.hvec s false A (asVector x)‖ ^ 2 ≤
      f.moment / f.mass * X.r (Width.sq x) := by
  let := b.floor.ambient
  refine (m.D.sub.norm_sq_hvec_le b.valid (r.gala.prices.horizontal hf hp ha) _).trans_eq ?_
  rw [r.gala.prices.gram hf hp ha hx, Complex.ofReal_re, r.shift hx]
  ring

theorem choir [HeightAPI] (b : Terrain l m s) (r : Spring p l m s X F) :
    Recognition l m s p X := by
  have set := actSetup b
  let := b.floor.ambient
  have act := b.floor.optimizer.toAction
  refine ⟨b,act.D_mem,fun p z => act.D_eval z p, ?_, m.D.sub.isHeight b.valid _,
    HeightAPI.law set,?_⟩
  · intro A Y
    let := b.floor.horiz.coherent
    let := b.floor.horiz.dense
    exact (b.floor.horiz.strong.visible_iff ..).mpr (A.visible_of_dense Y)
  intro x hx a hc span norm
  obtain ⟨g,tip,ok⟩ := narrow b
  choose A hA using fun n => r.gala.prices.bouquet 0 (ok n)
  have horiz n := r.gala.prices.horizontal (ok n) (tip.pos n) (hA n)
  let v n := m.D.sub.hvec s false (A n) (asVector x)
  have ok' z n := (r.gala.kit 0).slotOK_right (ok n) z
  have pos z n := (tip.right z).pos n
  let C z n := (A n).post (m.D.translate false z).bundleAF
  have hC z n : Bouquet m s realWidths F 0 ((g n).right z) (C z n) := by
    have h := (r.gala.wander.slot z 0 (ok n)).isoOn (fun _ _ => r.gala.wander.slot_iso z 0 (ok n) _)
    exact ⟨(set.horizontal (horiz n) z).pencil, (h.symm.mono (Set.subset_univ _)).trans
      ((hA n).iso.post _)⟩
  have e z n : (V).ride z (v n) = m.D.sub.hvec s false (C z n) (asVector x) :=
    (set.action (horiz n) _ z).symm
  have h := recognize_orbit g (H).subtypeₗᵢ (V).ride (V).ride_one hc _ span _ norm pos tip.support v
  obtain ⟨u,_,k⟩ := h (fun z n => by
      rw [e]
      intro y hy
      refine (congrArg (_ * ·) (r.mixed (ok' z n) (pos z n) (hC z n) hy).2).trans ?_
      rw [mul_div_cancel₀ _ (pos z n).ne']
      simp only [mul_comm])
    (fun z n => by rw [e]; exact bound b r (ok' z n) (pos z n) (hC z n) hx)
  refine ⟨u,?_,fun z => k z⟩
  rw [k, HilbRep.ride_one]
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Garden
