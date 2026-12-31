module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.EngineAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Inputs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Choose
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Plan.Cash
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Run

/-!
# Secant funding
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine

open Filter

variable [VerticalSystem] [TestAPI] [Mask.API] [PressureLemma] [CreditsLemma] [ZeroLemma]

section
variable {I J W L : Type} {K : GField}
variable [Fintype I] [Fintype J] [Nonempty J] [Fintype W] [Nonempty W] [Finite L]
variable {s : OC.Scale} {f : Oscillator.Frame s} {N : Type} [Nontrivial N]
variable {X : Framed f N} {R : Regulator X.samples} [R.Law]

private lemma Plan.Valid.blend {p : Plan I J W L K} (hp : p.Valid)
    (tr : Transfer X R) (a : Apt N) (hw : p.w ∈ Set.Icc 0 1)
    {q} (hq : q ∈ p.o.good) (i : X.sample q) :
    (X.samples.loc q i).D.Blend (.pair _ hw)
      ((p.center X.samples a p.δ q i).shift ↑(-p.cost))
      (fun b => if b then R.draw p.r (p.measured X.samples a) q i
        else p.center X.samples a 0 q i) := by
  rw [Plan.cost, ← add_assoc]
  refine approximate R p.r hw hp.total q i _ _ ?_
  intro ε he
  have get {P : Index → Prop} (h : ∀ᶠ z in runs, P z) : ∃ z, P z := by
    obtain ⟨a,ha⟩ := (eventually_curry_iff.mp h).exists
    obtain ⟨b,hb⟩ := (eventually_curry_iff.mp ha).exists
    obtain ⟨c,hc⟩ := hb.exists
    exact ⟨_, hc⟩
  obtain ⟨z,hm,hl,hs⟩ := get ((hp.mid_step X a hq i he).and
    ((hp.left_step X a hq i he).and ((eventually_all_finite p.r.E.finite_toSet).mpr
      (fun _ h => hp.measure_step X a h he))))
  refine ⟨p.billUnit f z, _,_,
    X.samples.mix (fun q => p.implementation X a (.meas q) z), ?_, hm,hl,hs⟩
  exact hp.raw_blend tr a z.band z.k z.n (CreditsLemma.credits hp hq _ _ _ _) i


private lemma Job.OK.funded {j : Job I J W L K} (hj : j.OK)
    (tr : Transfer X R) (a : Apt N) :
    R.Asym j.r j.o.good (j.center X.samples a) (j.measured X.samples a)
      (j.o.fee j.m) := by
  intro ε he
  obtain ⟨e,hpos,hsmall⟩ : ∃ e : ℝ, 0 < e ∧ Fintype.card I * (5 * e) ≤ ε := by
    have hk : 0 ≤ (Fintype.card I : ℝ) := Nat.cast_nonneg _
    refine ⟨ε / (5 * Fintype.card I + 1), by positivity, ?_⟩
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  filter_upwards [hj.choose hpos] with δ hδ
  obtain ⟨p,rfl,rfl,rfl,hp⟩ := hδ
  intro hw q hq i
  refine (hp.blend tr a hw hq i).mono
    (Probe.shift_mono le_rfl (EReal.coe_le_coe ?_)) (fun _ => le_rfl)
  rw [hp.cost_eq]
  exact neg_le_neg (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsmall) hp.δ_pos.le)

end

theorem build : EngineAPI where
  engine tr := ⟨by
    intro I J W L _ _ _ _ _ _ K a m y hy hm r γ t o ho ht hγ hs
    exact Job.OK.funded (j := ⟨m,y,o,r,γ,t⟩) ⟨hm,hy,ho,ht,hγ,hs⟩ tr a⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine
