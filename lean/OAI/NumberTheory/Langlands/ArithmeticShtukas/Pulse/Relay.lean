module

public import OAI.NumberTheory.Langlands.Digit.ShellAPI
public import OAI.NumberTheory.Langlands.EN.Batch
public import OAI.NumberTheory.Langlands.Fr.FramedAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PhysicalModel
public import OAI.NumberTheory.Langlands.EN.EvalGood
public import OAI.NumberTheory.Langlands.LatticeModifications.PlayedAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Console
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Listen
import OAI.NumberTheory.Langlands.Digit.Direct
import OAI.NumberTheory.Langlands.Digit.Project
import OAI.NumberTheory.Langlands.EN.BatchOps
import OAI.NumberTheory.Langlands.EN.EntropyHeat
import OAI.NumberTheory.Langlands.Fr.Shell
import OAI.NumberTheory.Langlands.EN.EvalGood.EvalBatch
import OAI.NumberTheory.Langlands.EN.EvalGood.EvalCalc
import OAI.NumberTheory.Langlands.LatticeModifications.Period.PPower

/-!
# Relays of digit meters from evaluations
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open LatticeModifications


open MeasureTheory EN Lab ArithmeticIntersections.Meters Digit

variable {Ω : Type} {G : Geo finiteKit} {H : Ω → Geo finiteKit} {p : Nat.Primes}

variable [MeasurableSpace Ω] [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : PhysicalModel p G} {F : ∀ i, PhysicalModel p (H i)}
    {reg : ∀ {A}, State G A → Prop}
    {π : ∀ i {A}, State G A → State (H i) A}

omit [CompactSpace Ω] [BorelSpace Ω] [IsProbabilityMeasure μ] in
lemma eval_eq (e : EvalGood G μ H reg π) {A} {x y : State G A}
    (hx : reg x) (hy : reg y) (h : ∀ i, π i x = π i y) : x = y := by
  have d := e.integral_dist_sq hx hy
  simpa [h] using d.symm

lemma Relay.valid [ShellAPI] [μ.IsOpenPosMeasure] {w : ℝ}
    (h : Relay M F reg π) (e : EvalGood G μ H reg π)
    (r : HasRate G w) (k : ∀ i, (F i).Valid w) : M.Valid w := by
  obtain ⟨i⟩ := μ.nonempty_of_neZero
  refine ⟨(k i).pos,r,?_,?_,?_⟩
  · intro D _
    have v := h D _ (physical ..).valid_std
    constructor
    · exact eval_eq e v.1 (e.reg_zero _) (fun i => by
        rw [v.2,((k i).laws D).std,e.eval_zero])
    · intro t U hu
      obtain ⟨ru,eu⟩ := h D U hu
      obtain ⟨rd,ed⟩ := h D _ ((physical ..).valid_delta t hu)
      exact eval_eq e rd (e.reg_warm _ ru) (fun i => by
        rw [ed,e.eval_warm _ _ ru,eu,((k i).laws D).delta _ hu])
    · intro U V hu hv
      obtain ⟨ru,eu⟩ := h D U hu
      obtain ⟨rv,ev⟩ := h D V hv
      rw [← e.integral_dist_sq ru rv]
      simp [eu,ev, fun i => ((k i).laws D).dSq hu hv]
    · intro U hu
      obtain ⟨ru,eu⟩ := h D U hu
      rw [← e.integral_lon ru]
      simp [eu, fun i => ((k i).laws D).lon hu]
    · exact (r _).trans (((k i).hasRate _).symm.trans ((k i).laws D).rate)
  · intro D E _ _ U V hu hv
    have : PPower p (D.prod E) := inferInstanceAs (PPower p (D × E))
    obtain ⟨ru,eu⟩ := h D U hu
    obtain ⟨rv,ev⟩ := h E V hv
    obtain ⟨rd,ed⟩ := h (D.prod E) _ (IsShellOn.direct hu hv)
    exact eval_eq e rd (e.reg_tens ru rv) (fun i => by
      rw [ed,e.eval_tens _ ru rv,eu,ev]; exact (k i).direct _ _ hu hv)
  · intro D E _ f U hu
    have : PPower p E := PPower.of_surjective f.toAddMonoidHom f.surjective
    obtain ⟨ru,eu⟩ := h D U hu
    obtain ⟨rp,ep⟩ := h E (project f U) (IsShellOn.project hu f.surjective)
    exact eval_eq e rp (e.reg_push _ ru) (fun i => by
      rw [ep,e.eval_push _ _ ru,eu]; exact (k i).project _ _ f hu)

omit [MeasurableSpace Ω] [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω] in
lemma Relay.point [Fr.API p.val] [ShellAPI]
    (h : Relay M F reg π)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (Z : Traj.Env p ι) {N : ℝ → Fr p.val ι} {t : ℝ}
    (b : Fr.Bounds Z.g Z.b N t) (ht : 0 ≤ t) :
    reg (Z.point M N t) ∧ ∀ i, π i (Z.point M N t) = Z.point (F i) N t := by
  have : PPower p.val Z.lab :=
    inferInstanceAs (PPower p.val (Period.Rel Z.g Z.b))
  exact h Z.lab _ (b.path_valid ht)

lemma batch_heat {K : LabelKit} {I : Type*} {G : I → Geo K} (b : Batch G) {A B}
    {x : ∀ i, State (G i) A} (h : b.mark x) (p : Piece A B) (t : ℝ) :
    b.mark (fun i => heat p (x i) t) := by
  apply b.ray _ h
  intro s hs
  simpa only [readDir_ray _ _ hs] using b.readLine p s

lemma eval_heard [μ.IsOpenPosMeasure] {A : Lab finiteKit}
    (e : EvalGood G μ H reg π) (D : ALab finiteKit) (z : A → D) (t : ℝ)
    {x : State G D.lab} {y : State G A} (hx : reg x) (hy : reg y) :
    Heard D z t x y ↔ ∀ i, Heard D z t (π i x) (π i y) := by
  let b := e.batch
  let g := (shear D ⟨z, True.intro⟩).symm
  have a := batch_heat b (b.push g (b.tens (b.zero _) (e.mark_orbit hx))) (.snd ..) t
  have c := b.tens (e.mark_orbit hy) (b.anchor D.lab t)
  have ha : ∀ i, π i (heat (.snd ..) (listen D z x) t) =
      heat (.snd ..) (listen D z (π i x)) t := a.2
  have hc : ∀ i, π i (y ⊗ₑ anchor G D.lab t) = π i y ⊗ₑ anchor _ D.lab t := c.2
  unfold Heard
  constructor
  · intro h i
    rw [← ha,h,hc]
  · intro h
    exact eval_eq e a.1 c.1 (fun i => (ha i).trans ((h i).trans (hc i).symm))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
