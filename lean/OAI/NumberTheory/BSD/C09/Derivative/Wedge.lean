module

public import OAI.NumberTheory.BSD.C09.Derivative.Trial
public import OAI.NumberTheory.BSD.C09.Wave.Profile

/-! Linear wedge moments for a layer at vertex i: outgoing waveforms
to all j ≠ i are right translates at the same z. This allows directly
averaging in z against the layer profile. -/

noncomputable section
open Filter Topology MeasureTheory

namespace OAI.NumberTheory.BSD.C09.Derivative

variable {ι : Type} [DecidableEq ι] (i : ι)
variable {G : PhaseGroup}

@[expose] public section

def fan (v : ι → WaveSum) : WGraph ι where
  edge j k := if j = k then 0 else if j = i then v k else if k = i then star (v j) else 0
  diag j := ite_eq_left rfl
  rev j k := by
    rcases eq_or_ne j k with rfl | h
    · simp
    rcases eq_or_ne j i with rfl|hj
    · simp [h, h.symm]
    rcases eq_or_ne k i with rfl|hk
    · simp [h, h.symm]
    simp [hj, hk]

lemma fan_spoke {j} (h : j ≠ i) (v) : fan i v i j = v j := by
  simp [fan, h.symm]

lemma fan_off (v) {j k} (hj : j ≠ i) (hk : k ≠ i) : fan i v j k = 0 := by
  simp [fan, hj, hk]

def wedge (m : ι → M) : M →ₗ[ℝ] Frame ι where
  toFun x := (fun j k =>
    if j = k then 0
    else if j = i then m k * x
    else if k = i then flip (m j * x)
    else 0, 0)
  map_add' _ _ := by
    simp
    funext j k
    simp only [Pi.add_apply]
    split_ifs <;> simp [mul_add]
  map_smul' _ _ := by
    simp
    funext j k
    simp only [Pi.smul_apply]
    split_ifs <;> simp

def profileMom (P : Profile G) : M := (P.mass, P.comass, P.mixed, P.amp)

end

public lemma wedge_ray (v : ι → WaveSum) (z : Z G) :
    wedge i (info ∘ v) (ray z) = frame (fan i fun j => (v j).tr z) 0 := by
  simp [wedge, frame, fan]
  funext j k
  split_ifs <;> simp

public lemma continuous_wedge [Fintype ι] (x) : Continuous (fun m => wedge i m x) := by
  have cf : Continuous flip := flip.continuous_of_finiteDimensional
  refine Continuous.prodMk (continuous_pi (fun j => continuous_pi (fun k => ?_))) continuous_const
  split_ifs <;> fun_prop

public lemma profileMom_add (P Q : Profile G) :
    profileMom (P + Q) = profileMom P + profileMom Q := by simp [profileMom]

private lemma ray_integral (P : Profile G) :
    Integrable (fun z => P z • ray z) (κ G) ∧
    (∫ z, P z • ray z ∂κ G) = profileMom P := by
  have e (z) : P z • ray z = (P z, z.freq * P z, P z • z.mark, z.rho * P z) := by
    simp [ray, mul_comm]
  simp_rw [e]
  have h₁ := P.integrable_mark.prodMk P.integrable_rho
  have h₂ := P.integrable_freq.prodMk h₁
  refine ⟨P.integrable.prodMk h₂, ?_⟩
  rw [integral_pair P.integrable h₂, integral_pair P.integrable_freq h₁,
    integral_pair P.integrable_mark P.integrable_rho]
  rfl

/-- Average a limiting bound over the layer profile; no uniformity required. -/
public lemma Up.ray_average {f : ℕ → ℝ} {c : ℝ} {P : Profile G} {p : M →ₗ[ℝ] ℝ}
    (hne : P ≠ 0)
    (h : ∀ z, 0 < P z → Up f (P.mass * p (ray z) + c)) :
    Up f (p (profileMom P) + c) := by
  let l := p.toContinuousLinearMap
  obtain ⟨hint, he⟩ := ray_integral P
  change Up f (l (profileMom P) + c)
  rw [← he, ← l.integral_comp_comm hint]
  have hi := l.integrable_comp hint
  simp only [map_smul, smul_eq_mul] at hi ⊢
  refine Up.average P.nonneg ?_ P.integrable hi h
  by_contra! he
  exact hne (Profile.ext fun x => (he x).antisymm (P.nonneg _))

end OAI.NumberTheory.BSD.C09.Derivative
