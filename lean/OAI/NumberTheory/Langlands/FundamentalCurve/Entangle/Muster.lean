module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.RawBase.Crew
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.ReleaseThm

@[expose] public section

open Set Filter Matrix Topology
open scoped Matrix.Norms.Elementwise BigOperators
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

namespace RawBase
open Gap
variable {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
variable {n : ℕ}
variable {κ : Fin 2 → ℝ} {K ε : ℝ}


variable {R : RawBase C} {j : Type} [Fintype j]

namespace Batch

variable (b : R.Batch j)

structure Slot (R : RawBase C) (j : Type) where
  m : ℕ
  G : FlagChain (Sb (bipro R.X)) m
  good : R.P.chart.Good G
  adapter : Adapter R.I j

def slot (ω : b.Ω) : Slot R j := ⟨_,b.G ω,b.good ω,b.adapter ω⟩

def gather {Ω : Type} [Fintype Ω] [Nonempty Ω] (f : Ω → Slot R j) : R.Batch j :=
  ⟨Ω,_,fun ω => (f ω).G,fun ω => (f ω).good,fun ω => (f ω).adapter⟩

variable (c : R.Batch j)

def midpoint : R.Batch j :=
  gather fun w : Bool × b.Ω × c.Ω => if w.1 then b.slot w.2.1 else c.slot w.2.2

omit [Fintype j] in
lemma midpoint_mean {E : Type} [AddCommGroup E] [Module ℝ E] [Module ℚ≥0 E]
    (f : Slot R j → E) :
    (𝔼 ω, f ((b.midpoint c).slot ω)) =
      (1/2:ℝ) • ((𝔼 ω, f (b.slot ω)) + (𝔼 ω, f (c.slot ω))) := by
  change (𝔼 w : Bool × b.Ω × c.Ω,
    f (if w.1 then b.slot w.2.1 else c.slot w.2.2)) = _
  rw [expect_prod,expect_bool]
  simp [expect_prod]

lemma midpoint_state (κ) :
    (b.midpoint c).state κ = (1/2:ℝ) • (b.state κ + c.state κ) := by
  rw [state,state,state,← smul_add,smul_comm (1/2:ℝ)]
  exact congrArg (R.mass⁻¹ • ·) (b.midpoint_mean c fun s =>
    via (s.adapter.map R.wire) (R.P.chart.state κ R.P.e s.G))

lemma midpoint_centered (hb : b.Centered) (hc : c.Centered) :
    (b.midpoint c).Centered := by
  intro x
  let f (s : Slot R j) := R.P.chart.deg ⊤ (probe 0 (s.adapter.map R.wire 0 *ᵥ x))
  exact (b.midpoint_mean c f).trans (by
    rw [show (𝔼 ω, f (b.slot ω)) = 0 from hb x,
      show (𝔼 ω, f (c.slot ω)) = 0 from hc x,zero_add,smul_zero])

end Batch

lemma convex_results (R : RawBase C) (κ) (B : Set (Matrix (PortHalf R.I) j ℝ)) :
    Convex ℝ (closure (R.results κ B)) := by
  apply convex_cl_mid
  rintro _ ⟨b,hb,hB,rfl⟩ _ ⟨c,hc,hB',rfl⟩
  refine ⟨_,b.midpoint_centered c hb hc,?_,b.midpoint_state c κ⟩
  rintro ⟨_|_,u,v⟩
  · exact hB' v
  · exact hB u

namespace Crew

variable (c : R.Crew n) (A D : Matrix (Fin n) j ℝ)

def batch (d : Sample R.I n → Matrix (PortHalf R.I) j ℝ) : R.Batch j :=
  ⟨_,c.m,c.G,c.good,fun ω => ⟨R.pad ω * A,d ω⟩⟩

lemma batch_centered (h : R.Raw κ K n ε) (d) : (c.batch A d).Centered := by
  intro x
  change (𝔼 ω : Sample R.I n, R.P.chart.deg ⊤
    (probe 0 ((Adapter.mk (R.pad ω * A) (d ω)).map R.wire 0 *ᵥ x))) = _
  simpa [jack,← mulVec_mulVec] using h.centered (atSign 0 (A *ᵥ x))

lemma batch_state (κ) :
    (c.batch A (fun ω => R.pad ω * D)).state κ = finalVia A D (c.state κ) := by
  rw [state,map_smul,map_expect_real]
  change R.mass⁻¹ • (𝔼 ω : Sample R.I n, via
    ((Adapter.mk (R.pad ω * A) (R.pad ω * D)).map R.wire) (c.ticket κ ω)) = _
  congr 1
  refine Finset.expect_congr rfl (fun ω _ => ?_)
  rw [finalVia,via_via]
  congr 2
  funext b
  simp [jack,Adapter.map,Matrix.mul_assoc,signedMap_mul_atPort,apply_ite (R.pad ω * ·)]

lemma continuous_batch [EnergyTheory.{0}] (h : R.Raw κ K n ε) :
    Continuous (fun d => (c.batch A d).state κ) := by
  change Continuous fun d : Sample R.I n → Matrix (PortHalf R.I) j ℝ => R.mass⁻¹ • (𝔼 ω : Sample R.I n, via
    ((Adapter.mk (R.pad ω * A) (d ω)).map R.wire) (c.ticket κ ω))
  simp only [expect_real]
  apply Continuous.fun_const_smul
  apply Continuous.fun_const_smul
  refine continuous_finsetSum _ fun ω _ => ?_
  exact (EnergyTheory.legal h.regular.ax (c.good ω)).continuous_via.comp
    ((Adapter.continuous_map_B _ _).comp (continuous_apply ω))

lemma in_results [EnergyTheory.{0}] (h : R.Raw κ K n ε)
    {B : Set (Matrix (PortHalf R.I) j ℝ)} (hB : Dense B) :
    finalVia A D (c.state κ) ∈ closure (R.results κ B) := by
  let S := Set.pi (univ : Set (Sample R.I n)) (fun _ => B)
  have dense : Dense S := dense_pi univ (fun _ _ => hB)
  have map : MapsTo (fun d => (c.batch A d).state κ) S (R.results κ B) :=
    fun d hd => ⟨_,c.batch_centered A h _,fun ω => hd ω trivial,rfl⟩
  rw [← c.batch_state]
  exact map.closure (c.continuous_batch A h) (dense _)

end Crew
end RawBase

theorem muster [ExtractionAPI] [EnergyTheory.{0}] [Gap.GapTheory] : EntangleAPI := by
  constructor
  intro C _ _ _ κ hκ K hK I u n R hn hR m a ha B hB
  obtain ⟨α,hα,law⟩ := Gap.GapTheory.gap _ hK
  have par : Params κ α := by
    obtain ⟨i,hi⟩ := (hR _ zero_lt_one).exists
    exact ⟨fun b => (hi.regular.ax.coeff b).1,hκ,hα⟩
  refine release (S:=fun i => (R i).crewBank κ (n i) α) (L:=2) par u hn ?_ ?_ ha
  · intro η hp
    obtain ⟨δ,hδ,l⟩ := law η hp
    obtain ⟨ε,he,hle⟩ := exists_between
      (show 0 < min 1 (min (δ/(16*170)) (η/((1+‖κ‖)*170))) by positivity)
    rw [lt_min_iff,lt_min_iff,
      lt_div_iff₀ (by norm_num : (0:ℝ) < 16*170),
      lt_div_iff₀ (by positivity : 0 < (1+‖κ‖)*170)] at hle
    filter_upwards [hR ε he] with i hi
    exact hi.ready l he hle.1.le (by linarith) (by linarith)
  · filter_upwards [hR _ zero_lt_one] with i hi
    refine ⟨RawBase.convex_results .., ?_⟩
    rintro A D _ ⟨c,_,rfl⟩
    exact c.in_results A D hi (hB i)

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
