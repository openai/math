module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerBasic
public import OAI.Analysis.AsymptoticField.Flow.Definition
public import OAI.Analysis.AsymptoticField.Vector
import OAI.Analysis.AsymptoticField.Derivative
import OAI.Analysis.AsymptoticField.DirectionalJets


open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.Stress
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Set Analysis.AsymptoticField Metric Filter
open scoped Topology

variable [Scale]

/-! ## Coarse charges

`A`: cost for amplitudes and bandwidths.
`D`: additional factor on time bandwidth (typically ≤ 1) to account
for compression of the suffix.
-/

namespace Vortex

def priceDirs (A D : ℝ) : Set ((𝓡 × 𝓡) × AsymptoticVector3) :=
  (Metric.closedBall 0 (D / A) ×ˢ Metric.closedBall 0 A⁻¹) ×ˢ
    Metric.closedBall 0 A⁻¹

/-- Supplementary to `Evolving`. Includes the amplitude and support
bounds for `Raw.Window`. We allow joint jets to be given directly by
a solution on a stage. -/
structure Price (A D : ℝ) (L : Vortex) (p : 𝓡 × 𝓡) : Prop where
  large : 1 ≤ A
  jet (x : AsymptoticVector3) : JetBound (priceDirs A D) (Function.uncurry L) (p, x) A
  support : Function.support (L p) ⊆ Metric.closedBall 0 A
  safe (x : AsymptoticVector3) : (L p).a x ≠ 0 → A⁻¹ ≤ ‖(L p).W x‖

/-- Price directions restricted to time and space (stress frozen). -/
def priceBaseDirs (A D : ℝ) : Set (𝓡 × AsymptoticVector3) :=
  closedBall 0 (D / A) ×ˢ closedBall 0 A⁻¹

variable {A B D E : ℝ} {L : Vortex} {p : 𝓡 × 𝓡}

theorem priceDirs_subset (ha0 : 0 < A) (ha : A ≤ B) (hd : E ≤ D) (hD : 0 ≤ D) :
    priceDirs B E ⊆ priceDirs A D :=
  prod_mono (prod_mono
    (closedBall_subset_closedBall (div_le_div₀ hD hd ha0 ha))
    (closedBall_subset_closedBall (inv_anti₀ ha0 ha)))
    (closedBall_subset_closedBall (inv_anti₀ ha0 ha))

theorem priceBaseDirs_subset (ha : 0 < A) (hd : 0 ≤ D) {C} (l : A ≤ C) :
    priceBaseDirs C D ⊆ priceBaseDirs A D :=
  prod_mono (closedBall_subset_closedBall (div_le_div_of_nonneg_left hd ha l))
    (closedBall_subset_closedBall (inv_anti₀ ha l))

theorem Price.pos (i : Price A D L p) : 0 < A :=
  zero_lt_one.trans_le i.large

theorem Price.weaken (h : L.Price A D p) (ha : A ≤ B) (hd : E ≤ D) (hD : 0 ≤ D) :
    L.Price B E p where
  large := h.large.trans ha
  jet x := ((h.jet x).mono ha).mono_set (priceDirs_subset h.pos ha hd hD)
  support := h.support.trans (closedBall_subset_closedBall ha)
  safe x hx := (inv_anti₀ h.pos ha).trans (h.safe x hx)

theorem fix_date {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {s : 𝓡} {x : AsymptoticVector3} {C : ℝ} {u : 𝓡 × AsymptoticVector3 → X}
    (j : JetBound (priceBaseDirs A D) u (s, x) C)
    (ha : 0 < A) (hd : 0 ≤ D) :
    JetBound (closedBall 0 A⁻¹) (fun y => u (s, y)) x C :=
  j.right fun _ hm => ⟨mem_closedBall_self (div_nonneg hd ha.le), hm⟩

end Vortex

namespace Material
open Function Vortex

/-- A bill, including one time derivative not charged for compression. -/
structure Bill {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    (A D : ℝ) (u : 𝓡 × AsymptoticVector3 → X) (s : 𝓡) (x : AsymptoticVector3) : Prop where
  jet : JetBound (closedBall 0 (D / A) ×ˢ closedBall 0 A⁻¹) u (s, x) A
  lip : JetBound (closedBall 0 A⁻¹) (fun y => dirDerivWithin univ (1, 0) u (s, y)) x A

/-- Bills at date `s` on the whole spatial domain:
the fields themselves (vorticity, tangent, weight),
induced velocity, first variation of vorticity and of induced velocity. -/
structure Statements (A D : ℝ) (f : 𝓡 → Raw)
    (δω δb : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (s : 𝓡) : Prop where
  raw (x) : Bill A D (uncurry f) s x
  b (x) : Bill A D (fun p => (f p.1).b p.2) s x
  omega1 (x) : Bill A D (uncurry δω) s x
  b1 (x) : Bill A D (uncurry δb) s x

variable {A D : ℝ} {s : 𝓡}

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {u : 𝓡 × AsymptoticVector3 → X} {x : AsymptoticVector3}

theorem Bill.freeze (h : Bill A D u s x) (ha : 0 < A) (hd : 0 ≤ D) :
    JetBound (closedBall 0 A⁻¹) (fun y => u (s, y)) x A :=
  fix_date h.jet ha hd

theorem Bill.weaken (h : Bill A D u s x)
    (ha : 0 < A) (hd : 0 ≤ D) {B} (l : A ≤ B) : Bill B D u s x :=
  ⟨(h.jet.mono_set (priceBaseDirs_subset ha hd l)).mono l,
    (h.lip.mono_set (closedBall_subset_closedBall (inv_anti₀ ha l))).mono l⟩

end

theorem Statements.weaken {f δω δb} (h : Statements A D f δω δb s)
    (ha : 0 < A) (hd : 0 ≤ D) {B} (l : A ≤ B) : Statements B D f δω δb s :=
  ⟨fun x => (h.raw x).weaken ha hd l, fun x => (h.b x).weaken ha hd l,
    fun x => (h.omega1 x).weaken ha hd l, fun x => (h.b1 x).weaken ha hd l⟩

end Material

/-! ## Seeds and sparks -/

namespace Vortex

/-- Slice (fixed time) support in a germ at zero stress. -/
def Seed (L : Vortex) (s : 𝓡) (x : AsymptoticVector3) : Prop :=
  ∃ᶠ q : 𝓡 × AsymptoticVector3 in 𝓝 (0, x), L (s, q.1) q.2 ≠ 0

/-- Ignition support: ignores the tangent field. -/
def Spark (L : Vortex) (s : 𝓡) (x : AsymptoticVector3) : Prop :=
  ∃ᶠ q : 𝓡 × AsymptoticVector3 in 𝓝 (0, x), (L (s, q.1)).a q.2 ≠ 0 ∨ (L (s, q.1)).ω q.2 ≠ 0

section
variable {L M : Vortex} {s : 𝓡} {x : AsymptoticVector3}

theorem seed_of_base (h : L.base s x ≠ 0) : L.Seed s x :=
  fun hf => hf.self_of_nhds h

theorem seed_of_W (h : (L.base s).W x ≠ 0) : L.Seed s x :=
  seed_of_base fun hz => h (congrArg (fun r => r.2.1) hz)

theorem spark_of_a (h : (L.base s).a x ≠ 0) : L.Spark s x :=
  fun hf => hf.self_of_nhds (.inl h)

theorem spark_of_vort (h : (L.base s).ω x ≠ 0) : L.Spark s x :=
  fun hf => hf.self_of_nhds (.inr h)

theorem spark_of_omega1 (h : L.omega1 s x ≠ 0) : L.Spark s x := by
  intro hz
  have hc : ContinuousAt (fun σ : 𝓡 => (σ, x)) 0 :=
    continuousAt_id.prodMk continuousAt_const
  have e : (fun σ => (L (s, σ)).ω x) =ᶠ[𝓝 0] (fun _ => 0) :=
    (hc.eventually hz).mono fun _ he => not_ne_iff.mp fun h => he (.inr h)
  apply h
  rw [omega1, dirDerivWithin, fderivWithin_univ, e.fderiv_eq]
  simp

theorem Spark.seed (h : L.Spark s x) : L.Seed s x :=
  h.mono fun _ h₀ hz => h₀.elim
    (fun e => e (congrArg (fun r => r.2.2) hz))
    (fun e => e (congrArg Prod.fst hz))

theorem Seed.congr (h : L.Seed s x) (e : ∀ᶠ σ in 𝓝 0, L (s, σ) = M (s, σ)) : M.Seed s x :=
  h.mp (((continuous_fst.tendsto (0, x)).eventually e).mono fun _ h => by rw [h]; exact id)

theorem Spark.congr (h : L.Spark s x) (e : ∀ᶠ σ in 𝓝 0, L (s, σ) = M (s, σ)) : M.Spark s x :=
  h.mp (((continuous_fst.tendsto (0, x)).eventually e).mono fun _ h => by rw [h]; exact id)

theorem Seed.mem_of_closed (hx : L.Seed s x) {S} (c : IsClosed S)
    (h : ∀ᶠ σ in 𝓝 0, Function.support (L (s, σ)) ⊆ S) : x ∈ S :=
  c.mem_of_frequently_of_tendsto
    ((hx.and_eventually (continuousAt_id.fst.eventually h)).mono fun _ h => h.2 h.1)
    continuousAt_id.snd

end

/-! ## Transport at zero stress -/

/-- Total velocity at the base, with incident `v`. -/
def current (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (L : Vortex) (s : 𝓡) : AsymptoticVector3 → AsymptoticVector3 :=
  (L.base s).vel (v s) 1

/-- Existence of trajectories through seeds with controlled linear evolution. -/
def Carries (A : ℝ) (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (L : Vortex) (I : Set 𝓡) : Prop :=
  ∀ ⦃s t : 𝓡⦄, uIcc s t ⊆ I → ∀ ⦃x : AsymptoticVector3⦄, L.Seed s x →
    ∃ y, CTraj (L.current v) y (uIcc s t) ∧ y s = x ∧
      LinStable (clin (L.current v) y) s t A

def sail (L : Vortex) (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3) :=
  cflow (L.current v)

/-- Fates of the endpoint and variational derivative. -/
structure Arrival (L : Vortex) (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (s t : 𝓡) (x : AsymptoticVector3) : Prop where
  seed : L.Seed t (L.sail v s t x)
  spark : L.Spark s x → L.Spark t (L.sail v s t x)
  det : (jacobianWithin univ (L.sail v s t) x).det = 1
  weight : (L.base t).a (L.sail v s t x) = (L.base s).a x
  tangent : (L.base t).W (L.sail v s t x) =
    dirDerivWithin univ ((L.base s).W x) (L.sail v s t) x
  vort : (L.base t).ω (L.sail v s t x) =
    dirDerivWithin univ ((L.base s).ω x) (L.sail v s t) x

/-- Passage on an open time interval. The current generates a
regular flow near all the seed routes. On seeds, trajectories are
unique; the flow is reversible and transports the fields. -/
structure Passage (L : Vortex)
    (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (I : Set 𝓡) : Prop where
  interval : I.OrdConnected
  reg : RegularOn (Function.uncurry (L.current v)) (I ×ˢ univ)
  good {s t x} : s ∈ I → t ∈ I → L.Seed s x →
    GoodFlow (L.current v) s t x
  arrival {s t x} : s ∈ I → t ∈ I → L.Seed s x →
    L.Arrival v s t x
  back {s t x} : s ∈ I → t ∈ I → L.Seed s x →
    L.sail v t s (L.sail v s t x) = x
  speed {s t x} : s ∈ I → t ∈ I → L.Seed s x →
    HasDerivAt (fun u => L.sail v s u x) (L.current v t (L.sail v s t x)) t
  charts {s} : s ∈ I →
    ∃ U, IsOpen U ∧ I ×ˢ {x | L.Seed s x} ⊆ U ∧
      RegularOn (Function.uncurry (L.sail v s)) U

namespace Passage

variable {L : Vortex} {v : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {I : Set 𝓡}
variable (p : L.Passage v I) {s t : 𝓡} (hs : s ∈ I) (ht : t ∈ I)
include p hs

theorem travels : RegularOn (Function.uncurry (L.sail v s)) (I ×ˢ {x | L.Seed s x}) := by
  obtain ⟨_, _, i, r⟩ := p.charts hs
  exact r.mono i

include ht

theorem smooth {x} (hx : L.Seed s x) : RegularAt (L.sail v s t) x := by
  obtain ⟨_, o, i, r⟩ := p.charts hs
  exact (r.regAt (x := (t, x)) (o.mem_nhds (i ⟨ht, hx⟩))).comp
    (.prod (.const t) .id)

theorem persists_W {x} (h : (L.base s).W x ≠ 0) :
    (L.base t).W (L.sail v s t x) ≠ 0 := by
  intro hz
  have i := seed_of_W h
  have d := (p.arrival ht hs (p.arrival hs ht i).seed).tangent
  rw [p.back hs ht i, hz, dirDerivWithin_zero_dir] at d
  exact h d

theorem persists_vort {x} (h : (L.base s).ω x ≠ 0) :
    (L.base t).ω (L.sail v s t x) ≠ 0 := by
  intro hz
  have i := (spark_of_vort h).seed
  have d := (p.arrival ht hs (p.arrival hs ht i).seed).vort
  rw [p.back hs ht i, hz, dirDerivWithin_zero_dir] at d
  exact h d

theorem persists {y} (hy : CTraj (L.current v) y (uIcc s t))
    (h : (L.base s).ω (y s) ≠ 0) : (L.base t).ω (y t) ≠ 0 := by
  rw [(p.good hs ht (spark_of_vort h).seed).unique t right_mem_uIcc _ hy rfl]
  exact p.persists_vort hs ht h

end Passage
end Vortex
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
