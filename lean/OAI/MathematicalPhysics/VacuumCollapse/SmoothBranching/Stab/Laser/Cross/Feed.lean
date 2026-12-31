module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Shard

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Input to the crossing construction

Compared to the slow background and transport input of `Cross.Input`, we allow a single
extra fast phase on any open pieces where it is present. The zero-order coefficient acts
at a large scale. This is possible due to its rank-one form (from principal-coefficient
variation) and phase translation. The contract here is the shard construction under the
corresponding coefficient conditions.

This is the common WKB tool for Hm3 including line/tip crossing, also used with no fast data.

* `z` has coordinates (auxiliary time, spacetime); `y` has coordinates (θ, auxiliary
  time, spacetime). The fast variable θ takes the value KΦ(x).
* Our input conditions only refer to local data along the short motion. Include the
  *entire* halo of each point of the central path on the under sheet. On the actual
  sheet use a lower (matching) part and a band part as in the window calculus.
* The mask is for going between the sheets in test construction (e.g. at a tip).
* We allow an arbitrary infinitesimal laser power loss regime set by `δ`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix

open Filter Topology Ultra WJ
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {E : Type*} {ι : Type}

/-! ## Slow data -/

structure Slow (ι : Type) where
  a : Pair (Mat 4 4)
  b : Pair (Fin 4 → Matrix ι ι ℂ)
  c : Pair (Matrix ι ι ℂ)

/-- Lengths in spacetime, skipping auxiliary time (on the band). -/
def Window.slen (W : Window) : Hy (V 5 → V 4) :=
  fun z i => W.L z i.succ

/-- Slow background, with alignment. -/
structure Background [Fintype ι] (W : Window) (S : Slow ι) : Prop where
  symm : W.Holds fun i z => (S.a i z).IsSymm
  a : W.Bounds .base 1 W.w S.a
  b : W.Bounds .base 1 W.w1 S.b
  c : W.Bounds .base 1 W.w2 S.c
  aligned (z : Hy (V 5)) (_ : W.Band z) (i j : Fin 4) :
    W.ScaledAt .base (W.slen z i * W.slen z j / W.d z) (fun y => S.a true y i j) z

/-! ## Fast data

Deviation from slow. True sheet only. Vanishes as a germ unless active (in the band).

* `a`, `b`, `c` are tame parts of coefficients; for the potential subtract first
  the rank-one part `K * ∂θZ * ℓ`.
* No estimates or regularity required for `Φ` or `ℓ` outside the active set.
* In the absence of fast data all deviations can be taken zero, with no active set.
-/

structure Fast (ι : Type) where
  period : ℝ
  active : Hy (V 5 → Prop)
  Φ : Hy (V 4 → ℝ)
  a : Hy (V 6 → Mat 4 4)
  b : Hy (V 6 → Fin 4 → Matrix ι ι ℂ)
  c : Hy (V 6 → Matrix ι ι ℂ)
  Z : Hy (V 6 → ι → ℂ)
  ℓ : Hy (V 5 → ι → ℂ)

/-- Germ condition, uniform in θ. -/
def Over (z : Hy (V 5)) (p : Hy (V 6 → Prop)) : Prop :=
  Ev (∀ᶠ w in 𝓝 z, ∀ θ, p (tx θ w))

def OverPeriodic (d : ℝ) (z : Hy (V 5)) (f : Hy (V 6 → E)) : Prop :=
  Ev (∀ᶠ w in 𝓝 z, Function.Periodic (fun θ => f (tx θ w)) d)

/-- Scaled bounds on the entire fiber, ordinary scale in θ. -/
def Fiber [NormedAddCommGroup E] [NormedSpace ℝ E] (W : Window) (z : Hy (V 5))
    (b : Budget) (r : Hy ℝ) (f : Hy (V 6 → E)) : Prop :=
  ∀ θ : Hy ℝ, AllJetAt b r (fun y => f (tx θ z + tx 1 (W.L z) * y)) 0

abbrev Duo (E : Type*) := Hy (Bool → V 6 → E)

def addFast [Add E] (f : Pair E) (g : Hy (V 6 → E)) : Duo E :=
  fun i y => if i then f i (sp y) + g y else f i (sp y)

namespace Fast

def covΦ (f : Fast ι) : Hy (V 5 → V 4) :=
  fun z => grad f.Φ (sp z)

def a' (f : Fast ι) (S : Slow ι) : Duo (Mat 4 4) :=
  addFast S.a f.a

def b' (f : Fast ι) (S : Slow ι) : Duo (Fin 4 → Matrix ι ι ℂ) :=
  addFast S.b f.b

def c' (f : Fast ι) (S : Slow ι) : Duo (Matrix ι ι ℂ) :=
  addFast S.c f.c

/-- Full model coefficients. -/
def model (f : Fast ι) (ω : Scale) (S : Slow ι) : Duo (LC ι ℂ) :=
  fun i y =>
    (f.a' S i y, f.b' S i y, f.c' S i y +
      (if i then ω.K • Matrix.vecMulVec (pd 0 f.Z y) (f.ℓ (sp y)) else 0))

def physical (f : Fast ι) (ω : Scale) (S : Slow ι) : Pair (LC ι ℂ) :=
  fun i z => f.model ω S i (tx (ω.K * f.Φ (sp z)) z)

/-- Translation-mode defect. At a fixed auxiliary time test the equation in
spacetime, allowing arbitrary angle offset. -/
def translation [Fintype ι] (f : Fast ι) (ω : Scale) (S : Slow ι) : Hy (V 6 → ι → ℂ) :=
  fun y =>
    let z := sp y
    let x := sp z
    let u x' := f.Z (tx (y 0 + ω.K * (f.Φ x' - f.Φ x)) (tx (z 0) x'));
    -(f.model ω S true y).resid (j2 u x)

end Fast

variable [Fintype ι]

structure QuietAt (f : Fast ι) (z : Hy (V 5)) : Prop where
  a : Over z fun y => f.a y = 0
  b : Over z fun y => f.b y = 0
  c : Over z fun y => f.c y = 0
  Z : Over z fun y => f.Z y = 0

structure ActiveAt (ω : Scale) (W : Window) (δ : Hy ℝ) (S : Slow ι) (f : Fast ι)
    (z : Hy (V 5)) : Prop where
  symm : Over z fun y => (f.a y).IsSymm
  periodic_a : OverPeriodic f.period z f.a
  periodic_b : OverPeriodic f.period z f.b
  periodic_c : OverPeriodic f.period z f.c
  periodic_Z : OverPeriodic f.period z f.Z
  phase : W.ScaledAt .base 1 (fun w => f.Φ (sp w) - f.Φ (sp z)) z
  a : Fiber W z ω.sub (ω.K⁻¹ * δ * W.w z) f.a
  b : Fiber W z ω.sub (δ * W.w1 z) f.b
  c : Fiber W z ω.sub (W.w2 z) f.c
  Z : Fiber W z ω.sub (δ * W.w z) f.Z
  ℓ : W.ScaledAt ω.sub (1 / W.d z ^ 2) f.ℓ z
  eik : Fiber W z ω.sub (ω.K⁻¹ / W.d z)
    (fun y => f.covΦ (sp y) ⬝ᵥ f.a' S true y *ᵥ f.covΦ (sp y))
  translate : Fiber W z ω.sub (δ * W.w1 z) (f.translation ω S)

structure Signal (ω : Scale) (P : Passage) (W : Window) (δ : Hy ℝ)
    (S : Slow ι) (f : Fast ι) : Prop where
  small : Mid ω δ
  period_pos : 0 < f.period
  low (z : Hy (V 5)) : W.Low z → Ev (¬f.active z)
  launch (z : Hy (V 5)) : W.Here true z → Ev (z 0 = 0) → Ev (¬f.active z)
  inactive (z : Hy (V 5)) : W.Here true z → Ev (¬f.active z) → QuietAt f z
  active (z : Hy (V 5)) : W.Band z → Ev (f.active z) → ActiveAt ω W δ S f z
  transverse (z : Hy (V 5)) : W.Band z → Ev (f.active z) →
    1 ≲ W.d z * (P.p (z 0) ⬝ᵥ S.a true z *ᵥ f.covΦ z)

/-! ## Evaluation data

Use a mask to extend tests from the two sheets to a single sheet.
On non-tip passages one can use the constant mask one. Through a tip,
the mask can cut off a modification at some negligible depth.

Around the edge of the evaluation set `F`, and in complementary patches,
the mask is only needed for smoothness and derivative estimates.
-/

/-- Use the under sheet here independently of matching the equation. -/
def Below (W : Window) (χ : Hy (V 5 → ℝ)) (z : Hy (V 5)) : Prop :=
  W.Low z ∨ Ev (χ =ᶠ[𝓝 z] fun _ => 0)

structure Patch (P : Passage) (W : Window) (χ : Hy (V 5 → ℝ)) (L : Set ℕ) : Prop where
  cover (z : Hy (V 5)) : P.Halo z → Below W χ z ∨ W.Band z
  scaled (z : Hy (V 5)) : P.Halo z → W.Band z → W.ScaledAt .base 1 χ z
  transition (z : Hy (V 5)) : P.Halo z → W.Band z →
    Ev (χ =ᶠ[𝓝 z] fun _ => 1) ∨ Below W χ z ∨ W.d z ≺ 1
  weight (z : Hy (V 5)) : P.Halo z → W.Band z →
    ∀ n ∈ L, W.w z ≲ W.d z ^ (n + 5)

/-- The mask is compatible with using this sheet for the equation:
either nominally use this sheet here, or the depth is negligible. -/
def Allows (ω : Scale) (W : Window) (χ : Hy (V 5 → ℝ)) (i : Bool) (z : Hy (V 5)) :
    Prop :=
  if i then W.Band z ∧ (Ev (χ =ᶠ[𝓝 z] fun _ => 1) ∨ W.d z ≺[ω.poly] 1)
  else Below W χ z ∨ (W.Band z ∧ W.d z ≺[ω.poly] 1)

def Modeled (ω : Scale) (P : Passage) (W : Window) (χ : Hy (V 5 → ℝ))
    (L : Set ℕ) (F : Hy (Set (V 4)))
    (models : Pair (LC ι ℂ)) (e : Hy (V 4 → LC ι ℂ)) : Prop :=
  ∀ z : Hy (V 5), P.Halo z → Ev (sp z ∈ F) → ∀ n ∈ L,
    ∃ i, Allows ω W χ i z ∧ TinyJet ω (n+2) (fun y => e (sp y) - models i y) z

/-! ## Output details

In addition to the shard we want symbol bounds at all orders where
no fast correction is needed. -/

/-- At a quiet point on the band. Also controls comoving time derivatives. -/
structure Rest (ω : Scale) (W : Window) (L : Set ℕ) (w : Hy (Wavelet ι))
    (z : Hy (V 5)) : Prop where
  clean : 1 ≲ W.d z → Clean ω w z
  r (n : ℕ) (_ : n ∈ L) (l : List (Fin 5)) (_ : l.length ≤ n+2) :
    W.ScaledAt ω.sub 1 (pds l w.r) z
  φ (n : ℕ) (_ : n ∈ L) (l : List (Fin 5)) (_ : l.length ≤ n+2) :
    Ev (z ∈ tsupport w.r) → W.ScaledAt ω.sub 1 (pds l w.φ) z

/-- Slow-flow geometry input (as furnished by readiness of the passage). -/
def Passable (W : Window) (P : Passage) (a : Pair (Mat 4 4))
    (ξ : Hy (V 4 → ℝ)) (b : Budget) (c : Hy (V 4 → ι → ℂ)) : Prop :=
  ∃ (core : Bool → Hy (V 5) → Prop) (φ : Pair ℝ),
    let W' := { W with core }
    W'.Tight P ∧ W'.Eikonal P a ξ φ ∧ W'.Transports P.σ b (velocity a φ) c

class Crossing : Prop where
  build {ι : Type} [Fintype ι] {ω : Scale} {P : Passage} {W : Window}
      {δ b : Hy ℝ} {S : Slow ι} {ξ : Hy (V 4 → ℝ)}
      {c : Hy (V 4 → ι → ℂ)} {f : Fast ι}
      {τ : Bool} {χ : Hy (V 5 → ℝ)} {L : Set ℕ} {F : Hy (Set (V 4))}
      {e : Hy (V 4 → LC ι ℂ)}
      (hb : Mid ω b) (hc : Kick ω.sub (P.x 0) c)
      (hp : P.Good) (hn : W.Normal) (hf : τ = true → W.Flat)
      (hs : Background W S)
      (hg : Passable W P S.a ξ ω.sub c)
      (hsig : Signal ω P W δ S f)
      (hχ : Patch P W χ L)
      (hm : Modeled ω P W χ L F (f.physical ω S) e) :
    ∃ w, Shard ω P τ L F e b ξ c w ∧
      (∀ z : Hy (V 5), P.Halo z → Below W χ z → Clean ω w z) ∧
      (∀ z : Hy (V 5), P.Halo z → W.Band z → Ev (¬f.active z) → Rest ω W L w z)

/-! ## No fast data -/

variable {ω : Scale} {P : Passage} {W : Window} {b : Hy ℝ}
variable {ξ : Hy (V 4 → ℝ)} {c : Hy (V 4 → ι → ℂ)}
variable {S : Slow ι} {τ : Bool} {χ : Hy (V 5 → ℝ)}
variable {L : Set ℕ} {F : Hy (Set (V 4))} {e : Hy (V 4 → LC ι ℂ)}

def Slow.models (S : Slow ι) : Pair (LC ι ℂ) :=
  fun i z => (S.a i z, S.b i z, S.c i z)

private def quiet (ι : Type) : Fast ι :=
  ⟨1, fun _ => False, fun _ => 0, fun _ => 0, fun _ => 0,
   fun _ => 0, fun _ => 0, fun _ => 0⟩

private theorem quiet_signal (hb : Mid ω b) : Signal ω P W b S (quiet ι) where
  small := hb
  period_pos := one_pos
  low _ _ := .of_forall id
  launch _ _ _ := .of_forall id
  inactive _ _ _ := by constructor <;> exact Ev.of_forall (Eventually.of_forall fun _ _ => rfl)
  active _ _ h := (ev_const.mp h).elim
  transverse _ _ h := (ev_const.mp h).elim

omit [Fintype ι] in
private theorem quiet_models :
    Eq (α := Pair (LC ι ℂ)) ((quiet ι).physical ω S) S.models := by
  funext k i z
  simp [Fast.physical, Fast.model, quiet, Fast.a', Fast.b', Fast.c', addFast, Slow.models]

theorem Crossing.slow [Crossing]
    (hb : Mid ω b) (hc : Kick ω.sub (P.x 0) c)
    (hp : P.Good) (hn : W.Normal) (hf : τ = true → W.Flat)
    (hs : Background W S)
    (hg : Passable W P S.a ξ ω.sub c)
    (hχ : Patch P W χ L)
    (hm : Modeled ω P W χ L F S.models e) :
    ∃ w, Shard ω P τ L F e b ξ c w ∧
      (∀ z : Hy (V 5), P.Halo z → Below W χ z → Clean ω w z) ∧
      (∀ z : Hy (V 5), P.Halo z → W.Band z → Rest ω W L w z) := by
  rw [← quiet_models (ω := ω)] at hm
  obtain ⟨w, hw, hc, hr⟩ := Crossing.build hb hc hp hn hf hs hg (quiet_signal hb) hχ hm
  exact ⟨w, hw, hc, fun z hz h => hr z hz h (.of_forall id)⟩

/-! ## Ordinary passages -/

/-- Simple window as in the case without a wedge-tip crossing. -/
structure Ordinary (P : Passage) (W : Window) : Prop where
  under : W.under = P.Halo
  band : Eq (α := Hy (V 5 → Prop)) W.band (fun _ => True)
  d : Eq (α := Hy (V 5 → ℝ)) W.d (fun _ => 1)
  w : Eq (α := Hy (V 5 → ℝ)) W.w (fun _ => 1)
  L : Eq (α := Hy (V 5 → V 5)) W.L (fun _ => 1)

namespace Ordinary

variable (h : Ordinary P W)
include h

theorem flat : W.Flat := by
  intro z _
  simp only [h.d, h.w, h.L]
  exact .of_forall ⟨trivial, trivial, trivial⟩

theorem normal : W.Normal := by
  intro z _
  constructor <;> simp only [h.d, h.w, h.L, one_pow, Pi.one_apply]
  · exact .of_forall one_pos
  · exact .rfl
  · exact .of_forall one_pos
  · exact .rfl
  · exact fun _ => .of_forall one_pos
  · exact fun _ => .rfl
  · exact fun _ => .rfl

theorem to_band {z : Hy (V 5)} (hz : P.Halo z) : W.Band z := by
  simp only [Window.Band, h.under, h.band]
  exact ⟨hz, .of_forall trivial⟩

theorem patch : Patch P W (fun _ => 1) L where
  cover _ hz := Or.inr (h.to_band hz)
  scaled _ _ _ := AllJetAt.const (.const _)
  transition _ _ _ := Or.inl (.of_forall .rfl)
  weight _ _ _ n _ := by simp only [h.w, h.d, one_pow]; exact .rfl

theorem allows (ω : Scale) {z : Hy (V 5)} (hz : P.Halo z) :
    Allows ω W (fun _ => 1) true z :=
  ⟨h.to_band hz, .inl (.of_forall .rfl)⟩

theorem scaledAt [NormedAddCommGroup E] [NormedSpace ℝ E] {z : Hy (V 5)}
    {b : Budget} {r : Hy ℝ} {f : Hy (V 5 → E)} (hf : AllJetAt b r f z) :
    W.ScaledAt b r f z := by
  simp only [Window.ScaledAt, h.L, one_mul]
  exact AllJetAt.comp_add_left z (hf.congr_point (.of_forall (add_zero _).symm))

theorem common [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Budget}
    {r : Hy ℝ} {f : Hy (V 5 → E)}
    (hf : ∀ z : Hy (V 5), P.Halo z → AllJetAt b r f z)
    (weight : Hy (V 5 → ℝ)) :
    W.Bounds b r weight (fun _ => f) where
  under z hz := hf z (h.under ▸ hz)
  low _ _ := .of_forall .rfl
  band _ _ := h.scaledAt (by simp only [sub_self]; exact .zero)

end Ordinary

section
open scoped Ultra.Grow

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {b : Budget} {r : Hy ℝ} {k : ℕ} {x : Hy A} {f : Hy (B → E)}

theorem jet_pre (g : A →L[ℝ] B) (hf : JetAt b k r f (g x)) :
    JetAt b k r (fun y => f (g y)) x := by
  apply JetAt.of_bound ((Budget.Bound.const (max 1 ‖g‖ ^ k)).mul_left hf.bound)
  filter_upwards [hf.cd] with i h
  exact ⟨h.comp x g.contDiff.contDiffAt, jnorm_comp_clm _ h⟩

theorem all_pre (g : A →L[ℝ] B) (hf : AllJetAt b r f (g x)) :
    AllJetAt b r (fun y => f (g y)) x :=
  fun k => jet_pre g (hf k)

/-- A vanishing germ has negligible jets. -/
theorem TinyJet.vanish {u : Hy (A → E)} (hu : Ev (u =ᶠ[𝓝 x] fun _ => 0)) :
    TinyJet ω k u x := by
  have h : JetAt ω.poly k 0 u x := .congr .zero hu
  exact ⟨h.cd, by ugrow [h.bound]⟩

end

theorem clean_of_out {w : Hy (Wavelet ι)} {z : Hy (V 5)}
    (h : ¬Ev (z ∈ tsupport w.r)) : Clean ω w z :=
  ⟨.congr .zero ((ev_not.mpr h).mono fun hz => notMem_tsupport_iff_eventuallyEq.mp hz),
    fun hz => (h hz).elim⟩

def Slow.lift (e : Hy (V 4 → LC ι ℂ)) : Slow ι where
  a _ z := (e (sp z)).a
  b _ z := (e (sp z)).b
  c _ z := (e (sp z)).c

theorem Ordinary.background (h : Ordinary P W)
    (he : ∀ z : Hy (V 5), P.Halo z →
      AllJetAt .base 1 e (sp z) ∧ Ev (∀ᶠ x in 𝓝 (sp z), (e x).a.IsSymm)) :
    Background W (Slow.lift e) := by
  have he' (z : Hy (V 5)) (hz : P.Halo z) : AllJetAt .base 1 (fun y => e (sp y)) z :=
    all_pre (spCLM 4) (he z hz).1
  constructor
  · intro i z hz
    have hz' : W.under z := by
      cases i
      · exact hz
      · exact Or.elim hz (·.1) (·.1)
    exact (he z (h.under ▸ hz')).2.mono fun h =>
      (spCLM 4).continuous.continuousAt.eventually h
  · exact h.common (fun z hz => (he' z hz).fst) _
  · exact h.common (fun z hz => (he' z hz).snd.fst) _
  · exact h.common (fun z hz => (he' z hz).snd.snd) _
  · intro z hz i j
    simp only [Window.slen, h.L, h.d, Pi.one_apply, one_mul, div_one]
    exact h.scaledAt ((he' z (h.under ▸ hz.1)).fst.map
      (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap)

/-- Special case for smooth propagation. -/
theorem Crossing.simple [Crossing] (τ : Bool)
    (hb : Mid ω b) (hc : Kick ω.sub (P.x 0) c) (hp : P.Good)
    (ho : Ordinary P W)
    (he : ∀ z : Hy (V 5), P.Halo z →
      AllJetAt .base 1 e (sp z) ∧ Ev (∀ᶠ x in 𝓝 (sp z), (e x).a.IsSymm))
    (hg : Passable W P (Slow.lift e).a ξ ω.sub c) :
    ∃ w, Shard ω P τ Set.univ Set.univ e b ξ c w ∧
      ∀ z : Hy (V 5), P.Here z → Clean ω w z := by
  have hm : Modeled ω P W (fun _ => 1) Set.univ Set.univ (Slow.lift e).models e := by
    intro z hz _ n _
    refine ⟨true, ho.allows ω hz, TinyJet.vanish (.of_forall ?_)⟩
    intro i
    exact Eventually.of_forall fun y => sub_self (e (sp y))
  obtain ⟨w, hw, _, hr⟩ := Crossing.slow hb hc hp ho.normal
    (fun _ : τ = true => ho.flat) (ho.background he) hg ho.patch hm
  refine ⟨w, hw, fun z hz => ?_⟩
  by_cases h : P.Halo z
  · exact (hr z h (ho.to_band h)).clean (by simp only [ho.d]; exact .rfl)
  · exact clean_of_out (fun h' => h (hw.supp z hz h'))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross
