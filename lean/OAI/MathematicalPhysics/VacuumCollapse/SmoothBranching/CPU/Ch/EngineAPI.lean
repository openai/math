module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.EngineRegular

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetPow

/-!
# Chain tests and estimates (Ch)

Contract `EngineTheory`.

The rough bound is stable under fairly aggressive masking (here, derivatives
cost up to frequency^.41 on normalized coordinates). For the sharp bound we
assume short-block product estimates on rays, allowing small jumps at every
step. The various trace tests require no such sharp hypothesis.

Trace conclusions exhibit a *single* walk through the chain, all the way down
to the gates (nonzero declared symbols and masks). Four basic input tests are
points, oscillatory curves (Ci), spatial data (for the short-slab iteration),
and spacetime packets. The last kind of test, special to the near-diagonal,
is retarded.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix FilterAll

open Param Ultra Bichar EAlg
open MeasureTheory
open scoped Matrix Real Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ### Trace primitives -/

/-- A walk through this chain, matching the output exactly and the input up
to the usual jump tolerance. -/
structure PointPass (g : Met) (F : Sym) (M : Masks) (imp : Bool) (G : Grid)
    (x y : V 3) (w : Walk) : Prop where
  walk : WalkOK g F M imp G w
  first : ‖(w.first G).1 - y‖ ≤ ‖(w.first G).2‖ ^ (-0.45 : ℝ)
  last : (w.last g G).1 = x
  χ : F.χ y ≠ 0

/-- Available precision in a packet match. -/
def matchRate (σ r : ℝ) : ℝ := min (min σ (r-σ)) (0.45*r)

/-- Mixed probe, testing along an input curve at one frequency. -/
def SpK.mixed (K : SpK) (x : V 3) (y : ℝ → V 3) (q : ℝ) (μ : ℝ → ℝ) : Mtx :=
  ∫ u, Micro.cis (q*u) • μ u • K x (y u)

/-- Retarded one-step test. -/
def Sym.retarded (F : Sym) (m : Band) (imp : Bool) (X Y : CFld) : ℂ :=
  ∫ t, ∫ s in Set.Iic t, (F.kernel m imp s t).hit X Y s t

def Studio.Retards (C : Studio) (X Y : CFld) : Prop :=
  ∀ s t, s ≤ t → sliceAt Y s ≠ 0 → sliceAt X t ≠ 0 → C.Slot s t

section
variable [Scale]

/-- Packet finer in momentum than its central frequency (or finer than
all frequencies in play). -/
structure Focused (σ r : Hy ℝ) (A : Hy Beam) (X : Hy CFld) : Prop where
  std : Std YY σ
  pos : Ev (0 < σ)
  lt : Ev (σ < b / 10 ∨ σ < r)
  freq : Freq A.k r
  test : BoxTest σ A X

/-- Additionally the full frequency is seen in spatial directions. -/
structure FocusedHigh (σ r : Hy ℝ) (A : Hy Beam) (X : Hy CFld) : Prop
    extends Focused σ r A X where
  high : Ev (b / 10 ≤ r)
  spatial : Freq (sp A.k) r

/-- Packet matches phase-space data at one endpoint. -/
structure EndMatch (C : Hy Studio) (g : Hy Met) (σ r : Hy ℝ) (A : Hy Beam)
    (t : Hy ℝ) (p : Hy Phase) : Prop where
  range : Studio.Range C ‖p.2‖ r
  spatial : Freq (sp A.k) r
  diff : A.diff (onRay g t p) A.freq ≲[sub] hh ^ matchRate σ r

/-- Continuous input data on an initial slice. -/
structure Audible (f : Hy VecFld) : Prop where
  continuous : Ev (Continuous f)
  moderate (y : Hy (V 3)) : Ev (‖y‖ ≤ 1) → ‖f y‖ ≲[powb] 1

/-- Ceiling test on the incoming frequency: if the data are low then so is
the incoming end. -/
def LowCheck (f : Hy VecFld) (e : Hy ℝ) : Prop :=
  ∀ p d : Hy ℝ, Std YY p → Std YY d → Ev (0 < p) →
    (∀ y : Hy (V 3), Ev (‖y‖ ≤ 1) → Typed p d f y) → Ev (e ≤ p)

/-- Curve test data. -/
structure OnCurve (e : Hy ℝ) (y : Hy (ℝ → V 3)) (μ : Hy (ℝ → ℝ)) : Prop where
  supp (u : Hy ℝ) : Ev (μ u ≠ 0) → u ≲[powb] 1
  curve (u : Hy ℝ) : Ev (u ∈ tsupport μ) → Typed (0.01*e) 0 y u
  weight (u : Hy ℝ) : Ev (u ∈ tsupport μ) → Typed (0.41*e) 0 μ u

/-- Input frequency exponent known through the first step. -/
def FixedInput (F : Hy Sym) (M : Hy Masks) (imp : Hy Bool)
    (G : Hy Grid) (e : Hy ℝ) : Prop :=
  ∀ x k : Hy (V 3),
    Ev (F.Gate (M G.lo) imp G.start (G.time (G.lo+1)) x k) → Freq k e

end

def Grid.Welcomes (G : Hy Grid) (C : Hy Studio) (X Y : Hy CFld) : Prop :=
  ∀ s t : Hy ℝ, Ev (sliceAt Y s ≠ 0) → Ev (sliceAt X t ≠ 0) → Grid.Good (G.ends s t) C

theorem Grid.Welcomes.hosts {G : Hy Grid} {C : Hy Studio} {X Y : Hy CFld}
    (h : Welcomes G C X Y) : Ev (G.Hosts C X Y) :=
  ev_forall.mpr fun s => ev_forall.mpr fun t => ev_imp.mpr fun hs => ev_imp.mpr fun ht =>
    (h s t hs ht).fits

theorem Grid.Sparse.welcomes {G : Hy Grid} {C : Hy Studio} {X Y : Hy CFld}
    (h : Sparse G) (hH : Ev (G.Hosts C X Y)) : Welcomes G C X Y :=
  fun s t hs ht => h.good_ends (filter_all _ => (¡hH) s t ¡hs ¡ht)

/-! ### Contract -/

class EngineTheory : Prop where
  add [Scale] {p : Hy ℝ} {C : Hy Studio} {m n : Hy Band} :
    Band.MaskAt p C m → Scale.Ok → Band.MaskAt p C n → Band.Bounded C (m + n) →
      Band.MaskAt p C (m + n)
  subtract [Scale] {p : Hy ℝ} {C : Hy Studio} {m n : Hy Band} :
    Band.MaskAt p C m → Scale.Ok → Band.MaskAt p C n → Band.Bounded C (m - n) →
      Band.MaskAt p C (m - n)
  mul [Scale] {p : Hy ℝ} {C : Hy Studio} {m n : Hy Band} :
    Band.MaskAt p C m → Scale.Ok → Band.MaskAt p C n →
      Band.MaskAt p C (m * n)

  spectrum_band [Scale] {C : Hy Studio} {g : Hy Met} {F : Hy Sym} :
    Engine C g F → ∀ {k : Hy (V 3)}, Ev (k ∈ F.spectrum) →
      ∃ e : Hy ℝ, Studio.Range C ‖k‖ e

  regular [Scale] {C : Hy Studio} {g : Hy Met} {F : Hy Sym} :
    Engine C g F →
    ∀ {p : Hy ℝ} {m : Hy Band} {n : Hy ℕ}, Band.MaskAt p C m → Std YY n →
      Ev (∀ s t, C.Slot s t → F.Regular n m s t)

  well [Scale] {C : Hy Studio} {g : Hy Met} {F : Hy Sym} :
    Engine C g F →
    ∀ {p : Hy ℝ} {M : Hy Masks} {G : Hy Grid} {n : Hy ℕ}, AllowsAt p C M G → Std YY n →
      Ev (F.Well n C M G)

  crude [Scale] {C : Hy Studio} {g : Hy Met} {F : Hy Sym} :
    Engine C g F →
    ∀ {G : Hy Grid} {M : Hy Masks}, Grid.Good G C → Allows C M G →
    ∀ (imp : Hy Bool) (x y : Hy (V 3)),
      ‖F.chain M imp G x y‖ ≲[powb] 1

  crude_dy [Scale] {C : Hy Studio} {g : Hy Met} {F : Hy Sym} :
    Engine C g F →
    ∀ {G : Hy Grid} {M : Hy Masks}, Grid.Good G C → Allows C M G →
    ∀ (imp : Hy Bool) (x y : Hy (V 3)),
      ‖fderiv ℝ (F.chain M imp G x) y‖ ≲[powb] 1

  cost [Scale] {C : Hy Studio} {g : Hy Met} {F : Hy Sym} :
    Engine C g F → ∀ {rate : Hy ℝ}, Sharp C g F rate →
    ∀ {G : Hy Grid} {M : Hy Masks}, Grid.Good G C → Allows C M G →
    ∀ (imp : Hy Bool) (x y : Hy (V 3)),
      ‖F.chain M imp G x y‖ ≲[sub] Real.exp (rate * G.span) * hh ^ (-10 * C.top)

  cost_act [Scale] {C : Hy Studio} {g : Hy Met} {F : Hy Sym} :
    Engine C g F → ∀ {rate : Hy ℝ}, Sharp C g F rate →
    ∀ {σ τ : Hy ℝ} {A B : Hy Beam} {X Y : Hy CFld}, BoxTest σ A X → BoxTest τ B Y →
    ∀ {G : Hy Grid} {M : Hy Masks}, Grid.Welcomes G C X Y → Allows C M G →
      ‖pair X (F.act M G Y)‖ ≲[sub]
        Real.exp (rate * (A.time - B.time)) * hh ^ (-10 * C.top)

  slices [Scale] {C : Hy Studio} {g : Hy Met} {F : Hy Sym} :
    Engine C g F →
    ∀ {σ τ : Hy ℝ} {A B : Hy Beam} {X Y : Hy CFld}, BoxTest σ A X → BoxTest τ B Y →
    ∀ {G : Hy Grid} {M : Hy Masks}, Ev (G.Hosts C X Y) → Allows C M G →
    ∀ {n : Hy ℕ}, Std YY n →
      Ev (F.Slices n C M G X Y)

  trace_point [Scale] {C : Hy Studio} {g : Hy Met} {F : Hy Sym} :
    Engine C g F →
    ∀ {G : Hy Grid} {M : Hy Masks}, Grid.Good G C → Allows C M G →
    ∀ {imp : Hy Bool} {x y : Hy (V 3)}, 1 ≲[powb] ‖F.chain M imp G x y‖ →
      ∃ w : Hy Walk, Ev (PointPass g F M imp G x y w)

  trace_mixed [Scale] {C : Hy Studio} {g : Hy Met} {F : Hy Sym} :
    Engine C g F →
    ∀ {G : Hy Grid} {M : Hy Masks}, Grid.Good G C → Allows C M G →
    ∀ {imp : Hy Bool} {e : Hy ℝ}, FixedInput F M imp G e →
    ∀ {x : Hy (V 3)} {y : Hy (ℝ → V 3)} {q : Hy ℝ} {μ : Hy (ℝ → ℝ)},
    OnCurve e y μ →
    1 ≲[powb] ‖(F.chain M imp G).mixed x y q μ‖ →
      ∃ (u : Hy ℝ) (w : Hy Walk),
        Ev (μ u ≠ 0) ∧ Ev (PointPass g F M imp G x (y u) w) ∧
        (q - deriv y u ⬝ᵥ (w.first G).2) / ‖(w.first G).2‖ ≲[sub] hh ^ (0.45*e)

  trace_slice [Scale] {C : Hy Studio} {g : Hy Met} {F : Hy Sym} :
    Engine C g F →
    ∀ {G : Hy Grid} {M : Hy Masks}, Grid.Good G C → Allows C M G →
    ∀ {σ r : Hy ℝ} {A : Hy Beam} {X : Hy CFld}, FocusedHigh σ r A X →
    ∀ {imp : Hy Bool} {f : Hy VecFld}, Audible f →
    1 ≲[powb] ‖testSlice X G.stop ((F.chain M imp G).send f)‖ →
      ∃ (x y : Hy (V 3)) (w : Hy Walk) (e : Hy ℝ),
        Ev (X (tx G.stop x) ≠ 0) ∧
        1 ≲[powb] ‖f y‖ ∧
        Ev (PointPass g F M imp G x y w) ∧
        Studio.Range C ‖(w.first G).2‖ e ∧ LowCheck f e ∧
        Studio.Range C ‖(w.last g G).2‖ r ∧
        ‖sp A.k - (w.last g G).2‖ / A.freq ≲[sub] hh ^ matchRate σ r

  trace_act [Scale] {C : Hy Studio} {g : Hy Met} {F : Hy Sym} :
    Engine C g F →
    ∀ {σ r : Hy ℝ} {A : Hy Beam} {X : Hy CFld}, Focused σ r A X →
    ∀ {τ k : Hy ℝ} {B : Hy Beam} {Y : Hy CFld}, Focused τ k B Y →
    ∀ {G : Hy Grid} {M : Hy Masks}, Grid.Welcomes G C X Y → Allows C M G →
    1 ≲[powb] ‖pair X (F.act M G Y)‖ →
      ∃ (s t : Hy ℝ) (x y : Hy (V 3)) (w : Hy Walk),
        Ev (X (tx t x) ≠ 0) ∧ Ev (Y (tx s y) ≠ 0) ∧
        Grid.Good (G.ends s t) C ∧
        Ev (PointPass g F M true (G.ends s t) x y w) ∧
        EndMatch C g σ r A t (w.last g (G.ends s t)) ∧
        EndMatch C g τ k B s (w.first (G.ends s t))

  trace_retarded [Scale] {C : Hy Studio} {g : Hy Met} {F : Hy Sym} :
    Engine C g F →
    ∀ {σ r : Hy ℝ} {A : Hy Beam} {X : Hy CFld}, FocusedHigh σ r A X →
    ∀ {τ k : Hy ℝ} {B : Hy Beam} {Y : Hy CFld}, Focused τ k B Y →
    Ev (C.Retards X Y) →
    ∀ {imp : Hy Bool} {m : Hy Band}, Band.Mask C m →
    1 ≲[powb] ‖F.retarded m imp X Y‖ →
      Ev (r = k) ∧ Freq (sp B.k) r ∧
      A.diff B A.freq ≲[sub]
        hh ^ (min (matchRate σ r) (matchRate τ k)) + |A.time - B.time|

namespace Band.MaskAt

export EngineTheory (add subtract mul)

end Band.MaskAt

namespace Engine

export EngineTheory (spectrum_band regular well crude crude_dy cost cost_act slices
  trace_point trace_mixed trace_slice trace_act trace_retarded)

end Engine

/-! ### Telescoping with admissible masks -/

/-- Telescope mask, scaled by 1/2 at the active site (to stay bounded by 1). -/
def Masks.halfDiff (M N : Masks) (i : ℕ) : Masks :=
  (M.splice N i).put i ((2:ℝ)⁻¹ • (M i - N i))

namespace Band.MaskAt

variable [EngineTheory] [Scale] {p : Hy ℝ} {C : Hy Studio} {m n : Hy Band}
  (h : MaskAt p C m) (hok : Scale.Ok)
include h hok

theorem smul (q : Hy ℝ) (hq : Ev (|q| ≤ 1)) : MaskAt p C (q • m) :=
  (MaskAt.const q hq).mul hok h

theorem half_sub (h' : MaskAt p C n) : MaskAt p C ((2:ℝ)⁻¹ • (m - n)) := by
  simp only [smul_sub]
  refine (h.smul hok _ (.of_forall (by norm_num))).subtract hok
    (h'.smul hok _ (.of_forall (by norm_num))) ?_
  intro K e s t x u ht
  filter_upwards [h.bounded ht, h'.bounded ht] with _ hm hn
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← mul_sub,
    abs_mul, abs_inv]
  exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hm hn))
    (by positivity)).trans (by norm_num)

end Band.MaskAt

namespace AllowsAt

variable [EngineTheory] [Scale] {p : Hy ℝ} {C : Hy Studio} {G : Hy Grid} {M N : Hy Masks}
  (h : AllowsAt p C M G) (hok : Scale.Ok)
include h hok

theorem mul (h' : AllowsAt p C N G) : AllowsAt p C (M * N) G :=
  fun i hi => (h i hi).mul hok (h' i hi)

theorem halfDiff (h' : AllowsAt p C N G) {i : Hy ℕ} (hi : Ev (i ∈ G.steps)) :
    AllowsAt p C (M.halfDiff N i) G :=
  (h.splice h' i).put i ((h i hi).half_sub hok (h' i hi))

theorem charges (c : Hy (V 3 → ℝ)) (hc : Band.MaskAt p C (fun _ _ x _ => c x)) :
    AllowsAt p C (M.charges G c) G := by
  intro i hi
  by_cases e : Ev (i+1 < G.hi)
  · refine ((hc.mul hok hc).mul hok (h i hi)).congr ?_
    filter_upwards [e] with _ e
    rw [Masks.charges, ite_eq_left e]
    simp only [sq]
    rfl
  · exact (h i hi).congr ((ev_not.mpr e).mono fun e => (ite_eq_right e).symm)

end AllowsAt

namespace BySite

variable {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

theorem half_term {G : Grid} {f : Masks → E} (hf : BySite G.steps f)
    (M N : Masks) (he : G.lo < G.hi) :
    ∃ i ∈ G.steps, ‖f M - f N‖ ≤ (2 * ↑(G.hi-G.lo)) * ‖f (M.halfDiff N i)‖ := by
  obtain ⟨i,hi,h⟩ := G.steps.exists_max_image (fun j => ‖f (M.diff N j)‖)
    ⟨G.lo,G.mem_steps.mpr ⟨le_rfl,he⟩⟩
  refine ⟨i,hi,?_⟩
  have e : f (M.diff N i) = (2:ℝ) • f (M.halfDiff N i) := by
    rw [Masks.halfDiff, hf.smul _ hi, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]
    rfl
  rw [hf.telescope]
  refine (norm_sum_le_of_le _ h).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, e, norm_smul, Real.norm_of_nonneg (by positivity),
    Grid.steps, Nat.card_Ico, ← mul_assoc, mul_comm _ 2]

theorem pop [Scale] {G : Hy Grid} (hlen : Ev (G.lo < G.hi))
    (hc : ↑(G.hi-G.lo) ≲[CPU.sub] 1) (f : Hy (Masks → E)) (hf : Ev (BySite G.steps f))
    (M N : Hy Masks) :
    ∃ i : Hy ℕ, Ev (i ∈ G.steps) ∧
      ‖f M - f N‖ ≲[CPU.sub] ‖f (M.halfDiff N i)‖ := by
  obtain ⟨i,hi⟩ := ev_exists.mp (filter_all _ => (¡hf).half_term M N ¡hlen)
  refine ⟨i, hi.mono (·.1), ?_⟩
  exact Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) (hi.mono (·.2)))
    (.mul_left (.mul_left (.const _) hc) .rfl)

end BySite

namespace Grid.Good

theorem length_sub [Scale] {C : Hy Studio} {G : Hy Grid} (h : Grid.Good G C)
    (hv : Studio.Valid C) :
    ↑(G.hi-G.lo) ≲[CPU.sub] 1 :=
  ((h.length_bound hv).mono level_le_sub).trans hv.ok.L_sub.1

end Grid.Good

namespace Sym

theorem send_site (F : Sym) (imp : Bool) (G : Grid) (f : VecFld) :
    BySite G.steps (fun M => (F.chain M imp G).send f) :=
  (F.chain_site imp G).post
    (((LinearMap.applyₗ f) ∘ₗ SpK.sendLin).restrictScalars ℝ)

theorem testSlice_site (F : Sym) (imp : Bool) (G : Grid) (X : CFld) (t : ℝ) (f : VecFld) :
    BySite G.steps (fun M => testSlice X t ((F.chain M imp G).send f)) :=
  (F.send_site imp G f).post ((testSlice X t).restrictScalars ℝ)

private theorem active_pair (F : Sym) (G : Grid) (X Y : CFld) (M N : Masks)
    (hne : pair X (F.act M G Y) ≠ pair X (F.act N G Y)) :
    ∃ s t, sliceAt Y s ≠ 0 ∧ sliceAt X t ≠ 0 := by
  have hx : X ≠ 0 := by
    intro he
    apply hne
    simp only [he, pair_def, Pi.zero_apply, star_zero, zero_dotProduct]
  have hy : Y ≠ 0 := by
    intro he
    apply hne
    simp only [he, map_zero]
  obtain ⟨q,hq⟩ := Function.ne_iff.mp hy
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hx
  exact ⟨_, _, sliceActive hq, sliceActive hp⟩

theorem pop_pair [Scale] {G : Hy Grid} {C : Hy Studio} {X Y : Hy CFld}
    (hw : Grid.Welcomes G C X Y) (hv : Studio.Valid C)
    {F : Hy Sym} {M N : Hy Masks}
    (hne : Ev (pair X (F.act M G Y) ≠ pair X (F.act N G Y))) :
    ∃ i : Hy ℕ, Ev (i ∈ G.steps) ∧
      ‖pair X (F.act M G Y) - pair X (F.act N G Y)‖
        ≲[sub] ‖pair X (F.act (M.halfDiff N i) G Y)‖ := by
  obtain ⟨s,hs⟩ := ev_exists.mp (hne.mono fun h => active_pair _ _ _ _ _ _ h)
  obtain ⟨t,ht⟩ := ev_exists.mp hs
  have hg := hw s t (ht.mono (·.1)) (ht.mono (·.2))
  exact BySite.pop (G := G) hg.lt (hg.length_sub hv) _
    (.of_forall (F.pair_site G X Y)) M N

end Sym

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch
