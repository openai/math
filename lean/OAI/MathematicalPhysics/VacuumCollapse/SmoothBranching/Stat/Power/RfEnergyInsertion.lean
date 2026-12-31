module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Power.RfEnergyCost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Energy.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Paint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.EnergyTelescope
import Mathlib.Data.Set.Finite.List
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Energy.Rough.Screen

/-!
# One-high-input calculus and insertion estimates

A `Fragment` represents a field with a given number of high (hot)
inputs, formally all set to the variable `v`. With zero such inputs,
it's independent of `v` and soft. With one, it has an explicit
factorization into soft multiplication after a hot slot. We can
compose fragments by pointwise multiplication. This makes pricing
an atom with a single high input an application of `Launch.insert`,
regardless of the position of that input.

The weights are natural numbers. A slot of weight a has order a−1;
each unit of weight is charged one power of μ on soft inputs.
Only when a reaches the atom's total (`t`) must the slot
have the improved commutator bound.

We check the low-input condition for two uses: fixed Fourier inputs
(for open propagation) and inputs from the low window of a remainder
field. This gives insertion order and scalar commutator estimates,
using the one-high calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Power

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix

open Micro Ultra
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix
open scoped OpShortcut
open Rf

/-! ## One-high calculus -/

section
variable {I J K L : Type} {μ ν : Hy ℝ}

section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {b : Budget} {c d : Hy ℝ}
  {f : Hy (V 3 → E)} {g : Hy (V 3 → F)}

private theorem Soft.map (h : Soft b μ c f) (L : E →L[ℝ] F) :
    Soft b μ c (fun x => L (f x)) :=
  ⟨h.per.mono fun hf => hf.map L, fun x => (h.zoom x).map L⟩

private theorem Soft.product (h : Soft b μ c f) (k : Soft b μ d g)
    (L : E →L[ℝ] F →L[ℝ] G) :
    Soft b μ (c*d) (fun x => L (f x) (g x)) :=
  ⟨(h.per.and k.per).mono fun s => s.1.map₂ s.2 (fun x y => L x y),
    fun x => (h.zoom x).bilinear L (k.zoom x)⟩

private theorem Soft.const (z : E) : Soft b μ 1 (fun _ : V 3 => z) :=
  ⟨.of_forall (.const _), fun _ => .const (.const _)⟩
end

abbrev Piece (I J : Type) := FSeq 3 I → V 3 → Arr J

variable [Fintype I] [Fintype J] [Fintype K] [Fintype L]

structure Feed (μ : Hy ℝ) (t a : ℕ) (U : Hy (FOp 3 I J)) : Prop where
  paid : Paid sharp (a-1) U
  prompt : a = t → Prompt μ (a-1) U

/-- Factorization criterion for a field with `n` hot inputs;
`w` is the weight so far, `t` target (total input weight of atom). -/
structure Fragment (μ : Hy ℝ) (t w n : ℕ) (X : Hy (Piece I J)) : Prop where
  cold : n = 0 → ∃ f : Hy (V 3 → Arr J),
    Soft sharp μ (μ ^ w) f ∧ Ev (∀ v, X v = f)
  hot : n = 1 → ∃ (A : Type) (_ : Fintype A) (a d : ℕ)
    (U : Hy (FOp 3 I A)) (f : Hy (V 3 → Matrix J A ℂ)),
    a + d = w ∧ Feed μ t a U ∧ Soft sharp μ (μ ^ d) f ∧
    Ev (∀ v x, X v x = f x *ᵥ vsynth (U v) x)

variable {t a w n n' : ℕ} {X : Hy (Piece I J)} {Y : Hy (Piece I K)}

private theorem Fragment.matrix (h : Fragment μ t w n X)
    {f : Hy (V 3 → Matrix K J ℂ)} (hf : Soft sharp μ (μ ^ a) f)
    (he : Ev (∀ v x, Y v x = f x *ᵥ X v x)) :
    Fragment μ t (a+w) n Y where
  cold hz := by
    obtain ⟨g, hg, e⟩ := h.cold hz
    simp only [pow_add]
    exact ⟨_, hf.product hg mvB, (he.and e).mono fun s v =>
      funext fun x => by rw [mvB_apply, s.1, s.2]⟩
  hot ho := by
    obtain ⟨A, i, b, d, U, g, hw, eU, hg, e⟩ := h.hot ho
    refine ⟨A, i, b, a+d, U, fun x => f x * g x, by rw [add_left_comm, hw], eU, ?_, ?_⟩
    · simp only [pow_add]
      simpa only [mmB_apply] using hf.product hg mmB
    · exact (he.and e).mono fun s v x => by rw [s.1, s.2, Matrix.mulVec_mulVec]

private theorem soft_matrix {f : Hy (V 3 → Arr J)} (hf : Soft sharp μ (μ ^ a) f)
    (B : Arr J →ₗ[ℂ] Arr K →ₗ[ℂ] Arr L) [DecidableEq K] :
    Soft sharp μ (μ ^ a) (fun x => LinearMap.toMatrix' (B (f x))) :=
  hf.map (((LinearMap.toMatrix'.toLinearMap ∘ₗ B).restrictScalars ℝ).toContinuousLinearMap)

private theorem Fragment.bilinear (h : Fragment μ t a n X) (g : Fragment μ t w n' Y)
    (B : Arr J →ₗ[ℂ] Arr K →ₗ[ℂ] Arr L) :
    Fragment μ t (a+w) (n+n') (fun v x => B (X v x) (Y v x)) := by
  classical
  cases n with
  | zero =>
    obtain ⟨f, hf, e⟩ := h.cold rfl
    rw [Nat.zero_add]
    exact g.matrix (soft_matrix hf B)
      (e.mono fun he v x => by rw [LinearMap.toMatrix'_mulVec, he])
  | succ n =>
    cases n' with
    | zero =>
      obtain ⟨f, hf, e⟩ := g.cold rfl
      rw [Nat.add_comm a]
      exact h.matrix (soft_matrix hf B.flip)
        (e.mono fun he v x => by rw [LinearMap.toMatrix'_mulVec, he, LinearMap.flip_apply])
    | succ n' =>
      exact ⟨by omega, by omega⟩

private theorem Fragment.coeff (h : Fragment μ t w n X)
    {f : Hy (V 3 → Matrix K J ℂ)} (hf : Soft sharp μ 1 f) :
    Fragment μ t w n (fun v x => f x *ᵥ X v x) := by
  simpa only [Nat.zero_add] using h.matrix
    (show Soft sharp μ (μ ^ (0:ℕ)) f by simpa only [pow_zero])
    (Y := fun v x => f x *ᵥ X v x) (.of_forall (fun _ _ => rfl))

abbrev Expr (I : Type) := FSeq 3 I → FSeq 3 I

/-- Cold input condition: stays soft through inked slots (order `a - 1`
costs `μ ^ a`). -/
def Mild (P : Paint) (μ : Hy ℝ) (y : Hy (FSeq 3 I)) : Prop :=
  ∀ (J : Type) [Fintype J] (a : ℕ) {U : Hy (FOp 3 I J)}, InkOp P sharp (a-1) U →
    Soft sharp μ (μ ^ a) (vsynth (U y))

/-- Cold input (independent of the variable) or hot (the variable itself),
entering one raw atom. -/
inductive Tag (P : Paint) (μ : Hy ℝ) : ℕ → Hy (Expr I) → Prop
| cold {y : Hy (FSeq 3 I)} : Mild P μ y → Tag P μ 0 (fun _ => y)
| hot : Tag P μ 1 id

variable {P : Paint} {u : Hy (Expr I)}

/-- Price criterion on a slot, for use with either type of input. -/
structure SlotOK (P : Paint) (μ : Hy ℝ) (t a : ℕ) (U : Hy (FOp 3 I J)) : Prop
    extends Feed μ t a U where
  ink : InkOp P sharp (a-1) U

private theorem Tag.read {U : Hy (FOp 3 I J)} (hu : Tag P μ n @u) (h : SlotOK P μ t a U) :
    Fragment μ t a n (fun v => vsynth (U (u v))) := by
  cases hu with
  | cold mild => exact
    ⟨fun _ => ⟨_, mild _ a h.ink, .of_forall (fun _ => rfl)⟩, by intro e; cases e⟩
  | hot =>
    classical
    refine ⟨by omega, fun _ =>
      ⟨J, ‹_›, a, 0, U, fun _ => 1, rfl, h.toFeed, ?_, ?_⟩⟩
    · simpa only [pow_zero] using Soft.const (μ := μ) (b := sharp) (1 : Matrix J J ℂ)
    exact .of_forall (fun _ _ => (Matrix.one_mulVec _).symm)

variable [Freq]

local notation "N" => Freq.N

/-- Promptness after gating and capping the input. -/
def Bid (μ ν : Hy ℝ) (u : Hy (Expr I)) : Prop :=
  ∃ U : Hy (FOp 3 I I), Prompt μ 1 U ∧
    Ev (∀ v, u (lpLow (N^2) (high ν v)) = U v)

variable {v : Hy (Expr I)}

private theorem Bid.add (h : Bid μ ν u) (g : Bid μ ν v) : Bid μ ν (fun w => u w + v w) :=
  let ⟨_, hu, e⟩ := h
  let ⟨_, hv, f⟩ := g
  ⟨_, hu.add hv, (e.and f).mono fun s w => congrArg₂ (· + ·) (s.1 w) (s.2 w)⟩

private theorem Bid.congr (h : Bid μ ν u) (he : Ev (∀ w, v w = u w)) : Bid μ ν v :=
  let ⟨_, hu, e⟩ := h
  ⟨_, hu, (he.and e).mono fun s w => (s.1 _).trans (s.2 w)⟩

omit [Freq] in
private theorem Prompt.smul {m : ℝ} {U : Hy (FOp 3 I J)} (h : Prompt μ m U)
    (c : ℂ) : Prompt μ m (c • U) :=
  ⟨h.paid.smul (.const _), fun hb hq =>
    ((h.comm hb hq).smul (r := c) (.const _)).congr (.of_forall (by
      intro; rw [map_smul, smul_comm]))⟩

private theorem Bid.smul (h : Bid μ ν u) (c : ℂ) : Bid μ ν (fun w => c • u w) :=
  let ⟨_, hu, e⟩ := h
  ⟨_, hu.smul c, e.mono fun s w => congrArg (c • ·) (s w)⟩

private theorem large_cap : 1 ≲[sharp] N ^ 2 :=
  .of_le (.of_forall zero_le_one) (Freq.huge.one_lt.mono fun h => one_le_pow₀ h.le)

private theorem summable_feed {U : Hy (FOp 3 I J)} {r : ℝ} (h : OrdOp sharp r U) :
    Ev (∀ v, Summable (U (lpLow (N^2) v))) :=
  ((h.bd 2).maps.and Freq.huge.one_lt).mono fun s v =>
    (s.1.ap (((capped_lpLow s.2.le v).finSupp (finite_cap _)).fits _)).summable_vsob (by norm_num)

variable [Later]

private theorem Soft.continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : Hy ℝ} {f : Hy (V 3 → E)} (h : Soft sharp μ c f) (w : Launch μ ν) :
    Ev (Continuous f) := by
  obtain ⟨_, _, r, _⟩ := w.rise
  have p := (h.mono_budget (sharp_le.trans subpow_le_poly)).plain r.nz w.rate
  have a : Ev (∀ x, ContinuousAt f x) :=
    ev_forall.mpr fun x => (p x 0).cd.mono ContDiffAt.continuousAt
  exact a.mono continuous_iff_continuousAt.mpr

variable [QTAPI]

/-- Main step: once we've reached the target, insert a high frequency gate
and pass through an output operator of complementary order. -/
private theorem Fragment.bid {V : Hy (FOp 3 J I)} {r : ℝ} (h : Fragment μ t t n X)
    (w : Launch μ ν) (ho : Prompt μ r V) (one : n = 1) (bal : r + (t - 1 : ℝ) = 1) :
    Bid μ ν (fun v => V (vanalyze (X v))) := by
  obtain ⟨A, i, a, d, U, f, rfl, feed, hf, he⟩ := h.hot one
  have cp : Prompt μ 0 (lpLow (N^2) : Hy (FOp 3 I I)) :=
    .of_std (.lpLow large_cap) w.cost
  have p := w.insert (feed.paid.comp cp.paid) d (fun hd =>
    (feed.prompt (by rw [hd, Nat.add_zero])).comp cp) hf
  have e : r + (↑a - 1 + 0 + ↑d) = 1 := by
    rw [add_zero, sub_add_eq_add_sub, ← Nat.cast_add]
    exact bal
  refine ⟨_, (ho.comp p).order e, ?_⟩
  refine (he.and ((hf.continuous w).and (summable_feed feed.paid.ord))).mono fun s v => ?_
  simp only [LinearMap.comp_apply,
    vmulOp_eq_vanalyze (matLp s.2.1 2) (s.2.2 (high ν v))]
  exact congrArg (fun f => V (vanalyze f)) (funext (s.1 _))

variable {M : Type} [Fintype M] {A : Hy (FOp 3 I J)} {B : Hy (FOp 3 I K)}
  {C : Hy (FOp 3 I L)} {D : Hy (FOp 3 M I)} {r : ℝ}

private theorem Launch.atom₂ (w : Launch μ ν) (a b : ℕ)
    (hu : Tag P μ n u) (hv : Tag P μ n' v) (one : n+n' = 1)
    (ha : SlotOK P μ (a+b) a A) (hb : SlotOK P μ (a+b) b B)
    {f : Hy (V 3 → Matrix M (J × K) ℂ)} (hf : Soft sharp μ 1 f)
    (hd : Prompt μ r D) (bal : r + ((a+b:ℕ)-1 : ℝ) = 1) :
    Bid μ ν (fun x => atom₂ A B f D (u x) (v x)) :=
  ((((hu.read ha).bilinear (hv.read hb) outer).coeff hf).bid w hd one bal).congr
    (.of_forall (fun _ => atom₂_apply ..))

private theorem Launch.atom₃ (w : Launch μ ν) (a b c : ℕ) {n'' : ℕ} {z : Hy (Expr I)}
    (hu : Tag P μ n u) (hv : Tag P μ n' v) (hz : Tag P μ n'' z) (one : n+(n'+n'') = 1)
    (ha : SlotOK P μ (a+(b+c)) a A) (hb : SlotOK P μ (a+(b+c)) b B)
    (hc : SlotOK P μ (a+(b+c)) c C)
    {f : Hy (V 3 → Matrix M (J × K × L) ℂ)} (hf : Soft sharp μ 1 f)
    (hd : Prompt μ r D) (bal : r + ((a+(b+c):ℕ)-1 : ℝ) = 1) :
    Bid μ ν (fun x => atom₃ A B C f D (u x) (v x) (z x)) :=
  let g := (hv.read hb).bilinear (hz.read hc) outer
  ((((hu.read ha).bilinear g outer).coeff hf).bid w hd one bal).congr
    (.of_forall (fun _ => atom₃_apply ..))

end

/-! ## Application to Taylor atoms

In `q₀` and `t₀` we feed the `U₀` slot using `Adjust` to have
a standard principal part. The unused columns remain zero through
Taylor division.
-/

section

open Rf.Energy

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

private def Alike (c : (K → ℝ) → Matrix J I ℂ) (u v : Arr I) : Prop :=
  ∀ i, u i = v i ∨ ∀ b j, c b j i = 0

section
variable {c : (K → ℝ) → Matrix J I ℂ} {u v : Arr I}

private theorem Alike.divide (h : Alike c u v) (cd : ContDiff ℝ 1 c) (p : Arr K) :
    Alike (divide c) (outer p u) (outer p v) := by
  rintro ⟨k, i⟩
  rcases h i with e|z
  · left; rw [outer_apply, outer_apply, e]
  right
  intro b j
  rw [Rf.divide]
  exact hadamard_ker cd (Matrix.entryLinearMap ℝ ℂ j i).toContinuousLinearMap
    (fun x => z x j) ..

omit [Fintype J] [Fintype K] in
private theorem Alike.mulVec (h : Alike c u v) : c 0 *ᵥ u = c 0 *ᵥ v := by
  funext j
  unfold Matrix.mulVec dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases h i with e|z
  · rw [e]
  · simp only [z, zero_mul]

end

variable {X : Indices}

omit [Fintype I] in
private theorem alike {s : Sys I X} {t : ℝ} {U : FOp 3 I X.U₀}
    (h : Adjust s t U) (v : FSeq 3 I) (x : V 3) :
    Alike (s.c₀ t x) (vsynth (s.U₀.op t v) x) (vsynth (U v) x) := by
  intro i
  rcases h i with e|z
  · left; rw [vsynth_apply, vsynth_apply, e]
  exact .inr (z x)

variable {P : Paint} {μ ν : Hy ℝ} [P.Law] [QTAPI] [Leak P]

public theorem Prompt.of_lead {m : ℝ} {U : Hy (FOp 3 I J)} {a : Hy (MSym 3 I J)}
    (h : Lead P sharp m U a) (cost : μ⁻¹ ≲[sharp] 1) : Prompt μ m U :=
  ((Prompt.lower (Paid.of_ink h.sub_qt) cost).add
    (.of_std (.qt_left h.sym) cost)).congr (.of_forall (sub_add_cancel ..))

private theorem SlotOK.of_ink {a t : ℕ} {U : Hy (FOp 3 I J)}
    (h : InkOp P sharp (a-1) U) (ne : a ≠ t) : SlotOK P μ t a U :=
  ⟨⟨Paid.of_ink h, fun e => (ne e).elim⟩, h⟩

private theorem SlotOK.of_lead {a t : ℕ} {U : Hy (FOp 3 I J)}
    {c : Hy (MSym 3 I J)} (h : Lead P sharp (a-1) U c) (cost : μ⁻¹ ≲[sharp] 1) :
    SlotOK P μ t a U :=
  let p := Prompt.of_lead h cost
  ⟨⟨p.paid, fun _ => p⟩, h.ink⟩

variable [Freq] {s : Hy (Sys I X)}

namespace Launch

omit [Freq] in
private theorem feed_L (h : Core P s) (t : Hy ℝ) (a : ℕ) (ne : 0 ≠ a) :
    SlotOK P μ a 0 (s.L.op t) :=
  .of_ink ((h.L.ink t).cong_order (by norm_num)) ne

omit [Freq] in
private theorem feed_Lo (h : Core P s) (t : Hy ℝ) :
    SlotOK P μ 2 1 (s.U₀.op t) :=
  .of_ink ((h.U₀.ink t).cong_order (by norm_num)) (by decide)

private theorem feed₀ (w : Launch μ ν) (h : Core P s) (t : Hy ℝ) :
    ∃ U : Hy (FOp 3 I X.U₀), Ev (Adjust s t U) ∧ SlotOK P μ 1 1 U :=
  let ⟨U, e, lead⟩ := h.leadU₀ t
  ⟨U, e, .of_lead (lead.cong_order (by norm_num)) w.cost⟩

private theorem feed₁ (w : Launch μ ν) (h : Core P s) (t : Hy ℝ) :
    SlotOK P μ 2 2 (s.U₁.op t) :=
  .of_lead ((h.leadU₁ t).cong_order (by norm_num)) w.cost

omit [QTAPI] in
private theorem soft {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : Hy (ℝ → V 3 → E)} (w : Launch μ ν) (h : Macro c) (t : Hy ℝ) :
    Soft sharp μ 1 (c t) :=
  .of_plain (h.per.mono fun e => e _) (h.slice t) w.cost

variable [Later] {u v z : Hy (Expr I)} {i j k : ℕ}

private theorem rawQ (w : Launch μ ν) (h : Core P s) (t : Hy ℝ)
    (hu : Tag P μ i u) (hv : Tag P μ j v) (one : i+j = 1) :
    Bid μ ν (fun x => s.rawQ t (u x) (v x)) := by
  simp only [Sys.rawQ, LinearMap.add_apply]
  have pv := Prompt.of_lead (h.leadV₀ t) w.cost
  refine .add (.add ?_ ?_) ?_
  · obtain ⟨U, adj, ok⟩ := w.feed₀ h t
    refine (w.atom₂ 0 1 hu hv one (feed_L h t 1 (by decide)) ok (w.soft h.q₀ t)
      (Prompt.of_lead (h.leadV₁ t) w.cost) (by norm_num)).congr ?_
    exact (adj.and h.c₀.slice_one).mono fun g x => by
      rw [atom₂_apply, atom₂_apply]
      exact congrArg _ (congrArg vanalyze (funext fun y =>
        ((alike g.1 _ y).divide (g.2 t y) _).mulVec))
  · exact w.atom₂ 0 2 hu hv one (feed_L h t 2 (by decide)) (w.feed₁ h t)
      (w.soft h.q₁ t) pv (by norm_num)
  · exact w.atom₂ 1 1 hu hv one (feed_Lo h t) (feed_Lo h t) (w.soft h.q₂ t) pv (by norm_num)

private theorem rawT (w : Launch μ ν) (h : Core P s) (t : Hy ℝ)
    (hu : Tag P μ i u) (hv : Tag P μ j v) (hz : Tag P μ k z) (one : i+(j+k) = 1) :
    Bid μ ν (fun x => s.rawT t (u x) (v x) (z x)) := by
  simp only [Sys.rawT, LinearMap.add_apply]
  have L₁ := feed_L (μ := μ) h t 1 (by decide)
  have L₂ := feed_L (μ := μ) h t 2 (by decide)
  have pv := Prompt.of_lead (h.leadV₀ t) w.cost
  refine .add (.add ?_ ?_) ?_
  · obtain ⟨U, adj, ok⟩ := w.feed₀ h t
    refine (w.atom₃ 0 0 1 hu hv hz one L₁ L₁ ok (w.soft h.t₀ t)
      (Prompt.of_lead (h.leadV₁ t) w.cost) (by norm_num)).congr ?_
    exact ((adj.and h.c₀.slice_one).and h.c₀.divide.slice_one).mono fun g x => by
      rw [atom₃_apply, atom₃_apply]
      exact congrArg _ (congrArg vanalyze (funext fun y =>
        (((alike g.1.1 _ y).divide (g.1.2 t y) _).divide (g.2 t y) _).mulVec))
  · exact w.atom₃ 0 0 2 hu hv hz one L₂ L₂ (w.feed₁ h t)
      (w.soft h.t₁ t) pv (by norm_num)
  · exact w.atom₃ 0 1 1 hu hv hz one L₂ (feed_Lo h t) (feed_Lo h t)
      (w.soft h.t₂ t) pv (by norm_num)

local notation "N" => Freq.N

variable {x y : Hy (FSeq 3 I)}

omit [Leak P] [Later] in
private theorem cold (hx : Mild P μ x) :
    Tag P μ 0 (fun _ => lpLow (N^2) x) :=
  .cold (fun _ _ a _ h => hx _ a ((h.comp (.lpLow large_cap)).cong_order (add_zero _)))

omit [Later] in
private theorem award {u : Hy (Expr I)} {V : Hy (FOp 3 I I)} (w : Launch μ ν)
    (h : Bid μ ν u) (he : Ev (∀ v, V v = lpLow (N^2) (u (lpLow (N^2) (high ν v))))) :
    Prompt μ 1 V :=
  let ⟨_, p, e⟩ := h
  (((Prompt.of_std (.lpLow large_cap) w.cost).comp p).order (zero_add _)).congr
    ((e.and he).mono fun g => LinearMap.ext fun v =>
      ((g.2 v).trans (congrArg _ (g.1 v))).symm)

private theorem q (w : Launch μ ν) (h : Core P s) (t : Hy ℝ) (hx : Mild P μ x) :
    Prompt μ 1 (s.q N t x ∘ₗ high ν) := by
  refine w.award (u := fun v => s.Q t (lpLow (N^2) x) v) ?_ (.of_forall fun _ => s.q_apply ..)
  simp only [Sys.Q, sym₂_apply]
  exact ((w.rawQ h t (cold hx) .hot rfl).add (w.rawQ h t .hot (cold hx) rfl)).smul _

private theorem c (w : Launch μ ν) (h : Core P s) (t : Hy ℝ) (hx : Mild P μ x) (hy : Mild P μ y) :
    Prompt μ 1 (s.c N t x y ∘ₗ high ν) := by
  refine w.award (u := fun v => s.T t (lpLow (N^2) x) (lpLow (N^2) y) v)
    ?_ (.of_forall fun _ => s.c_apply ..)
  simp only [Sys.T, sym₃_apply]
  have a := cold hx
  have b := cold hy
  have r := (w.rawT h t a b .hot rfl).add (w.rawT h t b a .hot rfl)
  have s := (w.rawT h t .hot a b rfl).add (w.rawT h t a .hot b rfl)
  have u := (w.rawT h t b .hot a rfl).add (w.rawT h t .hot b a rfl)
  exact ((r.add s).add u).smul _

end Launch
end

/-! ## Checking mildness of low inputs -/

section

open Rf.Energy Freq

private theorem pds_zoom {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : V 3 → E) (x : V 3) (r : ℝ) (l : List (Fin 3)) :
    pds l (fun y => f (x + r • y)) =
      fun y => r ^ l.length • pds l f (x + r • y) := by
  induction l with
  | nil => simp [pds]
  | cons i l ih =>
    rw [pds_cons, ih, pds_cons]
    funext y
    rw [pd_fun_const_smul, Soft.pd_zoom, List.length_cons, pow_succ, smul_smul]

variable {I J : Type} [Fintype I] [Fintype J]
section
variable {P : Paint} [P.Law] [QTAPI]

variable {μ : Hy ℝ}

/-- For mildness it's enough to check field *values* at all orders,
since zoom derivatives reduce to the same bounds with differentiated
operators. -/
private theorem Mild.of_value {y : Hy (FSeq 3 I)}
    (hy : Ev (FinSupp y)) (hm : Ev (μ ≠ 0))
    (h : ∀ {J : Type} [Fintype J] (a : ℕ) {U : Hy (FOp 3 I J)}, InkOp P sharp (a-1) U →
      ∀ x : Hy (V 3), ‖vsynth (U y) x‖ ≲[sharp] μ ^ a) :
    Mild P μ y := by
  intro J _ a U hu
  have ny : NiceSeq y := fun _ => hy.mono fun e => e.fits _
  have n := ny.map (fun s => ⟨_, (hu.ord.bd s).maps⟩)
  refine ⟨n.vsynth.per, fun x k => .of_pds ?_ (fun l hl => ?_) (.const _)⟩
  · refine (n.vsynth.smooth k).mono fun hf => ?_
    have s : ContDiff ℝ k (fun z : V 3 => x + μ⁻¹ • z) :=
      by fun_prop
    exact (hf.comp s).contDiffAt
  -- As in RigM.Radio's jet_of_pds we reduce to a fixed list.
  obtain ⟨w, e⟩ := std_zero_iff.mp (Ultra.Std.of_mem_finite (.const _)
    (.of_forall (List.finite_length_le (Fin 3) k)) hl)
  have d := h (w.length+a) (((Moser.ink_diffs w).comp hu).cong_order
    (by rw [Nat.cast_add, ← add_sub_assoc])) x
  simp only [pow_add] at d
  have dw : ‖(μ ^ w.length)⁻¹‖ ≲[sharp] (μ ^ w.length)⁻¹ := .abs .rfl
  refine .trans (.of_ev_eq ((e.and (n.pds_vsynth w)).mono fun g => ?_))
    (.trans (dw.mul d)
      (.of_ev_eq (hm.mono fun nz => inv_mul_cancel_left₀ (pow_ne_zero _ nz) _)))
  simp only [g.1, pds_zoom, smul_zero, add_zero, LinearMap.comp_apply]
  rw [g.2, norm_smul, inv_pow]

omit [QTAPI] in
private theorem synth_le (k : Port I) (x : V 3) :
    ‖vsynth (mass k • unit k) x‖ ≤ mass k := by
  rw [LinearMap.map_smul_of_tower, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (mass_pos _).le]
  refine (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_)
    (mass_pos _).le).trans (mul_one _).le
  obtain ⟨k, i⟩ := k
  intro j
  rw [vsynth_apply, pr_unit, map_smul, Pi.smul_apply, norm_smul, synth_unit, norm_osc, mul_one]
  by_cases h : j = i
  · simp [h]
  · rw [unit_of_ne h]; simp

private theorem Mild.basis {k : Hy (Port I)} (hm : Ev (μ ≠ 0)) (hk : Ev (mass k ≤ 3 * μ)) :
    Mild P μ (mass k • unit k) := by
  refine Mild.of_value (.of_forall ((FinSupp.unit _).rsmul _)) hm ?_
  have c : mass k ≲[sharp] μ := .trans (.of_le (.of_forall (mass_pos _).le) hk)
    (.mul_left (.const _) .rfl)
  have ann : Annular sharp (mass k) {k.1} :=
    fun _ h => .of_ev_eq (h.mono fun e => congrArg (fun k => brk (freq k)) e)
  intro J _ a U hu x
  refine .trans (hu.sup_band (.of_forall (one_le_brk _)) ann (.of_forall ?_)
    (fun _ => .of_le (.of_forall (norm_nonneg _)) (.of_forall (synth_le ..))) x) ?_
  · intro _ i hi
    have ne : i ≠ k := fun e => hi (congrArg Prod.fst e)
    rw [Pi.smul_apply, unit_of_ne ne, smul_zero]
  · refine .trans (.of_ev_eq (.of_forall ?_)) (c.pow a)
    intro
    unfold mass
    rw [← Real.rpow_add_one (brk_pos _).ne', sub_add_cancel, Real.rpow_natCast]

end

/-! ## Scales and operator bounds -/

variable [Freq] [Later]
local notation "σ" => (radius N / N)

omit [Later] in
private theorem power_lt {a b : ℝ} (h : a < b) : N ^ a ≺[subpow] N ^ b :=
  (Freq.huge.rpow_lt_rpow (.const _) (.const _)).mpr (.of_forall h)

private theorem launch (f : Flavor) : Launch (f.mu N) (f.nu N) where
  rate := (((mu_nu f).trans (nu_freq f)).bound.mono subpow_le_poly).trans Freq.tame.1
  nonneg := (nu_one f).mono fun e => zero_le_one.trans e
  tall := (Budget.Bound.of_le (.of_forall zero_le_one) (mu_one f)).trans_strict (mu_nu f)
  cheap := ((mu_nu f).antitone sharp_le).bound
  rise := by
    obtain ⟨a, b, c, ma, nc, pb, ab, bc⟩ :
        ∃ a b c : ℝ, f.mu = (· ^ a) ∧ f.nu = (· ^ c) ∧
          0 ≤ b ∧ a < b * 0.99999 ∧ b < c := by
      cases f
      · refine ⟨0.9999, 0.99993, 0.99995, rfl, rfl, ?_⟩; norm_num
      · refine ⟨0.39, 0.41, 0.44, rfl, rfl, ?_⟩; norm_num
    refine ⟨N ^ b, 0.99999, ⟨mu_one f, big.mono fun h => Real.one_le_rpow h pb,
      by constructor <;> norm_num, ?_⟩, by rw [nc]; exact (power_lt bc).antitone sharp_le⟩
    rw [ma]
    exact ((power_lt ab).antitone sharp_le).bound.trans
      (.of_ev_eq (Freq.huge.pos.mono fun e => Real.rpow_mul e.le ..))

private theorem sigma_pos : Ev (0 < σ) :=
  (radius_huge.pos.and Freq.huge.pos).mono fun s => div_pos s.1 s.2

omit [Freq] [Later] [Fintype I] [Fintype J] in
private theorem scaled_bd {b : Budget} {m : ℝ} {U : Hy (FOp 3 I J)} {r : Hy ℝ}
    (h : OrdOp b m (r⁻¹ • U)) (nz : Ev (r ≠ 0)) (s : ℝ) :
    OBd b (vsob (s+m)) (vsob s) U r := by
  have z := (h.bd s).rsmul (Budget.Bound.refl r)
  simp only [mul_one] at z
  exact z.congr (nz.mono fun e => smul_inv_smul₀ e _)

omit [Later] [Fintype I] in
private theorem tall_singleton {i : Hy (Port I)} (h : 1 ≺[subpow] mass i) :
    Tall {i} (mass i) :=
  ⟨h, fun _ e => .of_ev_eq (e.mono fun e => (congrArg mass e).symm)⟩

omit [Later] [Fintype I] [Fintype J] in
private theorem Paid.tiny {m : ℝ} {U : Hy (FOp 3 I J)} (h : Paid subpow m U)
    (i : Hy (Port I)) (j : Hy (Port J)) (g : BandFar (mass i) (mass j)) :
    Tiny ‖mat U j i‖ := by
  classical
  have sep : Apart {j} {i} := fun _ _ e f z =>
    g.1 ((Budget.SameOrder.of_ev_eq (f.mono fun e => congrArg mass e)).symm.trans
      (z.symm.trans (.of_ev_eq (e.mono fun e => congrArg mass e))))
  have a := g.2.elim (fun z => h.in_tall sep (tall_singleton z))
    (fun z => h.out_tall sep (tall_singleton z))
  have z := (a 0 0).mat_le j i
  simp [mat_cut] at z
  exact z.elim Tiny.of_zero id

variable {P : Paint} [P.Law] [QTAPI]

omit [Later] in
private theorem mild_low (f : Flavor) {v : Hy (FSeq 3 I)} (h : OBall sharp (vsob 0.505) v 1) :
    Mild P (f.mu N) (low f N v) := by
  have bd : OBd sharp (vsob 0.505) (vsob 0.505) (low (I := I) f N) 1 :=
    ⟨1, .of_forall (low_bd ..), .rfl⟩
  have s : Ev (Supported (fball (3*f.mu N)) (low f N v)) :=
    big.mono fun e => supported_low _ e _
  refine Mild.of_value (s.mono fun e => e.finSupp (finite_fball _))
    ((mu_one f).mono fun e => (zero_lt_one.trans_le e).ne') ?_
  have raise (a : ℕ) : OBall sharp (vsob (0.505+a)) (low f N v) (f.mu N ^ a) := by
    induction a with
    | zero =>
      simpa only [Nat.cast_zero, add_zero, pow_zero, one_mul] using bd.ap h
    | succ a ih =>
      simp only [Nat.cast_succ, ← add_assoc, pow_succ']
      exact Rough.soft_pay s ih rfl
  intro J _ a U hu x
  exact Rough.eye_ink hu (raise a) (by linarith only) x

variable [Leak P] {X : Indices} {s : Hy (Sys I X)} {v : Hy (FSeq 3 I)}

/-- Normalized insertion is prompt. Here `σ = radius N / N`. -/
private theorem ticket (h : Core P s) (f : Flavor) (t : Hy ℝ) (hv : InsInput v) :
    Prompt (f.mu N) 1 (σ⁻¹ • s.ins N f t v) := by
  have a : Mild P (f.mu N) (low f N v) := mild_low f (hv.trans radius_small.bound)
  have b : Mild P (f.mu N) (low f N (σ⁻¹ • v)) :=
    mild_low f ((hv.rsmul .rfl).trans (.of_ev_eq (sigma_pos.mono fun e =>
      inv_mul_cancel₀ e.ne')))
  have q : Prompt (f.mu N) 1 (gatedQ s N f t (low f N (σ⁻¹ • v))) :=
    (launch f).q h t b
  have c : Prompt (f.mu N) 1 (gatedC s N f t (low f N v) (low f N (σ⁻¹ • v))) :=
    (launch f).c h t a b
  refine ((q.smul 2).add (c.smul 3)).congr (.of_forall ?_)
  intro
  rw [ins_eq, smul_add]
  simp only [LinearMap.map_smul_of_tower]
  exact congrArg₂ (· + ·) (smul_comm ..) (smul_comm ..)

public theorem insert_sob (h : Core P s) (f : Flavor) (t : Hy ℝ) (hv : InsInput v) (j : ℝ) :
    OBd sharp (vsob (j+1)) (vsob j) (s.ins N f t v) σ :=
  scaled_bd (ticket h f t hv).paid.ord (sigma_pos.mono fun e => e.ne') j

public theorem insert_paid (h : Core P s) (f : Flavor) (t : Hy ℝ) (hv : InsInput v) :
    Paid sharp 1 (s.ins N f t v) :=
  ((ticket h f t hv).paid.rsmul radius_small.bound).congr
    (sigma_pos.mono fun e => smul_inv_smul₀ e.ne' _)

public theorem insert_keeps (h : Core P s) (f : Flavor) (t : Hy ℝ) (hv : InsInput v) :
    KeepsBands (s.ins N f t v) :=
  CT.AcrossBox.keeps (CT.AcrossBox.box (big.mono fun e => s.box_ins e ..))
    ((insert_paid h f t hv).mono_budget sharp_le).tiny

omit [Later] [Leak P] in
private theorem basis (f : Flavor) {k : Hy (Port I)} (hk : Ev (mass k ≤ 3*f.mu N)) :
    Mild P (f.mu N) (mass k • unit k) :=
  Mild.basis ((mu_one f).mono fun e => (zero_lt_one.trans_le e).ne') hk

public theorem gateQ (h : Core P s) (f : Flavor) (t : Hy ℝ)
    {k : Hy (Port I)} (hk : Ev (mass k ≤ 3*f.mu N)) (p : Hy ℝ) :
    OBd sharp 1 1 (gatedQ s N f t (unit k) ∘ₗ projOp (fball p)) ((mass k)⁻¹ * p) := by
  have e : Prompt (f.mu N) 1 (gatedQ s N f t (mass k • unit k)) :=
    (launch f).q h t (basis f hk)
  apply band
  rw [← vsob_zero, ← zero_add (1 : ℝ)]
  refine scaled_bd ?_ (.of_forall (inv_ne_zero (mass_pos _).ne')) 0
  simpa only [LinearMap.map_smul_of_tower, inv_inv] using e.paid.ord

public theorem gateC (h : Core P s) (f : Flavor) (t : Hy ℝ)
    {k l : Hy (Port I)} (hk : Ev (mass k ≤ 3*f.mu N)) (hl : Ev (mass l ≤ 3*f.mu N))
    (p : Hy ℝ) :
    OBd sharp 1 1 (gatedC s N f t (unit k) (unit l) ∘ₗ projOp (fball p))
      ((mass k)⁻¹ * (mass l)⁻¹ * p) := by
  have e : Prompt (f.mu N) 1 (gatedC s N f t (mass k • unit k) (mass l • unit l)) :=
    (launch f).c h t (basis f hk) (basis f hl)
  apply band
  rw [← vsob_zero, ← zero_add (1 : ℝ)]
  refine scaled_bd ?_ (.of_forall ?_) 0
  · simpa only [LinearMap.map_smul_of_tower, LinearMap.smul_apply, smul_smul,
      mul_inv, inv_inv] using e.paid.ord
  · intro; exact mul_ne_zero (inv_ne_zero (mass_pos _).ne') (inv_ne_zero (mass_pos _).ne')

/-- Cost of insertion commutator: μ times the expected size `σ`. -/
@[expose] public def fee (f : Flavor) : Hy ℝ := f.mu N * σ

omit [QTAPI] [Later] in
public theorem fee_small (f : Flavor) : fee f ≺[subpow] 1 := by
  simp only [fee, ← mul_div_assoc]
  refine .div_scale ?_
  simpa only [one_mul, mul_one] using
    ((mu_nu f).trans (nu_freq f)).mul_bound radius_soft.1 (.of_forall one_ne_zero)

public theorem insert_comm (h : Core P s) (f : Flavor) (t : Hy ℝ) (hv : InsInput v)
    {b : Budget} (hb : sharp ≤ b) {m : ℝ} {q : Hy (PS 3 → ℂ)}
    (hq : Symb b 1 0 m q) (j : ℝ) :
    OBd b (vsob (j+m)) (vsob j) (kick q (s.ins N f t v)) (fee f) := by
  refine scaled_bd ?_ (((mu_one f).and sigma_pos).mono fun e =>
    mul_ne_zero (zero_lt_one.trans_le e.1).ne' e.2.ne') j
  simpa only [fee, mul_inv, LinearMap.map_smul_of_tower, smul_smul, add_sub_cancel_left]
    using (ticket h f t hv).comm hb hq

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Power
