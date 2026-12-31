module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.SingleAngleApertures
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Lens

/-!
# Mask integration

Paper III: in leading stress formulas where passes have been pulled
inside all the angle averages (or for a late return), it helps to
evaluate at fixed labels. Typically the result is a sum of
contributions identically fixed on active histories save for products
of angular window factors.

Here we average over lists of angles. The basic factor law needs only
near-internality: no period or smoothness requirement. Indeed the list
order can be changed so as to average in a given angle first, by Fubini.
Neither do we require that each angle occurs only once.

Also: agreement with symbol averaging, linearity including for integer-range
sums, weights for billing masked atoms, product of unit pulses.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.NonlinearStack.Masks

open Analysis.AsymptoticField SymbolAlgebra DifferentialLayer Matrix Set
open scoped FastCol Matrix.Norms.Elementwise

variable [Scale] {I : Type} [Fintype I] [DecidableEq I]

abbrev Ang (I : Type) := I → 𝓡

section

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

def avg (js : List I) (f : Ang I → E) : Ang I → E :=
  js.foldr (fun j g θ => intervalIntegral 0 1 (fun t => g (θ + Pi.single j t))) f

def mean (f : Ang I → E) : E := avg Finset.univ.toList f 0

omit [Fintype I] in
theorem avg_cons (j : I) (js) (f : Ang I → E) (θ) :
    avg (j :: js) f θ = intervalIntegral 0 1 (fun t => avg js f (θ + Pi.single j t)) := rfl

omit [Fintype I] in
private theorem avg_one (j : I) (f : Ang I → E) (θ) :
    avg [j] f θ = intervalIntegral 0 1 (fun t => f (θ + Pi.single j t)) := rfl

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]

private theorem single_ni {f : X → 𝓡} {S} (hf : NearlyInternalOn f S) (j : I) :
    NearlyInternalOn (fun x => (Pi.single j (f x) : Ang I)) S :=
  hf.linear (LinearMap.single 𝓡 (fun _ => 𝓡) j)

variable [ModelVectorSpace E E₀]

theorem avg_param (js : List I) {S} {F : X → Ang I → E}
    (h : NearlyInternalOn (fun p => F p.1 p.2) (S ×ˢ univ)) :
    NearlyInternalOn (fun p => avg js (F p.1) p.2) (S ×ˢ univ) := by
  induction js with
  | nil => exact h
  | cons j _ ih =>
    exact (ih.comp (NearlyInternalOn.id.fst.fst.prod
      (NearlyInternalOn.id.fst.snd.add (single_ni NearlyInternalOn.id.snd j)))
      (fun _ h => ⟨h.1.1, trivial⟩)).intervalIntegral_const

variable {f : Ang I → E}

theorem avg_ni (js : List I) (h : NearlyInternal f) : NearlyInternal (avg js f) :=
  (avg_param js (S := univ (α := 𝓡)) (F := fun _ => f) (h.after NearlyInternalOn.id.snd)).comp
    ((NearlyInternalOn.const 0).prod NearlyInternalOn.id) (fun _ _ => ⟨trivial, trivial⟩)

omit [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] in
theorem shift_ni (h : NearlyInternal f) (θ : Ang I) (j : I) :
    NearlyInternalOn (fun t => f (θ + Pi.single j t)) (uIcc 0 1) :=
  h.after ((NearlyInternalOn.const θ).add (single_ni NearlyInternalOn.id j))

omit [Fintype I] in
theorem avg_const (js : List I) (c : E) (θ) : avg js (fun _ => c) θ = c := by
  induction js generalizing θ with
  | nil => rfl
  | cons _ _ ih => simp [avg_cons, ih]

theorem avg_sum (js : List I) {K : Type} {F : K → Ang I → E}
    (l : Finset K) (h : ∀ k ∈ l, NearlyInternal (F k)) (θ) :
    avg js (fun φ => ∑ k ∈ l, F k φ) θ = ∑ k ∈ l, avg js (F k) θ := by
  induction js generalizing θ with
  | nil => rfl
  | cons j js ih =>
    simp only [avg_cons, ih]
    exact intervalIntegral_sum fun k hk => shift_ni (avg_ni js (h k hk)) θ j

theorem avg_isum (js : List I) {F : 𝓡 → Ang I → E} (a b : 𝓡)
    (h : NearlyInternalOn (fun p => F p.1 p.2) (irange a b ×ˢ univ)) (θ) :
    avg js (fun φ => isum a b fun k => F k φ) θ =
      isum a b fun k => avg js (F k) θ := by
  induction js generalizing θ with
  | nil => rfl
  | cons j js ih =>
    simp only [avg_cons, ih]
    exact intervalIntegral_isum ((avg_param js h).comp
      (NearlyInternalOn.id.snd.prod
        ((NearlyInternalOn.const θ).add (single_ni NearlyInternalOn.id.fst j)))
      (fun _ h => ⟨h.2, trivial⟩))

theorem avg_stress (js : List I) {f : Ang I → 𝓡} (hf : NearlyInternal f) (M : E) (θ) :
    avg js (fun φ => f φ • M) θ = avg js f θ • M := by
  induction js generalizing θ with
  | nil => rfl
  | cons j js ih =>
    simp only [avg_cons, ih]
    exact intervalIntegral_smul_const (shift_ni (avg_ni js hf) θ j) M

end

variable {f g : Ang I → 𝓡}

theorem avg_mul (js : List I) (h : NearlyInternal f) (c : 𝓡) (θ) :
    avg js (fun φ => c * f φ) θ = c * avg js f θ := by
  simpa only [smul_eq_mul, mul_comm _ c] using avg_stress js h c θ

/-! ## Angular factors -/

theorem avg_rotate (j : I) (js : List I) (h : NearlyInternal f) :
    avg (j :: js) f = avg js (avg [j] f) := by
  induction js with
  | nil => rfl
  | cons k js ih =>
    funext θ
    rw [avg_cons, avg_cons k js (avg [j] f), ← ih]
    simp only [avg_cons]
    have ni := (avg_ni js h).after
      (((NearlyInternalOn.const θ).add (single_ni NearlyInternalOn.id.fst j)).add
        (single_ni NearlyInternalOn.id.snd k))
      (S := uIcc 0 1 ×ˢ uIcc 0 1)
    exact (intervalIntegral_swap ni).trans
      (intervalIntegral_congr fun _ _ => intervalIntegral_congr fun _ _ => by rw [add_right_comm])

theorem avg_congr_one {js} {j : I} (hj : j ∈ js) (hf : NearlyInternal f) (hg : NearlyInternal g)
    (e : avg [j] f = avg [j] g) : avg js f = avg js g := by
  induction js with
  | nil => simp at hj
  | cons k js ih =>
    rcases List.mem_cons.mp hj with rfl | hj
    · rw [avg_rotate _ _ hf, avg_rotate _ _ hg, e]
    · funext θ
      rw [avg_cons, avg_cons, ih hj]

/-- Factor law: a factor with known mean in one angle,
when the other factor is independent of that angle. -/
theorem avg_factor {js} {j : I} (hj : j ∈ js) (hf : NearlyInternal f)
    (quiet : ∀ (φ : Ang I) t, f (φ + Pi.single j t) = f φ) (hg : NearlyInternal g)
    {b} (hb : ∀ φ : Ang I, intervalIntegral 0 1 (fun t => g (φ + Pi.single j t)) = b) (θ) :
    avg js (fun φ => f φ * g φ) θ = avg js f θ * b := by
  rw [mul_comm, ← avg_mul js hf]
  apply congrFun
  apply avg_congr_one hj (hf.mul hg) ((NearlyInternalOn.const b).mul hf)
  funext φ
  simp only [avg_one, quiet, intervalIntegral_const, sub_zero, one_smul]
  exact (intervalIntegral_smul (shift_ni hg φ j) (f φ)).trans (by rw [hb, smul_eq_mul, mul_comm])

/-- A scalar window over all angles, with given mean. -/
structure Weight (f : Ang I → 𝓡) (a : 𝓡) : Prop where
  ni : NearlyInternal f
  mean_eq : mean f = a

namespace Weight

theorem const (c) : Weight (fun _ : Ang I => c) c :=
  ⟨.const c, avg_const Finset.univ.toList c 0⟩

theorem scale {a} (h : Weight f a) (c : 𝓡) :
    Weight (fun θ => c * f θ) (c * a) :=
  ⟨(NearlyInternalOn.const c).mul h.ni, (avg_mul Finset.univ.toList h.ni c 0).trans
    (congrArg (c * ·) h.mean_eq)⟩

/-- Add a periodic factor with a fresh tick. The mode must have coefficient
one on this tick, while the previous factors are independent of it. -/
theorem mode {a} (h : Weight f a) (k : I)
    (hf : ∀ (θ : Ang I) t, f (θ + Pi.single k t) = f θ)
    {r : Ang I} (hr : r k = 1) {g : 𝓡 → 𝓡}
    (hg : NearlyInternal g) (hp : Function.Periodic g 1) :
    Weight (fun θ => f θ * g (r ⬝ᵥ θ)) (a * intervalIntegral 0 1 g) := by
  have hi : NearlyInternal (fun θ => g (r ⬝ᵥ θ)) := hg.after
    (NearlyInternalOn.id.linear (dotProductBilin 𝓡 𝓡 r))
  refine ⟨h.ni.mul hi, (avg_factor (js := Finset.univ.toList) (by simp)
    h.ni hf hi ?_ 0).trans (congrArg (· * intervalIntegral 0 1 g) h.mean_eq)⟩
  intro θ
  simp only [dotProduct_add, dotProduct_single, hr, one_mul]
  exact intervalIntegral_shift_period hg hp _

end Weight

/-- Independent copies of a unit pulse. -/
theorem avg_pulse {K : Type} (l : Finset K) (i : K → I) (hi : Function.Injective i)
    {f : 𝓡 → 𝓡} (hf : NearlyInternal f) (hp : Function.Periodic f 1)
      (hm : intervalIntegral 0 1 f = 1) :
    avg Finset.univ.toList (fun θ => ∏ k ∈ l, f (θ (i k))) 0 = 1 := by
  suffices Weight (fun θ => ∏ k ∈ l, f (θ (i k))) 1 from this.mean_eq
  classical
  induction l using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact .const 1
  | @insert k l hk ih =>
    have quiet (θ : Ang I) (t : 𝓡) :
        ∏ m ∈ l, f ((θ + Pi.single (i k) t : Ang I) (i m)) = ∏ m ∈ l, f (θ (i m)) :=
      Finset.prod_congr rfl fun m hm => by
        rw [Pi.add_apply, Pi.single_eq_of_ne (hi.ne (ne_of_mem_of_not_mem hm hk)), add_zero]
    simpa only [Finset.prod_insert hk, single_dotProduct, hm, one_mul,
      mul_comm (∏ _ ∈ l, _) _] using ih.mode (i k) quiet (Pi.single_eq_same ..) hf hp

/-! ## Identification with symbol averaging -/

variable {w : World I} {x : AsymptoticVector3} {t : 𝓡}

theorem hear_mat (hw : w.OK) (hx : x ∈ w.W) (ht : t ∈ w.U)
    (js : List I) (M : DifferentialLayer.Mat3 w.Sym) (θ) :
    w.pathM (x, θ) (M.map (w.avgList js)) t =
      avg js (fun φ => w.pathM (x, φ) M t) θ := by
  unfold World.pathM
  induction js generalizing θ with
  | nil => rfl
  | cons j js ih =>
    change A.mat _ ((M.map (w.avgList js)).map (A.avg j)) = _
    rw [hw.avg_mat _ _ ⟨ht, hx, trivial⟩]
    simp only [ea, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, ← Pi.single_smul,
      smul_eq_mul, mul_one, mul_zero, ih]
    rfl

end PressureFeedback.NonlinearStack.Masks

end

end OAI.MathematicalPhysics.NavierStokes
