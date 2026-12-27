module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArrayPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Operations
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.Final

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF

open BSD.H

variable {P Q K I J : Type} [Field K]

/-! ### Finite scored arrays -/

section

variable [Finite I] [Finite J] (p : TF P K)
variable (L : Layout P I) (M : Layout P J) (a : I → K) (b : J → K)

@[simp] theorem eval_eq_bot : p.eval L a = ⊥ ↔ a = 0 := by
  apply eval_eq_bot_impl

@[simp] theorem eval_zero : p.eval L 0 = ⊥ :=
  (eval_eq_bot ..).mpr rfl

@[simp] theorem eval_const (F : Format P I) (c : ℝ) :
    p.eval (F.layout c) a = p.on F a + c := by
  apply eval_const_impl

theorem entry_le_eval (i) :
    p.logVal (a i) + L.score i ≤ p.eval L a := by
  apply entry_le_eval_impl

@[simp] theorem eval_shift (c : ℝ) :
    p.eval (L.shift c) a = p.eval L a + c := by
  apply eval_shift_impl

theorem eval_prod :
    p.eval (L.prod M) (fun x => a x.1 * b x.2) = p.eval L a + p.eval M b := by
  apply eval_prod_impl

theorem eval_pi {T : Type} [Fintype T] {ι : T → Type} [∀ t, Finite (ι t)]
    (L : ∀ t, Layout P (ι t)) (a : ∀ t, ι t → K) :
    p.eval (Layout.pi L) (fun x => ∏ t, a t (x t)) = ∑ t, p.eval (L t) (a t) := by
  apply eval_pi_impl

variable {L M a b}

theorem eval_mono {L' : Layout P I} (he : L.fmt = L'.fmt)
    (h : ∀ i, a i ≠ 0 → L.score i ≤ L'.score i) :
    p.eval L a ≤ p.eval L' a := by
  apply eval_mono_impl <;> assumption

theorem eval_kernel {δ : ℝ} (k : I → J → K)
    (hs : (L.fmt.prod M.fmt).Sep (fun x => k x.1 x.2))
    (hc : ∀ i j, p.logVal (k i j) ≤ ↑(δ + L.score i - M.score j))
    (hb : ∀ j, b j = ∑ᶠ i, a i * k i j) :
    p.eval M b ≤ p.eval L a + δ := by
  apply eval_kernel_impl <;> assumption

theorem eval_select (f : J → I) (hf : M.fmt.Morph L.fmt f)
    (hb : ∀ j, b j = a (f j))
    (hc : ∀ j, b j ≠ 0 → M.score j ≤ L.score (f j)) :
    p.eval M b ≤ p.eval L a := by
  apply eval_select_impl <;> assumption

theorem eval_interp [PseudoMetricSpace P] (hp : p.Realizes)
    {L M N : Layout P I} {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    (h : Layout.Interp u L M N) (a : I → K) :
    p.eval N a ≤ wbScale (1-u) (p.eval L a) + wbScale u (p.eval M a) := by
  apply eval_interp_impl <;> assumption

section
variable {T : Type} [Fintype T]

theorem eval_sum_le (s : Finset P) (hs : L.fmt.On s)
    (a : T → I → K) :
    p.eval L (fun i => ∑ t, a t i) ≤ lse (p.width s) (fun t => p.eval L (a t)) := by
  apply eval_sum_le_impl; assumption

theorem eval_sum (s : Finset P) (hn : s.Nonempty) (hs : L.fmt.On s)
    (a : T → I → K)
    (hd : ∀ x ∈ s, ∀ i j, L.fmt.agrees x i j →
      ∀ r t, a r i ≠ 0 → a t j ≠ 0 → r = t) :
    p.eval L (fun i => ∑ t, a t i) = lse (p.width s) (fun t => p.eval L (a t)) := by
  apply eval_sum_impl <;> assumption

end

theorem eval_wire [DecidableEq I] (x y : P) (c d : I → ℝ) :
    p.eval ((Layout.leg x c).prod (Layout.leg y d))
      (fun i => if i.1 = i.2 then 1 else 0) =
    lse (p.dist x y) (fun i => ↑(c i + d i)) := by
  apply eval_wire_impl

end

/-! ### Arbitrary arrays -/

variable (p : TF P K)
variable (L : Layout P I) (M : Layout P J) (a : I → K) (b : J → K)

theorem price_eq_eval [Finite I] :
    p.price L a = wbIncl (p.eval L a) := by
  apply price_eq_eval_impl

@[simp] theorem price_eq_bot : p.price L a = ⊥ ↔ a = 0 := by
  apply price_eq_bot_impl

@[simp] theorem price_zero : p.price L 0 = ⊥ :=
  (price_eq_bot ..).mpr rfl

theorem entry_le_price (i) :
    wbIncl (p.logVal (a i)) + L.score i ≤ p.price L a := by
  apply entry_le_price_impl

theorem price_leg (x : P) (c : I → ℝ) :
    p.price (Layout.leg x c) a = ⨆ i, wbIncl (p.logVal (a i)) + ↑(c i) := by
  apply price_leg_impl

theorem price_tiny [Subsingleton I] (c : ℝ) (i : I) :
    p.price (Layout.tiny P I c) a = wbIncl (p.logVal (a i)) + c := by
  apply price_tiny_impl

@[simp] theorem price_shift (c : ℝ) :
    p.price (L.shift c) a = p.price L a + c := by
  apply price_shift_impl

theorem price_smul (x : K) :
    p.price L (x • a) = wbIncl (p.logVal x) + p.price L a := by
  apply price_smul_impl

theorem price_prod :
    p.price (L.prod M) (fun x => a x.1 * b x.2) = p.price L a + p.price M b := by
  apply price_prod_impl

theorem price_pi {T : Type} [Fintype T] {ι : T → Type}
    (L : ∀ t, Layout P (ι t)) (a : ∀ t, ι t → K) :
    p.price (Layout.pi L) (fun x => ∏ t, a t (x t)) = ∑ t, p.price (L t) (a t) := by
  apply price_pi_impl

/-- Upper bounds on a finite family, even if arrays infinite. -/
theorem price_sum_le {T : Type} [Fintype T] {L : Layout P I}
    (s : Finset P) (hs : L.fmt.On s)
    (a : T → I → K) (c : T → WithBot ℝ)
    (hc : ∀ t, p.price L (a t) ≤ wbIncl (c t)) :
    p.price L (fun i => ∑ t, a t i) ≤ wbIncl (lse (p.width s) c) := by
  apply price_sum_le_impl <;> assumption

/-- Pullback of functional along positions -/
theorem price_pull (f : Q → P) (L : Layout Q I) :
    (p.pull f).price L a = p.price (L.map f) a := by
  apply price_pull_impl

theorem price_pullCoeff {k : Type} [Field k] (f : k →+* K) (a : I → k) :
    (p.pullCoeff f).price L a = p.price L (fun i => f (a i)) := by
  apply price_pullCoeff_impl

theorem price_scale (u : ℝ) (hu : 0 < u) :
    (p.scale u hu).price (L.scale u) a = u * p.price L a := by
  apply price_scale_impl

variable {L M a b}

theorem price_mono {L' : Layout P I} (he : L.fmt = L'.fmt)
    (h : ∀ i, a i ≠ 0 → L.score i ≤ L'.score i) :
    p.price L a ≤ p.price L' a := by
  apply price_mono_impl <;> assumption

/-- Primordial kernel comparison. Finite support is only needed on each
output coefficient's relevant terms. -/
theorem price_kernel {δ : ℝ} (k : I → J → K)
    (hs : (L.fmt.prod M.fmt).Sep (fun x => k x.1 x.2))
    (hc : ∀ i j, p.logVal (k i j) ≤ ↑(δ + L.score i - M.score j))
    (hf : ∀ j, (Function.support (fun i => a i * k i j)).Finite)
    (hb : ∀ j, b j = ∑ᶠ i, a i * k i j) :
    p.price M b ≤ p.price L a + δ := by
  apply price_kernel_impl <;> assumption

theorem price_select (f : J → I) (hf : M.fmt.Morph L.fmt f)
    (hb : ∀ j, b j = a (f j))
    (hc : ∀ j, b j ≠ 0 → M.score j ≤ L.score (f j)) :
    p.price M b ≤ p.price L a := by
  apply price_select_impl <;> assumption

theorem price_sub_le (L : Layout P I) (a : I → K) {s} (hs : L.fmt.Rect s) :
    p.price (L.sub hs) (fun i => a i) ≤ p.price L a :=
  p.price_select Subtype.val (Format.morph_sub hs) (fun _ => rfl) (fun _ _ => le_rfl)

/-- Face degeneration -/
theorem price_face {G : Type} [AddCommMonoid G] [LinearOrder G] [IsOrderedCancelAddMonoid G]
    (L : Layout P I) (a : I → K) (d : I → G) (c : G)
    (hd : L.fmt.ASep d) (hs : ∀ i, a i ≠ 0 → d i ≤ c) :
    p.price L ({i | d i = c}.indicator a) ≤ p.price L a := by
  apply price_face_impl <;> assumption

theorem price_interp [PseudoMetricSpace P] (hp : p.Realizes)
    {L M N : Layout P I} {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    (h : Layout.Interp u L M N) (a : I → K) :
    p.price N a ≤ ↑(1-u) * p.price L a + u * p.price M a := by
  apply price_interp_impl <;> assumption

/-! ### Powers and sectors -/

variable (L a)

/-- Sector realizes arbitrary strict lower bound. All separable totals
fixed (including scores). The entries of the powered sub-array are
restricted via a subformat. -/
theorem exists_sector {z : ℝ} (hz : (z:EReal) < p.price L a) :
    ∃ (N : Type) (_ : Fintype N) (_ : Nonempty N)
      (s : Set (N → I)) (_ : Finite s)
      (hs : (Format.pi fun _ => L.fmt).Rect s) (i : s),
    (∀ v : I → ℝ, L.fmt.ASep v → ∀ j ∈ s, ∑ n, v (j n) = ∑ n, v (i.val n)) ∧
    (∏ n, a (i.val n)) ≠ 0 ∧
    (↑(Fintype.card N * z : ℝ) : WithBot ℝ) <
      p.on ((Format.pi fun _ => L.fmt).sub hs) (fun j => ∏ n, a (j.val n)) +
      ↑(∑ n, L.score (i.val n)) := by
  apply exists_sector_impl; assumption

/-- Sector certificate is always a lower bound on price, also at
functionals/different scores than used to find the certificate. -/
theorem sector_le {N : Type} [Fintype N]
    {s : Set (N → I)} [Finite s] (hs : (Format.pi fun _ => L.fmt).Rect s)
    {c : ℝ} (hc : ∀ j ∈ s, c ≤ ∑ n, L.score (j n)) :
    wbIncl (p.on ((Format.pi fun _ => L.fmt).sub hs)
      (fun j => ∏ n, a (j.val n))) + c ≤
      Fintype.card N • p.price L a := by
  apply sector_le_impl; assumption

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF
