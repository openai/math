module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Expense
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.RadiusBall

/-!
# Budget class for critical substitutions
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands

open Filter


/-- Power of two of at most polynomial bit size. -/
def Dyad (d : HZ) : Prop :=
  ∃ k : ℕ → ℕ, POL' (fun i => k i) ∧ d = uf.cls fun i => 2 ^ k i

variable {src : ℕ → Point} {κ : ℕ → Cardinal.{0}} {T : Transfer src κ}
variable {V V' : ℕ → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module (src i).R (V i)]
  [∀ i, AddCommGroup (V' i)] [∀ i, Module (src i).R (V' i)]
  {P : ∀ i, ℝ → Set (V i)} {P' : ∀ i, ℝ → Set (V' i)}
  {h : Gauge src P} {h' : Gauge src P'}
variable {X Y : Type}
  [AddCommGroup X] [Module T.target.R X]
  [AddCommGroup Y] [Module T.target.R Y]

variable (src) in
def Receipts (P : ∀ i, ℝ → Set (V i)) : Prop :=
  ∀ᶠ i in uf.f, Expense.Ball (src i) (P i)

/-- The window map admits quasi-polynomial allowance `a`: an integral
representative with negligible entropy expense and radius dilation of order
`a` after dividing by its dyadic denominator. The sign of `a` is immaterial. -/
structure Loan (W : Window (h.ball T) X) (W' : Window (h'.ball T) Y)
    (F : X →ₗ[T.target.R] Y) (a : HR) : Prop where
  qp : QP a
  left : Receipts src P
  right : Receipts src P'
  backing : ∃ (f : ∀ i, V i →ₗ[(src i).R] V' i)
    (d : HZ) (ρ c : ℕ → ℝ),
    Dyad d ∧ uf.cls ρ ≼ₙ a * d.intReal ∧ Negligible N (uf.cls c) ∧
    (∀ᶠ i in uf.f, Expense (src i) (P i) (P' i) (f i) (ρ i) (c i)) ∧
    (∀ x, ∃ v, W.Rep 1 v x ∧ W'.Rep d (T.lin f v) (F x))


def SignalRed (W : Window (h.ball T) X) (F : Module.End T.target.R X) : Prop :=
  ∃ a, a ≺ₙ (1 : HR) ∧ Loan W W F a


namespace Dyad

variable {d e : HZ}

theorem one : Dyad 1 := ⟨fun _ => 0, by growth, by ultra; simp⟩

theorem q : Dyad Q := ⟨fun n => n+1, by growth [huge_N], by unfold Q; ultra; simp [Scale.q]⟩

theorem mul (hd : Dyad d) (he : Dyad e) : Dyad (d*e) := by
  obtain ⟨a, ha, rfl⟩ := hd
  obtain ⟨b, hb, rfl⟩ := he
  exact ⟨fun i => a i + b i, by growth [ha, hb, huge_N], by ultra; simp [pow_add]⟩

theorem pow {d : ℕ → ℤ} (hd : Dyad (uf.cls d)) {k : ℕ → ℕ} (hk : POL' (fun i => k i)) :
    Dyad (uf.cls fun i => d i ^ k i) := by
  obtain ⟨a, ha, e⟩ := hd
  refine ⟨fun i => a i * k i, by growth [ha, hk, huge_N], ?_⟩
  ultra at e
  ultra
  exact e.mono fun _ he => by rw [he, pow_mul]

theorem den (hd : Dyad d) : Den d := by
  obtain ⟨k, hk, rfl⟩ := hd
  refine den_D.of_dvd (by ultra with i; positivity) ((cls_dvd _ _).mpr ?_)
  have : ∀ᶠ i in uf.f, k i ≤ roof i := by growth unfold [roof] [hk, huge_N]
  exact this.mono fun i hi => by
    have := le_roof i
    exact_mod_cast pow_dvd_dg i (p := 2) (by decide) (by omega) hi

end Dyad

variable {V'' : ℕ → Type} [∀ i, AddCommGroup (V'' i)] [∀ i, Module (src i).R (V'' i)]
  {P'' : ∀ i, ℝ → Set (V'' i)} {h'' : Gauge src P''}
  {Z : Type} [AddCommGroup Z] [Module T.target.R Z]
  {W : Window (h.ball T) X} {W' : Window (h'.ball T) Y} {W'' : Window (h''.ball T) Z}
  {a b : HR} {F G : X →ₗ[T.target.R] Y} {d e : HZ}
  {f g : ∀ i, V i →ₗ[(src i).R] V' i}

variable (src) in
structure Dilation (P : ∀ i, ℝ → Set (V i)) (P' : ∀ i, ℝ → Set (V' i))
    (f : ∀ i, V i →ₗ[(src i).R] V' i) (d : HZ) (a : HR) : Prop where
  qp : QP a
  left : Receipts src P
  right : Receipts src P'
  dyad : Dyad d
  expense : ∃ ρ c : ℕ → ℝ, uf.cls ρ ≼ₙ a * d.intReal ∧ Negligible N (uf.cls c) ∧
    (∀ᶠ i in uf.f, Expense (src i) (P i) (P' i) (f i) (ρ i) (c i))

lemma expense_small {ρ c : ℕ → ℝ} (hc : Negligible N (uf.cls c))
    (hf : ∀ᶠ i in uf.f, Expense (src i) (P i) (P' i) (f i) (ρ i) (c i)) :
    ∀ᶠ i in uf.f, ∀ t : ℝ, 1 ≤ t →
      (src i).h (P i t) (f i ⁻¹' P' i (ρ i*t)) ≤ 1 := by
  have he := LtO.lt hc.infinitesimal zero_le_one
  ultra at he
  filter_upwards [hf, he] with i hi hi' r hr using
    (hi.le r hr).trans (ENNReal.ofReal_le_one.mpr hi'.le)

theorem Dilation.map (hf : Dilation src P P' f d a) :
    (h.ball T).Map (h'.ball T) d (T.lin f) := by
  obtain ⟨ρ, c, hl, hc, hh⟩ := hf.expense
  obtain ⟨n, hn⟩ := leO_iff.mp hl
  rw [abs_mul, abs_of_nonneg (zero_le_one.trans hf.dyad.den.one_le), ← mul_assoc] at hn
  refine h.ball_map T h' (hh.mono fun _ h => h.one_le) (expense_small hc hh)
    hf.dyad.den ?_ ((le_abs_self _).trans hn)
  growth [hf.qp, huge_N]

structure Pledge (W : Window (h.ball T) X) (W' : Window (h'.ball T) Y)
    (f : ∀ i, V i →ₗ[(src i).R] V' i) (d : HZ) (F : X →ₗ[T.target.R] Y) (a : HR) : Prop
    extends Dilation src P P' f d a where
  rep : ∀ {e}, Den e → ∀ {v x}, W.Rep e v x → W'.Rep (d*e) (T.lin f v) (F x)

theorem Dilation.pledge (hf : Dilation src P P' f d a) :
    Pledge W W' f d (hf.map.scaled W W') a :=
  ⟨hf, fun he _ _ hv => hf.map.scaled_rep W' he hv⟩

theorem Pledge.first (hf : Pledge W W' f d F a) {v x} (hv : W.Rep 1 v x) :
    W'.Rep d (T.lin f v) (F x) := by simpa using hf.rep Den.one hv

theorem Pledge.loan (hf : Pledge W W' f d F a) : Loan W W' F a := by
  obtain ⟨ρ, c, hl, hc, hh⟩ := hf.expense
  refine ⟨hf.qp, hf.left, hf.right, f, d, ρ, c, hf.dyad, hl, hc, hh, fun x => ?_⟩
  obtain ⟨v, hv⟩ := W.exists_rep 1 x
  exact ⟨v, hv, hf.first hv⟩

theorem Loan.pledged (hF : Loan W W' F a) : ∃ f d, Pledge W W' f d F a := by
  obtain ⟨f, d, ρ, c, hd, hl, hc, hh, lift⟩ := hF.backing
  have hf : Dilation src P P' f d a :=
    ⟨hF.qp, hF.left, hF.right, hd, ρ, c, hl, hc, hh⟩
  have eq : F = hf.map.scaled W W' := by
    ext x
    obtain ⟨v, hv, h⟩ := lift x
    exact h.unique (hf.pledge.first hv) hd.den
  exact ⟨f, d, eq.symm ▸ hf.pledge⟩

theorem Loan.mono (hF : Loan W W' F a) (hle : a ≼ₙ b) (hb : QP b) : Loan W W' F b := by
  obtain ⟨_, h, j, f, d, ρ, c, hd, hl, rest⟩ := hF
  exact ⟨hb,h,j,f,d,ρ,c,hd,hl.trans (hle.mul .rfl),rest⟩

namespace Transfer

variable (T)

theorem lin_add_eq (f g : ∀ i, V i →ₗ[(src i).R] V' i) :
    T.lin (fun i => f i + g i) = T.lin f + T.lin g := by
  apply LinearMap.ext; intro x
  rw [LinearMap.add_apply]
  apply T.ext
  filter_upwards [T.rep_lin (fun i => f i + g i) x, T.rep_lin f x, T.rep_lin g x,
    T.rep_add (T.lin f x) (T.lin g x)] with ω h hf hg he
  rw [h, he, hf, hg]
  rfl

theorem lin_neg_eq (f : ∀ i, V i →ₗ[(src i).R] V' i) :
    T.lin (fun i => -f i) = -T.lin f := by
  apply LinearMap.ext; intro x
  rw [LinearMap.neg_apply]
  apply T.ext
  filter_upwards [T.rep_lin (fun i => -f i) x, T.rep_lin f x, T.rep_neg (T.lin f x)] with ω h hf he
  rw [h, he, hf]
  rfl

theorem lin_zero_eq :
    T.lin (fun _ => 0 : ∀ i, V i →ₗ[(src i).R] V' i) = 0 := by
  simpa using T.lin_add_eq (V := V) (V' := V') (fun _ => 0) (fun _ => 0)

theorem lin_comp_eq (g : ∀ i, V' i →ₗ[(src i).R] V'' i)
    (f : ∀ i, V i →ₗ[(src i).R] V' i) :
    T.lin (fun i => g i ∘ₗ f i) = T.lin g ∘ₗ T.lin f := by
  apply LinearMap.ext; intro x
  rw [LinearMap.comp_apply]
  apply T.ext
  filter_upwards [T.rep_lin (fun i => g i ∘ₗ f i) x, T.rep_lin f x, T.rep_lin g (T.lin f x)]
    with ω h hf hg
  rw [h, hg, hf]
  rfl

theorem lin_one_eq :
    T.lin (fun i => (1 : Module.End (src i).R (V i))) = 1 := by
  apply LinearMap.ext; intro x
  exact T.ext (T.rep_lin _ x)

theorem lin_intCast_eq (z : ℕ → ℤ) :
    T.lin (fun i => (z i : Module.End (src i).R (V i))) = T.hz V (uf.cls z) := by
  exact (T.hz_cls z).symm

end Transfer

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
