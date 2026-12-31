module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Params
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.LoanData
import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.LoanTill
import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Expense.ExpenseMore

/-!
# Economics at critical rectangles

Two small-money calculations, after making critical-width
identifications by fetching.

1. A fetching operation itself is modest on loan, if total volume
   target is polynomial.
2. For a paid echo with just one-row polynomial volumes, charge the
   discrepancy of echo composed with fetching on one row only.
   It's tiny after normalization, so apply `waterwheel`.

Assumptions packaged as expense bounds per row plus
window-representative compatibility.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Regen
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands
open Scale Filter

/-!
## Sounding the critical reading test

A criterion for epicity on a direct summand of a window, from a small-error
radical test. Handles the large quasipolynomial integer normalization.
-/

section Sounding

variable {R X V : Type} [Ring R]
variable [AddCommGroup X] [Module R X]
variable [AddCommGroup V] [Module R V]
variable {B : Ball R V} {d : HZ}

/--
`g` is normalized internally as `ĝ = g/d`. To convey the small error estimate
for `ĝ-e` to a radical test we must match its witness lifting representatives
through the normalization divided by d. We adjust the input lift by d itself,
at no cost to representation because d is QP.
-/
theorem epic_by_sounding (W : Window B X) (den : Den d) (qp : QP d.intReal)
    (g e : Module.End R X) (g₀ e₀ : Module.End R V)
    (gt : ∀ x, e (g x) = g x) (et : ∀ x, e (e x) = e x)
    (hg : ∀ x v, W.Rep 1 v x → W.Rep 1 (g₀ v) (g x))
    (he : ∀ x v, W.Rep 1 v x → W.Rep 1 (e₀ v) (e x))
    (comm : ∀ v, g₀ (B.hz d v) = B.hz d (g₀ v))
    (radical : ∀ f : Module.End R X, (∀ x, ∃ v, W.Rep 1 v x ∧
      W.Rep d (g₀ v - B.hz d (e₀ v)) (f x)) → IsUnit (1+f)) :
    ∀ y, ∃ x, g x = e y := by
  have ok : B.Map B d LinearMap.id :=
    ⟨den, fun hr _ hv => B.mono hr (le_mul_of_one_le_left (zero_le_one.trans hr) den.one_le) hv,
      fun _ _ => rfl⟩
  let i := ok.scaled W W
  have unit : IsUnit (1 + (g * i - e)) := by
    refine radical _ fun x => ?_
    obtain ⟨w,hw⟩ := W.exists_rep 1 x
    obtain ⟨z,hz⟩ := W.exists_rep 1 (i x)
    have hw' : W.Rep d w (i x) := ok.scaled_one W hw
    have hz' : W.Rep d (B.hz d z) (i x) := by simpa using hz.mul_left den .one
    have hv : W.Rep 1 (B.hz d z) x := by
      apply hw.change
      simpa using B.small (a:=1) den.one_le (intReal_one.ge) qp (by simp [intReal_one])
        ((hz'.eq_iff hw' den).mp rfl)
    refine ⟨_, hv, Window.Rep.sub ?_ ?_⟩
    · rw [comm]
      simpa using (hg _ _ hz).mul_left den .one
    · simpa using (he _ _ hv).mul_left den .one
  intro y
  let z := (↑unit.unit⁻¹ : Module.End R X) y
  have hz : (1 + (g * i - e)) z = y :=
    congrArg (fun l : Module.End R X => l y) (unit.unit.mul_inv)
  have h := congrArg (fun z => e z) hz
  refine ⟨i z, ?_⟩
  simpa [gt,et] using h

end Sounding

/-!
## Waterwheel: a unit makes a projected transform epic

Criterion for unary feedback epicity on sections: after identifying
at critical width, normalize by the main scalar. The transform on
one row is close to the row projector (small radius on loan).
That yields a unit, so its image contains that summand.

Only need economic estimates on that row. This matters: our
volumes are polynomial per row, not necessarily overall.
-/

section Waterwheel

variable {src : ℕ → Point} {κ : ℕ → Cardinal.{0}} {T : Transfer src κ}
variable {V : ℕ → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module (src i).R (V i)]
  {P : ∀ i, ℝ → Set (V i)} {h : Gauge src P}
variable {X : Type} [AddCommGroup X] [Module T.target.R X]

variable (W : Window (h.ball T) X)
variable (f e : ∀ i, Module.End (src i).R (V i)) (M E : Module.End T.target.R X)
variable (mf : ∀ {v x}, W.Rep 1 v x → W.Rep 1 (T.lin f v) (M x))
variable (ee : ∀ {v x}, W.Rep 1 v x → W.Rep 1 (T.lin e v) (E x))

private lemma lin_stage_err (d : ℕ → ℤ) (v : T.Obj V) :
    T.lin (fun i => f i - d i • e i) v = T.lin f v - T.hz V (uf.cls d) (T.lin e v) := by
  rw [T.hz_cls, ← LinearMap.comp_apply, ← T.lin_comp_eq]
  simp only [sub_eq_add_neg, T.lin_add_eq, T.lin_neg_eq]
  rfl

include mf ee

private lemma proj (H : ∀ᶠ i in uf.f, ∀ v, e i (f i v) = f i v) (x : X) :
    E (M x) = M x := by
  obtain ⟨v,hv⟩ := W.exists_rep 1 x
  refine (ee (mf hv)).unique ?_ Den.one
  convert mf hv using 1
  refine T.ext ?_
  filter_upwards [T.eventually H, T.rep_lin f v, T.rep_lin e (T.lin f v)]
    with i h hf he
  rw [he,hf,h]


/-- Waterwheel criterion. Stage matrices `f` should already have an input
projector. The projected transform hits every projected vector. -/
theorem waterwheel
    (proj₂ : ∀ᶠ i in uf.f, ∀ v, e i (e i v) = e i v)
    (proj₁ : ∀ᶠ i in uf.f, ∀ v, e i (f i v) = f i v)
    (d : ℕ → ℤ) (qd : QP (uf.cls d).intReal)
    {a : HR} (ha : a ≺ₙ (1:HR))
    (good : Dilation src P P (fun i => f i - d i • e i) (uf.cls d) a)
    (x : X) :
    ∃ y, M y = E x := by
  have EE := proj W e e E E ee ee proj₂
  have EM := proj W f e M E mf ee proj₁
  refine epic_by_sounding W good.dyad.den qd M E (T.lin f) (T.lin e) EM EE
    (fun _ _ => mf) (fun _ _ => ee) (T.lin_hz f _) ?_ x
  intro g p
  apply Loan.isUnit_one_add (W := W) _ ha
  obtain ⟨ρ,c,hρ,hc,hg⟩ := good.expense
  refine ⟨good.qp,good.left,good.right, _, _, ρ, c, good.dyad,hρ,hc,hg,?_⟩
  simpa only [lin_stage_err] using! p

end Waterwheel

/-! ## Coins -/

def gain (n : ℕ) : ℤ := 2 ^ clicks n
def stain (n : ℕ) : ℝ := loss n 0 * 2 ^ clicks n
def echoChange (n : ℕ) (v : ℝ) : ℝ := count n * (2 * (v / cool n))

private lemma dyad_gain : Dyad (uf.cls gain) :=
  ⟨clicks, PL.pol pl_clicks,rfl⟩

private lemma qp_gain' : QP (uf.cls gain).intReal := by
  rw [show (uf.cls gain).intReal = uf.cls fun n => (2:ℝ)^clicks n by ultra; simp [gain]]
  exact qp_gain


private def slip (C : ℝ) := uf.cls (fun n => cool n ^ C * loss n 0)

private lemma slip_tiny (C : ℝ) : slip C ≺ₙ (1:HR) := by
  growth unfold [slip,loss,cool,l] [huge_N]

private lemma slip_qp (C : ℝ) : QP (slip C) := by
  growth [slip_tiny C,huge_N]


private lemma negligible_echo (C : ℝ) {u v : ℕ → ℝ} (hu : POL' u) (hv : POL' v) :
    Negligible N (uf.cls (fun n => C * u n / cool n + echoChange n (v n))) := by
  simp only [echoChange, ← mul_div_assoc, ← add_div]
  have hn : POL' (fun n => C * u n + count n * (2 * v n)) := by
    growth [huge_N,pl_count,hu,hv]
  exact (show ∀ z : ℕ → ℝ, POL' z → Negligible N (uf.cls (fun n => z n / cool n)) from
    fun z hz => by growth unfold [cool,l] [huge_N,hz]) _ hn

private lemma negligible_fetch (C : ℝ) {u : ℕ → ℝ} (hu : POL' u) :
    Negligible N (uf.cls (fun n => C * u n / cool n)) := by
  growth unfold [cool,l] [huge_N,hu]


section Shake
variable (E : Point) {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  [Module E.R X] [Module E.R Y]
  {P : ℝ → Set X} {Q : ℝ → Set Y} {C : ℝ} {n : ℕ} {u v : ℝ}

lemma shake_coin (hP : Expense.Ball E P)
    {f j : X →ₗ[E.R] Y} {g : Y →ₗ[E.R] X} (gj : ∀ x, g (j x) = x)
    (hf : Expense E P Q (f - gain n • j) (stain n) (echoChange n v))
    (hg : Expense E Q P g (cool n ^ C) (C * u / cool n)) :
    Expense E P P (g ∘ₗ f - gain n • LinearMap.id)
      (cool n ^ C * stain n) (C * u / cool n + echoChange n v) := by
  convert hg.comp hP hf using 1
  ext
  simp [gj]

end Shake

section Select
variable {I : Type} {V : I → Type} [∀ i, AddCommGroup (V i)]

section
variable {R : Type} [Ring R] [∀ i, Module R (V i)]

open Classical in
def pick (o : I) : Module.End R (∀ i, V i) :=
  LinearMap.piMap (fun i => if i = o then 1 else 0)

lemma pick_apply [DecidableEq I] (o i : I) (z : ∀ i, V i) :
    pick (R := R) o z i = if i = o then z i else 0 := by
  by_cases h : i = o <;> simp [pick,h]

end

variable {E : Point} [∀ i, Module E.R (V i)]
variable {P : ∀ i, ℝ → Set (V i)} {o : I}

private lemma expense_pick {f : ∀ i, Module.End E.R (V i)} {a c} {d : ℤ}
    (hP : Expense.Ball E (fun r => {x : ∀ i, V i | ∀ i, x i ∈ P i r}))
    (hf : Expense E (P o) (P o) (f o - d • LinearMap.id) a c) :
    Expense E (fun r => {x : ∀ i, V i | ∀ i, x i ∈ P i r}) (fun r => {x : ∀ i, V i | ∀ i, x i ∈ P i r})
      (LinearMap.piMap f ∘ₗ pick o - d • pick o) a c := by
  classical
  refine Expense.of_force hf.one_le hf.nonneg (fun r hr x hx => (hf.force hr (hx o)).imp ?_)
  intro m hm i
  by_cases e : i = o
  · subst i
    simpa [pick_apply] using hm
  · simpa [pick_apply,e] using hP.zero (one_le_mul_of_one_le_of_one_le hf.one_le hr) i

end Select


variable {src : ℕ → Point} {κ : ℕ → Cardinal.{0}} {T : Transfer src κ}
variable {I : ℕ → Type}
variable {V V' : ∀ n, I n → Type}
  [∀ n i, AddCommGroup (V n i)] [∀ n i, Module (src n).R (V n i)]
  [∀ n i, AddCommGroup (V' n i)] [∀ n i, Module (src n).R (V' n i)]
  {P : ∀ n i, ℝ → Set (V n i)} {Q : ∀ n i, ℝ → Set (V' n i)}

def quilt (P : ∀ n i, ℝ → Set (V n i)) (n : ℕ) (r : ℝ) : Set (∀ i, V n i) :=
  {x | ∀ i, x i ∈ P n i r}

variable {h : Gauge src (quilt P)} {h' : Gauge src (quilt Q)}
variable {X Y : Type} [AddCommGroup X] [Module T.target.R X]
  [AddCommGroup Y] [Module T.target.R Y]

theorem turn_coin (W : Window (h.ball T) X)
    (f : ∀ n i, Module.End (src n).R (V n i)) (o : ∀ n, I n)
    (F E : Module.End T.target.R X)
    (fr : ∀ {v x}, W.Rep 1 v x →
      W.Rep 1 (T.lin (fun n => LinearMap.piMap (f n)) v) (F x))
    (er : ∀ {v x}, W.Rep 1 v x → W.Rep 1 (T.lin (fun n => pick (o n)) v) (E x))
    (C : ℝ) {u v : ℕ → ℝ} (hu : POL' u) (hv : POL' v)
    (receipts : Receipts src (quilt P))
    (fee : ∀ᶠ n in uf.f,
      Expense (src n) (P n (o n)) (P n (o n)) (f n (o n) - gain n • LinearMap.id)
        (cool n ^ C * stain n) (C * u n / cool n + echoChange n (v n)))
    (x : X) :
    ∃ y, F y = E x := by
  classical
  suffices ∃ y, (F*E) y = E x from this.imp' E (fun _ => id)
  refine waterwheel W (fun n => LinearMap.piMap (f n) ∘ₗ pick (o n)) (fun n => pick (o n))
    _ _ ?_ er ?_ ?_ gain qp_gain' (slip_tiny C) ?_ x
  · intro v x hx
    rw [T.lin_comp_eq]
    exact fr (er hx)
  · refine Eventually.of_forall (fun n _ => funext (fun i => ?_))
    by_cases e : i = o n <;> simp [pick_apply,e]
  · refine Eventually.of_forall (fun n _ => funext (fun i => ?_))
    by_cases e : i = o n <;> simp [pick_apply,e]
  · refine ⟨slip_qp C,receipts,receipts,dyad_gain,fun n => cool n ^ C * stain n,_,
      ?_,negligible_echo C hu hv,?_⟩
    · rw [show slip C * (uf.cls gain).intReal =
          uf.cls fun n => cool n ^ C * stain n by unfold slip; ultra; simp [stain,gain,mul_assoc]]
    · filter_upwards [receipts,fee] with n h hn using expense_pick h hn


theorem fetch_coin [∀ n, Finite (I n)]
    (W : Window (h.ball T) X) (W' : Window (h'.ball T) Y)
    (f : ∀ n i, V n i →ₗ[(src n).R] V' n i) (F : X →ₗ[T.target.R] Y)
    (fr : ∀ {v x}, W.Rep 1 v x →
      W'.Rep 1 (T.lin (fun n => LinearMap.piMap (f n)) v) (F x))
    {C : ℝ} (hC : 1 ≤ C)
    {u : ∀ n, I n → ℝ} (hu : POL' (fun n => ∑ᶠ i, u n i))
    (left : Receipts src (quilt P)) (right : Receipts src (quilt Q))
    (fee : ∀ᶠ n in uf.f, ∀ i, Expense (src n) (P n i) (Q n i) (f n i)
      (cool n ^ C) (C * u n i / cool n)) :
    Loan W W' F ((N.log ^ 4).exp) := by
  refine ⟨by growth [huge_N],left,right,fun n => LinearMap.piMap (f n),
    1,fun n => cool n ^ C,_,.one,?_,negligible_fetch C hu,?_,?_⟩
  · rw [intReal_one]
    growth unfold [cool,l] [huge_N]
  · filter_upwards [fee] with n h
    have g := Expense.pi
      (Real.one_le_rpow (one_le_cool n) (zero_le_one.trans hC)) h
    let := Fintype.ofFinite (I n)
    simp only [finsum_eq_sum_of_fintype, div_eq_mul_inv,
      ← Finset.sum_mul, ← Finset.mul_sum] at g ⊢
    exact g
  · intro x
    obtain ⟨v,hv⟩ := W.exists_rep 1 x
    exact ⟨_,hv,fr hv⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Regen
