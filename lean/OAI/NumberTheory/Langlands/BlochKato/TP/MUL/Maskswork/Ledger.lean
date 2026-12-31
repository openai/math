module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Maskswork.Powered
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Maskswork.Unary
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Maskswork.Factor
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Quarto

/-!
# Finite-stage ledger

Quantitative mask reading on sections via unary expense estimates.
We're at a high rectangle d, in raw F and its scaling X, with a
finite-stage presentation of F.W and budget predicates defining
a window to X.W. This local set of hypotheses is `Ledger`.

We read constants and small unary errors on X.W by giving
finite-stage witnesses on the presentation of F.W. The expense
estimate on those witnesses (unary grid fee) leads to a budget
for the self-reading of corresponding masks on X.
Then we can apply the factoring argument for actual samples.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Maskswork

open DC Filter Studio Scale
open scoped ENNReal
open Pixel Studio.Fabric

private lemma expense_pi {E : Point} {J : Type} [Fintype J]
    {V : J → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module E.R (V i)]
    {P : ∀ i, ℝ → Set (V i)}
    {f : ∀ i, Module.End E.R (V i)} {a : ℝ} (ha : 1 ≤ a) {b : J → ℝ}
    (h : ∀ i, Expense E (P i) (P i) (f i) a (b i)) :
    Expense E (fun r => {x | ∀ i, x i ∈ P i r}) (fun r => {x | ∀ i, x i ∈ P i r})
      (LinearMap.piMap f) a (∑ i, b i) := by
  refine ⟨ha, Finset.sum_nonneg fun i _ => (h i).nonneg, fun r hr => Point.Force.h_le ?_⟩
  intro x hx
  exact Point.Force.pi fun i => Point.Force.of_h (h i).nonneg ((h i).le _ hr) (hx i)

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {E : ℕ → Point} {κ : ℕ → Cardinal.{0}}
  {P : Packets K} {β : ℕ → ℝ} {T : Scale.Transfer E κ}
  (U : Raw P β T)
  {I : ℕ → Type}

abbrev RoomFee := ∀ n, Paint K → ℝ → Set (U.base n).A

def fee (d : HD I K) (low : RoomFee U) (n : ℕ) (r : ℝ) :
    Set (rooms U (reps d) n) :=
  {x | ∀ i, (x i).val ∈ low n (reps d n i) r}

variable {U}
variable {v : HR → Grid.Gauge U.system} {φ : Zrows I →+* (U.F I).A.End}
  (w : Powered v φ)
variable {d : HD I K} {low : RoomFee U} {g : Gauge E (fee U d low)}
  (W : Window (g.ball T) ((U.dust I v).X.W d))

/-- Local presentation and gauge on sections at d. -/
structure Ledger : Prop where
  high : (P.hbar I β).High d
  quarto : ∀ᶠ n in uf.f, ∀ i, Quarto P β (reps d n i)
  mass : POL' (fun n => ∑ᶠ i, Raw.vol P β (reps d n i))
  print : ∃ C, ∀ n, ∃ m, PrintOK β (E n) (U.base n).W m C (low n)
  receipts : Receipts E (fee U d low)
  bij : Function.Bijective ((U.dust I v).X.castH ∅ d)
  presentation : ∃ e : (U.F I).W d ≃ₗ[T.target.R] T.Obj (rooms U (reps d)),
    (∀ x, ∀ᶠ ω in T.env, ∀ i, (T.rep (e x) ω i).val = row U I x.val ω i) ∧
    ∀ l, Den l → ∀ x y, W.Rep l (e x) y →
      (w.rate.toOK.wWin d).Rep l ⟨x.val,x.prop.1⟩ ⟨y.val,y.prop.1⟩

variable {w W}

namespace Ledger

variable (h : Ledger w W)
include h

private theorem loan {c : Set (HD I K)} {g' : (U.dust I v).Good c}
    (bij : Function.Bijective ((U.dust I v).X.castH c d))
    {a : Op (U.F I) (U.F I) c 0}
    {b : Op (U.dust I v).X (U.dust I v).X c 0}
    (prom : Dust.Promotes g' g' Q a b)
    {f : ∀ n, Module.End (E n).R (rooms U (reps d) n)}
    {r : HR} (budget : Dilation E (fee U d low) (fee U d low) f Q r)
    (write : ∀ e : (U.F I).W d ≃ₗ[T.target.R] T.Obj (rooms U (reps d)),
      (∀ x, ∀ᶠ ω in T.env, ∀ i, (T.rep (e x) ω i).val = row U I x.val ω i) →
      ∀ x y, T.lin f (e x) = e y → a.Writes d d x.val y.val) :
    Loan W W ((U.dust I v).X.selfRead b d) r := by
  obtain ⟨e, row, rep⟩ := h.presentation
  refine loan_selfRead W e (g'.win d) bij
    (fun l hl x y p => g'.win_rf (rep l hl x y p))
    a budget ?_ (write e row)
  intro x y p
  simpa only [mul_one] using prom.diag d Den.one p

/-- Constant real label, scalar operator, empty cut. -/
theorem constant (c : ℝ) :
    Loan W W ((U.dust I v).X.selfRead (w.rate.coef (Aqp.const I c)) d) 1 := by
  have prom := (w.rate.select w.rate.toOK.good_empty).promotes
    (Round.floor_round (Aqp.const I c))
  let z := Round.floor (Aqp.const I c)
  rw [w.rate.token_eq] at prom
  rw [Dust.Row.coef]
  apply h.loan h.bij prom (scalar_dilation h.receipts c)
  intro e row
  exact scalar_writes (φ z) _ e row (fun n => roundReal n c) (w.square z)

variable (p : Duo I K) (bij : Function.Bijective ((U.dust I v).X.castH p.cuts d))
include bij

theorem mask_constant (c : ℝ) :
    Loan W W ((U.dust I v).X.selfRead (w.masks.map p (Aqp.const p.cells c)) d) 1 := by
  rw [show Aqp.const p.cells c = p.ofRow (Aqp.const I c) from rfl,
    w.pays, selfRead_cut h.bij bij]
  exact h.constant c

variable (wa : (P.hbed I β).w d p.x = HP.width p.a.pole)
  (wb : (P.hbed I β).w d p.y = HP.width p.b.pole)
include wa wb

omit bij wb in
private theorem unary_dilation {x : Aqp (Duo.single p.a p.u)} (hx : Crumbs x)
    {f : RoomMaps U (reps d)}
    (hf : Patch U (pairL p) (fun n i j => Round.floor x n ⟨i, j⟩) f) :
    Dilation E (fee U d low) (fee U d low)
      (fun n => LinearMap.piMap (f n)) Q allowance := by
  obtain ⟨C, print⟩ := h.print
  apply error_dilation h.receipts h.mass C
  filter_upwards [hf, hx, h.quarto, width_rows (pairL p) (draw d) wa, headroom_eventually]
    with n hf hx quarto width hh
  obtain ⟨_, print⟩ := print n
  have := w.clear.batch.finite n
  let := Fintype.ofFinite (I n)
  rw [finsum_eq_sum_of_fintype, Finset.mul_sum, Finset.sum_div]
  have ha : 1 ≤ headroom n ^ C * (4 * maxTag n) :=
    one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow ((by norm_num : (1 : ℝ) ≤ 2).trans hh)
        (zero_le_one.trans print.one_le))
      (one_le_mul_of_one_le_of_one_le (by norm_num) (maxTag_one _))
  refine expense_pi (f := f n)
    (P := fun i r => {y | y.val ∈ low n (reps d n i) r}) ha ?_
  intro i
  let a := (pairL p).rl n i
  apply print.fee (quarto i) (quarto i) _ (pairL p).axis a.marks_apart
    (by rw [Clasp.whole_marks]; exact (width i).symm) (maxTag_one n) hh
  intro y t mem
  obtain ⟨j, rfl⟩ := a.mem_marks.mp mem
  refine ⟨0, Round.floor x n ⟨i,j⟩, inf_eq_left.mpr (a.nonneg j), by rw [map_zero, add_zero],
    round_crumb (hx ⟨i,j⟩), ?_⟩
  rw [map_zero, add_zero]
  exact hf i y j

theorem unary_left (x : Aqp (Duo.single p.a p.u)) (hx : Crumbs x) :
    Loan W W ((U.dust I v).X.selfRead (w.masks.map p (p.ofLeft x)) d) allowance := by
  obtain ⟨f, hf⟩ := exists_patch w.br.ok (lr p) (draw d) h.high wa wb
    (fun n i j => Round.floor x n ⟨i,j⟩)
  apply h.loan bij (w.promotes p (Round.floor_round (p.ofLeft x)))
    (h.unary_dilation p wa hx hf)
  intro e row
  exact hf.writes (pairR p) (draw d) w.ready (lr p) e row

theorem unary_right (x : Aqp (Duo.single p.b p.u)) (hx : Crumbs x) :
    Loan W W ((U.dust I v).X.selfRead (w.masks.map p (p.ofRight x)) d) allowance := by
  have bij' : Function.Bijective ((U.dust I v).X.castH p.swap.cuts d) := by
    rwa [p.cuts_swap]
  rw [← w.ok.swap, selfRead_cut bij' bij, p.flipTo_ofRight]
  exact h.unary_left p.swap bij' wb wa x hx

theorem factor
    {l : ℕ} [Fact l.Prime] {J : Type} [Fintype J] [DecidableEq J]
    (r : Rotor K l J) (z : K) (sound : r.Sound) (cap : Captures p r z) (j k : J) :
    ∃ y : Aqp p.cells, (∀ n i, y.val n i = r.X (p.ζ i) j k) ∧
      Loan W W ((U.dust I v).X.selfRead (w.masks.map p
        (speed p.cells (-r.rate) * y - Aqp.const _ (r.U z j k))) d) allowance := by
  let read := (selfReadRing bij).comp (w.masks.map p)
  have e (x) : (U.dust I v).X.selfRead (w.masks.map p x) d = read x :=
    selfRead_eq bij _
  simp only [e]
  apply loss p r z W sound cap read
  · intro c; rw [← e]; exact h.mask_constant p bij c
  · intro x hx; rw [← e]; exact h.unary_left p bij wa wb x hx
  · intro x hx; rw [← e]; exact h.unary_right p bij wa wb x hx

end Ledger

end OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Maskswork
