module
public import OAI.NumberTheory.BSD.C05.Energy.Flatten

/-!
# Probes and promotion in the energy inequality

Without assuming closedness of the matrix degree:

* The energy inequality works with arbitrary simple charges, gives slope
  bounds and allows a stronger mixed statement even if more tests are
  present.
* To prove the basic (decoupled) inequality it's enough to check it with
  the first test a probe. This uses our reversal trick: after promoting to
  simple charges one can reverse and then telescope.
* To prove the energy inequality it's enough to verify optimizer-payment
  inequalities on probes.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.Paints.MatrixDegree
open HeckeWeil.AR

variable {P : Paint} {L : Type*} [RankLat L] {D : MatrixDegree P L}
  {e : P.Euler} {X Y : P.Swatch} {q r m : Request P L}

/-! ## Basic -/

/-- The decoupled comparison for a fixed first test implies universal payment. -/
lemma pays_of_dec
    (h : ∀ {ι : Type} [Fintype ι] {U : ι → L}, (∀ j, D.reg (U j)) →
      ∀ {Y : P.Swatch}, 0 ≤ Y →
      ∀ {a b : ι → ℝ}, 0 ≤ a → 0 ≤ b →
      D.energy (bid X U a) + D.pay e (bid X U a) (bid Y U b) ≤
        D.energy (bid X U a + bid Y U b)) :
    D.Pays D.Ticket e 0 X Y 0 := by
  apply Pays.of_earn
  intro q r hq hr ex _ t ht
  rw [← pay_smul_right]
  have h' := hr.smul ht.le
  obtain ⟨_,_,_,_,_,hU,ha,hb,_,e1,e2,_⟩ := (hq.joint h').repr_bid
  rw [← e1, ← e2, ex]
  exact h hU h'.nonneg.1 ha hb

namespace Basic

lemma pays_simple (h : D.Basic e) (hX : 0 ≤ X) (Y : P.Swatch) :
    D.Pays D.Simple e 0 X Y 0 :=
  (pays_of_dec fun hU _ hY => h.dec hU hX hY).promote h.finite

lemma earn_simple (h : D.Basic e) (hq : q.On D.Simple) (hr : r.On D.Simple) :
    D.Earn q r (D.pay e q r) :=
  (h.pays_simple hq.nonneg.1 _).earn hq hr rfl rfl

lemma dec_simple (h : D.Basic e) (hq : q.On D.Simple) (hr : r.On D.Simple) :
    D.energy q + D.pay e q r ≤ D.energy (q+r) :=
  (h.earn_simple hq hr).at_one

lemma pay_le_simple (h : D.Basic e) (hq : q.On D.Simple) (hr : r.On D.Simple) :
    D.pay e q r ≤ size (D.opt q) * size (D.opt r) :=
  (h.earn_simple hq hr).le (h.finite.ok hq.nonneg) (h.finite.ok hr.nonneg)

lemma pays_enlarge (h : D.Basic e) {X' Y' Z : P.Swatch} {k : ℝ}
    (hp : D.Pays D.Simple e k X Y Z)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hx : X ≤ X') (hy : Y ≤ Y') :
    D.Pays D.Simple e k X' Y' Z := by
  have q := hp.add_right h.finite hY (sub_nonneg.mpr hy) (fun _ hu => h.pays_simple hu _)
  rw [add_sub_cancel] at q
  have r := q.reverse h.finite h.symm (fun _ => id)
  have s := r.add_right h.finite hX (sub_nonneg.mpr hx) (fun _ hu => h.pays_simple hu _)
  rw [add_sub_cancel] at s
  exact s.reverse h.finite h.symm (fun _ => id)

end Basic

lemma basic_of_pays_probe (hf : D.Finite) (he : ∀ X Y, e X Y = e Y X)
    (h : ∀ i x Y, 0 ≤ Y → D.Pays D.Ticket e 0 (P.probe i x) Y 0) :
    D.Basic e := by
  have claim (Y : P.Swatch) (hy : 0 ≤ Y) : ∀ X, 0 ≤ X → D.Pays D.Ticket e 0 X Y 0 := by
    induction Y, hy using P.test_induction with
    | probe _ _ => exact fun X hX => (h _ _ X hX).reverse_ticket hf he
    | add _ _ h1 h2 ih1 ih2 => exact fun X hX => (ih1 X hX).add_right hf h1 h2 ih2
  refine ⟨hf, he, ?_⟩
  intro ι _ U hU X Y hX hY a b ha hb
  exact ((claim Y hY X hX).earn (D.on_bid hU hX ha) (D.on_bid hU hY hb) rfl rfl).at_one

lemma basic_of_probe (hf : D.Finite) (he : ∀ X Y, e X Y = e Y X)
    (h : ∀ {ι : Type} [Fintype ι] {U : ι → L}, (∀ j, D.reg (U j)) →
      ∀ i x {Y : P.Swatch}, 0 ≤ Y →
      ∀ {a b : ι → ℝ}, 0 ≤ a → 0 ≤ b →
      D.energy (bid (P.probe i x) U a) + D.pay e (bid (P.probe i x) U a) (bid Y U b) ≤
        D.energy (bid (P.probe i x) U a + bid Y U b)) :
    D.Basic e :=
  basic_of_pays_probe hf he fun i x _ _ => pays_of_dec (fun hU => h hU i x)

/-! ## EI -/

namespace EI

variable {i : P.I} {x y : P.axis i → ℝ}

private lemma mix_ticket (h : D.EI e)
    (j : q.Joint D.Ticket r m)
    (ex : q.1 = P.probe i x) (ey : r.1 = P.probe i y) (ez : m.1 = P.mix i x y) :
    D.energy q + (D.pay e q r - P.k i * D.tax m) ≤ D.energy (q+r) := by
  obtain ⟨_,_,_,_,_,hU,ha,hb,hc,e1,e2,e3⟩ := j.repr_bid
  rw [← e1, ← e2, ← e3, ex, ey, ez]
  exact h.mix hU i x y ha hb hc

lemma pays_mix_simple (h : D.EI e) (hx : P.probe i x ≤ X) (hy : P.probe i y ≤ Y) :
    D.Pays D.Simple e (P.k i) X Y (P.mix i x y) := by
  refine h.toBasic.pays_enlarge (Pays.promote ?_ h.finite)
    (P.probe_nonneg _ _) (P.probe_nonneg _ _) hx hy
  intro q r m j ex ey ez t ht
  have ey' : (t • r).1 = P.probe i (Real.sqrt t • y) := by
    rw [Prod.smul_fst, ey, P.probe_smul, Real.sq_sqrt ht.le]
  have ez' : (Real.sqrt t • m).1 = P.mix i x (Real.sqrt t • y) := by
    rw [Prod.smul_fst, ez, P.mix_smul_right]
  have k := h.mix_ticket (j.scale_right ht.le) ex ey' ez'
  rwa [pay_smul_right, tax_smul, Real.sq_sqrt ht.le,
    mul_left_comm (P.k i) t, ← mul_sub] at k

variable (h : D.EI e) (j : q.Joint D.Simple r m)
  (hx : P.probe i x ≤ q.1) (hy : P.probe i y ≤ r.1) (ez : m.1 = P.mix i x y)
include h j hx hy ez

lemma earn_mix_simple : D.Earn q r (D.pay e q r - P.k i * D.tax m) :=
  h.pays_mix_simple hx hy j rfl rfl ez

lemma mix_simple : D.energy q + (D.pay e q r - P.k i * D.tax m) ≤ D.energy (q+r) :=
  (h.earn_mix_simple j hx hy ez).at_one

lemma pay_mix_le_simple : D.pay e q r - P.k i * D.tax m ≤ size (D.opt q) * size (D.opt r) :=
  (h.earn_mix_simple j hx hy ez).le (h.finite.ok j.left.nonneg) (h.finite.ok j.right.nonneg)

end EI

/-! ## Payment via optimizers -/

variable (D) in
/-- Optimizer at q is attained and backs payment k toward r. -/
def Paid (q r : Request P L) (k : ℝ) : Prop :=
  D.Attains q ∧ k ≤ D.eval r (D.opt q)

variable {k l : ℝ}

lemma Maximizer.paid {F} (h : D.Maximizer q F) (hk : k ≤ D.eval r F) : D.Paid q r k :=
  ⟨h.attains, h.eq_opt ▸ hk⟩

lemma Paid.earn (h : D.Paid q r k) (hr : D.OK r) : D.Earn q r k :=
  (h.1.earn hr).mono h.2

lemma Paid.windfall (h : D.Paid q r k) (hr : D.OK r) :
    D.energy q + k + dist (D.opt (q+r)) (D.opt q) ^ 2 / 2 ≤ D.energy (q+r) := by
  have hi := (h.1.ok.add hr).gap h.1.regular
  rw [obj_add, h.1.obj_eq] at hi
  exact le_trans (add_le_add (add_le_add le_rfl h.2) le_rfl) hi

lemma Paid.mono (h : D.Paid q r k) (hle : l ≤ k) : D.Paid q r l := ⟨h.1, hle.trans h.2⟩

lemma Paid.add (h : D.Paid q r k) (h' : D.Paid q m l) : D.Paid q (r+m) (k+l) := by
  refine ⟨h.1, ?_⟩
  rw [eval_add]
  exact add_le_add h.2 h'.2

lemma Paid.smul (h : D.Paid q r k) (hl : 0 ≤ l) : D.Paid q (l • r) (l*k) := by
  refine ⟨h.1, ?_⟩
  rw [eval_smul]
  exact mul_le_mul_of_nonneg_left h.2 hl

lemma Maximizer.paid_atom {F G} (h : D.Maximizer q F) (e : P.Euler) (hG : D.Regular G)
    {a : ℝ} (ha : 0 ≤ a) :
    D.Paid q (atom G a) (D.pay e q (atom G a)) := by
  apply h.paid
  rw [pay_atom_right, eval_atom, pair_comm]
  exact mul_le_mul_of_nonneg_left (h.eval_le_pair hG) ha

lemma Paid.charges (h : D.Paid q (bare r.1) (D.pay e q (bare r.1)))
    (hr : r.On D.Regular) : D.Paid q r (D.pay e q r) := by
  refine ⟨h.1, ?_⟩
  rw [pay_eq_right, eval]
  apply add_le_add
  · simpa only [pay_bare_right, eval_bare] using h.2
  · refine Request.tally_mono hr.nonneg (fun F hF => ?_)
    rw [pair_comm]
    exact h.1.eval_le_pair (hr.good F hF)

lemma paid_of_probe (h : ∀ j y, D.Paid q (bare (P.probe j y)) (D.pay e q (bare (P.probe j y))))
    (hr : r.On D.Regular) : D.Paid q r (D.pay e q r) := by
  suffices ∀ Y : P.Swatch, 0 ≤ Y → D.Paid q (bare Y) (D.pay e q (bare Y)) from
    (this _ hr.nonneg.1).charges hr
  intro Y hY
  induction Y, hY using P.test_induction with
  | probe j y => exact h j y
  | add _ _ _ _ ih ih' =>
    rw [bare_add, pay_add_right]
    exact ih.add ih'

/-- Optimizer criterion for Basic. -/
lemma basic_of_paid (hf : D.Finite) (he : ∀ X Y, e X Y = e Y X)
    (h : ∀ {ι : Type} [Fintype ι] {U : ι → L}, (∀ j, D.reg (U j)) →
      ∀ i x j y {a : ι → ℝ}, 0 ≤ a →
      D.Paid (bid (P.probe i x) U a) (bare (P.probe j y))
        (D.pay e (bid (P.probe i x) U a) (bare (P.probe j y)))) :
    D.Basic e := by
  apply basic_of_probe hf he
  intro ι _ U hU i x Y hY a b ha hb
  have hr := D.on_bid hU hY hb
  have k := paid_of_probe (fun j y => h hU i x j y ha) hr.simple.regular
  exact (k.earn (hf.ok hr.nonneg)).at_one

/-- Optimizer criterion for EI. -/
lemma ei_of_paid (hf : D.Finite) (he : ∀ X Y, e X Y = e Y X)
    (dec : ∀ {ι : Type} [Fintype ι] {U : ι → L}, (∀ j, D.reg (U j)) →
      ∀ i x j y, i ≠ j → ∀ {a : ι → ℝ}, 0 ≤ a →
      D.Paid (bid (P.probe i x) U a) (bare (P.probe j y))
        (D.pay e (bid (P.probe i x) U a) (bare (P.probe j y))))
    (mix : ∀ {ι : Type} [Fintype ι] {U : ι → L}, (∀ j, D.reg (U j)) →
      ∀ i x y {a b c : ι → ℝ}, 0 ≤ a → 0 ≤ b → (∀ j, c j ^ 2 ≤ a j * b j) →
      D.Paid (bid (P.probe i x) U a) (bid (P.probe i y) U b)
        (D.pay e (bid (P.probe i x) U a) (bid (P.probe i y) U b)
          - P.k i * D.tax (bid (P.mix i x y) U c))) :
    D.EI e where
  toBasic := by
    apply basic_of_paid hf he
    intro ι _ U hU i x j y a ha
    by_cases h : i = j
    · subst j
      simpa using mix hU i x y ha le_rfl (c := 0) (by simp)
    · exact dec hU i x j y h ha
  mix hU i x y _ _ _ ha hb hc :=
    ((mix hU i x y ha hb hc).earn (hf.ok (bid_nonneg _ (P.probe_nonneg i y) hb))).at_one

end OAI.NumberTheory.BSD.Paints.MatrixDegree
