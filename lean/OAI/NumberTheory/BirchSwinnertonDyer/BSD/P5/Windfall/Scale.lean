module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Encore

/-!
# Rounding and unifying trials

Work at an array of sizes, pitches (controls
for the two-rate estimate), width ratios, and play-end coordinates.
Pad the size to a common size at each ceiling. Use one dial per
ceiling. Given encore price bounds we recover a single two-rate
estimate, and a weight bound still in terms of pitch. Separately the
weight fits even within our fixed subquadratic allowance, however
slowly the desired pitch grows.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.CategoryTheory CategoryTheory Trial Real

variable {α : Type}

def rounded (x : ℝ) := 2 * (1 + (⌈x⌉₊ : ℝ))

lemma pace_le_rounded {x : ℝ} (h : 0 ≤ x) : pace x ≤ rounded x := by
  rw [rounded, pace, abs_of_nonneg h]; linarith [Nat.le_ceil x]

lemma rounded_le {x : ℝ} (h : 0 ≤ x) : rounded x ≤ 4 * pace x := by
  rw [rounded, pace, abs_of_nonneg h]; linarith [Nat.ceil_lt_add_one h]

def Binned {X} (u : α → ℝ) (f : α → X) : Prop :=
  ∀ i j, ⌈u i⌉₊ = ⌈u j⌉₊ → f i = f j

structure Pitch (u : α → ℝ) where
  r : α → ℝ
  nn : ∀ i, 0 ≤ u i
  one : ∀ i, 1 ≤ r i
  le : ∀ i, r i ≤ rounded (u i)
  escapes (a : ℝ) : ∃ z, ∀ i, r i < a → u i ≤ z
  binned : Binned u r

namespace Pitch

variable {u : α → ℝ} (p : Pitch u)

abbrev bill (i : α) : Dial := ⟨_,_,p.one i,p.le i⟩
abbrev wage (i : α) := (p.bill i).reward

def dial (D : ℝ) (hD : 1 ≤ D) (i : α) : Dial :=
  (p.bill i).larger (D * (p.bill i).v)
    (le_mul_of_one_le_left (p.bill i).pos.le hD)

lemma dial_reward (D : ℝ) (hD : 1 ≤ D) (i) :
    (p.dial D hD i).reward = D ^ 2 * p.wage i :=
  Dial.larger_reward ..

lemma dial_ge (D : ℝ) (hD : 1 ≤ D) (i) :
    D * pace (u i) ≤ (p.dial D hD i).v :=
  mul_le_mul_of_nonneg_left (pace_le_rounded (p.nn i)) (zero_le_one.trans hD)

lemma dial_binned (D : ℝ) (hD : 1 ≤ D) : Binned u (p.dial D hD) := by
  intro i j hij
  simp [dial, Dial.larger, rounded, hij, p.binned i j hij]

lemma wage_poly : Poly u p.wage := by
  refine ((((lin_pace u).const_mul 4).poly).pow 2).of_le' fun i => ?_
  rw [abs_of_nonneg (zero_le_one.trans (p.bill i).enough)]
  exact (p.bill i).upper.trans (pow_le_pow_left₀ (p.bill i).pos.le (rounded_le (p.nn i)) _)

def full (nn : ∀ i, 0 ≤ u i) : Pitch u where
  nn := nn
  r i := rounded (u i)
  one i := (one_le_pace _).trans (pace_le_rounded (nn i))
  le _ := le_rfl
  binned i j e := by simp [rounded, e]
  escapes a :=
    ⟨a, fun i h => ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)).trans
      ((pace_le_rounded (nn i)).trans h.le)⟩

lemma full_wage (nn : ∀ i, 0 ≤ u i) : Subquad u (full nn).wage := by
  refine ⟨16,fun i => ?_⟩
  rw [abs_of_nonneg (zero_le_one.trans ((full nn).bill i).enough)]
  change rounded (u i) ^ 2 / (1 + log (rounded (u i))) ≤ _
  calc
    _ ≤ (4 * pace (u i)) ^ 2 / logpace (u i) := div_le_div₀
      (sq_nonneg _) (pow_le_pow_left₀ ((full nn).bill i).pos.le (rounded_le (nn i)) _)
      (logpace_pos _) (add_le_add le_rfl (log_le_log (pace_pos _) (pace_le_rounded (nn i))))
    _ = _ := by unfold spiral; ring

lemma wage_tail {δ : ℝ} (pos : 0 ≤ δ) (le : δ ≤ 1/2) :
    Subquad u (fun i => rounded (u i) * p.r i ^ δ) := by
  refine ((full_wage p.nn).const_mul 2).of_le fun i => ?_
  have hp := (p.bill i).pos
  rw [abs_of_nonneg (mul_nonneg hp.le (rpow_nonneg (p.bill i).rp.le _))]
  exact ((mul_le_mul_of_nonneg_left (rpow_le_rpow (p.bill i).rp.le (p.le i) pos) hp.le).trans
    (((full p.nn).bill i).weight le)).trans (le_abs_self _)

lemma pot_poly (D) (hD) {r : α → ℝ} (w : Poly u r) :
    Poly u (fun i => (p.dial D hD i).reward + r i) := by
  simp only [dial_reward]
  exact ((Poly.const ..).mul p.wage_poly).add w

variable {C : Type*} [Category* C] [Preadditive C] [Price C]
variable (D : ℝ) (hD : 1 ≤ D) (r : α → ℝ) (T : Tariff)

/-- Encore prices at one endpoint. -/
def Paid (i : α) (z : ℝ) {X Y : C} (f : X ⟶ Y) : Prop :=
  let d := p.dial D hD i
  let c := d.reward + r i
  (∀ t, c ≤ t → z ≤ exp t → Quote f (T.cap t) t) ∧
    ∀ M, 1 ≤ M → T.bar M ≤ d.r → z ≤ exp (M*d.v) →
      Quote f (T.fee M * c) (M*d.v)

variable {r} (w : Poly u r)
include w

lemma ordinary {X Y : α → C} {F : ∀ i, X i ⟶ Y i}
    {z : α → ℝ} (e : ExpLin u z)
    (paid : ∀ i, p.Paid D hD r T i (z i) (F i)) :
    Ordinary u F := by
  obtain ⟨g,hg⟩ := (p.pot_poly D hD w).max e.ell.poly
  refine ⟨T.cap.comp (g + Growth.id), fun i h hh => ?_⟩
  let t := (g + Growth.id) (|u i| + h)
  have g_le : g |u i| ≤ t := by
    refine (g.mono (by linarith : |u i| ≤ |u i| + h)).trans ?_
    exact le_add_of_nonneg_right (Growth.id.nonneg _)
  have both := max_le_iff.mp (((le_abs_self _).trans (hg i)).trans g_le)
  have ez : z i ≤ exp t := by
    refine le_trans ?_ (exp_le_exp.mpr both.2)
    rw [ell, exp_log (by positivity)]
    linarith [le_abs_self (z i)]
  have le : h ≤ t :=
    (le_add_of_nonneg_left (abs_nonneg (u i))).trans ((le_max_right 0 _).trans
      (le_add_of_nonneg_left (g.nonneg _)))
  exact (((paid i).1 t both.1 ez).mono le_rfl le).price

/-- The two-rate bound uniformly at every request. -/
lemma rate (nn : ∀ i, 0 ≤ r i) (M) (hM : 1 ≤ M) :
    ∃ K : ℝ, ∀ i z, z ≤ exp (M * pace (u i)) → ∀ {X Y : C} {f : X ⟶ Y},
      p.Paid D hD r T i z f →
        Quote f (K * (p.wage i + r i)) (M * pace (u i)) := by
  obtain ⟨g,hg⟩ := (p.pot_poly D hD w).max ((lin_pace u).const_mul M).poly
  obtain ⟨a,e⟩ := p.escapes (T.bar M)
  refine ⟨max (T.cap (g a)) (T.fee M * D^2),
    fun i z le X Y f paid => ?_⟩
  have wage : 1 ≤ p.wage i + r i := le_add_of_le_of_nonneg (p.bill i).enough (nn i)
  by_cases bar : T.bar M ≤ (p.dial D hD i).r
  · have mv : M * pace (u i) ≤ M * (p.dial D hD i).v := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      exact (le_mul_of_one_le_left (pace_pos _).le hD).trans (p.dial_ge ..)
    refine (paid.2 M hM bar (le.trans (exp_le_exp.mpr mv))).mono ?_ mv
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans wage))
    rw [dial_reward, mul_assoc, mul_add (D^2)]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (le_mul_of_one_le_left (nn i) (by nlinarith))) (T.nn _)
  · have small := g.mono (show |u i| ≤ a by
      rw [abs_of_nonneg (p.nn i)]; exact e i (lt_of_not_ge bar))
    obtain ⟨f₁,f₂⟩ := max_le_iff.mp (((le_abs_self _).trans (hg i)).trans small)
    refine (paid.1 _ f₁ (le.trans (exp_le_exp.mpr f₂))).mono ?_ f₂
    exact (le_mul_of_one_le_right (T.cap.nonneg _) wage).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (zero_le_one.trans wage))

end Pitch

variable {u : α → ℝ} (p : Pitch u)

structure Bond (ε : ℝ) (z : α → ℤ) : Prop where
  pos : ∀ i, 0 < z i
  binned : Binned u z
  bound : ∃ J : ℝ, ∀ i, log (z i) ≤ J * (rounded (u i) * p.r i ^ ε)

lemma Bond.subquad {p : Pitch u} {ε} (pos : 0 ≤ ε) (le : ε ≤ 1/2)
    {z} (h : Bond p ε z) :
    Subquad u (fun i => ell (z i)) := by
  obtain ⟨J,b⟩ := h.bound
  refine ((Subquad.const u (log 2)).add ((p.wage_tail pos le).const_mul J)).of_le fun i => ?_
  rw [abs_of_nonneg (ell_nonneg _)]
  refine (le_trans ?_ (add_le_add (le_refl (log 2)) (b i))).trans (le_abs_self _)
  have hp : (1 : ℝ) ≤ z i := by exact_mod_cast h.pos i
  rw [ell, abs_of_pos (zero_lt_one.trans_le hp), ← log_mul (by norm_num)
    (zero_lt_one.trans_le hp).ne']
  exact log_le_log (by linarith) (by linarith)

variable {C : Type*} [Category* C] [Preadditive C] [Price C] {K : Kit C}
variable {s : α → K.Scene} {r : α → ℝ} {β ε : ℝ}

/-- A batch of section-reproducing continuations. -/
structure Batch (ε β : ℝ) (r : α → ℝ) (s : α → K.Scene) where
  m : α → ℕ
  bond : Bond p ε (fun i => m i)
  extend (i) (z : ℝ) : (s i).band ⟶ K.L (s i).x (s i).p z
  stream (i) : K.Stream (s i).x (s i).y (s i).b (s i).a (s i).p (extend i)
  reel (i) : K.Reel (s i).x (s i).b (s i).a (s i).p (s i).z β (m i) (extend i (s i).z)
  ordinary {z : α → ℝ} (e : ExpLin u z) (le : ∀ i, (s i).z ≤ z i) :
    Ordinary u (fun i => extend i (z i))
  rate (M : ℝ) (hM : 1 ≤ M) : ∃ J : ℝ, ∀ i z, (s i).z ≤ z → z ≤ exp (M * pace (u i)) →
    Quote (extend i z) (J * (p.wage i + r i)) (M * pace (u i))

lemma Pitch.batch (enc : K.Encore β) (pos : 0 < ε)
    (ratio : ∀ i, (s i).width / (s i).a = r i)
    (w : Poly u r)
    (settings : ∃ D : ℝ, 1 ≤ D ∧ ∀ i v, D*pace (u i) ≤ v → (s i).Eligible β v) :
    Nonempty (Batch p ε β r s) := by
  obtain ⟨D,hD,h⟩ := settings
  let d := p.dial D hD
  have e (i) := h i _ (p.dial_ge D hD i)
  have nn (i) : 0 ≤ r i := by
    rw [← ratio]
    exact div_nonneg (sub_nonneg.mpr (e i).wide) (s i).pos.le
  obtain ⟨c,-,T,pool⟩ := enc ε pos
  choose n hn log get using pool
  choose F st motion using fun i => get (d i) (s i) (e i)
  have pay (i) (z) (le : (s i).z ≤ z) : p.Paid D hD r T i z (F i z) := by
    simpa only [Kit.Scene.cost, Kit.Scene.extra, ratio, Paid] using (motion i z le).2
  refine ⟨⟨fun i => n (d i),?_,F,st,?_,?_,?_⟩⟩
  · refine ⟨fun i => Int.natCast_pos.mpr (hn _),fun i j h =>
      congrArg (fun a => (n a : ℤ)) (p.dial_binned _ _ i j h),
      c*D,fun i => ?_⟩
    rw [Int.cast_natCast, ← mul_assoc _ _ (_ ^ ε), mul_assoc c D]
    exact log (d i)
  · intro i
    simpa only [K.crop_self, Category.id_comp] using (motion i _ le_rfl).1
  · exact fun e le => p.ordinary D hD T w e (fun i => pay _ _ (le i))
  · intro M hM
    obtain ⟨J,hJ⟩ := p.rate (C := C) D hD T w nn M hM
    exact ⟨J,fun i z le b => hJ i z b (pay i z le)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
