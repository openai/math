module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Rates
public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Active
public import OAI.NumberTheory.Langlands.Tensor.ScoresAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Face
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Amplification-regularized cost on finite tables

Asymptotic cost via eventual upper bounds (limsup).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Analysis.Langlands

open Tensor Filter Topology

private def asym (f : ℕ → EReal) :=
  sInf ((↑) '' {r : ℝ | ∀ᶠ n in atTop, f n ≤ ↑((n:ℝ) * r)} : Set EReal)

private theorem upper {f : ℕ → EReal} {r : ℝ}
    (h : ∀ᶠ n in atTop, f n ≤ ↑((n:ℝ) * r)) : asym f ≤ r :=
  sInf_le ⟨r,h,rfl⟩

private theorem lower {f : ℕ → EReal} {a : EReal}
    (h : ∀ r : ℝ, (∀ᶠ n in atTop, f n ≤ ↑((n:ℝ) * r)) → a ≤ r) :
    a ≤ asym f := by
  apply le_sInf; rintro _ ⟨r,hr,rfl⟩; exact h r hr

private theorem linear {f : ℕ → EReal} {a : WithBot ℝ} (h : ∀ n, f n = wExtend (n • a)) :
    asym f = wExtend a := by
  cases a with
  | coe a =>
    have e (n) : f n = ↑((n:ℝ) * a) := by
      rw [h,← WithBot.coe_nsmul,nsmul_eq_mul,wExtend_coe]
    rw [wExtend_coe]
    refine le_antisymm (upper (Eventually.of_forall fun n => (e n).le)) (lower fun r hr => ?_)
    obtain ⟨n,hn,le⟩ := ((eventually_gt_atTop 0).and hr).exists
    rw [e,EReal.coe_le_coe_iff] at le
    exact EReal.coe_le_coe_iff.mpr ((mul_le_mul_iff_right₀ (by positivity : 0 < (n:ℝ))).mp le)
  | bot =>
    refine le_antisymm ?_ bot_le
    by_contra! lt
    obtain ⟨r,-,hr⟩ := EReal.exists_between_coe_real lt
    apply hr.not_ge
    apply upper
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [h,succ_nsmul,WithBot.add_bot,wExtend_bot]
    exact bot_le

private theorem shift {f g : ℕ → EReal} {δ : ℝ}
    (h : ∀ n, g n ≤ f n + ↑((n:ℝ) * δ)) : asym g ≤ asym f + δ := by
  apply (EReal.sub_le_iff_le_add (.inl (by simp)) (.inl (by simp))).mp
  refine lower fun r hr => (EReal.sub_le_iff_le_add (.inl (by simp)) (.inl (by simp))).mpr ?_
  rw [← EReal.coe_add]
  refine upper (hr.mono fun n hn => ?_)
  rw [mul_add,EReal.coe_add]
  exact (h n).trans (add_le_add hn le_rfl)

private theorem shift_eq {f g : ℕ → EReal} {δ : ℝ}
    (h : ∀ n, g n = f n + ↑((n:ℝ) * δ)) : asym g = asym f + δ := by
  refine le_antisymm (shift (fun n => (h n).le)) ?_
  apply (EReal.le_sub_iff_add_le (.inl (by simp)) (.inl (by simp))).mp
  rw [sub_eq_add_neg, ← EReal.coe_neg]
  refine shift fun n => ?_
  rw [h, add_assoc, ← EReal.coe_add, mul_neg, add_neg_cancel, EReal.coe_zero, add_zero]

private theorem sublinear {f g : ℕ → EReal} {c : ℝ}
    (h : ∀ n, 0 < n → g n ≤ f n + ↑(c * Real.log (2*n))) :
    asym g ≤ asym f := by
  refine lower fun r hr => ?_
  by_contra! lt
  obtain ⟨s,hrs,hs⟩ := EReal.exists_between_coe_real lt
  rw [EReal.coe_lt_coe_iff] at hrs
  have e : Tendsto (fun n : ℕ => Real.log (2 * n) / (2 * n) * (c * 2)) atTop (𝓝 0) := by
    have k := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2))
    simpa using k.mul_const (c * 2)
  apply hs.not_ge
  apply upper
  filter_upwards [hr, eventually_gt_atTop 0, e.eventually (gt_mem_nhds (sub_pos.mpr hrs))]
    with n hn hpos err
  refine (h n hpos).trans ((add_le_add hn le_rfl).trans ?_)
  rw [← EReal.coe_add,EReal.coe_le_coe_iff]
  change Real.log (2 * n) / (2 * n) * (c * 2) < s - r at err
  field_simp at err
  linarith

variable {X : Type}

public structure FiniteRates (x y : X) (p : Price X ℚ) (A : Type)
    [Ring A] [Algebra ℚ A] where
  cost : ∀ {I} [Finite I], Table X I → (I → A) → EReal
  wire : ∀ {I J F f G g δ R} [Finite I] [Finite J] [Finite R],
    Wire x y (I := I) (J := J) F f G g δ R → cost G g ≤ cost F f + δ
  face : ∀ {I} [Finite I] (F : Table X I) (f : I → A) {m}, F.fmt.LocalSum m →
    (∀ i, f i ≠ 0 → 0 ≤ m i) →
    cost F ({i | m i = 0}.indicator f) ≤ cost F f
  scalar_eq : ∀ {I} [Finite I] (F : Table X I) (t : I → ℚ),
    cost F (scalar A t) = wExtend (F.quote p t)
  product : ∀ {I J} [Finite I] [Finite J] (F : Table X I) (G : Table X J) (f : I → A) (t : J → ℚ),
    cost (F.prod G) (times f t) = cost F f + cost G (scalar A t)

public theorem finite_rates [ScoreAPI] {x y : X} {p : Price X ℚ} (hp : p.Law .trivial)
    {D : Club} (hD : D.Stable) (ha : Activates D p x y)
    {A : Type} [Ring A] [Algebra ℚ A] (ok : D.ok A) :
    Nonempty (FiniteRates x y p A) := by
  let a (n : ℕ) := (hD ok (Fin n)).some
  let cost {I} (F : Table X I) (f : I → A) := asym (fun n => high x y p (a n) F f)
  have scalar_eq {I} [Finite I] (F : Table X I) (t : I → ℚ) :
      cost F (scalar A t) = wExtend (F.quote p t) :=
    linear fun n => high_scalar (a n) hp hD ha F t
  refine ⟨{
    cost F f := cost F f
    scalar_eq := scalar_eq
    wire w := shift fun n => high_wire (a n) hp w
    face F f _ hm hnn := by
      obtain ⟨c,hc⟩ := high_face x y F f hp hD ha hm hnn
      exact sublinear fun n hn => hc n hn (a n)
    product F G f t := ?_
  }⟩
  rw [scalar_eq]
  cases e : G.quote p t with
  | bot =>
    have e0 : t = 0 := hp.score.bot_iff.mp e
    subst t
    rw [wExtend_bot,EReal.add_bot,show times f 0 = scalar A 0 by ext; simp [scalar,times],
      scalar_eq, Table.quote,hp.score.bot_iff.mpr rfl,wExtend_bot]
  | coe s =>
    rw [wExtend_coe]
    exact shift_eq fun n => high_product (a n) hp F G f t s e

end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
