module

public import OAI.NumberTheory.BSD.C02.Rot.Twist.Envelope
public import OAI.NumberTheory.BSD.C02.Rot.Inside.Lines
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Scale

/-! Arithmetic transfer for the branching step.

* PF transfer to estimates: `Lineage.preSystem`.
* Dilation limits.
* PF transfer to tangent prices: `Seed.possible`.
-/

@[expose] public noncomputable section

/-! Nonzero tests, and a pre-system of estimates obeying PF. -/

namespace OAI.NumberTheory.BSD.C02.Rot.Inside
open HeckeWeil.T Transcendence.Tensor RankCircuits
open scoped Classical

variable {E K : Type} {F : NF}

open Transcendence.Schanuel.TensorPrice (Raw)

/-- A nonzero raw tensor. -/
structure Cargo (K E : Type) [Field K] extends Raw K E where
  ne : val ≠ 0

namespace Cargo
variable [Field K] (x y : Cargo K E) {d : E → E → ℝ} {C : Tariff K} {p q : Book E K}

abbrev ask (x : Cargo K E) (p : Book E K) := p.real x.lay x.val
abbrev mass (x : Cargo K E) (C : Tariff K) := (C.mass x.val).unbotD 0

lemma coe_ask (h : General d C p) : ↑(x.ask p) = p.val x.lay x.val :=
  h.coe_real _ x.ne

lemma bill (h : Estimate d C p) : ↑(x.ask p) = p.val x.lay x.val :=
  h.coe_real _ x.ne

lemma mass_coe (C : Tariff K) : ↑(x.mass C) = C.mass x.val := by
  rw [mass]
  cases e : C.mass x.val with
  | bot => exact (x.ne (C.mass_eq_bot.mp e)).elim
  | coe _ => rfl

def unit (K E : Type) [Field K] : Cargo K E := ⟨Raw.one K E, one_ne_zero⟩

def mul : Cargo K E := ⟨x.toRaw.prod y.toRaw, ExtendedRiemannHypothesis.tmul_ne_zero x.ne y.ne⟩
def pow (n : ℕ) : Cargo K E := ⟨x.toRaw.power n, ExtendedRiemannHypothesis.tpow_ne_zero x.ne n⟩
def place {E' : Type} (x : Cargo K E) (f : E → E') : Cargo K E' := ⟨x.toRaw.map f, x.ne⟩

lemma unit_ask (h : General d C p) : (unit K E).ask p = 0 :=
  real_unit h _

lemma unit_mass (C : Tariff K) : (unit K E).mass C = 0 := by
  rw [← WithBot.coe_eq_coe, mass_coe]
  change C.mass (1 : Unit → K) = _
  simp [C.mass_eq, ExtendedRiemannHypothesis.soft_const]

lemma mul_ask (h : General d C p) : (x.mul y).ask p = x.ask p + y.ask p :=
  h.real_tmul x.lay y.lay x.ne y.ne

lemma mul_mass (C : Tariff K) : (x.mul y).mass C = x.mass C + y.mass C := by
  rw [← WithBot.coe_eq_coe, WithBot.coe_add, mass_coe, mass_coe, mass_coe]
  exact C.mass_tmul x.val y.val

lemma pow_ask (h : General d C p) (n : ℕ) : (x.pow n).ask p = n * x.ask p := by
  rw [← nsmul_eq_mul, ← WithBot.coe_eq_coe, WithBot.coe_nsmul, coe_ask _ h, coe_ask _ h]
  exact h.val_tpow ..

lemma pow_mass (C : Tariff K) (n : ℕ) : (x.pow n).mass C = n * x.mass C := by
  rw [← nsmul_eq_mul, ← WithBot.coe_eq_coe, WithBot.coe_nsmul, mass_coe, mass_coe]
  exact C.mass_pow ..

lemma draw_le (h : Estimate d C q) (s : Draw q p) : x.ask p ≤ x.ask q := by
  rw [← WithBot.coe_le_coe, coe_ask _ (s.perfect h).toGeneral, bill _ h]
  exact s.le ..

lemma draw_eq (h : Estimate d C q) : ∃ p, Draw q p ∧ x.ask p = x.ask q := by
  obtain ⟨p,s,e⟩ := h.draw x.lay x.val
  exact ⟨p,s,congrArg (fun a => a.unbotD 0) e⟩

lemma of_val {x y : Cargo K E} (e : x.toRaw = y.toRaw) : x = y := by
  cases x; cases y; cases e; rfl

def emb (x : Cargo F E) (v : Spot F) : Cargo v.K E :=
  ⟨x.toRaw.base v.emb, v.emb_ne x.ne⟩

lemma unit_emb (v : Spot F) : (unit F E).emb v = unit v.K E :=
  of_val (congrArg (Raw.of (unit F E).lay) (funext fun _ => map_one v.emb))

lemma mul_emb (x y : Cargo F E) (v : Spot F) :
    (x.mul y).emb v = (x.emb v).mul (y.emb v) :=
  of_val (congrArg (Raw.of (x.mul y).lay) (v.emb_tmul ..))

lemma pow_emb (x : Cargo F E) (n : ℕ) (v : Spot F) :
    (x.pow n).emb v = (x.emb v).pow n :=
  of_val (congrArg (Raw.of (x.pow n).lay)
    (funext (fun i => map_prod v.emb (fun j => x.val (i j)) Finset.univ)))

lemma place_emb {E' : Type} (x : Cargo F E) (f : E → E') (v : Spot F) :
    (x.place f).emb v = (x.emb v).place f := rfl

lemma pow_integral {x : Cargo F E} (hx : Integral x.val) (n : ℕ) :
    Integral (x.pow n).val :=
  fun i => IsIntegral.prod (s := Finset.univ) _ (fun j _ => hx (i j))

open scoped NumberField

lemma denominator (a : Raw F E) : ∃ c : F, c ≠ 0 ∧ Integral (c • a.val) := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (𝓞 F)) a.val
  refine ⟨algebraMap (𝓞 F) F b.val, ?_, fun i => ?_⟩
  · exact (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr
      (nonZeroDivisors.ne_zero b.property)
  · obtain ⟨x,hx⟩ := hb i
    change IsIntegral ℤ (_ * a.val i)
    rw [← Algebra.smul_def, ← hx]
    exact x.property

set_option backward.isDefEq.respectTransparency false in
/-- Integral reservoir for a cold draw. -/
lemma reservoir {q p : Book E F} (h : Estimate d (Tariff.cold F) q) (s : Draw q p)
    (t : Finset (Cargo F E)) (ε : ℝ) (he : 0 < ε) :
    ∃ a : Cargo F E, Integral a.val ∧ ∀ x ∈ t,
      (x.mul a).ask q ≤ x.ask p + a.ask p + ε := by
  obtain ⟨b,hb,hres⟩ := s.reservoir (t.image Cargo.toRaw) ε he
  obtain ⟨c,hc,hi⟩ := denominator b
  let a : Cargo F E := ⟨.of b.lay (c • b.val), smul_ne_zero hc hb⟩
  have hp := (s.perfect h).toGeneral
  refine ⟨a,hi,fun x hx => ?_⟩
  rw [← WithBot.coe_le_coe, bill _ h, WithBot.coe_add, WithBot.coe_add, coe_ask _ hp, coe_ask _ hp]
  have e : tmul x.val (c • b.val) = c • tmul x.val b.val :=
    funext fun _ => mul_left_comm ..
  change q.val _ (tmul _ (c • b.val)) ≤ _ + p.val _ (c • b.val) + _
  rw [e, h.val_smul, hp.val_smul, Tariff.cold_scalar hc, zero_add, zero_add]
  exact hres _ (Finset.mem_image_of_mem _ hx)

end Cargo

abbrev Season (F : NF) (E : Type) :=
  ℕ+ → (v : Spot F) → Book E v.K

/-- PF for estimate books. All tests in this file are nonzero. -/
structure PreSystem (d : E → E → ℝ) (q : Book E F) (w : Season F E) : Prop where
  cold : Estimate d (Tariff.cold F) q
  warm (t v) : Estimate d (v.rate t) (w t v)
  dom (t v) (x : Cargo F E) :
    (x.emb v).ask (w t v) ≤ x.ask q + (x.emb v).mass (v.rate t)
  pf (t) {s : Finset (Spot F)} (hs : Enough s) (x : Cargo F E) (hi : Integral x.val) :
    0 ≤ ∑ v ∈ s, ((x.emb v).ask (w t v) - x.ask q)

end OAI.NumberTheory.BSD.C02.Rot.Inside

/-! Thermal prices in the lineage of twist envelopes; PF transfer to estimates. -/

namespace OAI.NumberTheory.BSD.C02.Rot.Inside
open HeckeWeil.T Transcendence.Tensor RankCircuits
open scoped Classical

variable {E K : Type} {F : NF}
open Transcendence.Schanuel.TensorPrice (Raw)
open Twist

variable {H : Sheet E} {G : Frame H} [Field K] {C : Tariff K}

namespace Cargo

/-- Twist as a single piece of cargo. -/
def twist (x : Cargo K E) (R : Run G) : Cargo K G.S :=
  ⟨.of (R.D.layout H.page G.o (G.fold ∘ R.i) (fun c => x.lay.pow (R.l c)))
    (R.D.tensor (fun c => tpow x.val (R.l c))), R.D.load_ne _ x.ne⟩

lemma twist_emb (x : Cargo F E) (R : Run G) (v : Spot F) :
    (x.twist R).emb v = (x.emb v).twist R := by
  apply of_val
  apply congrArg (Raw.of (x.twist R).lay)
  ext
  simp [twist, emb, Raw.of, Raw.base, Deck.tensor, tpow, tpi]

lemma twist_integral {x : Cargo F E} (hx : Integral x.val) (R : Run G) :
    Integral (x.twist R).val := by
  intro i
  simp only [twist, Raw.of, Deck.tensor, tpow, tpi]
  exact IsIntegral.prod _ (fun _ _ => IsIntegral.prod _ (fun _ _ =>
    IsIntegral.prod _ (fun _ _ => hx _)))

lemma twist_mass (x : Cargo K E) (R : Run G) (C : Tariff K) :
    (x.twist R).mass C ≤ R.m * x.mass C + R.err * C.c := by
  rw [← WithBot.coe_le_coe, mass_coe]
  exact (R.D.load_mass _ C (x.mass_coe C).ge).trans (WithBot.coe_le_coe.mpr
    (add_le_add le_rfl (by
      rw [mul_comm R.err]
      exact mul_le_mul_of_nonneg_left R.logTag_le C.c_nonneg)))

lemma coe_twist {p : Book G.S K} (hp : Perfect G.d C p) (x : Cargo K E) (R : Run G) :
    ↑((x.twist R).ask p) = R.load p x.lay x.val := coe_ask _ hp.toGeneral

lemma ask_le (x : Cargo K E) (P : Pool H C) (b : ℝ) (hb : 0 ≤ b) {r : ℝ}
    (h : ∀ (G : Frame H) p, P.ok G p → ∀ R : Run G,
      (x.twist R).ask p ≤ R.m * r + R.err * b) :
    x.ask P.book ≤ r := by
  rw [← WithBot.coe_le_coe, bill _ P.estimate]
  refine Pool.Admissible.val ⟨b,hb,fun G p hp R => ?_⟩
  rw [← coe_twist (P.perfect hp), WithBot.coe_le_coe]
  exact h G p hp R

lemma upper (x : Cargo K E) (P : Pool H C) (ε : ℝ) (he : 0 < ε) :
    ∃ b, 0 ≤ b ∧ ∀ (G : Frame H) p, P.ok G p → ∀ R : Run G,
      (x.twist R).ask p ≤ R.m * (x.ask P.book + ε) + R.err * b := by
  have lt : P.book.val x.lay x.val < ↑(x.ask P.book + ε) := by
    rw [← bill _ P.estimate, WithBot.coe_lt_coe]
    exact lt_add_of_pos_right _ he
  obtain ⟨b,hb,g⟩ := P.adm lt
  refine ⟨b,hb,fun G p hp R => ?_⟩
  rw [← WithBot.coe_le_coe, coe_twist (P.perfect hp)]
  exact g G p hp R

end Cargo

/-- Cold pool and thermal criterion on its parent-frame prices.
The specification records the thermal good event(s) we wish to preserve. -/
structure Lineage (F : NF) (H : Sheet E) where
  cold : Pool H (Tariff.cold F)
  Q (G : Frame H) : Spec F G.S
  criterion {G : Frame H} {h} (ok : cold.ok G h) : Criterion G.d h (Q G)

namespace Lineage
variable (L : Lineage F H)

def warm (t : ℕ+) (v : Spot F) : Pool H (v.rate t) where
  ok G p := ∃ h, L.cold.ok G h ∧ Thermal G.d h t v p ∧ L.Q G t v p
  perfect := by
    rintro G p ⟨h,_,th,_⟩
    exact th.perfect
  sparse ε he := by
    obtain ⟨G,h,R,ok,hm,hr⟩ := L.cold.sparse ε he
    obtain ⟨p,hp,_⟩ := L.criterion ok t _ (enough_infinities F)
      (Layout.subsingle _ Unit) 1 one_ne_zero (Integral.one _ _) 1 one_pos
    exact ⟨G,p v,R,⟨h,ok,hp v⟩,hm,hr⟩

private lemma cap {h : Book G.S F} (ok : L.cold.ok G h) (t : ℕ+)
    {s : Finset (Spot F)} (hs : Enough s) (x : Cargo F G.S) (hi : Integral x.val)
    {b : Spot F → ℝ} (hb : ∀ v p, (L.warm t v).ok G p → (x.emb v).ask p ≤ b v) :
    s.card * x.ask h ≤ ∑ v ∈ s, b v := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨p,hp,f⟩ := L.criterion ok t s hs x.lay x.val x.ne hi ε he
  change -ε ≤ ∑ v ∈ s, ((x.emb v).ask (p v) - x.ask h) at f
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at f
  apply le_trans _ (add_le_add (Finset.sum_le_sum
    (fun v _ => hb v (p v) ⟨h,ok,hp v⟩)) le_rfl)
  linarith only [f]

lemma dom (t : ℕ+) (v : Spot F) (x : Cargo F E) :
    (x.emb v).ask (L.warm t v).book ≤ x.ask L.cold.book + (x.emb v).mass (v.rate t) := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨b,hb,k⟩ := x.upper L.cold ε he
  rw [add_right_comm]
  refine Cargo.ask_le _ _ _ (add_nonneg hb (v.rate t).c_nonneg) ?_
  rintro G p ⟨h,ok,th,_⟩ R
  rw [mul_add, mul_add R.err, add_add_add_comm]
  refine le_trans ?_ (add_le_add (k G h ok R) ((x.emb v).twist_mass R _))
  rw [← x.twist_emb, ← WithBot.coe_le_coe, WithBot.coe_add,
    Cargo.coe_ask _ th.perfect.toGeneral, Cargo.coe_ask _ (L.cold.perfect ok).toGeneral,
    Cargo.mass_coe]
  exact th.dom ..

/-- PF transfer. -/
theorem preSystem :
    PreSystem H.d L.cold.book (fun t v => (L.warm t v).book) where
  cold := L.cold.estimate
  warm t v := (L.warm t v).estimate
  dom := L.dom
  pf t {s} hs x hi := by
    rcases s.eq_empty_or_nonempty with e|hne
    · simp [e]
    have pos : 0 < (s.card : ℝ) := by exact_mod_cast hne.card_pos
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_nonneg, ← le_div_iff₀' pos]
    refine le_of_forall_pos_le_add fun ε he => ?_
    choose b hb f using fun v => (x.emb v).upper (L.warm t v) ε he
    refine x.ask_le L.cold ((∑ v ∈ s, b v) / s.card)
      (div_nonneg (Finset.sum_nonneg (fun v _ => hb v)) pos.le)
      (fun G h ok R => ?_)
    let a v := (x.emb v).ask (L.warm t v).book
    have g : s.card * (x.twist R).ask h ≤ ∑ v ∈ s, (R.m * (a v + ε) + R.err * b v) :=
      L.cap ok t hs (x.twist R) (Cargo.twist_integral hi R)
        (fun v p hp => by rw [Cargo.twist_emb]; exact f v G p hp R)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, ← le_div_iff₀' pos, add_div,
      mul_div_assoc, mul_div_assoc, add_div, mul_div_cancel_left₀ _ pos.ne'] at g
    exact g

end Lineage
end OAI.NumberTheory.BSD.C02.Rot.Inside

/-! Dilation limits on a cone. -/

namespace OAI.NumberTheory.BSD.C02.Rot.Inside
open HeckeWeil.T Transcendence.Tensor RankCircuits
open scoped Classical

variable {E K : Type} {F : NF}
variable [Field K]
open Filter Topology
open ExtendedRiemannHypothesis (scaleBot)

variable {d : E → E → ℝ} {p : Book E K}

def raiseBy (p : Book E K) (z : ℝ) : Book E K :=
  ⟨fun L T => scaleBot z (p.val L T)⟩

lemma raw_scale (z : ℝ) (a : WithBot ℝ) :
    (scaleBot z a).unbotD 0 = z * a.unbotD 0 := by
  cases a <;> simp [ExtendedRiemannHypothesis.scaleBot_coe]

lemma raise_rate (p : Book E K) (z : ℝ) (s : Finset E) :
    (raiseBy p z).rate s = z * p.rate s := by
  rw [Book.rate, Book.rate, ← mul_div_assoc]
  exact congrArg (· / _) (raw_scale z (p.ghz s Bool))

structure Heats (z : ℝ) (C D : Tariff K) : Prop where
  pos : 0 < z
  scalar (a : K) : scaleBot z (C.scalar a) = D.scalar a
  fee {X Y : Type} [Finite X] [Finite Y] (A : Matrix Y X K) :
    scaleBot z (C.feeOp A) = D.feeOp A

lemma heats_cold {z : ℝ} (hz : 0 < z) : Heats z (Tariff.cold K) (Tariff.cold K) where
  pos := hz
  scalar a := by
    by_cases ha : a = 0
    · rw [Tariff.scalar_eq_bot _ |>.mpr ha, ExtendedRiemannHypothesis.scaleBot_bot]
    · rw [Tariff.cold_scalar ha, ExtendedRiemannHypothesis.scaleBot_zero]
  fee A := by
    by_cases ha : A = 0
    · rw [Tariff.feeOp_eq_bot _ |>.mpr ha, ExtendedRiemannHypothesis.scaleBot_bot]
    · rw [Tariff.cold_feeOp ha, ExtendedRiemannHypothesis.scaleBot_zero]

lemma Spot.raise_lam (v : Spot F) (t n : ℕ+) :
    n * (v.rate (t*n)).lam = (v.rate t).lam := by
  rw [Spot.lam, Spot.lam]
  simp

lemma Spot.charge (v : Spot F) (t n : ℕ+) (x) :
    scaleBot n ((v.rate (t*n)).charge x) = (v.rate t).charge x := by
  rw [Tariff.charge, Tariff.charge, ExtendedRiemannHypothesis.scaleBot_scaleBot, raise_lam]

lemma Spot.heats (v : Spot F) (t n : ℕ+) :
    Heats n (v.rate (t*n)) (v.rate t) where
  pos := by positivity
  scalar a := by
    rw [Tariff.scalar, Tariff.scalar, Spot.charge]
    cases v <;> rfl
  fee A := by
    rw [Tariff.feeOp, Tariff.feeOp, Spot.charge]
    cases v <;> rfl

lemma Spot.raise_mass (v : Spot F) (t n : ℕ+) (x : Cargo v.K E) :
    n * x.mass (v.rate (t*n)) = x.mass (v.rate t) := by
  rw [Cargo.mass, Cargo.mass, ← raw_scale, Tariff.mass, Tariff.mass, v.charge]
  cases v <;> rfl

lemma Spot.raise_c (v : Spot F) (t n : ℕ+) :
    n * (v.rate (t*n)).c = (v.rate t).c := by
  have e : (v.rate (t*n)).arch = (v.rate t).arch := by cases v <;> rfl
  simp only [Tariff.c, e]
  split
  · rw [← mul_div_assoc, raise_lam]
  · rw [mul_zero]

variable {z : ℝ} {C D : Tariff K}

lemma Heats.raise (hz : Heats z C D) (hp : Perfect d C p) :
    Perfect (fun u v => z * d u v) D (raiseBy p z) where
  val_eq_bot := ExtendedRiemannHypothesis.scaleBot_eq_bot.trans hp.val_eq_bot
  val_tmul L M T U := by simp only [raiseBy, hp.val_tmul, ExtendedRiemannHypothesis.scaleBot_add]
  val_smul L a T := by simp only [raiseBy, hp.val_smul, ExtendedRiemannHypothesis.scaleBot_add, hz.scalar]
  val_mv ha T := by
    simp only [raiseBy, ← hz.fee, ← ExtendedRiemannHypothesis.scaleBot_add]
    exact ExtendedRiemannHypothesis.scaleBot_mono hz.pos.le (hp.val_mv ha T)
  move L u v T := by
    simp only [raiseBy, mul_assoc, ← ExtendedRiemannHypothesis.scaleBot_coe, ← ExtendedRiemannHypothesis.scaleBot_add]
    exact ExtendedRiemannHypothesis.scaleBot_mono hz.pos.le (hp.move ..)
  split hs := ⟨by
    intro X I _ _ L hL T hd
    rw [raise_rate]
    simp only [raiseBy, (hp.split hs).direct hL hd, ExtendedRiemannHypothesis.scaleBot_soft hz.pos]⟩

variable [SMul ℝ E]

/-- Minimal cone geometry. Allows duplicated roots and zero distances. -/
structure Conic (d : E → E → ℝ) where
  o : E
  root (x) : d o ((0:ℝ) • x) = 0
  scale (x y) {r : ℝ} (hr : 0 < r) : d (r • x) (r • y) = r * d x y
  assoc (x : E) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : r • s • x = (r*s) • x
  line (x : E) {r s : ℝ} (hr : 0 ≤ r) (hs : r ≤ s) :
    d (r • x) (s • x) = (s-r) * d o x

/-- Full rate along rays. -/
def RayFull (d : E → E → ℝ) (p : Book E K) :=
  ∀ [DecidableEq E] (x : E) (r s : ℝ), 0 ≤ r → r ≤ s →
    p.rate {r • x, s • x} = d (r • x) (s • x)

def zoom (p : Book E K) (z : ℝ) : Book E K :=
  (raiseBy p z).map (z⁻¹ • ·)

lemma ask_zoom (x : Cargo K E) (z : ℝ) :
    x.ask (zoom p z) = z * (x.place (z⁻¹ • ·)).ask p :=
  raw_scale z _

namespace Conic
variable (g : Conic d)
include g

lemma zoom_perfect (hp : Perfect d C p) (hz : Heats z C D) :
    Perfect d D (zoom p z) :=
  (hz.raise hp).map (by intro u v; rw [g.scale _ _ (inv_pos.mpr hz.pos),
    mul_inv_cancel_left₀ hz.pos.ne'])

lemma zoom_rate [DecidableEq E] (hp : Perfect d C p) (hz : Heats z C D)
    (u v : E) (a : ℝ)
    (e : p.rate {z⁻¹ • u, z⁻¹ • v} = d (z⁻¹ • u) (z⁻¹ • v) + a) :
    (zoom p z).rate {u,v} = d u v + z*a := by
  rw [zoom, (hz.raise hp).rate_map_pair, raise_rate, e, g.scale _ _ (inv_pos.mpr hz.pos),
    mul_add, mul_inv_cancel_left₀ hz.pos.ne']

variable (hp : Perfect d (Tariff.cold K) p)
include hp

lemma ask_root (x : Cargo K E) :
    (x.place ((0:ℝ) • ·)).ask p ≤ 0 := by
  let y := x.place ((0:ℝ) • ·)
  have hc : ¬ (Tariff.cold K).arch := by simp [Tariff.cold]
  have hc0 : freightD d y.lay.view (fun _ => g.o) id = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    have mem : u ∈ (x.lay.map ((0:ℝ) • ·)).supp := y.lay.view.finite_supp.mem_toFinset.mp hu
    rw [Layout.supp_map] at mem
    obtain ⟨v,_,rfl⟩ := mem
    rw [id_eq, g.root, zero_mul]
  rw [← WithBot.coe_le_coe, Cargo.coe_ask _ hp.toGeneral]
  apply (hp.upper g.o y.lay y.val).trans
  rw [hc0, WithBot.coe_zero, add_zero]
  exact mass_nonpos hc (fun i => ExtendedRiemannHypothesis.trivAV_le_one _)

lemma ask_anti (ray : RayFull d p) (x : Cargo K E) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    x.ask (zoom p b) ≤ x.ask (zoom p a) := by
  have hb := ha.trans_le hab
  let t := a/b
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg ha.le hb.le,(div_le_one hb).mpr hab⟩
  have e : t * a⁻¹ = b⁻¹ := by rw [show t = a/b from rfl]; field_simp
  have xa : 0 ≤ a⁻¹ := (inv_pos.mpr ha).le
  have xb : 0 ≤ b⁻¹ := (inv_pos.mpr hb).le
  have xba : b⁻¹ ≤ a⁻¹ := (inv_le_inv₀ hb ha).mpr hab
  let f (r : ℝ) := (x.place (r • ·)).ask p
  have root : f 0 ≤ 0 := g.ask_root hp x
  have convex : f b⁻¹ ≤ (1-t)*f 0 + t*f a⁻¹ := by
    refine hp.real_between (by simp [Tariff.cold]) (ExtendedRiemannHypothesis.trivAV K)
      (by simp [Tariff.cold]) x.lay x.val ((0:ℝ) • ·) (a⁻¹ • ·) (b⁻¹ • ·) ht ?_
    intro u
    rw [ray u _ _ le_rfl xb, ray u _ _ le_rfl xa, ray u _ _ xb xba,
      g.line u le_rfl xb, g.line u le_rfl xa, g.line u xb xba, ← e]
    constructor <;> ring
  rw [ask_zoom, ask_zoom]
  calc
    _ ≤ b * (t * f a⁻¹) := mul_le_mul_of_nonneg_left
      (convex.trans (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr ht.2) root))) hb.le
    _ = a * f a⁻¹ := by rw [← mul_assoc, show t = a/b from rfl, mul_div_cancel₀ _ hb.ne']

end Conic

lemma pn_high (r : ℝ) : ∀ᶠ n : ℕ+ in atTop, r ≤ (n : ℝ) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 r)
  have pos : 0 < m := by exact_mod_cast ((le_max_left ..).trans_lt hm)
  exact (eventually_ge_atTop (⟨m,pos⟩ : ℕ+)).mono fun _ e =>
    ((le_max_right ..).trans hm.le).trans (Nat.cast_le.mpr e)

omit [SMul ℝ E] in
lemma ask_limits {I : Type*} {f : I → Book E K} {l : Filter I} [l.NeBot]
    (hp : Tendsto f l (𝓝 p)) (hf : ∀ᶠ i in l, Perfect d C (f i))
    (x : Cargo K E) :
    Tendsto (fun i => x.ask (f i)) l (𝓝 (x.ask p)) :=
  tendsto_book_real hp (hf.mono fun _ h => h.toGeneral) _ _

structure Tangent (d : E → E → ℝ) (p h : Book E F) : Prop where
  good : Global d h
  below (x : Cargo F E) (n : ℕ+) : x.ask h ≤ x.ask (zoom p n)
  approx (t : Finset (Cargo F E)) (ε : ℝ) (he : 0 < ε) :
    ∃ n : ℕ+, ∀ x ∈ t, x.ask (zoom p n) ≤ x.ask h + ε

lemma Conic.zoom_place (g : Conic d) (x : Cargo K E) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (x.place (r • ·)).ask (zoom p (r * a)) = r * x.ask (zoom p a) := by
  rw [ask_zoom, ask_zoom, mul_assoc, Cargo.ask, Cargo.ask]
  simp only [Cargo.place, Transcendence.Schanuel.TensorPrice.Raw.map,
    Transcendence.Schanuel.TensorPrice.Raw.of, ← Layout.map_comp]
  have eq : ((r * a)⁻¹ • ·) ∘ (r • ·) = (a⁻¹ • · : E → E) := by
    funext x
    rw [Function.comp_apply, g.assoc x (by positivity) hr, mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ hr.ne', mul_one]
  rw [eq]

theorem Conic.tangent (g : Conic d) {p : Book E F}
    (hp : Perfect d (Tariff.cold F) p)
    (pair : ∀ [DecidableEq E] (u v : E), p.rate {u,v} = d u v) :
    ∃ h, Tangent d p h := by
  let f (n : ℕ+) := zoom p n
  let U := Ultrafilter.of (atTop (α := ℕ+))
  have hf : ∀ᶠ n in U, Perfect d (Tariff.cold F) (f n) :=
    Eventually.of_forall fun n => g.zoom_perfect hp (heats_cold (by positivity))
  obtain ⟨h,hh,lim⟩ := Perfect.subseq g.o U hf
  have ray : RayFull d p := fun _ _ _ _ _ => pair ..
  have below (x : Cargo F E) (a : ℝ) (ha : 0 < a) : x.ask h ≤ x.ask (zoom p a) := by
    have : ∀ᶠ n : ℕ+ in U, a ≤ (n : ℝ) := Ultrafilter.of_le _ (pn_high a)
    exact le_of_tendsto (ask_limits lim hf x) (this.mono fun _ e => g.ask_anti hp ray x ha e)
  have hom (x : Cargo F E) (r : ℝ) (hr : 0 < r) :
      (x.place (r • ·)).ask h = r * x.ask h := by
    apply le_antisymm
    · apply ge_of_tendsto (tendsto_const_nhds.mul (ask_limits lim hf x))
      refine Eventually.of_forall fun n => ?_
      exact (below _ _ (mul_pos hr (show 0 < (n:ℝ) by positivity))).trans_eq
        (g.zoom_place x (by positivity) hr)
    · apply ge_of_tendsto (ask_limits lim hf (x.place _))
      refine Eventually.of_forall fun n => ?_
      have e := mul_le_mul_of_nonneg_left (below x (n/r) (by positivity)) hr.le
      rwa [← g.zoom_place x (by positivity) hr, mul_div_cancel₀ _ hr.ne'] at e
  refine ⟨h,⟨hh,?_,?_⟩,fun x n => below x n (by positivity),?_⟩
  · intro _ u v
    apply tendsto_nhds_unique_of_eventuallyEq
      (tendsto_rate lim (hf.mono fun _ h => h.toGeneral) _) tendsto_const_nhds
    refine Eventually.of_forall fun n => ?_
    simpa only [mul_zero, add_zero] using g.zoom_rate hp
      (heats_cold (show 0 < (n:ℝ) by positivity)) u v 0 (by rw [pair, add_zero])
  · intro I _ L T r hr
    by_cases ht : T = 0
    · rw [ht, hh.val_zero, hh.val_zero, ExtendedRiemannHypothesis.scaleBot_bot]
    rw [← hh.coe_real _ ht, ← hh.coe_real _ ht, ExtendedRiemannHypothesis.scaleBot_coe, WithBot.coe_eq_coe]
    exact hom ⟨.of L T,ht⟩ r hr
  · intro t ε he
    have : ∀ᶠ n in U, ∀ x ∈ t, x.ask (f n) ≤ x.ask h + ε :=
      (eventually_all_finite t.finite_toSet).mpr fun x _ =>
        (ask_limits lim hf x).eventually (ge_mem_nhds (lt_add_of_pos_right _ he))
    exact this.exists

end OAI.NumberTheory.BSD.C02.Rot.Inside

namespace OAI.NumberTheory.BSD.C02.Rot.Inside
open HeckeWeil.T Transcendence.Tensor RankCircuits
open scoped Classical

variable {E K : Type} {F : NF}
variable [Field K] [SMul ℝ E]
variable {d : E → E → ℝ}
open Filter Topology

namespace Cargo

/-- One batch: sites zoomed toward the root, tensor-powered, with reservoir. -/
def batch (x : Cargo K E) (n : ℕ+) (a : Cargo K E) : Cargo K E :=
  ((x.place ((n:ℝ)⁻¹ • ·)).pow n).mul a

lemma batch_ask (x : Cargo K E) {q : Book E K} {C : Tariff K}
    (hq : Perfect d C q) (n : ℕ+) (a) :
    (x.batch n a).ask q = x.ask (zoom q n) + a.ask q := by
  rw [batch, mul_ask _ _ hq.toGeneral, pow_ask _ hq.toGeneral, ask_zoom]

lemma batch_emb (x : Cargo F E) (v : Spot F) (n : ℕ+) (a) :
    (x.batch n a).emb v = (x.emb v).batch n (a.emb v) := by
  rw [batch, mul_emb, pow_emb, place_emb]; rfl

lemma batch_mass (v : Spot F) (x : Cargo v.K E) (t n : ℕ+) (a) :
    (x.batch n a).mass (v.rate (t*n)) =
      x.mass (v.rate t) + a.mass (v.rate t) / n := by
  rw [batch, mul_mass, pow_mass]
  refine congrArg₂ (· + ·) (v.raise_mass t n x) ?_
  rw [eq_div_iff (by positivity : (n:ℝ) ≠ 0), mul_comm]
  exact v.raise_mass t n a

lemma batch_integral {x a : Cargo F E} (hi : Integral x.val) (ha : Integral a.val) (n) :
    Integral (x.batch n a).val :=
  Integral.tmul (pow_integral (x := x.place _) hi n) ha

end Cargo

/-- Sufficient conditions for transfer to tangent, with selected exact pairs. -/
structure Seed (d : E → E → ℝ) (R : E → E → Prop)
    (q p : Book E F) (w : Season F E) : Prop extends PreSystem d q w where
  stable {u v} (e : R u v) {r : ℝ} (hr : 0 < r) : R (r • u) (r • v)
  draw : Draw q p
  exactCold [DecidableEq E] (u v) : p.rate {u,v} = d u v
  rays {j} : Draw q j → RayFull d j
  exactWarm {t v j} : Draw (w t v) j → Pairs d R t v j

namespace Seed

variable {q p h : Book E F} {w : Season F E} {R : E → E → Prop}
variable (L : Seed d R q p w) (g : Conic d) (tg : Tangent d p h)

include L

lemma selected : Perfect d (Tariff.cold F) p :=
  L.draw.perfect L.cold

include g in
lemma batch_anti (x a : Cargo F E) {m n : ℕ+} (e : m ≤ n) :
    (x.batch n a).ask q ≤ (x.batch m a).ask q := by
  obtain ⟨j,s,e₀⟩ := (x.batch n a).draw_eq L.cold
  rw [← e₀]
  apply le_trans _ ((x.batch m a).draw_le L.cold s)
  have pj := s.perfect L.cold
  rw [x.batch_ask pj, x.batch_ask pj]
  exact add_le_add
    (g.ask_anti pj (L.rays s) x (by positivity) (by exact_mod_cast e)) le_rfl

include tg

lemma batch_le (x a : Cargo F E) (n : ℕ+) :
    x.ask h + a.ask p ≤ (x.batch n a).ask q := by
  apply le_trans _ ((x.batch n a).draw_le L.cold L.draw)
  rw [x.batch_ask L.selected]
  exact add_le_add (tg.below ..) le_rfl

include g

lemma batch_reservoir (Z : Finset (Cargo F E)) (ε : ℝ) (he : 0 < ε) :
    ∃ a : Cargo F E, Integral a.val ∧ ∀ᶠ n : ℕ+ in atTop, ∀ x ∈ Z,
      (x.batch n a).ask q ≤ x.ask h + a.ask p + ε := by
  obtain ⟨m,hm⟩ := tg.approx Z _ (half_pos he)
  let B (x : Cargo F E) := (x.place ((m:ℝ)⁻¹ • ·)).pow m
  obtain ⟨a,ha,e⟩ := Cargo.reservoir L.cold L.draw (Z.image B) _ (half_pos he)
  refine ⟨a,ha,(eventually_ge_atTop m).mono (fun n hn x hx => ?_)⟩
  apply (L.batch_anti g x a hn).trans
  have r := e (B x) (Finset.mem_image_of_mem _ hx)
  rw [← Cargo.mul_ask _ _ L.selected.toGeneral] at r
  change (x.batch m a).ask q ≤ (x.batch m a).ask p + ε/2 at r
  rw [x.batch_ask L.selected] at r
  linarith only [r, hm x hx]

end Seed

abbrev Family (F : NF) (E : Type) := (v : Spot F) → Book E v.K

/-- Gap (PF credit) on cargo x. -/
def credit (h : Book E F) (u : Family F E) (x : Cargo F E) (v : Spot F) :=
  (x.emb v).ask (u v) - x.ask h

/-- Domination overrun (PF debit) on cargo y. -/
def debit (h : Book E F) (t : ℕ+) (u : Family F E) (y : Cargo F E) (v : Spot F) :=
  credit h u y v - (y.emb v).mass (v.rate t)

namespace Seed
variable {q p h : Book E F} {w : Season F E} {R : E → E → Prop}
variable (L : Seed d R q p w) (g : Conic d) (tg : Tangent d p h)
variable (t : ℕ+)
include L g tg

/-- With finite tests and tolerance, PF credit on target test simultaneously
pays all requested domination debits (one per spot in the sum). -/
lemma approx (x : Cargo F E) (hi : Integral x.val)
    (Z : Finset (Cargo F E)) (S : Finset (Spot F)) (ε : ℝ) (he : 0 < ε) :
    ∃ u : Family F E,
      (∀ v, Perfect d (v.rate t) (u v) ∧ Pairs d R t v (u v)) ∧
      ∀ s, Enough s → s ⊆ S → ∀ y : Spot F → Cargo F E, (∀ v ∈ s, y v ∈ Z) →
        0 ≤ ∑ v ∈ s, (credit h u x v - debit h t u (y v) v + ε) := by
  obtain ⟨a,ha,upper⟩ := L.batch_reservoir g tg Z _ (half_pos he)
  have small : ∀ᶠ n : ℕ+ in atTop, ∀ v ∈ S, (a.emb v).mass (v.rate t) / n ≤ ε/2 := by
    refine (eventually_all_finite S.finite_toSet).mpr fun v _ =>
      (pn_high ((a.emb v).mass (v.rate t) / (ε/2))).mono fun n e =>
        (div_le_iff₀' (by positivity)).mpr ?_
    exact (div_le_iff₀ (half_pos he)).mp e
  obtain ⟨n,hn,tiny⟩ := (upper.and small).exists
  choose j hj eq using fun v => ((x.batch n a).emb v).draw_eq (L.warm (t*n) v)
  have perf v := (hj v).perfect (L.warm _ _)
  let u (v : Spot F) := zoom (j v) n
  refine ⟨u,fun v => ⟨g.zoom_perfect (perf v) (v.heats t n),?_⟩,?_⟩
  · intro _ b c e
    exact (g.zoom_rate (perf v) (v.heats t n) b c _
      (L.exactWarm (hj v) _ _ (L.stable e (by positivity)))).trans
        (congrArg (_ + ·) (v.raise_c t n))
  intro s hs hS y hy
  apply (L.pf (t*n) hs (x.batch n a) (Cargo.batch_integral hi ha n)).trans
  refine Finset.sum_le_sum fun v hv => ?_
  rw [← eq, Cargo.batch_emb, Cargo.batch_ask _ (perf v)]
  have dec := (((y v).batch n a).emb v).draw_le (L.warm (t*n) v) (hj v)
  have dom := dec.trans (L.dom ..)
  rw [Cargo.batch_emb, Cargo.batch_ask _ (perf v), Cargo.batch_mass] at dom
  dsimp only [debit, credit, u]
  linarith only [dom, hn _ (hy v hv), tiny v (hS hv), L.batch_le tg x a n]

open scoped ExtendedRiemannHypothesis

lemma balance (x : Cargo F E) (hi : Integral x.val) :
    ∃ u : Family F E,
      (∀ v, Perfect d (v.rate t) (u v) ∧ Pairs d R t v (u v)) ∧
      ∀ s, Enough s → ∀ y : Spot F → Cargo F E,
        ∑ v ∈ s, debit h t u (y v) v ≤ ∑ v ∈ s, credit h u x v := by
  let I := Finset (Cargo F E) × Finset (Spot F) × ℕ+
  let α (i : I) := (i.2.2 : ℝ)
  have pos i : 0 < α i := by dsimp only [α]; positivity
  choose f h₀ h₁ using fun i : I =>
    L.approx g tg t x hi i.1 i.2.1 _ (inv_pos.mpr (pos i))
  let U := Ultrafilter.of (atTop (α := I))
  have perf v : ∀ᶠ i in U, Perfect d (v.rate t) (f i v) :=
    Eventually.of_forall fun i => (h₀ i v).1
  choose u pu lim using fun v => Perfect.subseq g.o U (perf v)
  refine ⟨u,fun v => ⟨pu v, Pairs.of_limit (lim v) (perf v)
    (Eventually.of_forall fun i => (h₀ i v).2)⟩,fun s hs y => ?_⟩
  have high (i : I) : ∀ᶠ j in U, i ≤ j := Ultrafilter.of_le _ (eventually_ge_atTop i)
  have large : Tendsto α U atTop := by
    refine tendsto_atTop.mpr fun r => ?_
    obtain ⟨n,hn⟩ := (pn_high r).exists
    exact (high (∅,∅,n)).mono fun _ e => hn.trans (Nat.cast_le.mpr e.2.2)
  rw [← sub_nonneg, ← Finset.sum_sub_distrib]
  have cv v z : Tendsto (fun i => credit h (f i) z v) U (𝓝 (credit h u z v)) :=
    (ask_limits (lim v) (perf v) (z.emb v)).sub tendsto_const_nhds
  have tnd v :
      Tendsto (fun i => credit h (f i) x v - debit h t (f i) (y v) v + (α i)⁻¹)
        U (𝓝 (credit h u x v - debit h t u (y v) v)) := by
    rw [← add_zero (_ - debit h t u (y v) v)]
    exact ((cv v x).sub ((cv v (y v)).sub tendsto_const_nhds)).add
      (tendsto_inv_atTop_zero.comp large)
  apply ge_of_tendsto (tendsto_finsetSum s (fun v _ => tnd v))
  exact (high (s.image y, s, 1)).mono fun i e =>
    h₁ i s hs e.2.1 y (fun v hv => e.1 (Finset.mem_image_of_mem y hv))

lemma criterion : Criterion d h (Pairs d R) := by
  intro t s hs X _ M T ht hi ε he
  let x : Cargo F E := ⟨.of M T,ht⟩
  obtain ⟨u,hu,hb⟩ := L.balance g tg t x hi
  let one := Cargo.unit F E
  have zero v : debit h t u one v = 0 := by
    unfold debit credit one
    rw [Cargo.unit_emb, Cargo.unit_mass, Cargo.unit_ask tg.good.perfect.toGeneral,
      Cargo.unit_ask (hu v).1.toGeneral, sub_zero, sub_zero]
  refine ⟨u,fun v => ⟨⟨(hu v).1,?_⟩,(hu v).2⟩,?_⟩
  · have s' : Enough (insert v s) := fun σ => Finset.mem_insert_of_mem (hs σ)
    let b := ∑ j ∈ insert v s, credit h u x j
    have bound z : debit h t u z v ≤ b := by
      have e := hb _ s' (fun j => if j = v then z else one)
      rw [Finset.sum_eq_single_of_mem v (Finset.mem_insert_self ..)
        (fun j _ hj => by rw [ite_eq_right hj, zero]), ite_eq_left rfl] at e
      exact e
    have nonpos z : debit h t u z v ≤ 0 := by
      by_contra! hp
      obtain ⟨n,hn⟩ := exists_nat_gt (b / debit h t u z v)
      have e := bound (z.pow n)
      rw [debit, credit, Cargo.pow_emb, Cargo.pow_mass,
        Cargo.pow_ask _ (hu v).1.toGeneral, Cargo.pow_ask _ tg.good.perfect.toGeneral,
        ← mul_sub, ← mul_sub] at e
      exact ((div_lt_iff₀ hp).mp hn).not_ge e
    intro Y _ N A
    by_cases ha : A = 0
    · rw [ha, show v.emb ∘ (0 : Y → F) = 0 by ext; simp, (hu v).1.val_zero]
      exact bot_le
    have e := nonpos ⟨.of N A,ha⟩
    rw [debit, credit, sub_nonpos, sub_le_iff_le_add', ← WithBot.coe_le_coe,
      WithBot.coe_add, Cargo.mass_coe, Cargo.coe_ask _ (hu v).1.toGeneral,
      Cargo.coe_ask _ tg.good.perfect.toGeneral] at e
    exact e
  · exact (neg_nonpos.mpr he.le).trans (by
      have e := hb _ hs (fun _ => one)
      simp only [zero, Finset.sum_const_zero] at e
      exact e)

omit tg in
/-- Transfer theorem, concluding the target for a conic board via estimates. -/
theorem possible : Possible F d R := by
  obtain ⟨h,tg⟩ := g.tangent L.selected L.exactCold
  exact ⟨h,tg.good,L.criterion g tg⟩

end Seed
end OAI.NumberTheory.BSD.C02.Rot.Inside
