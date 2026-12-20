module

public import OAI.NumberTheory.BSD.C02.Chime.Counter
public import OAI.NumberTheory.RankCircuits.Aero.Newton

/-!
# Fixed-temperature masks

Here a binary sensor (two-ended instrument) is identified as exactly
a binary mask, after normalizing by negative log-price of a certain
geometric wire. The row-leg formalism then proves idempotence.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Bose OAI.NumberTheory.RankCircuits.Aero
  OAI.NumberTheory.ExtendedRiemannHypothesis Filter Chip Polynomial
open scoped Classical

namespace OAI.NumberTheory.BSD.C02.Chime.Counter

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
variable (R : Counter K) (lo hi : Pair Site)

/-! ## Polynomial rows -/

def row : R.Item A[X] →o R.Item A where
  toFun x := R.make (x.dev.row hi)
  monotone' := fun _ _ h => via ((R.make_le.mp (by simpa [make])).row _)

lemma row_mint (d : Device Site A[X]) :
    R.row hi (mint R.mkt d) = mint R.mkt (d.row hi) :=
  same (Device.Same.row ((R.make_le.mp (mint_dev _).le).antisymm
    (R.make_le.mp (mint_dev _).ge)) hi)


lemma row_issue (x : R.Item A) (y) :
    R.row hi (issue CAlgHom x + y) = x + R.row hi y := by
  obtain ⟨_,rfl⟩ := mint_surj _ x
  obtain ⟨_,rfl⟩ := mint_surj _ y
  rw [issue_mint, ← mint_prod,row_mint,row_mint,← mint_prod]
  exact same (Device.row_inject ..)

lemma row_coin (y : R.Item A[X]) (c) :
    R.row hi (y + coin c) = R.row hi y + coin c := by
  rw [add_comm, add_comm (R.row hi y), ← R.row_issue,issue_coin]

lemma row_port (y : R.Item A[X]) :
    R.row hi (y + port R.P hi X) = R.row hi y := by
  obtain ⟨_,rfl⟩ := mint_surj _ y
  rw [port, ← mint_prod,row_mint,row_mint]
  exact same (Device.row_tap ..)

lemma scope_eq (z : A) :
    scope R.P lo hi z = R.row hi (port R.P lo (C z + X)) :=
  (R.row_mint ..).symm

lemma pulse_self : pulse R.P hi hi = 0 := by simp [pulse,hingeCost]

lemma row_X :
    R.row hi (port R.P hi X) = (0 : R.Item A) := by
  simpa [R.scope_eq, R.pulse_self] using scope_zero (A:=A) R.P (hi:=hi) (.inr rfl)

lemma row_zero : R.row hi (0 : R.Item A[X]) = (0 : R.Item A) := by
  rw [← R.row_port, zero_add, row_X]

/-! ## Binary sensor -/

def glass (z : A) : R.Item A :=
  scope R.P lo hi z + coin (-pulse R.P lo hi)

lemma issue_glass {B : Type} [CommRing B] [Algebra K B] (f : A →ₐ[K] B) (z : A) :
    issue f (R.glass lo hi z) = R.glass lo hi (f z) := by simp [glass,issue_scope]

def fork (z : A) : R.Item A[X] :=
  port R.P hi X + port R.P lo (C z - X)

lemma fork_stock (z : A) : Stock (R.fork lo hi z) := (stock_port ..).add (stock_port ..)

lemma glass_neg_eq (z : A) :
    R.glass lo hi (-z) = R.row hi (R.fork lo hi z) + coin (-pulse R.P lo hi) := by
  rw [glass,scope_eq, fork,add_comm (port R.P hi X),row_port,map_neg,
    ← port_neg _ _ (C z-X), neg_sub, add_comm (-C z), sub_eq_add_neg]

lemma through {z : A} {x} (h : issue CAlgHom x ≤ R.fork lo hi z) :
    x + R.glass lo hi (-z) ≤ R.glass lo hi (-z) := by
  rw [glass_neg_eq, ← add_assoc, ← row_issue]
  exact add_le_add ((R.row hi).monotone ((R.fork_stock ..).combine h le_rfl)) le_rfl

variable {lo hi}

lemma glass_nn (h : Low lo hi) (z : A) : 0 ≤ R.glass lo hi z := by
  rw [glass, ← coin_move, zero_add]
  exact pulse_le_scope _ h z

lemma glass_supply (h : Low lo hi) (x y : A) :
    R.glass lo hi (x+y) ≤ port R.P hi x + port R.P lo y := by
  rw [glass, coin_move, neg_neg]
  exact scope_supply _ h x y

lemma glass_add_neg (h : Low lo hi) (z : A) :
    R.glass lo hi z + R.glass lo hi (-z) ≤ R.glass lo hi (-z) := by
  apply R.through
  rw [issue_glass,fork]
  exact (congrArg _ (add_sub_cancel X _)).symm.le.trans (R.glass_supply h _ _)

lemma glass_neg (h : Low lo hi) (z : A) :
    R.glass lo hi (-z) = R.glass lo hi z := by
  have m (x : A) : R.glass lo hi x ≤ R.glass lo hi (-x) :=
    (le_add_of_nonneg_right (R.glass_nn h _)).trans (R.glass_add_neg h x)
  exact le_antisymm (by simpa using m (-z)) (m z)

lemma glass_stock (h : Low lo hi) (z : A) :
    Stock (R.glass lo hi z) :=
  ⟨R.glass_nn h z,by simpa only [R.glass_neg h] using R.glass_add_neg h z⟩

variable {α β : Type} [Finite α]

lemma glass_stamp (h : Low lo hi) (hl : lo.score ≤ 0)
    {z : α → K} (hz : ∀ i, R.v (z i) ≤ 1) :
    R.glass lo hi z ≤ stamp R.mkt lo.site z := by
  rw [glass, coin_move, neg_neg]
  exact scope_via_stamp _ h hl hz

lemma decode [Fintype β] (h : lo.score ≤ 0)
    (f : α → β) {z : β → K} (hz : Function.Injective z) (hb : ∀ i, R.v (z i) ≤ 1)
    {c : ℝ} (hc : ∀ i, Real.log (R.v (delta z i)) - Nat.card β * lo.score ≤ c)
    (hs : Low (soften lo c) hi) :
    stamp R.mkt lo.site f ≤ R.glass lo hi (z ∘ f) +
      coin (pulse R.P lo hi - pulse R.P (soften lo c) hi + c) := by
  cases isEmpty_or_nonempty α
  · exact (R.items_eq ..).le
  have := (‹Nonempty α›.map f)

  apply (coin_cancel (pulse R.P (soften lo c) hi)).mp
  refine (recover R.P hz hb h hc hs f).trans ?_
  rw [glass,add_assoc,add_assoc]
  apply add_le_add le_rfl
  rw [← map_add, ← map_add]
  exact (congrArg coin (by ring)).le

end OAI.NumberTheory.BSD.C02.Chime.Counter


namespace OAI.NumberTheory.BSD.C02.Bell

open Chime

variable {p : Nat.Primes} {A : Type} [CommRing A] [Algebra (Cp p) A]

abbrev Shot.pair (u : Shot) (t : ℕ+) : Pair Site := ⟨u.site, u.depth / t⟩

lemma Shot.low {d u : Shot} (h : d.depth < u.depth ∨ d = u) (t : ℕ+) :
    Low (d.pair t) (u.pair t) := h.imp
  (fun e => div_lt_div_of_pos_right e (by positivity)) (fun e => by rw [e])

lemma Shot.pulse {K : Type} [Field K] (R : Counter K) (d u : Shot) (t) :
    pulse R.P (d.pair t) (u.pair t) = fee t u d := by rw [Aero.pulse,R.metric]; rfl

namespace Mints

lemma roots {x : Bell p A[X]} {f} (h : Mints x f) (u) :
    Mints (Bell.roots p u x) (fun t P => P.counter.row ((u t).pair t) (f t P)) := by
  obtain ⟨_,rfl,h⟩ := h
  rw [Bell.roots,via_mk]
  refine byDev (fun t P => ?_)
  rw [← h, fromDev,fromDev,Counter.make,Counter.make,Counter.row_mint]
  exact mint_eq (.prodComm ..) (fun _ _ _ h => ⟨h.2,h.1⟩) (fun _ => rfl)
    (fun _ => add_comm ..)

lemma taps (y : ℕ+ → A) (x b) :
    Mints (Bell.taps p y x b) (fun t P => port P.P ⟨x t,b t / t⟩ (y t)) :=
  byDev fun _ _ => rfl

lemma masks (y : ℕ+ → A) (u d) :
    Mints (Bell.masks p y u d)
      (fun t P => P.counter.glass ((d t).pair t) ((u t).pair t) (-y t)) := by
  rw [Bell.masks,binds_eq,mul_one,splits]
  refine ((((taps ..).mul (taps ..)).roots u).mul (cashes _)).congr fun t P => ?_
  rw [Counter.glass_neg_eq, Shot.pulse]
  rfl

lemma mask (y : A) {u d : Shot} (h : d.depth < u.depth ∨ d = u) :
    Mints (Bell.mask p y u d) (fun t P => P.counter.glass (d.pair t) (u.pair t) y) :=
  (masks ..).congr fun t P => P.counter.glass_neg (Shot.low h t) _

lemma stock {x : Bell p A} {f} (h : Mints x f)
    (hs : ∀ᶠ t in divF, ∀ P, Aero.Stock (f t P)) : Stock x :=
  ⟨one.le h (hs.mono fun _ k P => (k P).pos),
    (h.mul h).eq h (hs.mono fun _ k P => (k P).free (k P) le_rfl)⟩

end Mints

lemma roots_taps (u : ℕ+ → Shot) :
    roots p u (taps p (fun _ => (X : A[X])) (fun t => (u t).site) (fun t => (u t).depth)) = 1 :=
  ((Mints.taps ..).roots _).eq Mints.one
    (Eventually.of_forall fun _ P => P.counter.row_X _)

lemma stock_masks (y : ℕ+ → A) {u d : ℕ+ → Shot}
    (h : ∀ᶠ t in divF, (d t).depth < (u t).depth ∨ d t = u t) :
    (masks p y u d).Stock :=
  (Mints.masks ..).stock (h.mono fun _ k P => P.counter.glass_stock (Shot.low k _) _)

lemma hinge_sub_le {d x y : ℝ} (hd : 0 ≤ d) (hx : 0 < x) (hy : x ≤ y) :
    hingeCost d x - hingeCost d y ≤ d * Real.log (y / x) := by
  rw [hingeCost, hingeCost, ← mul_sub]
  rcases hd.eq_or_lt with rfl | hd
  · simp
  have yp := hx.trans_le hy
  have ex := sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (neg_lt_zero.mpr hx) hd))
  have ey := sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (neg_lt_zero.mpr yp) hd))
  apply mul_le_mul_of_nonneg_left _ hd.le
  rw [neg_sub_neg, ← Real.log_div ey.ne' ex.ne']
  apply Real.log_le_log (div_pos ey ex)
  have w := div_pos hx yp
  have v := sub_nonneg.mpr ((div_le_one yp).mpr hy)
  have c := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-y/d)) v w.le (sub_add_cancel ..)
  simp only [smul_eq_mul, Real.exp_zero,mul_zero,zero_add,mul_one,
    show x / y * (-y / d) = -x / d by field_simp] at c
  rw [div_le_div_iff₀ ex hx]
  field_simp at c ⊢
  linarith only [c]

lemma decode_bit (p : Nat.Primes) {α : Type} [Finite α] (f : α → Bool)
    {u d : Shot} (h : d.depth < u.depth) (k : d.depth ≤ 0) :
    record p f d.site ≤ mask p (fun i => if f i then 1 else 0) u d *
      cash (rho d.site u.site * Real.log ((u.depth - 2*d.depth)/(u.depth-d.depth))) := by
  let c := rho d.site u.site * Real.log ((u.depth - 2*d.depth)/(u.depth-d.depth))
  let b (t : ℕ+) := -(2*d.depth/t)
  let z (x : Bool) : Cp p := if x then 1 else 0
  have lim : Tendsto (fun t => c + b t) divF (nhds c) := by
    simpa using tendsto_const_nhds (x:=c) |>.add
      ((tendsto_const_nhds (x:=2*d.depth)).div_atTop tendsto_real).neg
  rw [← cashes_eq_cash lim]
  apply (Mints.record ..).le ((Mints.mask _ (.inl h)).mul (Mints.cashes _))
  refine Eventually.of_forall fun t P => ?_
  have hz : UnitCode P.counter.v z :=
    ⟨fun i => by cases i <;> simp [z], fun {i j} => by cases i <;> cases j <;> simp [z]⟩
  have tp : 0 < (t:ℝ) := by positivity
  have a : (d.pair t).score ≤ 0 := div_nonpos_of_nonpos_of_nonneg k tp.le
  have g : 2*d.depth < u.depth := by linarith
  have s : Low (soften (d.pair t) (b t)) (u.pair t) :=
    .inl (by simpa [soften,b] using div_lt_div_of_pos_right g tp)

  refine (P.counter.decode a f hz.inj hz.small ?_ s).trans (add_le_add le_rfl (coin_mono
    (add_le_add ?_ le_rfl)))
  · simp [hz.delta,b,mul_div_assoc]
  · simp only [pulse, P.counter.metric,soften,b,neg_neg, ← sub_div]
    refine (hinge_sub_le (rho_nonneg ..) (div_pos (sub_pos.mpr h) tp)
      (div_le_div_of_nonneg_right (by linarith) tp.le)).trans ?_
    rw [div_div_div_cancel_right₀ tp.ne']

end OAI.NumberTheory.BSD.C02.Bell
