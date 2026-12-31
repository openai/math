module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic.Helpers
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Series.Matches

/-!
# Evaluation at a positive-price cutoff

Across a `Board` (local, phase shifts frozen) we estimate evaluation
of the formal operations.

* For the inverse metric, volume and Einstein density we recover
  the true fields of the evaluated metric up to an error paying the
  cutoff price (with a width allowance).
* Thus we can begin a layer tower with the discrepancy left to the
  bare layer. Meanwhile the fixed-point equation against the evaluated
  formal density holds **exactly** (`Ready.eval_fp`).

See `Logic.API` for context.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic

set_option autoImplicit false

@[expose] public section

noncomputable section

section

open ZoomCalc

variable {σ : Type} [Finite σ]
variable {d : ℕ} {c r w : ℝ}

/-- Conditions to recover evaluation with slope `c`, reserve `r`, width `w`.
The cutoff degree `d` can be arbitrary. We use the tariff `Tariff.cap d c r`. -/
structure Cutoff (c r w : ℝ) : Prop where
  slope : 0 ≤ c
  width : 0 ≤ w
  bound : 20*w < r

omit [Finite σ] in
theorem Tariff.Valid.cutoff {t : Tariff σ} (h : t.Valid w) (hc : 0 ≤ c) :
    Cutoff c t.reserve w :=
  ⟨hc, h.width.le, by linarith only [h.width,h.bound]⟩

namespace Cutoff

variable (k : Cutoff c r w)
include k

theorem nonneg : 0 ≤ r := by linarith only [k.width, k.bound]

theorem modest : (Tariff.cap (σ := σ) d c r).Modest w :=
  ⟨Tariff.cap_balanced, k.width, k.bound.le⟩

variable [Zoom]

/-- Relation with fees for transporting polynomials. -/
def rel (d : ℕ) : EE.Rel (Series σ KC) KC where
  r p := Series.Matches d c r (p*w)
  mono h l := h.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) k.width)
  add := Series.Matches.add
  neg := Series.Matches.neg
  mul h h' := by rw [Nat.cast_add, add_mul]; exact h.mul h' k.slope k.nonneg
  zero := .zero
  one := by rw [Nat.cast_zero, zero_mul]; exact .one
  half := by
    rw [Nat.cast_zero, zero_mul, ← EE.map_half (Series.C (σ := σ) (R := KC))]
    exact .const (by rw [neg_zero]; exact price_half)

/-! ### Scalar ratios: a determinant matching a value -/

open Series

variable {f : Series σ KC} {b : KM} {x : KC}
variable (h : Matches d c r (4*w) f x)
variable (hb : Background w b) (he : f 0 = b.det)
include h hb he

omit hb in
private theorem delta : Price (c+r-4*w) (x-b.det) := by
  rw [← he]; exact h.delta k.slope

private theorem safe : x.re < 0 ∧ Low w x.re := by
  have hd := (k.delta h he).re
  rw [KC.sub_re] at hd
  have ha : High w (x.re - b.det.re) :=
    hd.high (by linarith only [k.width,k.bound,k.slope])
  constructor
  · have hl := ha.abs_lt hb.lower
    rw [abs_of_neg hb.negative] at hl
    have ht := (le_abs_self _).trans_lt hl
    exact (sub_lt_iff_lt_add.mp ht).trans_eq (neg_add_cancel _)
  · have hl := hb.lower.add ha
    rwa [add_sub_cancel] at hl

omit k h in
private theorem ratio_zero : (C b.det⁻¹ * f - 1 : Series σ KC) 0 = 0 := by
  rw [Series.sub_apply, mul_apply_zero, C_zero, he, one_apply_zero, inv_mul_cancel₀ hb.det_ne, sub_self]

private theorem ratio :
    Matches d c (r-5*w) 0 (C b.det⁻¹ * f - 1) (b.det⁻¹ * x - 1) := by
  have h₁ := (Matches.const hb.price_inv_det).mul h k.slope k.nonneg
  apply (h₁.sub (Matches.one.mono (by linarith only [k.width]))).reprice
  · rw [ratio_zero hb he]; exact Price.zero
  · linarith only

omit h hb he in
private theorem reclaim {g : Series σ KC} {y : KC} (hg : Matches d c (r-5*w) 0 g y) :
    Matches d c r (5*w) g y :=
  hg.reprice (hg.head.mono (by linarith only [k.width])) (by linarith only)

theorem inv :
    Matches d c r (6*w) (C b.det⁻¹ * inv1 (C b.det⁻¹ * f - 1)) x⁻¹ := by
  have hx := low_of_re (k.safe h hb he).2
  have hq : Matches d c r (5*w) (inv1 (C b.det⁻¹ * f - 1)) (b.det / x) := by
    apply k.reclaim
    apply (k.ratio h hb he).inv1 k.slope (by linarith only [k.bound,k.width]) (ratio_zero hb he)
    · rw [add_sub_cancel, div_eq_mul_inv, mul_mul_mul_comm,
        inv_mul_cancel₀ hb.det_ne, mul_inv_cancel₀ hx.ne_zero, one_mul]
    · have hp : Price 0 (b.det / x - 1) := by
        rw [div_sub_one hx.ne_zero]
        exact ((k.delta h he).sub_symm.div hx).mono (by linarith only [k.width,k.bound,k.slope])
      exact sub_add_cancel (b.det / x) 1 ▸ hp.add Price.one
  have e : b.det⁻¹ * (b.det / x) = x⁻¹ := by
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hb.det_ne, one_mul]
  rw [← e]
  exact ((Matches.const hb.price_inv_det).mul hq k.slope k.nonneg).mono (by linarith only)

theorem vol :
    Matches d c r (7*w)
      (C (KC.sqrt (-b.det)) * sqrt1 (C EE.half) (C b.det⁻¹ * f - 1)) (KC.sqrt (-x)) := by
  obtain ⟨hx,hl⟩ := k.safe h hb he
  have hx' : 0 < (-x).re := by rw [KC.neg_re]; exact neg_pos.mpr hx
  have hl' : Low w (-x).re := by rw [KC.neg_re]; exact hl.neg
  have hv := hb.low_det.neg.csqrt hb.neg_det
  have hq : Matches d c r (5*w) (sqrt1 (C EE.half) (C b.det⁻¹ * f - 1))
      (KC.sqrt (-x) / KC.sqrt (-b.det)) := by
    apply k.reclaim
    apply (k.ratio h hb he).sqrt1 (Matches.const (by rw [neg_zero]; exact price_half))
      k.slope (by linarith only [k.bound,k.width]) (ratio_zero hb he)
    · rw [EE.half, ← map_add, show (2⁻¹ : ℚ) + 2⁻¹ = 1 by norm_num, map_one]
    · rw [← sq, div_pow, KC.sq_sqrt hx', KC.sq_sqrt hb.neg_det, add_sub_cancel,
          neg_div_neg_eq, div_eq_inv_mul]
    · rw [div_sub_one hv.ne_zero]
      have hd := (k.delta h he).neg
      rw [neg_sub'] at hd
      exact ((price_sqrt_sub hx' hb.neg_det hl' hd).div hv).mono (by linarith only)
  have hs := (Matches.const (hb.price_root k.width)).mul hq k.slope k.nonneg
  rw [mul_div_cancel₀ _ hv.ne_zero] at hs
  exact hs.mono (by linarith only)

end Cutoff

/-! ## Pointwise matching -/

open Series

variable [Zoom] {α : Type} {ι : α → Type}

/-- Matching a matrix series at a single point. -/
def AtMatch (d : ℕ) (c r fee : ℝ) (z : Clocks ι × K4) (g : Meter σ ι) (a : KM) : Prop :=
  ∀ i j, Matches d c r fee (pack g z i j) (a i j)

theorem eval_pack (g : Meter σ ι) (z : Clocks ι × K4) (i j) (d) :
    eval d (pack g z i j) = eval d g z i j := by
  rw [eval, eval, Finset.sum_apply, Matrix.sum_apply]
  rfl

theorem eval_point (g : Series σ (Scalar ι)) (z : Clocks ι × K4) (d) :
    eval d (point g z) = eval d g z := by
  rw [eval, eval, Finset.sum_apply]
  rfl

namespace AtMatch

variable {z : Clocks ι × K4} {g : Meter σ ι} {a : KM}

section

variable {p : ℝ} (h : AtMatch d c r p z g a)
include h

theorem mono {q : ℝ} (le : p ≤ q) : AtMatch d c r q z g a := fun i j => (h i j).mono le

theorem err : Price (c*(d+1)+r-p) (eval d g z - a) := by
  intro i j
  rw [Matrix.sub_apply, ← eval_pack]
  exact (h i j).err

theorem price (hc : 0 ≤ c) (hr : 0 ≤ r) : Price (-p) a := fun i j => (h i j).price hc hr

theorem delta (hc : 0 ≤ c) : Price (c+r-p) (a - g 0 z) := fun i j => (h i j).delta hc

end

theorem of_pair {g' p e}
    (h : AtPair (Tariff.cap d c r) e (-p) z g g') :
    AtMatch d c r p z g (eval d g z) := by
  intro i j
  rw [← eval_pack]
  refine Matches.evaluated ?_ ?_
  · have hp := (h (n := 0) Tariff.cap_balanced.down.zero).left
    rw [Tariff.base_zero, zero_add] at hp
    exact hp i j
  · intro n hn hd
    have hp := (h hd).left
    rw [Tariff.base_of_ne _ hn] at hp
    exact hp i j

variable (h : AtMatch d c r w z g a) (k : Cutoff c r w)
include h k

theorem rel : (k.rel d).mat 1 (pack g z) a := by
  change AtMatch d c r (↑(1:ℕ)*w) z g a
  rw [Nat.cast_one, one_mul]
  exact h

theorem det : Matches d c r (4*w) (pack g z).det a.det := by
  have hd := (k.rel d).det (h.rel k)
  rw [Fintype.card_fin,mul_one] at hd
  exact hd

variable (hb : Background w (g 0 z))
include hb

theorem safe : a.det.re < 0 ∧ Low w a.det.re :=
  k.safe (h.det k) hb (Series.det_zero _)

theorem background (hs : a.IsSymm) : Background w a :=
  ⟨hs, h.price k.slope k.nonneg, (h.safe k hb).1, (h.safe k hb).2⟩

theorem upper : AtMatch d c r (10*w) z (upper g) a⁻¹ := by
  let R := k.rel (σ := σ) d
  change R.mat 10 (pack (Logic.upper g) z) a⁻¹
  rw [pack_upper hb.det_ne, Matrix.inv_def]
  have ha := R.adjugate (h.rel k)
  rw [Fintype.card_fin,mul_one] at ha
  rw [Ring.inverse_eq_inv]
  exact R.smul_mat (p := 6) (k.inv (h.det k) hb (det_zero _)) ha

theorem volume : Matches d c r (7*w) (point (volume g) z) (KC.sqrt (-a.det)) := by
  rw [point_volume hb.det_ne]
  exact k.vol (h.det k) hb (det_zero _)

theorem dens {dg : Fin 4 → KM} {ddg : Fin 4 → Fin 4 → KM}
    (hd : ∀ i, AtMatch d c r (10*w) z (dxMeter i g) (dg i))
    (hdd : ∀ i j, AtMatch d c r (10*w) z (dxMeter i (dxMeter j g)) (ddg i j))
    {Λ : KC} (hΛ : Price (-w) Λ) :
    AtMatch d c r (90*w) z (dens Λ g)
      (EE.density Λ (KC.sqrt (-a.det)) a a⁻¹ dg ddg) := by
  let R := k.rel (σ := σ) d
  have hl : w ≤ 10*w := by linarith only [k.width]
  have rΛ : R.r 10 (C Λ) Λ := Matches.const (hΛ.mono (neg_le_neg hl))
  have hv := (h.volume k hb).mono (show 7*w ≤ 10*w by linarith only [k.width])
  change R.mat (9*10) (pack (Logic.dens Λ g) z) _
  rw [pack_dens]
  exact R.density rΛ hv (h.mono hl) (h.upper k hb) hd hdd

end AtMatch

end

section

open ZoomCalc Series

/-! ## Local theorem -/

variable [Zoom] {σ α : Type} [Finite σ] {ι : α → Type}
variable {d : ℕ} {c r w : ℝ} {z : Clocks ι × K4} {g : Meter σ ι}

namespace Board

variable (h : Board (Tariff.cap d c r) w z g)
include h

theorem eval_hol : Hol (freeze (eval d g) z.1) (disc w z.2) := by
  have e : freeze (eval d g) z.1 = fun x => ∑ n ∈ MI.cap d, g n (z.1,x) := by
    funext x
    rw [freeze, eval, Finset.sum_apply]
  rw [e]
  exact Hol.sum fun n hn => h.hol (MI.mem_cap.mp hn)

theorem eval_match_on {x} (hx : x ∈ disc w z.2) :
    AtMatch d c r w (z.1,x) g (eval d g (z.1,x)) :=
  .of_pair ((h.refl (d := 0)).onDisc hx)

theorem eval_match : AtMatch d c r w z g (eval d g z) :=
  h.eval_match_on mem_disc_self

section

variable (k : Cutoff c r w)
include k

theorem eval_price : Raw.PriceOn (disc w z.2) (-w) (freeze (eval d g) z.1) :=
  fun _ hx => (h.eval_match_on hx).price k.slope k.nonneg

theorem eval_safe : (eval d g z).det.re < 0 ∧ Low w (eval d g z).det.re :=
  h.eval_match.safe k h.head

theorem eval_patch
    (hs : ∀ x ∈ disc w z.2, (eval d g (z.1,x)).IsSymm) :
    Raw.Patch w (freeze (eval d g) z.1) z.2 where
  nonneg := k.width
  hol := h.eval_hol
  price := h.eval_price k
  symm := hs
  pos := by rw [KC.neg_re]; exact neg_pos.mpr (h.eval_safe k).1
  low := by rw [KC.neg_re]; exact (h.eval_safe k).2.neg

theorem eval_upper :
    Price (c*(d+1)+r-10*w) (eval d (upper g) z - (eval d g z)⁻¹) :=
  (h.eval_match.upper k h.head).err

theorem eval_volume :
    Price (c*(d+1)+r-7*w) (eval d (volume g) z - KC.sqrt (-(eval d g z).det)) := by
  rw [← eval_point]
  exact (h.eval_match.volume k h.head).err

end

private theorem hol_entry (i j) (n) (hn : n ∈ MI.cap d) :
    Hol (fun x => g n (z.1,x) i j) (disc w z.2) :=
  fun _ ha hu => (h.hol (MI.mem_cap.mp hn) ha hu).entry i j

variable [ArcTheory]

private theorem dx_sum {x} (hx : x ∈ disc w z.2) (l i j : Fin 4) :
    EE.Spot.dm (freeze (eval d g) z.1) x l i j =
    ∑ n ∈ MI.cap d, dxMeter l g n (z.1,x) i j := by
  change difZ (fun y => eval d g (z.1,y) i j) _ (Pi.single l 1) = _
  simp only [eval, Finset.sum_apply, Matrix.sum_apply]
  exact HolAt.difZ_sum (fun n hn => (h.hol_entry i j n hn).at_disc hx) _

theorem dm_eval (l) :
    EE.Spot.dm (freeze (eval d g) z.1) z.2 l = eval d (dxMeter l g) z := by
  apply Matrix.ext; intro i j
  rw [h.dx_sum mem_disc_self, eval, Finset.sum_apply, Matrix.sum_apply]

theorem ddm_eval (p l) :
    EE.Spot.ddm (freeze (eval d g) z.1) z.2 p l = eval d (dxMeter p (dxMeter l g)) z := by
  apply Matrix.ext; intro i j
  change difZ (fun y => EE.Spot.dm (freeze (eval d g) z.1) y l i j) z.2 (Pi.single p 1) = _
  refine (difZ_congr (g := fun y => ∑ n ∈ MI.cap d, dxMeter l g n (z.1,y) i j) ?_ _).trans ?_
  · filter_upwards [disc_mem_nhdsZ w] with y hy
    exact h.dx_sum hy l i j
  · rw [HolAt.difZ_sum, eval, Finset.sum_apply, Matrix.sum_apply]
    · rfl
    · intro n hn
      exact ((h.hol_entry i j n hn).hol_difZ_const (.disc _ _) (Pi.single l 1)).at_disc mem_disc_self

theorem eval_dens_match (k : Cutoff c r w) {Λ : KC} (hΛ : Price (-w) Λ) :
    AtMatch d c r (90*w) z (dens Λ g) (Raw.E Λ (freeze (eval d g) z.1) z.2) := by
  rw [Raw.E, EE.Spot.density]
  refine h.eval_match.dens k h.head ?_ ?_ hΛ
  · intro i; rw [h.dm_eval]
    exact (AtMatch.of_pair ((h.refl (d := 0)).dxMeter i)).mono (by linarith only [k.width])
  · intro i j; rw [h.ddm_eval]
    exact (AtMatch.of_pair ((h.refl (d := 0)).dd i j)).mono (by linarith only [k.width])

/-- The evaluated formal density matches the raw density of the evaluated metric. -/
theorem eval_dens (k : Cutoff c r w) {Λ : KC} (hΛ : Price (-w) Λ) :
    Price (c*(d+1)+r-90*w) (eval d (dens Λ g) z - Raw.E Λ (freeze (eval d g) z.1) z.2) :=
  (h.eval_dens_match k hΛ).err

end Board

/-! ## Some consequences -/

theorem eval_isSymm (hs : ∀ n : MI σ, n.size ≤ d → (g n z).IsSymm) :
    (eval d g z).IsSymm := by
  rw [eval, Finset.sum_apply, Matrix.IsSymm, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun n hn => hs n (MI.mem_cap.mp hn)

section

variable {Λ : KC} {U : Set K4} {Ω : Set (K4 × K4)} {Q : MF → OH} {e : ℝ}
variable {H : OH} {θ : Clocks ι}

open Raw

/-- Constructing a bare-layer certificate. The checks are local to each
spacetime disc. On the optical side we just consume the raw error estimate. -/
theorem bare_of_boards [RawTheory] [ArcTheory]
    (hb : ∀ x ∈ U, ∃ w c r,
      Cutoff c r w ∧ e + 10100*w ≤ c*(d+1)+r ∧ Price (-w) Λ ∧
      (∀ y ∈ disc w x, Board (Tariff.cap d c r) w (θ,y) g) ∧
      (∀ y ∈ disc w x, (eval d g (θ,y)).IsSymm) ∧
      Hol (freeze (eval d (dens Λ g)) θ) (disc w x))
    (ho : PriceOn Ω e (H - Q (freeze (eval d g) θ))) :
    bare Λ U Ω Q e (freeze (eval d g) θ) (freeze (eval d (dens Λ g)) θ) H := by
  refine bare_of_error ?_ ho
  intro x hx
  obtain ⟨w,_,_,k,hle,hΛ,hg,hs,hf⟩ := hb x hx
  exact ⟨w,(hg x mem_disc_self).eval_patch k hs,hf, fun y hy =>
    ((hg y hy).eval_dens k hΛ).mono (by linarith only [hle,k.width])⟩

end

namespace Lit

variable [Finite α] [∀ a, Finite (ι a)]
variable (h : Lit (Tariff.cap d c r) w g)
variable (k : Cutoff c r w)
include h

theorem uniform_eval [RawTheory] : UniformZ w (eval d g) :=
  UniformZ.sum fun _ hn => h.uniform (MI.mem_cap.mp hn)

include k

theorem eval_background (hs : (eval d g z).IsSymm) : Background w (eval d g z) :=
  (h.board k.width z).eval_match.background k (h.star z) hs

theorem eval_patch (hs : ∀ z, (eval d g z).IsSymm) (θ x) :
    Raw.Patch w (freeze (eval d g) θ) x :=
  (h.board k.width (θ,x)).eval_patch k fun _ _ => hs _

theorem eval_upper :
    Price (c*(d+1)+r-10*w) (eval d (upper g) - fun z => (eval d g z)⁻¹) :=
  fun z => (h.board k.width z).eval_upper k

theorem eval_dens [ArcTheory] {Λ : KC} (hΛ : Price (-w) Λ) (θ) :
    Price (c*(d+1)+r-90*w)
      (freeze (eval d (dens Λ g)) θ - Raw.E Λ (freeze (eval d g) θ)) :=
  fun x => (h.board k.width (θ,x)).eval_dens k hΛ

end Lit

namespace Ready

open Raw

variable [Finite α] [∀ a, Finite (ι a)] [LinearOrder α]
variable [Theory] [RawTheory] [ArcTheory] {β : Type}
variable {F : Frame σ β ι} {L : β → Loom ι} {g : β → Meter σ ι}
variable {seed : β → Threads σ ι} {b : β}

theorem bare (h : Ready F L g seed)
    (hf : Funds F b (Tariff.cap d c r) (g b) (seed b))
    (hc : 0 ≤ c)
    {e} (he : e + 10100*F.w ≤ c*(d+1)+r)
    {θ} (hs : ∀ x, (eval d ((L b).fabric (g b) (seed b)) (θ,x)).IsSymm)
    {U Ω H} {Q : MF → OH}
    (ho : PriceOn Ω e (H - Q (freeze (eval d ((L b).fabric (g b) (seed b))) θ))) :
    bare (L b).Λ U Ω Q e
      (freeze (eval d ((L b).fabric (g b) (seed b))) θ)
      (freeze (eval d (dens (L b).Λ ((L b).fabric (g b) (seed b)))) θ) H := by
  refine bare_of_boards (fun x _ => ⟨F.w,c,r,hf.valid.cutoff hc,he,h.works.lambda_price b,
    fun _ _ => (h.fabric_lit hf).board h.works.width_pos.le _, fun x _ => hs x, ?_⟩) ho
  exact ((h.uniform_eval_dens (fun _ hn => hf.sub hn) b).freeze θ).hol x

end Ready

end

namespace Paid

open ZoomCalc Series

/-! ## Consequences of payment for evaluation -/

variable {σ A : Type} [Finite σ] [Prices A] [AddCommGroup A] [PriceGroup A]
variable {d : ℕ} {t : Tariff σ} {f : Series σ A} {p q c r : ℝ}

theorem eval_tail (h : Paid t p f) (hd : ∀ n : MI σ, n.size ≤ d → n ∈ t.D)
    {k : ℕ} (hk : k ≤ d) (hq : ∀ n : MI σ, n.size ≤ d → k < n.size → q ≤ t.p n + p) :
    Price q (eval d f - eval k f) := by
  classical
  have sub : MI.cap (σ := σ) k ⊆ MI.cap d :=
    fun _ hn => MI.mem_cap.mpr ((MI.mem_cap.mp hn).trans hk)
  rw [eval, eval, ← Finset.sum_sdiff_eq_sub sub]
  refine Price.sum fun n hn => ?_
  rw [Finset.mem_sdiff, MI.mem_cap, MI.mem_cap, not_le] at hn
  have h0 : n ≠ 0 := MI.size_pos.mp (Nat.zero_le k |>.trans_lt hn.2)
  exact (h (hd n hn.1) h0).mono (hq n hn.1 hn.2)

theorem eval_head (h : Paid t p f) (hd : ∀ n : MI σ, n.size ≤ d → n ∈ t.D)
    (hq : ∀ n : MI σ, n.size ≤ d → n ≠ 0 → q ≤ t.p n + p) :
    Price q (eval d f - f 0) := by
  rw [← eval_at_zero]
  exact h.eval_tail hd (Nat.zero_le d) fun n hn hn' => hq n hn (MI.size_pos.mp hn')

theorem cap_tail (h : Paid (Tariff.cap d c r) p f) (hc : 0 ≤ c) {k : ℕ} (hk : k ≤ d) :
    Price (c*(k+1)+r+p) (eval d f - eval k f) := by
  refine h.eval_tail (fun _ hn => hn) hk fun n _ hn => ?_
  change _ ≤ c*n.size+r+p
  rw [← Nat.cast_succ]
  gcongr
  exact hn

theorem cap_head (h : Paid (Tariff.cap d c r) p f) (hc : 0 ≤ c) :
    Price (c+r+p) (eval d f - f 0) := by
  simpa only [Nat.cast_zero, zero_add, mul_one, eval_at_zero] using h.cap_tail hc (Nat.zero_le d)

theorem cap_eval (h : Paid (Tariff.cap d c r) p f) (hc : 0 ≤ c) (hz : f 0 = 0) :
    Price (c+r+p) (eval d f) := by
  simpa only [hz, sub_zero] using h.cap_head hc

end Paid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic
