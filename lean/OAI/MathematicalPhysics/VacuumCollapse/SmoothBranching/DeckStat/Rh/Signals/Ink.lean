module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.SignalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickMaskAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTensor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price

/-!
# Band prices for statistical fields

Deterministic bookkeeping for Rh2, `SignalAPI`.
We compress dyadic bounds (tail off the active band and mask price on it)
(`Seed` of Rf; reused in Rh) into a single mask price with arbitrary Sobolev
shift (for each mask). It acts well under order-zero ops and
lets us prove global estimates with weight `brk^center` times an off-band
penalty. No further dyadic decompositions.

* Rates and ink; cells vs. `Seed`.
* A `Packet` is random coefficients charged for a single grade, a
  `Pack` for all the grades. `Proper` adds pairing requirements.
* Saturation produces envelopes, and radial summation turns them into
  densities; this will let us do sharp convolution estimates.
* `Motion` updates by a deterministic spatial operator, including a
  way to make a V¹ packet (with the small HS requirement) from A.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.Signals

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix FilterAll Ultra.Auction

open scoped FastInstances Matrix ComplexConjugate
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix
open Ultra Micro Stat Stat.Rf Filter

local notation "N" => Freq.N

abbrev Idx (I : Type) := Λ 3 × I

/-- A drawing. P parameter; L noise labels. -/
abbrev Pad (P L : Hy Type) (I : Type) := Family (P → L → FSeq 3 I)

variable {I J : Type} {P Q L : Hy Type}

/-! ## Cost to ink a drawing -/

section

/-- Open price with two ports: a group of noise ports, and the spatial port. -/
def Cost (b : Budget) (m : Family (Mask L)) (x : Bool) (f : Pad P L I) (A : Hy ℝ) :=
  Open b (m.prod (mask x)) (fun p j => f p j.1 j.2) A

namespace Cost

variable {b b' : Budget} {m : Family (Mask L)} {x : Bool}
  {f g : Pad P L I} {A B : Hy ℝ}

lemma open_ (h : Cost b m x f A) :
    Open b (m.prod (mask x)) (fun p j => f p j.1 j.2) A := h

lemma trans (h : Cost b m x f A) (l : A ≲[b] B) : Cost b m x f B :=
  Open.trans h l

lemma mono (h : Cost b m x f A) (l : b ≤ b') : Cost b' m x f A :=
  Open.mono h l

lemma congr (h : Cost b m x f A) (he : Ev (f = g)) : Cost b m x g A :=
  Open.congr h (by filter_upwards [he] with i hi using by rw [hi])

variable [MaskTheory]

lemma add (h : Cost b m x f A) (k : Cost b m x g A) :
    Cost b m x (f+g) A := Open.add h k

lemma zero : Cost b m x (P := @P) (I := I) 0 A := Open.zero

lemma neg (h : Cost b m x f A) : Cost b m x (-f) A := Open.neg h

lemma rsmul {u : Hy ℝ} (h : Cost b m x f A) (hu : u ≲[b] B) :
    Cost b m x (u • f) (B*A) := Open.rsmul h hu

lemma restrict (h : Cost b m x f A) (π : Family (Q → P)) :
    Cost b m x (fun q => f (π q)) A := Open.restrict h π

lemma map {T : Hy (FOp 3 I J)} (h : Cost b m x f A) (l : OBd b 1 1 T B) :
    Cost b m x (fun p i => T (f p i)) (B*A) := Open.map_const h l

lemma ball (h : Cost b m x f A) (p : Family P) (i : Family L) :
    OBall b 1 (f p i) A := ((h.open_.fix p).slice i).ball

lemma hsum {D : Type} {t : Hy (Finset D)} {F : Family (D → P → L → FSeq 3 I)}
    (c : Hy (D → ℝ)) (h : ∀ j : Hy D, Ev (j ∈ t) → Cost b m x (F j) (c j)) :
    Cost b m x (fun p i => ∑ j ∈ t, F j p i) (∑ j ∈ t, |c j|) :=
  (Open.hsum (f := fun j p k => F j p k.1 k.2) (fun j hj => (h j hj).open_)).congr
    (.of_forall (funext fun _ => funext fun _ => by simp only [Finset.sum_apply]))

end Cost
end

def height (k : Idx I) : ℝ := brk (freq k.1)
lemma height_pos (k : Idx I) : 0 < height k := brk_pos _

def rise (d : ℝ) : FOp 3 I I :=
  diagOp fun k => ((height k ^ d : ℝ) : ℂ)

lemma rise_apply (d : ℝ) (u : FSeq 3 I) (k : Idx I) :
    rise d u k = ↑(height k ^ d : ℝ) * u k := rfl

lemma rise_rise (d e : ℝ) (u : FSeq 3 I) :
    rise d (rise e u) = rise (d+e) u := by
  funext k
  rw [rise_apply, rise_apply, rise_apply, Real.rpow_add (height_pos k),
    Complex.ofReal_mul, mul_assoc]

lemma rise_zero (u : FSeq 3 I) : rise 0 u = u :=
  funext fun _ => by rw [rise_apply, Real.rpow_zero, Complex.ofReal_one, one_mul]

lemma bd_rise (d : ℝ) : Bd (vsob d) 1 (rise (I := I) d) 1 :=
  bd_diagOp zero_le_one fun k => by
    simp [sob_apply, height, abs_of_pos (Real.rpow_pos_of_pos (brk_pos _) _)]

lemma bd_unrise (d : ℝ) : Bd 1 (vsob d) (rise (I := I) (-d)) 1 :=
  bd_diagOp zero_le_one fun k => by
    simp [sob_apply, height,
      abs_of_pos (Real.rpow_pos_of_pos (brk_pos _) _)]
    rw [← Real.rpow_add (brk_pos _), add_neg_cancel, Real.rpow_zero]

variable {b : Budget} {m : Family (Mask L)} {x : Bool}
  {f g : Pad P L I} {A B : Hy ℝ}

lemma transport [MaskTheory] {d e : ℝ} {T : Hy (FOp 3 I J)}
    (h : Cost b m x (fun p i => rise d (f p i)) A)
    (hT : OBd b (vsob d) (vsob e) T B) :
    Cost b m x (fun p i => rise e (T (f p i))) (B*A) := by
  have l := h.map ((RBd.of_ball (.of_forall (bd_rise e))).comp
    (hT.comp (.of_ball (.of_forall (bd_unrise d)))))
  simpa only [one_mul, mul_one, LinearMap.comp_apply, rise_rise,
    neg_add_cancel, rise_zero] using l

/-! ## Rates

A band `[N^lo,N^hi]`, a `center` Sobolev exponent, and a fee (power of N)
at the center. Then the rate for any Sobolev exponent is the worse of
the rates at the two ends of the band. -/

structure Rate where
  lo : ℝ
  hi : ℝ
  center : ℝ
  fee : ℝ

/-- Ink charge exponent. -/
def Rate.price (t : Rate) (d : ℝ) : ℝ :=
  t.fee + max (t.lo * (d-t.center)) (t.hi * (d-t.center))

variable {t : Rate}

lemma Rate.at_center (t : Rate) : t.price t.center = t.fee := by simp [Rate.price]

lemma Rate.above (ht : t.lo ≤ t.hi) {d} (hd : t.center ≤ d) :
    t.price d = t.fee + t.hi * (d-t.center) := by
  rw [Rate.price, max_eq_right (mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hd))]

lemma Rate.below (ht : t.lo ≤ t.hi) {d} (hd : d ≤ t.center) :
    t.price d = t.fee + t.lo * (d-t.center) := by
  rw [Rate.price, max_eq_left (mul_le_mul_of_nonpos_right ht (sub_nonpos.mpr hd))]

variable [Freq]

def Ink (b : Budget) (m : Family (Mask L)) (x : Bool) (f : Pad P L I) (t : Rate) :=
  ∀ d, Cost b m x (fun p i => rise d (f p i)) (N ^ t.price d)

namespace Ink

lemma mono {b' : Budget} (h : Ink b m x f t) (l : b ≤ b') : Ink b' m x f t :=
  fun d => (h d).mono l

variable [MaskTheory]

lemma restrict (h : Ink b m x f t) (π : Family (Q → P)) :
    Ink b m x (fun q => f (π q)) t :=
  fun d => (h d).restrict π

lemma add (h : Ink b m x f t) (k : Ink b m x g t) : Ink b m x (f+g) t := by
  intro d
  simp only [Pi.add_apply, map_add]
  exact (h d).add (k d)

lemma neg (h : Ink b m x f t) : Ink b m x (-f) t := by
  intro d
  simp only [Pi.neg_apply, map_neg]
  exact (h d).neg

lemma zero : Ink b m x (I := I) (P := P) 0 t := by
  intro d
  simp only [Pi.zero_apply, map_zero]
  exact Cost.zero

lemma through (h : Ink b m x f t) {T : Hy (FOp 3 I J)}
    (hT : ∀ d, OBd b (vsob d) (vsob d) T 1) :
    Ink b m x (fun p i => T (f p i)) t := by
  intro d
  simpa only [one_mul] using transport (h d) (hT d)

end Ink

/-! ## Specialize to Rf -/

def lower : Grade → ℝ
  | .a | .h1 | .h3 => 1
  | _ => 0.46

def lineA : Rate := ⟨1,1,0,-1.5⟩

omit [Freq] in
lemma priceA (d) : lineA.price d = -1.5 + d := by simp [Rate.price, lineA]

def line (c : Grade) : c.lbl Bool → Bool → Rate :=
  match c with
  | .a => fun _ _ => lineA
  | .z => fun y _ =>
      if y.1 = y.2 then ⟨0.46,1,1,-1.5⟩ else ⟨0.46,1,0,-2.5⟩
  | .h1 => fun _ _ => ⟨1,1,0,-1.5-0.73⟩
  | .h3 => fun y x =>
      if y.1 = x then ⟨1,1,0,-1.5-0.46⟩ else ⟨1,1,0,-1.5-0.73⟩
  | .v1 | .v3 => fun _ _ => ⟨0.46,1,0,-1.5-0.94⟩
  | .w1 | .w3 | .w5 => fun _ _ => ⟨0.46,1,0,-1.5-1.19⟩

variable {c : Grade}

omit [Freq] in
lemma lower_range (c : Grade) : lower c ∈ Set.Icc 0 1 := by
  cases c <;> constructor <;> norm_num [lower]

omit [Freq] in
lemma line_range (y : c.lbl Bool) (x : Bool) :
    (line c y x).lo = lower c ∧ (line c y x).hi = 1 := by
  cases c <;> (first | exact ⟨rfl,rfl⟩ | (simp only [line]; split <;> exact ⟨rfl,rfl⟩))

omit [Freq] in
lemma line_ok (y : c.lbl Bool) (x : Bool) :
    (line c y x).lo ≤ (line c y x).hi := by
  rw [(line_range y x).1, (line_range y x).2]
  exact (lower_range _).2

omit [Freq] in
lemma line_fee {r : ℝ} (hr : 0 < r) (p : ℝ) (y : c.lbl Bool) (x : Bool) :
    c.fee r p y x = r ^ (line c y x).fee / p ^ (line c y x).center := by
  cases c <;> simp only [line, Grade.fee, baseFee, lineA] <;> (try split_ifs) <;>
    simp only [Real.rpow_one, Real.rpow_zero, div_one]
  all_goals try rw [sub_eq_add_neg, Real.rpow_add hr]
  rw [show (-2.5 : ℝ) = -1.5 - 1 from by norm_num, Real.rpow_sub hr, Real.rpow_one]

omit [Freq] in
lemma floorFreq (r : ℝ) (c : Grade) : c.floorFreq r = r ^ lower c := by
  cases c <;> simp [Grade.floorFreq, lower]

def budget (c : Grade) := if c = .a then sharp else subpow

lemma budget_le [Later] (c : Grade) : budget c ≤ subpow := by
  unfold budget
  split
  · exact sharp_le
  · exact le_rfl

/-- Smaller cap used at the junction. -/
abbrev roof (r : ℝ) : Set (Idx I) := fball (r^2/2)

abbrev Label (c : Grade) : Hy Type := c.lbl NoiseSlot

structure Cell (c : Grade) (f : Pad P (Label c) I) : Prop where
  real : Ev (∀ p i, vflipConj (f p i) = f p i)
  supp : Ev (∀ p i, Supported (roof N) (f p i))
  ink {y : c.lbl Bool} {x : Bool} :
    c.Need y x → Ink (budget c) (c.port y) x f (line c y x)

/-- All noise ports inputs. -/
def white : (c : Grade) → c.lbl Bool
  | .a | .h1 | .v1 | .w1 => false
  | .z => (false,false)
  | .h3 | .v3 | .w3 => (false,false,false)
  | .w5 => (false,false,false,false,false)

omit [Freq] in
lemma white_need (c : Grade) : c.Need (white c) true := by
  cases c <;> simp [Grade.Need, white]

omit [Freq] in
lemma white_port (c : Grade) (K : Type) :
    c.port (K := K) (white c) = mask false := by
  cases c <;> exact Mask.ext fun _ _ => rfl

abbrev toneLine (c : Grade) := line c (white c) true

namespace Cell
variable {f g : Pad P (Label c) I}

lemma white_ink (h : Cell c f) :
    Ink (budget c) (mask false) true f (toneLine c) := by
  have k := h.ink (white_need c)
  simpa only [white_port] using k

variable [MaskTheory]

lemma restrict (h : Cell c f) (π : Family (Q → P)) :
    Cell c (fun q => f (π q)) where
  real := filter_all _ => fun _ => (¡h.real) _
  supp := filter_all _ => fun _ => (¡h.supp) _
  ink hy := (h.ink hy).restrict π

lemma add (h : Cell c f) (k : Cell c g) : Cell c (f+g) where
  real := by
    filter_upwards [h.real, k.real] with i hi ki
    simp only [Pi.add_apply, map_add, hi, ki, implies_true]
  supp := filter_all _ => fun p i => ((¡h.supp) p i).add ((¡k.supp) p i)
  ink hy := (h.ink hy).add (k.ink hy)

lemma neg (h : Cell c f) : Cell c (-f) where
  real := by
    filter_upwards [h.real] with i hi
    simp only [Pi.neg_apply, map_neg, hi, implies_true]
  supp := filter_all _ => fun p i => ((¡h.supp) p i).neg
  ink hy := (h.ink hy).neg

lemma zero : Cell c (P := P) (I := I) 0 where
  real := .of_forall fun _ _ => map_zero _
  supp := .of_forall fun _ _ _ _ => rfl
  ink _ := Ink.zero

end Cell

/-! ## Recover band costs from ink, and conversely -/

variable {p : Hy ℝ}

lemma dyad_tame (hp : Dyad p) : Tame p := by fgrow [hp.one_le, hp.upper, hp.pos, Freq.tame]

/-- Frequency annulus bound used for shifted-band rules. -/
lemma freq_ann (hp : Dyad p) (k : Hy (Idx I)) (hk : Ev (k ∈ ann 3 p)) :
    height k ≐ p := by
  simp only [mem_ann, Set.mem_Icc, ev_and] at hk
  unfold height
  fgrow [hk.1, hk.2, hp.pos]

open Classical in
def localRise (p d : ℝ) : FOp 3 I I :=
  diagOp fun k => if k ∈ ann 3 p then ((height k ^ d : ℝ) : ℂ) else 0

omit [Freq] in
lemma local_eq {p : ℝ} {u : FSeq 3 I} (hu : Supported (ann 3 p) u) (d : ℝ) :
    localRise p d u = rise d u := by
  funext k
  rw [localRise, diagOp_apply, rise_apply]
  split
  · rfl
  next hk => rw [hu k hk, mul_zero, mul_zero]

/- Price tactics scoped to Signals. -/

attribute [scoped price_def] Tame Tiny

@[scoped price_rule SmoothBranching.Stat.Freq.N 1]
lemma n_rate : Ev (0 < N) ∧ 1 ≺ₛ N ∧ Tame N :=
  ⟨Freq.huge.pos, Freq.large, Freq.tame⟩

omit [Freq] in
@[scoped price_rule height] lemma height_min (k : Idx I) : 1 ≤ height k := one_le_brk _

lemma local_cost (hp : Dyad p) (d : ℝ) :
    OBd b 1 1 (localRise (I := I) p d) (p ^ d) := by
  refine rBd_diagOp (fun k => ?_)
  simp only [Wt.one_apply, one_mul, mul_one]
  by_cases hk : Ev (k ∈ ann 3 p)
  · have h : height k ^ d ≲[b] p ^ d := by aprice [freq_ann hp k hk, hp.pos]
    refine Budget.Bound.trans (.of_ev_eq ?_) h
    filter_upwards [hk] with i hi
    rw [ite_eq_left hi, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos (height_pos _) _)]
  · refine Budget.Bound.trans (.of_ev_eq ?_) Budget.Bound.zero
    filter_upwards [ev_not.mpr hk] with i hi; simp [hi]

abbrev band (p : Hy ℝ) (f : Pad P L I) : Pad P L I :=
  fun v i => lpBand p (f v i)

section
variable [MaskTheory]

lemma Cost.rise_band (hp : Dyad p) (h : Cost b m x (band p f) A) (d : ℝ) :
    Cost b m x (fun v i => rise d (band p f v i)) (p ^ d * A) :=
  (h.map (local_cost hp d)).congr (filter_all _ =>
    funext fun _ => funext fun _ => local_eq (supported_lpBand ¡hp.one_le _) _)

lemma Ink.band (h : Ink b m x f t) (hp : Dyad p) (d : ℝ) :
    Cost b m x (Signals.band p f) (p ^ (-d) * N ^ t.price d) := by
  have k : Cost b m x (Signals.band p (fun v i => rise d (f v i))) (N ^ t.price d) := by
    simpa only [one_mul] using
      (h d).map (.of_ball (.of_forall (lpBand_bd p 1)))
  refine (k.rise_band hp (-d)).congr ?_
  refine .of_forall (funext fun v => funext fun i => funext fun j => ?_)
  simp only [Signals.band, rise_apply, lpBand_apply]
  rw [mul_left_comm, ← mul_assoc (↑(height j ^ (-d) : ℝ) : ℂ)]
  rw [← Complex.ofReal_mul, ← Real.rpow_add (height_pos _), neg_add_cancel, Real.rpow_zero,
    Complex.ofReal_one, one_mul]
end

lemma tail_price (ht : t.lo ≤ t.hi) (hp : Dyad p)
    (ha : ¬ (N ^ t.lo ≲ₛ p ∧ p ≲ₛ N ^ t.hi)) (A : Hy ℝ)
    (h : ∀ d, A ≲ₛ p ^ (-d) * N ^ t.price d) : Tiny A := by
  have g : p ^ (-t.center) * N ^ t.fee ≲[poly] 1 := by
    aprice [dyad_tame hp, hp.pos]
  by_cases hi : p ≲ₛ N ^ t.hi
  · have k : p / N ^ t.lo ≺ₛ 1 := by aprice [ha, hi, hp.pos]
    refine tiny_of_decay k g fun j => (h (t.center-j)).trans ?_
    rw [Rate.below ht (sub_le_self _ (Nat.cast_nonneg _))]
    aprice [hp.pos]
  · have k : N ^ t.hi / p ≺ₛ 1 := by aprice [hi, hp.pos]
    refine tiny_of_decay k g fun j => (h (t.center+j)).trans ?_
    rw [Rate.above ht (le_add_of_nonneg_right (Nat.cast_nonneg _))]
    aprice [hp.pos]

section
variable [MaskTheory]

lemma Ink.dust (ht : t.lo ≤ t.hi) (h : Ink subpow m x f t)
    (hp : Dyad p) (ha : ¬ (N ^ t.lo ≲ₛ p ∧ p ≲ₛ N ^ t.hi))
    (v : Family P) (i : Family L) : Dust (lpBand p (f v i)) := by
  have k d := RBall.iff.mp ((h.band hp d).ball v i)
  refine RBall.iff.mpr ⟨(k 0).1, ?_⟩
  exact (tail_price ht hp ha _ (fun d => (k d).2)).little

lemma Cell.soft [Later] {f : Pad P (Label c) I} (h : Cell c f) :
    SoftProfile c f where
  tail p hp ha := (h.white_ink.mono (budget_le c)).dust (line_ok ..) hp (by
    rw [(line_range ..).1,(line_range ..).2]
    simpa only [Grade.ActiveDyad, floorFreq, Real.rpow_one] using ha)
  cost p y x hp hy := by
    apply Cost.open_ (f := band p f)
    apply (((h.ink hy).mono (budget_le c)).band hp (line c y x).center).trans
    rw [Rate.at_center]
    exact .of_ev_eq (filter_all _ => by
      rw [line_fee ¡Freq.huge.pos, Real.rpow_neg (¡hp.pos).le, div_eq_mul_inv, mul_comm])

lemma Cell.sharpA {f : Pad P NoiseSlot I} (h : Cell .a f) :
    SharpProfile f := by
  intro p hp x j
  have h : Ink sharp (mask (!x)) x f lineA := h.ink (by cases x <;> simp [Grade.Need])
  apply Cost.open_ (f := band p f)
  by_cases k : p ≲ N
  · refine (h.band hp (-(j:ℝ))).trans ?_
    rw [priceA]
    have g : wt N p ≐ N / p := by unfold wt; fgrow [k, hp.pos, Freq.huge.pos]
    have gp : Ev (0 < wt N p) := filter_all _ => wt_pos ¡Freq.huge.pos ¡hp.pos
    unfold baseFee
    aprice [g,gp,hp.pos]
  · refine (h.band hp j).trans ?_
    rw [priceA]
    have g : wt N p ≐ p / N := by unfold wt; fgrow [k, hp.pos, Freq.huge.pos]
    have gp : Ev (0 < wt N p) := filter_all _ => wt_pos ¡Freq.huge.pos ¡hp.pos
    unfold baseFee
    aprice [g,gp,hp.pos]

lemma seed [Later] {u : Family (P → Blocks I NoiseSlot)}
    (h : ∀ c, Cell c (fun p => u p c)) : Seed u where
  real := by
    have l := eventually_all.mpr fun c => (h c).real
    exact l.mono fun _ hl p c => hl c p
  supp := by
    have l := eventually_all.mpr fun c => (h c).supp
    exact l.mono fun _ hl p c => hl c p
  soft c := (h c).soft
  sharpA := (h .a).sharpA
end

/-! ## Compressing the dyads

First, the two summation estimates: dyads have negligible cardinal
cost in the soft budget; in sharp estimates we use an extra wt decay.
-/

lemma dyads_cost : ↑(dyads N).card ≲ₛ 1 := by
  simp only [dyads, card_powers, Nat.cast_add, Nat.cast_one]
  have h : Ev ((↑(binary (8*N^2)) : ℝ) * Real.log 2 ≤ 3 * Real.log N) := by
    filter_upwards [show Ev (8 ≤ N) by aprice []] with i hi
    have hlo : 1 ≤ 8*N^2 := by nlinarith only [hi]
    have k := Real.log_le_log (by positivity) ((binary_spec hlo).1.trans
      (show _ ≤ N ^ 3 by rw [pow_succ' N 2]; gcongr))
    simpa [Real.log_pow] using k
  have l : Real.log N ≲ₛ 1 := Freq.huge.log_subpow
  fgrow [h, show Ev (0 ≤ (↑(binary (8*N^2)) : ℝ)) from .of_forall (Nat.cast_nonneg _),
    Real.log_pos (show (1:ℝ) < 2 by norm_num),
    l]

omit [Freq] in
lemma wt_step {r p : ℝ} (hr : 0 < r) (hp : 0 < p) :
    (wt r p)⁻¹ ≤ 6 * r/(r+p) - 6 * r/(r+p*2) := by
  unfold wt
  field_simp
  rw [show r+p*2-(r+p)=p from by ring]
  have k : (r+p)*(r+p*2) ≤ (p^2+r^2)*6 := by nlinarith [sq_nonneg (r-p)]
  linarith only [mul_le_mul_of_nonneg_left k hp.le]

omit [Freq] in
lemma wt_sum {r : ℝ} (hr : 0 < r) :
    ∑ p ∈ dyads r, (wt r p)⁻¹ ≤ 6 := by
  rw [dyads, sum_powers]
  calc
    _ ≤ ∑ j ∈ Finset.range (binary (8*r^2)+1),
        (6*r/(r+2^j) - 6*r/(r+2^(j+1))) :=
      Finset.sum_le_sum fun j _ => by rw [pow_succ]; exact wt_step hr (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_range_sub' (fun j => 6*r/(r+2^j))]
      exact (sub_le_self _ (by positivity)).trans ((div_le_iff₀ (by positivity)).mpr (by linarith))

lemma label_card (c : Grade) : ↑(Fintype.card (Label c)) ≲[poly] 1 := by
  have h : ↑(Fintype.card NoiseSlot) ≲[poly] 1 := by aprice [noise_card]
  have e : Ev ((↑(Fintype.card (Label c)) : ℝ) = ↑(Fintype.card NoiseSlot) ^ c.deg) :=
    .of_forall (by intro; unfold Label; rw [Fintype.card_congr (c.slots), Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow])
  aprice [h,e]

section
variable [MaskTheory]

lemma dust_cost [Testable P] [Testable L] [∀ [UIdx], Fintype L] [Fintype I]
    (hL : ↑(Fintype.card L) ≲[poly] 1)
    (hs : Ev (∀ v i, Supported (roof N) (f v i)))
    (h : ∀ (v : Family P) (i : Family L), Dust (f v i)) (ha : Tame A) :
    Cost b m x f A := by
  let t : Family (Finset (L × Idx I)) :=
    Finset.univ ×ˢ freqBall 3 (N^2/2) ×ˢ Finset.univ
  have ct : ↑t.card ≲[poly] 1 := by
    have k : Ev ((↑(freqBall 3 (N^2/2)).card : ℝ) ≤ (N^2/2+1)^3) :=
      .of_forall (card_freqBall_le (by positivity))
    simp only [t, Finset.card_product, Finset.card_univ, Nat.cast_mul]
    aprice [k, hL]
  refine Open.trans (Open.crude (A := A / (↑t.card+1)) t ?_ ?_) ?_
  · filter_upwards [hs] with i hi v j hj
    refine hi v j.1 j.2 (fun hj' => hj ?_)
    simp only [t, Finset.mem_product, Finset.mem_univ, true_and, and_true, mem_freqBall]
    exact (norm_le_brk _).trans (mem_fball.mp hj')
  · intro v j
    have k := (h v j.1).coord j.2
    simp only [Wt.one_apply, one_mul] at k
    aprice [k, ha, ct]
  · aprice []

/-- Sum shifted LP charges. -/
lemma cost_rise {d : ℝ} (hs : Ev (∀ v i, Supported (roof N) (f v i)))
    (u : Hy (ℝ → ℝ))
    (h : ∀ p : Hy ℝ, Dyad p →
      Cost b m x (fun v i => rise d (band p f v i)) (u p)) :
    Cost b m x (fun v i => rise d (f v i)) (∑ p ∈ dyads N, |u p|) := by
  refine (Cost.hsum (F := fun p v i => rise d (lpBand p (f v i)))
    (t := dyads N) u h).congr ?_
  filter_upwards [hs, show Ev (1 ≤ N) from by aprice []] with i hi hn
  funext v j
  rw [← map_sum, sum_dyads_lpBand hn]
  exact (hi v j).mono (fball_mono (by nlinarith))

omit [MaskTheory] in
lemma price_band (ht : t.lo ≤ t.hi) (hp : Dyad p) (h : N ^ t.lo ≲ₛ p ∧ p ≲ₛ N ^ t.hi) (d : ℝ) :
    p ^ d * (N ^ t.fee / p ^ t.center) ≲ₛ N ^ t.price d := by
  rcases le_total t.center d with hd|hd
  · rw [Rate.above ht hd]
    have g : p ^ (d-t.center) ≲ₛ N ^ (t.hi * (d-t.center)) := by
      aprice [hp.pos, hd, h.2]
    fgrow [hp.pos, Freq.huge.pos, g]
  · rw [Rate.below ht hd]
    have g : p ^ (d-t.center) ≲ₛ N ^ (t.lo * (d-t.center)) := by
      aprice [hp.pos, hd, h.1]
    fgrow [hp.pos, Freq.huge.pos, g]

lemma ink_soft [Fintype I] [Testable P]
    {f : Pad P (Label c) I} {y : c.lbl Bool}
    (hs : Ev (∀ v i, Supported (roof N) (f v i)))
    (h : SoftProfile c f) (hy : c.Need y x) :
    Ink subpow (c.port y) x f (line c y x) := by
  intro d
  refine (cost_rise hs (fun _ => N ^ (line c y x).price d) ?_).trans ?_
  · intro p hp
    by_cases ha : c.ActiveDyad p
    · have k : Cost subpow (c.port y) x (band p f)
          (N ^ (line c y x).fee / p ^ (line c y x).center) :=
        Cost.trans (h.cost p y x hp hy)
          (.of_ev_eq (filter_all _ => line_fee ¡Freq.huge.pos _ _ _))
      exact (k.rise_band hp d).trans (price_band (line_ok ..) hp (by
        rw [(line_range ..).1,(line_range ..).2]
        simpa only [Grade.ActiveDyad,floorFreq,Real.rpow_one] using ha) d)
    · have k : Cost subpow (c.port y) x (band p f) (N^(line c y x).price d / p ^ d) :=
        dust_cost (label_card c) (filter_all _ => fun _ _ => ((¡hs) _ _).lpBand _)
          (h.tail p hp ha) (by aprice [dyad_tame hp, hp.pos])
      exact (k.rise_band hp d).trans (by fgrow [hp.pos])
  · simp only [Finset.sum_const,nsmul_eq_mul]
    fgrow [dyads_cost]

omit [Freq] [MaskTheory] in
lemma wt_rpow {r p : ℝ} (hr : 0 < r) (hp : 0 < p) (d : ℝ)
    {j : ℕ} (hj : |d| ≤ j) :
    (p/r) ^ d ≤ wt r p ^ j := by
  have w := one_le_wt hr hp
  rcases le_total 0 d with hd|hd
  · rw [abs_of_nonneg hd] at hj
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow (by positivity) (div_le_wt hr.le hp.le) hd).trans
      (Real.rpow_le_rpow_of_exponent_le w hj)
  · rw [abs_of_nonpos hd] at hj
    rw [show (p/r) ^ d = (r/p) ^ (-d) by aprice [hr,hp], ← Real.rpow_natCast, wt_symm]
    exact (Real.rpow_le_rpow (by positivity) (div_le_wt hp.le hr.le)
      (neg_nonneg.mpr hd)).trans (Real.rpow_le_rpow_of_exponent_le (one_le_wt hp hr) hj)

lemma ink_sharp {f : Pad P NoiseSlot I} (hs : Ev (∀ v i, Supported (roof N) (f v i)))
    (h : SharpProfile f) (x : Bool) : Ink sharp (mask (!x)) x f lineA := by
  intro d
  obtain ⟨j,hj⟩ := exists_nat_ge |d|
  refine (cost_rise hs (fun p => (wt N p)⁻¹ * N ^ lineA.price d) ?_).trans ?_
  · intro p hp
    have k : Cost sharp (mask (!x)) x (band p f) (baseFee N / wt N p ^ (j+1)) :=
      h p hp x _
    apply (k.rise_band hp d).trans
    rw [priceA]
    unfold baseFee
    have w : Ev (p ^ d / N ^ d ≤ wt N p ^ j) :=
      filter_all _ => by
        rw [← Real.div_rpow (¡hp.pos).le (¡Freq.huge.pos).le]
        exact wt_rpow ¡Freq.huge.pos ¡hp.pos d hj
    simp only [pow_succ]
    fgrow [hp.pos, Freq.huge.pos, w]
  · have w : Ev (0 ≤ ∑ p ∈ dyads N, (wt N p)⁻¹) :=
      filter_all _ => Finset.sum_nonneg fun _ hm =>
        (inv_pos.mpr (wt_pos ¡Freq.huge.pos (zero_lt_one.trans_le
          (one_le_of_mem_powers hm)))).le
    have e : Ev ((∑ p ∈ dyads N, |(wt N p)⁻¹ * N ^ lineA.price d|) =
          (∑ p ∈ dyads N, (wt N p)⁻¹) * N ^ lineA.price d) := by
      filter_upwards [Freq.huge.pos] with i hn
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ hm => abs_of_pos (mul_pos
        (inv_pos.mpr (wt_pos hn (zero_lt_one.trans_le (one_le_of_mem_powers hm))))
        (Real.rpow_pos_of_pos hn _))
    have k : Ev ((∑ p ∈ dyads N, (wt N p)⁻¹) ≤ 6) := filter_all _ => wt_sum ¡Freq.huge.pos
    fgrow [w,k,e]

lemma cell [Fintype I] [Testable P] {u : Family (P → Blocks I NoiseSlot)}
    (h : Seed u) (c : Grade) :
    Cell c (fun p => u p c) where
  real := filter_all _ => fun _ => (¡h.real) _ _
  supp := filter_all _ => fun _ => (¡h.supp) _ _
  ink {y x} hy := by
    by_cases ha : c = .a
    · subst c
      have he : y = (!x) := by cases y <;> cases x <;> first | rfl | exact (hy rfl).elim
      subst y
      exact ink_sharp (f := fun p => u p .a)
        (filter_all _ => fun p => (¡h.supp) p .a) h.sharpA x
    · rw [budget, ite_eq_right ha]
      exact ink_soft (filter_all _ => fun _ => (¡h.supp) _ _) (h.soft c) hy
end

/-! ## Random packets

We operate with one grade at a time. A packet is a cell sampled at some
parameter; the choice need not be deterministic or even internal as a
function of the toss.
-/

/-- Actual coefficients, indexed by toss. -/
abbrev Roll (L : Hy Type) (I : Type) := Toss → Family (L → FSeq 3 I)

abbrev Frame (c : Grade) (I : Type) := Roll (Label c) I

def Sample (S : Session) (q : Pad P L I) (a : Roll L I) :=
  ∀ᶠ ω in S.hp, ∃ p : Family P, Ev (q p = a ω)

variable {S : Session}

lemma Sample.test {q : Pad P L I} {a : Roll L I} (h : Sample S q a) :
    Testable P := by
  obtain ⟨_,p,_⟩ := Eventually.exists h
  exact ⟨.inl ⟨p⟩⟩

def Packet (S : Session) (c : Grade) (a : Frame c I) :=
  ∃ (P : Hy Type) (q : Pad P (Label c) I), Cell c q ∧ Sample S q a

namespace Packet

variable {a a' : Frame c I}

lemma congr (h : Packet S c a) (he : ∀ᶠ ω in S.hp, Ev (a ω = a' ω)) :
    Packet S c a' := by
  obtain ⟨P,q,h,s⟩ := h
  refine ⟨P,q,h,?_⟩
  filter_upwards [s,he] with ω hs he
  obtain ⟨p,hp⟩ := hs
  exact ⟨p, filter_all _ => (¡hp).trans ¡he⟩

lemma shape (h : Packet S c a) :
    ∀ᶠ ω in S.hp, Ev (∀ i, vflipConj (a ω i) = a ω i ∧ Supported (roof N) (a ω i)) := by
  obtain ⟨P,q,h,s⟩ := h
  filter_upwards [s] with ω hs
  obtain ⟨p,hp⟩ := hs
  filter_upwards [hp, h.real, h.supp] with _ e r l
  rw [← e]
  exact fun _ => ⟨r ..,l _ _⟩

variable [MaskTheory]

lemma zero : Packet (I := I) S c (fun _ => 0) :=
  ⟨Unit, 0, Cell.zero, .of_forall fun _ => ⟨(), .of_forall rfl⟩⟩

lemma add (h : Packet S c a) (k : Packet S c a') :
    Packet S c (fun ω => a ω + a' ω) := by
  obtain ⟨P,q,h,s⟩ := h
  obtain ⟨Q,r,k,t⟩ := k
  refine ⟨P × Q,_,(h.restrict Prod.fst).add (k.restrict Prod.snd), ?_⟩
  filter_upwards [s,t] with ω hs ht
  obtain ⟨p,hp⟩ := hs
  obtain ⟨v,hv⟩ := ht
  exact ⟨(p,v), filter_all _ => congrArg₂ (·+·) ¡hp ¡hv⟩

lemma neg (h : Packet S c a) : Packet S c (fun ω => -a ω) := by
  obtain ⟨P,q,h,s⟩ := h
  refine ⟨P,-q,h.neg,?_⟩
  filter_upwards [s] with ω hs
  obtain ⟨p,hp⟩ := hs
  exact ⟨p, filter_all _ => congrArg Neg.neg ¡hp⟩

lemma sum {D : Type} (s : Finset D) (F : D → Frame c I) (h : ∀ i, Packet S c (F i)) :
    Packet S c (fun ω => ∑ i ∈ s, F i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end Packet

def Thin (S : Session) (a : Roll L I) :=
  ∀ᶠ ω in S.hp, OBall sharp 1 (Function.uncurry (a ω)) N⁻¹

namespace Thin

variable {a a' : Roll L I}

lemma zero : Thin (L := L) (I := I) S (fun _ => 0) :=
  .of_forall fun _ => RBall.zero

lemma add (h : Thin S a) (k : Thin S a') :
    Thin S (fun ω => a ω + a' ω) := by
  filter_upwards [h,k] with ω h k
  exact h.add k

lemma neg (h : Thin S a) : Thin S (fun ω => -a ω) := by
  filter_upwards [h] with ω h
  exact h.neg

end Thin

abbrev Stock (I : Type) := Toss → Clips I

structure Pack (S : Session) (u : Stock I) : Prop where
  packet (c : Grade) : Packet S c (fun ω => u ω c)
  thin : Thin S (fun ω => u ω .v1)

section
variable [Fintype I]

structure Proper (S : Session) (q : Spect I) (u : Stock I) : Prop extends Pack S u where
  pairing : ∀ᶠ ω in S.hp, Match q (u ω .a) ∧ InsertOK (u ω .a) (hSingle ω.dice (u ω))

variable [MaskTheory] {q : Spect I} {u : Stock I}

lemma proper_sound {T : Tape I} (h : Sound S T) : Proper S T.q T.run := by
  obtain ⟨w,hw⟩ := h.cert
  have := w.test
  refine ⟨⟨fun c => ⟨_,_,cell w.seed c,?_⟩, hw.mono fun _ r => r.small⟩,
    hw.mono fun _ r => ⟨r.match_,r.cross⟩⟩
  filter_upwards [hw] with ω hω
  obtain ⟨p,hp⟩ := hω.performed
  exact ⟨p, filter_all _ => congrFun ¡hp c⟩

omit [Fintype I] in
lemma Pack.batch [Later] (h : Pack S u) : ∃ w : Batch I,
    ∀ᶠ ω in S.hp, ∃ p : Family w.Param, Ev (w.clips p = u ω) := by
  choose P f g s using h.packet
  let R : Hy Type := (c : Grade) → P c
  let t : Family (R → Blocks I NoiseSlot) := fun r c => f c (r c)
  have ht : Seed t := seed fun c => (g c).restrict (fun r : R => r c)
  have l : ∀ᶠ ω in S.hp, ∃ p : Family R, Ev (t p = u ω) := by
    filter_upwards [eventually_all.mpr s] with ω hω
    choose p hp using hω
    refine ⟨(fun c => p c), ?_⟩
    filter_upwards [eventually_all.mpr hp] with i hi
    exact funext hi
  obtain ⟨_,r,_⟩ := l.exists
  exact ⟨⟨R, ⟨.inl ⟨r⟩⟩, t, ht⟩, l⟩

lemma Proper.ready [Later] (h : Proper S q u) {ξ : Toss → Hy (FSeq 3 I)}
    (hξ : ∀ᶠ ω in S.hp, OBall sharp (vsob S.s) (ξ ω - value ω.dice (u ω)) N⁻¹) :
    Ready S q ξ := by
  obtain ⟨w,k⟩ := h.toPack.batch
  refine ⟨w, ?_⟩
  filter_upwards [k,h.pairing,h.thin,hξ] with ω hw hp hs hx
  exact ⟨u ω, ⟨hw,hp.1,hp.2,hs⟩,hx⟩

end

/-! ## Weights

Absorb Sobolev shifts into a positive spectral envelope. Saturation
gives a single envelope that works for all subsequent estimates.
-/

def dress (w : Idx I → ℝ) : FOp 3 I I := diagOp fun k => w k

/-- The size allowed at a single frequency. -/
def Allows (b : Budget) (t : Rate) (k : Hy (Idx I)) (r : Hy ℝ) :=
  ∀ d : ℝ, height k ^ d * r ≲[b] N ^ t.price d

/-- Shift grid indexed by the naturals. -/
private def grid (t : Rate) (j : ℕ) : ℝ :=
  if j % 2 = 0 then t.center + ↑(j/2) else t.center - ↑(j/2)

private lemma interpolate {k : Hy (Idx I)} {r : Hy ℝ} {a d d₁ d₂ : ℝ}
    (h₁ : height k ^ d₁ * r ≲[b] N ^ (t.fee + a * (d₁-t.center)))
    (h₂ : height k ^ d₂ * r ≲[b] N ^ (t.fee + a * (d₂-t.center)))
    (hd₁ : d₁ ≤ d) (hd₂ : d ≤ d₂) :
    height k ^ d * r ≲[b] N ^ (t.fee + a * (d-t.center)) := by
  by_cases h : height k ≲ N ^ a
  · aprice [h,hd₁,h₁]
  · aprice [h,hd₂,h₂]

private lemma allows_grid (ht : t.lo ≤ t.hi)
    {k : Hy (Idx I)} {r : Hy ℝ}
    (h : ∀ j, height k ^ grid t j * r ≲[b] N ^ t.price (grid t j)) :
    Allows b t k r := by
  have hc := h 0
  simp only [grid, Nat.zero_mod, ↓reduceIte, Nat.zero_div,
    Nat.cast_zero, add_zero, Rate.at_center] at hc
  intro d
  rcases le_total t.center d with hd|hd
  · obtain ⟨j,hj⟩ := exists_nat_ge (d-t.center)
    have hh := h (2*j)
    rw [grid, ite_eq_left (by omega), show 2*j/2=j by omega,
      Rate.above ht (le_add_of_nonneg_right (Nat.cast_nonneg _))] at hh
    rw [Rate.above ht hd]
    exact interpolate (by simpa using hc) hh hd (by linarith)
  · obtain ⟨j,hj⟩ := exists_nat_ge (t.center-d)
    have hh := h (2*j+1)
    rw [grid, ite_eq_right (by omega), show (2*j+1)/2=j by omega,
      Rate.below ht (sub_le_self _ (Nat.cast_nonneg _))] at hh
    rw [Rate.below ht hd]
    exact interpolate hh (by simpa using hc) (by linarith) hd

lemma Ink.envelope [MaskTheory] (h : Ink b m x f t) (ht : t.lo ≤ t.hi) :
    ∃ (w : Hy (Idx I → ℝ)) (g : Pad P L I),
      (∀ k : Hy (Idx I), Allows b t k (w k)) ∧
      Cost b m x g 1 ∧ Ev (∀ v i, dress w (g v i) = f v i) := by
  let F : Family (ℕ → P → L → FSeq 3 I) := fun j v i => rise (grid t j) (f v i)
  have face (j : ℕ) : ∃ c : Hy ℝ, c ≲[b] N ^ t.price (grid t j) ∧
      Ev (0 < c ∧ Fac (m.prod (mask x)) (fun v i => F j v i.1 i.2) c) := by
    obtain ⟨C,hc,hp,hf⟩ := (h (grid t j)).open_.out
    exact ⟨C * |N ^ t.price (grid t j)|, by fgrow [hc],
      ev_and.mpr ⟨by aprice [hp], hf⟩⟩
  choose c fee hc using face
  obtain ⟨n,hn,ok⟩ := overspill (fun n => ∀ j ∈ Finset.range (n+1), 0 < c j ∧
      Fac (m.prod (mask x)) (fun v i => F j v i.1 i.2) (c j))
    (fun n => (eventually_all_finset _).mpr fun j _ => hc j)
  let u : Hy (ℕ → ℝ) := fun j => (1/2)^j / c j
  let r := (show Hy (Finset ℕ) from Finset.range (n+1))
  have up : Ev (∀ j ∈ r, 0 < u j) :=
    filter_all _ => fun j hj => div_pos (by positivity) ((¡ok) j hj).1
  let W : Hy (Idx I → ℝ) := fun k => ∑ j ∈ r, u j * height k ^ grid t j
  have wp : Ev (∀ k, 0 < W k) := by
    filter_upwards [up] with _ hi k
    exact Finset.sum_pos (fun j hj => mul_pos (hi _ hj)
      (Real.rpow_pos_of_pos (height_pos _) _)) ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  refine ⟨(fun k => (W k)⁻¹), (fun v i => dress W (f v i)), ?_, ?_, ?_⟩
  · intro k
    apply allows_grid ht
    intro j
    have hj : Ev (j ∈ r) := (near_atTop.mp hn j).mono fun hl =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le hl)
    have h : Ev ((1/2)^j / c j * height k ^ grid t j ≤ W k) := by
      filter_upwards [hj, up] with _ hm hu
      exact Finset.single_le_sum (f := fun j => u j * height k ^ grid t j)
        (fun i hi => (mul_pos (hu _ hi) (Real.rpow_pos_of_pos (height_pos _) _)).le) hm
    have a : Ev (0 < c j) := (hc j).mono fun l => l.1
    aprice [a,h,fee j]
  · refine ((Cost.hsum (F := fun j => u j • F j) (t := r)
      (fun j => (1/2)^j) ?_).trans ?_).congr ?_
    · intro j hj
      have k : Cost b m x (F j) (c j) :=
        Open.of_fac (filter_all _ => ((¡ok) j ¡hj).2)
      exact (k.rsmul (u := u j) .rfl).trans (.of_ev_eq (filter_all _ =>
        div_mul_cancel₀ _ ((¡ok) j ¡hj).1.ne'))
    · simp only [abs_pow, abs_of_pos (show (0:ℝ)<1/2 by norm_num)]
      have g : Ev ((∑ j ∈ r, (1/2 : ℝ)^j) ∈ Set.Icc 0 2) := .of_forall (by
        intro
        refine ⟨Finset.sum_nonneg fun _ _ => by positivity, ?_⟩
        unfold r
        linarith only [geom_sum_mul (1/2 : ℝ) (n+1),
          show (0:ℝ) ≤ (1/2)^(n+1) by positivity])
      simp only [Set.mem_Icc, ev_and] at g
      fgrow [g]
    · refine .of_forall (funext fun v => funext fun i => funext fun k => ?_)
      simp only [W, dress, diagOp_apply, Finset.sum_apply, Pi.smul_apply, F, rise_apply,
        Complex.real_smul, Complex.ofReal_sum, Finset.sum_mul, Complex.ofReal_mul, mul_assoc]
  · filter_upwards [wp] with _ hp v i
    funext k
    simp [dress, diagOp_apply, (hp k).ne']

/-! ## Density peaks

Square-summable radial bumps. `peak δ q` is a *density*
(localized near radius N^q), with mass measured in ℓ².
-/

def tilt (s r : ℝ) (k : Λ 3) :=
  r ^ (-s) * brk (freq k) ^ (s-1.5)

def bump (s r : ℝ) (k : Λ 3) :=
  min (tilt s r k) (tilt (-s) r k)

def peak (s q : ℝ) : Hy (Idx I → ℝ) := fun k => bump s (N ^ q) k.1

variable {s r : ℝ}

section
omit [Freq]

lemma tilt_pos (s) (hr : 0 < r) (k : Λ 3) : 0 < tilt s r k :=
  mul_pos (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos (brk_pos _) _)

lemma bump_pos (s) (hr : 0 < r) (k : Λ 3) : 0 < bump s r k :=
  lt_min (tilt_pos s hr k) (tilt_pos _ hr k)

/-- Restricted sum (use for inner or outer side). -/
lemma tilt_sum (hs : s ≠ 0) (hr : 0 < r) (t : Finset (Λ 3))
    (h : ∀ k ∈ t, brk (freq k) ^ (2*s) ≤ r ^ (2*s)) :
    ∑ k ∈ t, tilt s r k ^ 2 ≤ radialC 3 (2*s-3) := by
  have e : (2*s-3) + ((3 : ℕ) : ℝ) = 2*s := by norm_num
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hr (2*s))
  rw [Finset.sum_mul]
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_))
    (sum_sob_radial (by rw [e]; exact mul_ne_zero (by norm_num) hs) t
      (by positivity) (by simpa [e,sob_apply]))
  intro k _
  unfold tilt
  rw [sob_apply]
  aprice [hr, brk_pos (freq k)]

lemma bump_ball (hs : 0 < s) : ∃ C, ∀ r : ℝ, 0 < r →
    Ball 1 (fun k => (bump s r k : ℂ)) C := by
  refine ⟨Real.sqrt (radialC 3 (2*s-3) + radialC 3 (2*(-s)-3)), ?_⟩
  refine fun r hr => ⟨Real.sqrt_nonneg _, fun t => ?_⟩
  simp only [Wt.one_apply,one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [Real.sq_sqrt (add_nonneg (radialC_nonneg ..) (radialC_nonneg ..)),
    ← t.sum_filter_add_sum_filter_not (fun k => brk (freq k) ≤ r)]
  refine add_le_add (le_trans (Finset.sum_le_sum ?_) (tilt_sum hs.ne' hr _ ?_))
    (le_trans (Finset.sum_le_sum ?_) (tilt_sum (neg_ne_zero.mpr hs.ne') hr _ ?_))
  · exact fun k _ => pow_le_pow_left₀ (bump_pos _ hr _).le (min_le_left ..) _
  · exact fun k hk => Real.rpow_le_rpow (brk_pos _).le (Finset.mem_filter.mp hk).2 (by positivity)
  · exact fun k _ => pow_le_pow_left₀ (bump_pos _ hr _).le (min_le_right ..) _
  · exact fun k hk => Real.rpow_le_rpow_of_nonpos hr
      (le_of_not_ge (Finset.mem_filter.mp hk).2) (by linarith)

end

lemma peak_pos (s q : ℝ) : Ev (∀ k : Idx I, 0 < peak s q k) :=
  filter_all _ => fun _ => bump_pos s (Real.rpow_pos_of_pos ¡Freq.huge.pos _) _

lemma peak_ball [Finite I] (hs : 0 < s) (q : ℝ) :
    OBall b 1 (fun k : Idx I => (peak s q k : ℂ)) 1 := by
  obtain ⟨C,h⟩ := bump_ball hs
  refine (rBall_fiber_iff (w := 1)).mpr fun _ => ⟨C,
    filter_all _ => h _ (Real.rpow_pos_of_pos ¡Freq.huge.pos _), ?_⟩
  fgrow []

lemma pay_peak [Finite I] (hs : 0 < s) (q : ℝ) {a : Hy (FSeq 3 I)}
    (h : ∀ k : Hy (Idx I), ‖a k‖ ≲[b] A * peak s q k) :
    OBall b 1 a A := by
  refine ((peak_ball hs q).dom_mul (c := A) ?_).trans (by fgrow [])
  intro k
  simp only [Wt.one_apply,one_mul,Complex.norm_real,Real.norm_eq_abs]
  fgrow [h k]

/-- Pointwise criterion to buy a peak. -/
lemma peak_try (s q : ℝ) (k : Hy (Idx I))
    (h : ∀ u : ℝ, |u| ≤ s → height k ^ (1.5 + u) * A ≲[b] B * N ^ (q*u))
    (hs : 0 ≤ s) : A ≲[b] B * peak s q k := by
  have g : ∀ u : ℝ, |u| ≤ s → A ≲[b] B * tilt (-u) (N ^ q) k.1 := by
    intro u hu
    unfold tilt
    change A ≲[b] B * (_ * height k ^ (-u-1.5))
    aprice [h u hu]
  have g₁ := g (-s) (by simp [abs_of_nonneg hs])
  rw [neg_neg] at g₁
  have g₂ := g s (by simp [abs_of_nonneg hs])
  unfold peak bump
  aprice [g₁,g₂]

/-- Away from summation borderline. -/
def Regular (t : Rate) (d : ℝ) := t.lo = t.hi ∨ d + 1.5 ≠ t.center

omit [Freq] in
lemma Regular.affine {d : ℝ} (h : Regular t d) (ht : t.lo ≤ t.hi) :
    ∃ s q : ℝ, 0 < s ∧ ∀ u : ℝ, |u| ≤ s →
      t.price (d+1.5+u) = t.price (d+1.5) + q*u := by
  rcases h with e|ne
  · refine ⟨1,t.hi,zero_lt_one,fun u _ => ?_⟩
    simp only [Rate.price, e, max_self]
    ring
  rcases ne.lt_or_gt with h|h
  · refine ⟨_, t.lo, sub_pos.mpr h, fun u hu => ?_⟩
    rw [Rate.below ht (by linarith [(abs_le.mp hu).2]), Rate.below ht h.le]
    ring
  · refine ⟨_, t.hi, sub_pos.mpr h, fun u hu => ?_⟩
    rw [Rate.above ht (by linarith [(abs_le.mp hu).1]), Rate.above ht h.le]
    ring

lemma density [Finite I] {w : Hy (Idx I → ℝ)} (ht : t.lo ≤ t.hi)
    (h : ∀ k : Hy (Idx I), Allows b t k (w k))
    {d} (hd : Regular t d) :
    OBall b 1 (fun k => ((height k ^ d * w k : ℝ) : ℂ)) (N ^ t.price (d+1.5)) := by
  obtain ⟨s,q,hs,hq⟩ := hd.affine ht
  refine pay_peak hs q fun k => peak_try s q k ?_ hs.le
  intro u hu
  have g := h k (d+1.5+u)
  rw [hq u hu] at g
  simp only [Complex.norm_real, Real.norm_eq_abs]
  fgrow [g,Freq.huge.pos, show Ev (0 < height k) from .of_forall (height_pos _)]

/-! ## HS prices for actual coefficients -/

lemma hs_weight [MaskTheory] [Finite I]
    (ht : t.lo ≤ t.hi)
    (h : Ink b (mask false) true f t) {d} (hd : Regular t d) (v : Family P) :
    OBall b 1 (fun j : L × Idx I => rise d (f v j.1) j.2) (N ^ t.price (d+1.5)) := by
  obtain ⟨w,g,hw,hg,he⟩ := h.envelope ht
  let W : Hy (FSeq 3 I) := fun k => ((height k ^ d * w k : ℝ) : ℂ)
  have k : OBall b 1 (vecOp (diagOp W)) (N ^ t.price (d+1.5)) := by
    rw [← Wt.one_prod_one]
    apply rBall_vec_diagOp.mpr
    simpa only [mul_one] using density ht hw hd
  have m := (hg.open_.fix v).flip
  simp only [Mask.prod_flip, mask_flip, Bool.not_false, Bool.not_true] at m
  refine (((MaskOBd.mat_iff.mp m).vec_comp_one k).trans (by fgrow [])).congr ?_
  filter_upwards [he] with _ eq
  funext j
  rw [vecOp_apply, mat_comp_diagOp, mat_liftK, ← eq, rise_apply, dress, diagOp_apply]
  dsimp only [W]
  rw [Complex.ofReal_mul]
  rw [mul_comm (g v _ _), mul_assoc]

lemma hsA [MaskTheory] [Finite I] {a : Roll NoiseSlot I}
    (h : Packet S .a a) (d : ℝ) :
    ∀ᶠ ω in S.hp, OBall sharp 1
      (fun j : NoiseSlot × Idx I => rise d (a ω j.1) j.2) (N ^ d) := by
  obtain ⟨P,f,h,hp⟩ := h
  filter_upwards [hp] with ω hw
  obtain ⟨v,hv⟩ := hw
  have k := hs_weight (t := lineA) le_rfl h.white_ink (d := d) (.inl rfl) v
  rw [priceA, show -1.5 + (d+1.5) = d by ring] at k
  exact k.congr (by filter_upwards [hv] with _ e; rw [e]; rfl)

/-! ## Applying a deterministic spatial transformation -/

/-- Order-`s` movement that keeps cell support and reality. -/
structure Motion (s : ℝ) (T : Hy (FOp 3 I J)) : Prop where
  bd (d : ℝ) : OBd sharp (vsob (d+s)) (vsob d) T 1
  real : Ev (∀ u, Supported (roof N) u → vflipConj u = u →
    vflipConj (T u) = T u)
  supp : Ev (∀ u, Supported (roof N) u → Supported (roof N) (T u))

variable {T : Hy (FOp 3 I J)}

lemma Motion.bd_zero (h : Motion 0 T) (d : ℝ) :
    OBd sharp (vsob d) (vsob d) T 1 := by simpa only [add_zero] using h.bd d

def push (T : Hy (FOp 3 I J)) (a : Roll L I) : Roll L J :=
  fun ω => fun i => T (a ω i)

lemma Sample.push {a : Roll L I} (h : Sample S f a) (T : Hy (FOp 3 I J)) :
    Sample S (fun v i => T (f v i)) (Signals.push T a) := by
  filter_upwards [h] with ω hw
  obtain ⟨v,hv⟩ := hw
  exact ⟨v,by filter_upwards [hv] with _ e; rw [e]; rfl⟩

lemma Thin.push {a : Roll L I} (h : Thin S a) (k : Motion 0 T) :
    Thin S (Signals.push T a) := by
  filter_upwards [h] with ω h
  have m := k.bd_zero 0
  rw [vsob_zero,vsob_zero] at m
  exact ((m.onSnd_one L).ap h).trans (by fgrow [])

lemma sharp_budget [Later] (c : Grade) : sharp ≤ budget c := by
  unfold budget
  split
  · exact le_rfl
  · exact sharp_le

variable [MaskTheory] [Later]

lemma Packet.push {a : Frame c I} (h : Packet S c a) (k : Motion 0 T) :
    Packet S c (Signals.push T a) := by
  obtain ⟨P,f,h,p⟩ := h
  refine ⟨_,_,⟨?_,?_,fun hy => (h.ink hy).through
    (fun d => (k.bd_zero d).mono (sharp_budget c))⟩,p.push T⟩
  · exact filter_all _ => fun _ _ => (¡k.real) _ ((¡h.supp) _ _) ((¡h.real) _ _)
  · exact filter_all _ => fun _ _ => (¡k.supp) _ ((¡h.supp) _ _)

lemma Pack.push {u : Stock I} (h : Pack S u) (k : Motion 0 T) :
    Pack S (fun ω => fun c i => T (u ω c i)) :=
  ⟨fun c => (h.packet c).push k, h.thin.push k⟩

/-- A hard-band rate with a gain just under 1. -/
def dropA : Rate := ⟨1,1,0,-1.5-0.94⟩

omit [Freq] [Later] [MaskTheory] in
lemma price_drop (d) : dropA.price d = -1.5-0.94 + d := by
  simp [Rate.price, dropA]

omit [Later] [MaskTheory] in
lemma ink_v1 {f : Pad P NoiseSlot I} {y : Bool}
    (h : Ink subpow (mask y) x f dropA) :
    Ink subpow (mask y) x f (line .v1 y x) := by
  intro d
  have g : dropA.price d ≤ (line .v1 y x).price d := by
    rw [price_drop]
    simp only [line, Rate.price, sub_zero, one_mul]
    exact add_le_add le_rfl (le_max_right _ _)
  exact (h d).trans (by aprice [g])

lemma down_packet {a : Roll NoiseSlot I} (h : Packet S .a a) (k : Motion (-1) T) :
    Packet S .v1 (push T a) := by
  obtain ⟨P,f,h,p⟩ := h
  refine ⟨_,_,⟨?_,?_,?_⟩,p.push T⟩
  · exact filter_all _ => fun _ _ => (¡k.real) _ ((¡h.supp) _ _) ((¡h.real) _ _)
  · exact filter_all _ => fun _ _ => (¡k.supp) _ ((¡h.supp) _ _)
  · intro y x hy
    have m : Ink sharp (mask y) x f lineA := h.ink hy
    refine ink_v1 (fun d => ((transport (m _) (k.bd d)).mono sharp_le).trans ?_)
    rw [priceA, price_drop]
    fgrow [Freq.large,Freq.huge.pos]

omit [Later] in
lemma down_thin [Finite I] {a : Roll NoiseSlot I}
    (h : Packet S .a a) (k : Motion (-1) T) :
    Thin S (push T a) := by
  filter_upwards [hsA h (-1)] with ω h
  have m := k.bd 0
  rw [vsob_zero, zero_add] at m
  have n := m.comp (.of_ball (.of_forall (bd_unrise (-1))))
  refine (((n.onSnd_one NoiseSlot).ap h).congr ?_).trans (by aprice [])
  exact .of_forall (funext fun (i,j) => by
    change T (rise _ (rise _ _)) _ = _
    rw [rise_rise, neg_add_cancel, rise_zero]
    rfl)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.Signals
