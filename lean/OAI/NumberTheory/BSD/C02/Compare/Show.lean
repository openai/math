module

public import OAI.NumberTheory.BSD.C02.Compare.Amp
public import OAI.NumberTheory.BSD.C02.Compare.Stout
public import OAI.NumberTheory.BSD.C02.Compare.Neat
import OAI.NumberTheory.RankCircuits.Place.Basic

/-!
# Dynamic songs

For shows (rail and pad, the matrix and non-matrix normal-form factors)
with picks (matrix tests), construct dynamic songs for the comparison.

* Slide: affine motion for independent factors.
* Rail: matrix factor. Matrix ticket (computed rent against origin).
* Invoice: rail clamped with a test becomes an invoice (Fiscal).
* Pad: remaining factors, closed under product.
* Show: rail and pad, and the construction of the song.
-/

@[expose] public section
noncomputable section

/-!
## Building motions

Independent signal factors combine to give tones satisfying the
motion requirement.
-/


namespace OAI.NumberTheory.BSD.C02.Rehearsal

open Filter Topology HeckeWeil.T
open scoped RankCircuits Classical NumberField

namespace Wisp

variable {K : Type} [Field K] {A B C : Slot}
variable {c : Tariff K} {P : Price Arena2 c}

def rent (x : Signal K A) (P : Price Arena2 c) := x.cap.real P

structure Slide (P : Price Arena2 c) (x : ℝ → Signal K A) : Prop where
  live (d : ℝ) (hd : 0 < d) : (x d).cap.Live
  deform : Deform x
  straight : Straight (fun d => (x d).rent P)

lemma Slide.const {x : Signal K A} (h : x.cap.Live) :
    Slide P (fun _ => x) := ⟨fun _ _ => h, .const _, .const _⟩

variable [Dry c]

lemma slide_of {x : ℝ → Signal K A} (hd : Deform x)
    {r : ℝ → ℝ} (hr : Straight r)
    (h : ∀ d, 0 < d → (x d).cap.cost P = ↑(r d)) :
    Slide P x :=
  ⟨fun d h' => live_of_cost _ (h d h'), hd,
   hr.congr fun d h' => (real_eq P (h d h')).symm⟩

lemma rent_coe {x : Signal K A} (hx : x.cap.Live) :
    (x.rent P : WithBot ℝ) = x.cap.cost P := hx.coe P

section pair
variable {f : A → B} {g : A → C} (h : Function.Bijective (fun a => (f a,g a)))
include h

lemma pair_cost {x : Signal K B} {y : Signal K C} (hx : x.cap.Live) (hy : y.cap.Live) :
    (x.pull f * y.pull g).cap.cost P = ↑(x.rent P + y.rent P) := by
  rw [cap_pair h, cost_mul, WithBot.coe_add, rent_coe hx, rent_coe hy]

lemma rent_pair {x : Signal K B} {y : Signal K C} (hx : x.cap.Live) (hy : y.cap.Live) :
    (x.pull f * y.pull g).rent P = x.rent P + y.rent P :=
  real_eq P (pair_cost h hx hy)

lemma Slide.pair {x : ℝ → Signal K B} {y : ℝ → Signal K C}
    (hx : Slide P x) (hy : Slide P y) :
    Slide P (fun d => (x d).pull f * (y d).pull g) :=
  slide_of (.mul (hx.deform.pull _) (hy.deform.pull _)) (hx.straight.add hy.straight)
    (fun d hd => pair_cost h (hx.live d hd) (hy.live d hd))

end pair
section pi
variable {ι : Type} [Fintype ι] {D : ι → Slot}
  {f : ∀ i, A → D i} (h : Function.Bijective (fun a i => f i a))
include h

lemma pi_cost {x : ∀ i, Signal K (D i)} (hx : ∀ i, (x i).cap.Live) :
    (∏ i, (x i).pull (f i)).cap.cost P = ↑(∑ i, (x i).rent P) := by
  rw [cap_pi h, cost_prod, WithBot.coe_sum]
  exact Finset.sum_congr rfl fun i _ => (rent_coe (hx i)).symm

lemma rent_pi {x : ∀ i, Signal K (D i)} (hx : ∀ i, (x i).cap.Live) :
    (∏ i, (x i).pull (f i)).rent P = ∑ i, (x i).rent P :=
  real_eq P (pi_cost h hx)

lemma Slide.pi {x : ∀ i, ℝ → Signal K (D i)} (hx : ∀ i, Slide P (x i)) :
    Slide P (fun d => ∏ i, (x i d).pull (f i)) :=
  slide_of (.prod fun i => (hx i).deform.pull _) (Straight.sum fun i => (hx i).straight)
    (fun d hd => pi_cost h (fun i => (hx i).live d hd))

end pi
end Wisp

/-- A test with chosen score bound. -/
structure Pick (A : Row Time) where
  reed : Reed A
  neat : reed.Neat
  size : ℝ
  pos : 0 < size
  bound t i : |(reed t).score i| ≤ size

namespace Pick
open Wisp
variable {A D : Row Time}

def of {x : Reed A} (h : x.Neat) : Pick A :=
  ⟨x, h, max 1 h.scores.choose, lt_max_of_lt_left one_pos,
    fun t i => (h.scores.choose_spec t i).trans (le_max_right ..)⟩

def reix (p : Pick A) (e : Row.Iso A D) : Pick D :=
  ⟨_, p.neat.reix e, p.size, p.pos, p.bound⟩

variable {B : Bench} (v : B.V)

def test (p : Pick A) (t : Time) : Comb (B.K v) (A t) :=
  (p.reed t).map (Int.castRingHom _)

variable {v} {l : Gear} {t : Time}

lemma abv (x : B.K v) : (B.tariff v l t).abv x = ‖x‖ := rfl

lemma norm_int (i : 𝓞 B.F) : ‖B.intEmb v i‖ ≤ 1 :=
  RankCircuits.finEmb_norm_le_one v.val.2 i

lemma mild_int (i : 𝓞 B.F) :
    (B.tariff v l t).scalar (B.intEmb v i) ≤ 0 := by
  -- Same argument as Landing.Columns
  by_cases h : B.intEmb v i = 0
  · simp [h]
  rw [Tariff.scalar_of_ne _ h, abv]
  exact WithBot.coe_le_coe.mpr (mul_nonpos_of_nonneg_of_nonpos
    (B.tariff v l t).pos.le (Real.log_nonpos (norm_nonneg (B.intEmb v i))
      (norm_int i)))

lemma mild (p : Pick A) : Mild (B.tariff v l t) (p.test v t) := by
  have h (x : ℤ) : (B.tariff v l t).scalar x ≤ 0 := by
    rw [← map_intCast (B.intEmb v)]
    exact mild_int _
  exact ⟨fun _ _ => h _, fun _ _ => h _⟩

theorem motion {R : Slot} {P : Price Arena2 (B.tariff v l t)} (p : Pick (A * fun _ => R))
    {x : ℝ → Signal (B.K v) (A t)} (hx : Slide P x) :
    Tone.Motion P (fun d => Tone.struck (x d) (p.test v t)) p.size where
  good _ hd := Tone.good_struck _ p.mild (p.bound t) (hx.live _ hd)
  line := hx.deform.pluck _
  rent := hx.straight

end Pick
end OAI.NumberTheory.BSD.C02.Rehearsal

/-!
## The matrix factor

A matrix factor consists of scored columns over the integers of the
base field with row slot I. Normal-form song will include it, with a
stipend matching the matrix normalization as a score bonus.

The wall distance normally moves with d, except for parks. Independent
of the wall mode, prices against a center record are affine.
-/


namespace OAI.NumberTheory.BSD.C02.Rehearsal
open Filter Topology Wisp
open scoped RankCircuits NumberField Classical

structure Rail (B : Bench) where
  I : Row Time
  slim : Slim I
  comb : Block B I
  fee : ℝ
  cert : Stout comb fee

/-- Choice of an optional stationary wall distance (for parks). -/
abbrev Stop := Option Gear

def H : Stop → ℝ → ℝ → ℝ
  | none, J, d => d * J ^ 6
  | some r, _, _ => r

lemma H_pos (w : Stop) {J d : ℝ} (hJ : 0 < J) (hd : 0 < d) :
    0 < H w J d := by
  cases w with
  | none => exact mul_pos hd (pow_pos hJ _)
  | some r => exact r.prop

theorem H_straight (w : Stop) (J z : ℝ) :
    Straight (fun d => H w J d * z) := by
  cases w with
  | some r => exact Straight.const ((r:ℝ) * z)
  | none =>
    simp only [H, mul_assoc]
    exact Straight.linear (J ^ 6 * z)

namespace Rail
variable {B : Bench} (r : Rail B)

def matrix (v : B.V) (t : Time) : Comb (B.K v) (r.I t) :=
  (r.comb t).map (B.intEmb v)

lemma mild (v : B.V) (t : Time) (l : Gear) :
    Mild (B.tariff v l t) (r.matrix v t) :=
  ⟨fun _ _ => Pick.mild_int _, fun _ _ => Pick.mild_int _⟩

def unit (v : B.V) (t : Time) : Signal (B.K v) (r.I t) :=
  column (r.matrix v t) 0

def size : ℝ := max 0 r.cert.scores.choose

lemma size_nonneg : 0 ≤ r.size := le_max_left ..

lemma bound (t i) : |(r.comb t).score i| ≤ r.size :=
  (r.cert.scores.choose_spec t i).trans (le_max_right ..)

/-- Matrix leg score bound. -/
def a (w : Stop) (J : ℝ) : ℝ := H w J 1 / J * r.size

/-- Negative of the invoice normalization. -/
def stipend (w : Stop) (b J : ℝ) (t : Time) : ℝ :=
  -(H w J 1 * Real.log (Fintype.card (r.I t)) - r.a w J - b)

def part (w : Stop) (b J d : ℝ) (v : B.V) (t : Time) : Signal (B.K v) (r.I t) :=
  (column ((r.matrix v t).dilate (H w J d / J)) (wall (H w J d))).bonus (r.stipend w b J t)

/-- Explicit rent. -/
def ticket (w : Stop) (b J d : ℝ) (t : Time) :=
  H w J d * Real.log (∑ i, Real.exp ((r.comb t).score i / J)) + r.stipend w b J t

section
variable (w : Stop) (b J : ℝ) (v : B.V) (t : Time)

theorem comb_dilate {K : Type} [CommSemiring K] {A : Slot}
    (c : Comb K A) (x y : ℝ) :
    (c.dilate y).dilate x = c.dilate (x * y) := by
  simp only [Comb.dilate, mul_assoc]

lemma deform : Deform (fun d => r.part w b J d v t) := by
  unfold part
  refine Deform.bonus ?_ (.const _)
  cases w with
  | some s =>
    simp only [H]
    exact .const _
  | none =>
    have h := Deform.dilate (column ((r.matrix v t).dilate (J ^ 6 / J)) (wall (J ^ 6)))
    simpa only [dilate_column, comb_dilate, ← map_smul, smul_eq_mul, H,
      ← mul_div_assoc] using h

variable {J v t} {l : Gear} (P : HeckeWeil.T.Price Arena2 (B.tariff v l t))

theorem cost {d} (hJ : 0 < J) (hd : 0 < d) :
    (r.part w b J d v t).cap.cost P = ↑(r.ticket w b J d t) := by
  rw [part, cap_bonus, cost_bonus, cost_matrix P (r.mild ..) (H_pos w hJ hd),
    ticket, WithBot.coe_add]
  rfl

theorem slide (hJ : 0 < J) :
    Slide P (fun d => r.part w b J d v t) :=
  slide_of (r.deform ..)
    (Straight.add (H_straight ..) (.const _))
    (fun _ hd => r.cost w b P hJ hd)

end

def bill (w : Stop) (b J : ℝ) : ℝ :=
  r.cert.tally (1 / J) + J * Real.sqrt (b / H w J 1) * (4 * r.cert.mag)

lemma tends_bill (b : ℝ) : Tendsto (r.bill none b) atTop (𝓝 r.fee) := by
  have t : Tendsto (fun J : ℝ => J * Real.sqrt (b / H none J 1)) atTop (𝓝 0) := by
    have h := tendsto_const_nhds (x := Real.sqrt b) |>.div_atTop
      (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0))
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with J hJ
    rw [H, one_mul, show J ^ 6 = (J ^ 3) ^ 2 by ring,
      Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]
    field_simp
  have ti : Tendsto (fun J : ℝ => 1/J) atTop (𝓝[>] 0) := by
    simpa only [one_div] using tendsto_inv_atTop_nhdsGT_zero
  unfold bill
  simpa only [Function.comp_def, zero_mul, add_zero] using
    (r.cert.tends.comp ti).add (t.mul_const (4 * r.cert.mag))

end Rail
end OAI.NumberTheory.BSD.C02.Rehearsal

/-!
## Matrix factor to configuration

At a stage, at d = 1. We use a single invoice, centered at zero in
stage coordinates and encoding the matrix and test. Plucking against
the test and leaving the extra letters visible gives the corresponding
pressure bell.
-/


namespace OAI.NumberTheory.BSD.C02.Rehearsal
open Filter Topology Wisp Mill
open scoped RankCircuits Classical NumberField

variable {B : Bench}

namespace Invoice

variable (w : Cash B.F) (g : Stage B)

/-- Matrix row signal, at bench wall `h`. -/
def part (v : B.V) (h : ℝ) (t : ℕ+) : Signal (B.K v) (w.I t) :=
  (column ((w.g t).map (B.intEmb v)) (wall h)).bonus (-w.rent t)

def test (v : B.V) (t : ℕ+) :=
  (w.h t).map (Int.castRingHom (B.K v))

def table : Table B w.X :=
  Config.matrix w id 0 1

variable (v : B.V)

/-- The invoice sheet in the original plane. -/
abbrev sheet (h : ℝ) (t : ℕ+) : Silk Arena2 (w.X → B.K v) :=
  ((Silk.atom (X := (w.g t).col) (wall h) (w.g t).score id).join
    (Silk.atom (X := (w.h t).col) 0 (w.h t).score id)
    (fun i j x => B.emb v (w.coeff t x i j))).bonus (-w.rent t)

theorem pluck (h : ℝ) (t : ℕ+) :
    (part w v h t).pluck (test w v t) = mk (sheet w v h t) := by
  rw [part, pluck_bonus, Wisp.pluck, column, column, atom, atom, pull, map_mk, mul_mk, close,
    map_mk, bonus_mk]
  refine mk_eq (.refl _) (fun _ _ _ => .rfl) (fun _ => rfl) (fun j => ?_)
  funext x
  change (∑ᶠ i : w.I t, B.intEmb v ((w.g t).mat i j.1) * ↑((w.h t).mat (i,x) j.2)) =
    B.emb v (w.coeff t x j.1 j.2)
  simp only [Cash.coeff, map_sum, map_mul, map_intCast, finsum_eq_sum_of_fintype]
  rfl

theorem device (l : Gear) (t : ℕ+) (h : ℝ)
    (hu : w.u = g.set (wall h)) (hv : w.v = g.set 0) :
    (g.raiseSilk l v (sheet w v h t)).dev =
      Settle.invoice (B.emb v) ⟨w, id, 0, g.s l⟩ t := by
  simp only [Stage.raiseSilk, sheet, Silk.dev, Silk.send_bonus,
    Silk.send_join, Silk.send_atom, Silk.scale_bonus, Silk.scale_join, Silk.scale_atom, mul_neg,
    Settle.invoice, Mill.Invoice.device, Mill.Invoice.col, Mill.Invoice.row, zero_whereAt, hu, hv]
  rfl

theorem represents (l : Gear) (h : ℝ)
    (hu : w.u = g.set (wall h)) (hv : w.v = g.set 0) :
    g.raise l v (fun t => (part w v h t).pluck (test w v t)) =
      enc (B.emb v) (Config.scale (g.s l) (table w)) := by
  rw [table, Config.scale_matrix, mul_zero, mul_one, Config.matrix, enc_invoice]
  simp only [pluck, Stage.raise_mk, Silk.bell, device w g v l _ h hu hv]

end Invoice

namespace Rail
variable (r : Rail B)

structure ReadyAt {A : Row Time} (p : Pick A) (n : ℕ+) : Prop where
  dim : ∃ C : ℝ, ∀ᶠ t in divF, Real.log (Fintype.card (r.I ⟨n,t⟩)) ≤ C * Real.sqrt t
  qr (σ : RankCircuits.Arch B.F) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ t in divF,
    Mill.QR (Mill.emb σ (r.comb ⟨n,t⟩)) (r.cert.ell σ ⟨n,t⟩) (ε * t)
  bound (σ : RankCircuits.Arch B.F) : ∀ᶠ t in divF, ∀ i,
    |r.cert.ell σ ⟨n,t⟩ i| ≤ r.cert.mag * B.rate ⟨n,t⟩
  cheap (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in divF, Cheap (embZ (p.reed ⟨n,t⟩)) (ε * t)

lemma dim {A : Row Time} (h : Slim A) :
    ∀ᶠ n in divF, ∃ C : ℝ, ∀ᶠ t in divF, Real.log (Fintype.card (A ⟨n,t⟩)) ≤ C * Real.sqrt t := by
  filter_upwards [h] with n hn
  obtain ⟨k,hk⟩ := hn
  refine ⟨k * 2, ?_⟩
  filter_upwards [hk] with t ht
  refine (Real.log_le_log (by positivity) ht).trans ?_
  rw [Real.log_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt t by positivity)
  rw [Real.log_sqrt (by positivity)] at this
  linarith

theorem ready {A : Row Time} (p : Pick A) :
    ∀ᶠ n in divF, r.ReadyAt p n := by
  filter_upwards [dim r.slim, eventually_all.mpr r.cert.qr,
    eventually_all.mpr (fun σ => eventually_timeUF.mp (r.cert.bound σ)), p.neat.entries]
    with n hd hq hb hc
  refine ⟨hd, hq, hb, fun ε hε => (hc ε hε).mono fun t h => ?_⟩
  have norm (i : ℤ) : ‖algebraMap ℤ ℂ i‖ = |(i:ℝ)| := by simp
  exact ⟨fun i j => (norm _).trans_le (h i j).1, fun j i => (norm _).trans_le (h i j).2⟩

lemma qr_dilate {A : Slot} {b : Comb ℂ A} {ell T}
    (qr : QR b ell T) {z : ℝ} (hz : 0 < z) :
    QR (b.dilate z) ell T := by
  obtain ⟨U,V,hu,hv,htri,he⟩ := qr.factors
  exact ⟨qr.sum_eq_zero, U, V, hu, hv,
    fun i j h => htri i j ((mul_lt_mul_iff_right₀ hz).mp h), @he⟩

lemma dist_set (w : Stop) (g : Stage B) :
    dist (g.set (wall (H w g.J 1))) (g.set 0) = H w g.J 1 := by
  rw [Stage.set, Stage.set, dist_add_right, g.R.isometry.dist_eq, dist_zero_right, wall.norm_map,
    Real.norm_of_nonneg (H_pos w g.pos one_pos).le]

abbrev testRow (X : Row ℕ+) : Row Time :=
  r.I * fun t => X t.n

variable {X : Row ℕ+} (p : Pick (r.testRow X))
variable (w : Stop) (g : Stage B) (h : r.ReadyAt p g.n)

@[implicit_reducible]
def cash : Cash B.F where
  X := X g.n
  I t := r.I ⟨g.n,t⟩
  g t := (r.comb ⟨g.n,t⟩).dilate (H w g.J 1 / g.J)
  h t := p.reed ⟨g.n,t⟩
  u := g.set (wall (H w g.J 1))
  v := g.set 0
  u_ne_v := dist_pos.mp ((dist_set w g).symm ▸ H_pos w g.pos one_pos)
  dim_bound := h.dim
  a := r.a w g.J
  b := p.size
  B := r.cert.mag * B.fuel g.n
  a_nonneg := mul_nonneg (div_pos (H_pos w g.pos one_pos) g.pos).le r.size_nonneg
  b_pos := p.pos
  B_nonneg := mul_nonneg r.cert.mag_nonneg (B.fuel_pos _).le
  g_bound := .of_forall fun t i => by
    simp only [Comb.dilate, abs_mul, abs_of_pos (div_pos (H_pos w g.pos one_pos) g.pos)]
    exact mul_le_mul_of_nonneg_left (r.bound ..)
      (div_pos (H_pos w g.pos one_pos) g.pos).le
  h_bound := .of_forall fun _ => p.bound _
  ell σ t := r.cert.ell σ ⟨g.n,t⟩
  ell_bound σ := (h.bound σ).mono fun _ k i => (k i).trans_eq (by dsimp [Bench.rate]; ring)
  qr σ ε hε := (h.qr σ ε hε).mono fun _ k => qr_dilate k (div_pos (H_pos w g.pos one_pos) g.pos)
  cheap := h.cheap

lemma A_cash : (r.cash p w g h).A = H w g.J 1 :=
  dist_set w g

lemma neg_rent (t : ℕ+) :
    - (r.cash p w g h).rent t = r.stipend w p.size g.J ⟨g.n,t⟩ := by
  rw [Cash.rent, A_cash]
  rfl

lemma tilt (σ) (t : ℕ+) :
    (r.cash p w g h).tilt σ t =
      tilted r.comb ⟨g.n,t⟩ (1 / g.J) (r.cert.ell σ ⟨g.n,t⟩) / t := by
  let u := r.cash p w g h
  have e (i : (u.g t).col) :
      (u.g t).score i / H w g.J 1 =
        1 / g.J * (r.comb ⟨g.n,t⟩).score i := by
    simp only [u, cash, Comb.dilate]
    have := H_pos w g.pos one_pos
    field_simp
  rw [Cash.tilt, A_cash, tilted, div_right_comm _ _ (t:ℝ)]
  dsimp only [u] at e
  simp only [e, ← mul_div_assoc, ← Finset.sum_div]
  rfl

lemma tilt_limit {K : Type} [Field K] (z : Cash K) (σ : RankCircuits.Arch K) :
    Tendsto (z.tilt σ) divF (𝓝 (limUnder divF (z.tilt σ))) := by
  have bd : ∀ᶠ t in divF, |z.tilt σ t| ≤ z.B := by
    filter_upwards [z.ell_bound σ] with t ht
    unfold Cash.tilt
    have hp : 0 < ∑ i, Real.exp ((z.g t).score i / z.A) :=
      Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_comm, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      (by rw [abs_div, abs_of_pos (show (0:ℝ)<t by positivity), div_le_iff₀ (by positivity)]; exact ht i)
      (Real.exp_pos _).le
  obtain ⟨y,-,hy⟩ := isCompact_Icc.ultrafilter_le_nhds' (divUF.map (z.tilt σ))
    (show Set.Icc (-z.B) z.B ∈ divUF.map (z.tilt σ) from bd.mono fun _ => abs_le.mp)
  have h : Tendsto (z.tilt σ) divF (𝓝 y) := hy
  rwa [h.limUnder_eq]

/-- A stage's configuration realizing the matrix leg with its test. -/
structure Realizes (c : Table B (X g.n)) (δ : ℝ) : Prop where
  final : c.Final
  charge (σ) :
    Config.charge σ c ≤ B.fuel g.n / g.J * (r.bill w p.size g.J + δ)
  bell (l : Gear) (v : B.V) :
    g.raise l v (fun t =>
      (r.part w p.size g.J 1 v ⟨g.n,t⟩).pluck (p.test v ⟨g.n,t⟩)) =
      enc (B.emb v) (Config.scale (g.s l) c)

lemma realizes (δ : ℝ)
    (ht : ∀ σ, ∀ᶠ t in divF,
      tilted r.comb ⟨g.n,t⟩ (1/g.J) (r.cert.ell σ ⟨g.n,t⟩) ≤
        1/g.J * (r.cert.tally (1/g.J) + δ) * B.rate ⟨g.n,t⟩) :
    r.Realizes p w g (Invoice.table (r.cash p w g h)) δ := by
  refine ⟨Config.final_matrix.mpr one_pos, fun σ => ?_, fun l v => ?_⟩
  · rw [Invoice.table, Config.charge_matrix, Cash.charge, A_cash]
    have hlt : limUnder divF ((r.cash p w g h).tilt σ) ≤
        1/g.J * (r.cert.tally (1/g.J) + δ) * B.fuel g.n := by
      apply le_of_tendsto (tilt_limit _ _)
      filter_upwards [ht σ] with t h'
      rw [tilt, div_le_iff₀ (by positivity)]
      simpa only [Bench.rate, mul_comm (t:ℝ), mul_assoc] using h'
    refine (add_le_add hlt le_rfl).trans_eq ?_
    simp only [cash, bill]
    have := g.pos
    field_simp
    ring
  · have e := Invoice.represents (r.cash p w g h) g v l (H w g.J 1) rfl rfl
    simp only [Invoice.part, neg_rent] at e
    exact e

lemma eventually_realizes {J : ℝ} (hJ : 0 < J) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in divF, ∀ R, ∃ c, r.Realizes p w ⟨J,hJ,n,R⟩ c δ := by
  filter_upwards [r.ready p,
    eventually_all.mpr (fun σ => eventually_timeUF.mp
      (r.cert.tilt σ _ (one_div_pos.mpr hJ) δ hδ))] with n hn ht R
  exact ⟨_, r.realizes p w ⟨J,hJ,n,R⟩ hn δ ht⟩

end Rail
end OAI.NumberTheory.BSD.C02.Rehearsal

/-!
## Chip pads

The non-matrix factors are bundled in a pad. A pad carries its
configuration witness (for every stage) and stamp list, with separated
records. Pads juxtapose. We need not dilate a pad; instead normal form
will require witnesses for all dilations.

In play, at equal fraction parameters the pad is literally a dilation of
its unit signal with a wall offset, as are matrix columns up to score
bonus.
-/

namespace OAI.NumberTheory.BSD.C02.Rehearsal

open Filter Topology Wisp Mill
open scoped RankCircuits NumberField Classical

structure Pad (B : Bench) where
  list : SetList B
  row : Row ℕ+
  unit (v : B.V) (t : Time) : Signal (B.K v) (row t.n)
  part (J k d : ℝ) (v : B.V) (t : Time) : Signal (B.K v) (row t.n)
  cfg (g : Stage B) : Table B (row g.n)
  sym (g : Stage B) (i : list.Ix) (j : g.Occ (list.stamp i)) :
    row g.n → 𝓞 (list.stamp i).t.F
  bg (g : Stage B) (t : ℕ+) : ℝ

variable {B : Bench}

namespace Pad
variable (p : Pad B)

def fee := p.list.fee

abbrev cell (g : Stage B) (k : ℝ) (v : B.V) (t : ℕ+) :=
  p.part g.J k 1 v ⟨g.n,t⟩

def tokens [Timbre] (g : Stage B) (k : ℝ) (l : Gear) (v : B.V) :=
  ∏ i, ∏ j, g.token k l v (p.list.stamp i) j (p.sym g i j)

structure Good [Timbre] : Prop where
  diagonal (J k v t) :
    p.part J k k v t =
      ((p.unit v t).dilate (k * J ^ 5)).send (· + wall (k * J ^ 6))
  slide {J k : ℝ} (hJ : 0 < J) (hk : 0 < k) {v t l} (P : HeckeWeil.T.Price Arena2 (B.tariff v l t)) :
    Slide P (fun d => p.part J k d v t)
  final (g) : (p.cfg g).Final
  charge (g σ) : Config.charge σ (p.cfg g) = 0
  sep (g u w) : (p.cfg g).Same u w → (∀ i j, p.sym g i j u = p.sym g i j w) → u = w
  fits (g i j) :
    BoxFits (p.list.stamp i).basis.basis ((p.list.stamp i).N.val g.n) (p.sym g i j)
  bell (g : Stage B) {k l} (hk : 0 < k) (ok : p.list.Ok g k l) (v : B.V) :
    g.raise l v (p.cell g k v) =
      enc (B.emb v) (Config.scale (g.s l) (p.cfg g)) * p.tokens g k l v
  rent (g : Stage B) {k l} (hk : 0 < k) (ok : p.list.Ok g k l)
      (v : B.V) (S : Stock B) (M : Bell.Market v.val.1) :
    Tendsto (fun t => g.s l * ((M.mean t).avg
      (fun P => (p.cell g k v t).rent (g.quote l v S t P)) - p.bg g t))
      divF (𝓝 (p.list.base g k l v))

lemma Good.live [Timbre] {p : Pad B} (h : p.Good) (g : Stage B) {k} (hk : 0 < k)
    {v : B.V} {t : ℕ+} {l} (P : HeckeWeil.T.Price Arena2 (B.tariff v l ⟨g.n,t⟩)) :
    (p.cell g k v t).cap.Live :=
  (h.slide g.pos hk P).live 1 one_pos

end Pad

namespace SetList

@[implicit_reducible] def empty (B : Bench) : SetList B where
  Ix := Empty
  stamp := Empty.elim
  good i := i.elim

instance : IsEmpty (empty B).Ix := inferInstanceAs (IsEmpty Empty)

lemma fee_empty : (empty B).fee = 0 := Fintype.sum_empty _

lemma base_empty (g : Stage B) (k l v) : (empty B).base g k l v = 0 :=
  Fintype.sum_empty _

variable (p q : SetList B)

@[implicit_reducible] def append : SetList B where
  Ix := p.Ix ⊕ q.Ix
  stamp := Sum.elim p.stamp q.stamp
  good := Sum.rec p.good q.good

lemma fee_append : (append p q).fee = p.fee + q.fee :=
  Fintype.sum_sum_type _

lemma base_append (g k l v) :
    (append p q).base g k l v = p.base g k l v + q.base g k l v :=
  Fintype.sum_sum_type _

end SetList

namespace Wisp

lemma record_unit (K : Type) [Field K] (s : Arena2) : record K s 1 = 1 := by
  rw [record, atom, one_mk]
  refine mk_eq (.refl Unit) (fun _ _ _ => iff_of_true (fun _ => rfl) trivial)
    (fun _ => rfl) (fun _ => funext fun _ => ite_eq_left rfl)

lemma cap_unit (K : Type) [Field K] :
    cap (A := 1) (K := K) 1 = 1 := by
  rw [cap, record_unit, one_mul, trace, one_def, map_pure, one_def]
  exact congrArg _ (finsum_unique (fun _ : Unit => (1 : K)))

end Wisp

namespace Pad

@[implicit_reducible]
def blank (B : Bench) : Pad B where
  list := .empty B
  row _ := 1
  unit _ _ := 1
  part _ _ _ _ _ := 1
  cfg _ := 0
  sym _ i := Empty.elim i
  bg _ _ := 0

lemma fee_blank : (blank B).fee = 0 := SetList.fee_empty

lemma good_blank [Timbre] : (blank B).Good where
  diagonal := by simp [blank]
  slide _ _ _ _ _ P := by
    dsimp [blank]
    refine slide_of (.const _) (Straight.const 0) ?_
    simp [cap_unit, cost_one]
  final _ := Config.final_zero
  charge _ _ := map_zero _
  sep _ _ _ _ _ := rfl
  fits _ i := Empty.elim i
  bell := by simp [blank, tokens, Stage.raise_one]
  rent g k l _ _ v S M := by
    have e {t} (P) : ((blank B).cell g k v t).rent (g.quote l v S t P) = 0 :=
      real_eq _ (by simp [blank, cell, cap_unit, cost_one])
    simp only [e]
    simp [blank, SetList.base_empty]

variable (p q : Pad B)

@[implicit_reducible] def prod : Pad B where
  list := p.list.append q.list
  row n := p.row n * q.row n
  unit v t := (p.unit v t).pull Prod.fst * (q.unit v t).pull Prod.snd
  part J k d v t := (p.part J k d v t).pull Prod.fst * (q.part J k d v t).pull Prod.snd
  cfg g := (p.cfg g).prod (q.cfg g)
  sym g := Sum.rec (fun i j => p.sym g i j ∘ Prod.fst) (fun i j => q.sym g i j ∘ Prod.snd)
  bg g t := p.bg g t + q.bg g t

lemma fee_prod : (p.prod q).fee = p.fee + q.fee :=
  SetList.fee_append ..

variable [Timbre] [RunFacts]

lemma tokens_prod (g k l v) :
    (p.prod q).tokens g k l v =
      Bell.pull _ Prod.fst (p.tokens g k l v) * Bell.pull _ Prod.snd (q.tokens g k l v) := by
  simp only [tokens, map_prod, Stage.pull_token]
  exact Fintype.prod_sum_type _

omit [Timbre] [RunFacts] in
lemma fit_pull {K : NF} {ι α β : Type} {b : Module.Basis ι ℤ (𝓞 K)}
    {M} {z : α → 𝓞 K} (hz : BoxFits b M z) (f : β → α) : BoxFits b M (z ∘ f) :=
  fun i => let ⟨_,h⟩ := hz i; ⟨_, fun a => h (f a)⟩

lemma Good.prod [Chime.API] {p q : Pad B} (hp : p.Good) (hq : q.Good) :
    (p.prod q).Good where
  diagonal := by
    simp only [Pad.prod, hp.diagonal, hq.diagonal, dilate_mul, send_mul,
      dilate_pull, send_pull, implies_true]
  slide hJ hk _ t _ P :=
    Slide.pair (A := p.row t.n * q.row t.n) (B := p.row t.n) (C := q.row t.n)
      (f := Prod.fst) (g := Prod.snd) Function.bijective_id
      (hp.slide hJ hk P) (hq.slide hJ hk P)
  final g := by simp [Pad.prod, Config.prod, hp.final, hq.final]
  charge g σ := by simp [Pad.prod, Config.prod, hp.charge, hq.charge]
  sep g u w h e := by
    simp only [Pad.prod, Config.prod, Config.same_add, Config.same_pull] at h
    exact Prod.ext (hp.sep _ _ _ h.1 (fun i j => e (.inl i) j))
      (hq.sep _ _ _ h.2 (fun i j => e (.inr i) j))
  fits g := Sum.rec
    (fun i j => fit_pull (hp.fits g i j) Prod.fst)
    (fun i j => fit_pull (hq.fits g i j) Prod.snd)
  bell g k l hk ok v := by
    rw [tokens_prod]
    simp only [Pad.prod, Config.prod, map_add, ← Config.pull_scale, enc_add, enc_pull]
    rw [mul_mul_mul_comm, ← map_mul, ← map_mul,
        ← hp.bell g hk (fun i => ok (.inl i)),
        ← hq.bell g hk (fun i => ok (.inr i)),
        ← Stage.raise_pull, ← Stage.raise_pull, ← Stage.raise_mul]
  rent g k l hk ok v S M := by
    rw [show (p.prod q).list = p.list.append q.list from rfl, SetList.base_append]
    refine ((hp.rent g hk (fun i => ok (.inl i)) v S M).add
      (hq.rent g hk (fun i => ok (.inr i)) v S M)).congr fun t => ?_
    have e (P) : ((p.prod q).cell g k v t).rent (g.quote l v S t P) =
        (p.cell g k v t).rent (g.quote l v S t P) + (q.cell g k v t).rent (g.quote l v S t P) :=
      rent_pair (A := p.row g.n * q.row g.n) (B := p.row g.n) (C := q.row g.n)
        (f := Prod.fst) (g := Prod.snd) Function.bijective_id
        (hp.live g hk (g.quote l v S t P)) (hq.live g hk (g.quote l v S t P))
    simp only [e, RankCircuits.Mean.add, ← mul_add, sub_add_sub_comm]
    rfl

end Pad
end OAI.NumberTheory.BSD.C02.Rehearsal

/-!
## Dynamic songs

A show consists of a rail (matrix) and pad (chips).
Any pick (matrix test) gives a dynamic song.
-/

namespace OAI.NumberTheory.BSD.C02.Rehearsal

open Filter Topology Wisp Mill
open scoped RankCircuits NumberField Classical

structure Show (B : Bench) [Timbre] where
  rail : Rail B
  pad : Pad B
  good : pad.Good

namespace Show

variable {B : Bench} [Timbre] (s : Show B)

abbrev row := s.rail.testRow s.pad.row

def fee := s.rail.fee + s.pad.fee

def unit (v : B.V) (t : Time) : Signal (B.K v) (s.row t) :=
  (s.rail.unit v t).pull Prod.fst * (s.pad.unit v t).pull Prod.snd

variable (w : Stop)

/-- The signal at k,d. -/
def part (b J k d : ℝ) (v : B.V) (t : Time) : Signal (B.K v) (s.row t) :=
  (s.rail.part w b J d v t).pull Prod.fst * (s.pad.part J k d v t).pull Prod.snd

lemma slide (b : ℝ) {J k : ℝ} (hJ : 0 < J) (hk : 0 < k)
    {v t l} (P : HeckeWeil.T.Price Arena2 (B.tariff v l t)) :
    Slide P (fun d => s.part w b J k d v t) :=
  Slide.pair (A := s.row t) (B := s.rail.I t) (C := s.pad.row _)
    (f := Prod.fst) (g := Prod.snd) Function.bijective_id
    (s.rail.slide _ b P hJ) (s.good.slide hJ hk P)

variable {D : Slot} (p : Pick (s.row * fun _ => D))

def song : Song B D where
  tone J k d _ v t := Tone.struck (s.part w p.size J k d v t) (p.test v t)
  size := p.size
  motion hJ hk _ _ _ P := p.motion (s.slide w p.size hJ hk P)
  bill J := s.rail.bill w p.size J + (1 + 1 / J) * s.pad.fee

lemma tends_bill : Tendsto (s.song none p).bill atTop (𝓝 s.fee) := by
  have t : Tendsto (fun J : ℝ => 1 + 1 / J) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (a := (1:ℝ)) (tendsto_const_nhds.div_atTop (a := (1:ℝ))
      (tendsto_id (x := atTop)))
  have u := (s.rail.tends_bill p.size).add (t.mul_const s.pad.fee)
  rw [one_mul] at u
  exact u

def side : Pick (s.rail.testRow (fun n => s.pad.row n * D)) :=
  p.reix (fun _ => .prodAssoc ..)

variable (g : Stage B) (c : Table B (s.pad.row g.n × D))

@[implicit_reducible]
def amp : Amp g s.pad.list D where
  X := s.pad.row g.n
  cfg := Config.pull Prod.fst (s.pad.cfg g) + c
  sym i j := s.pad.sym g i j ∘ Prod.fst
  signal k _ v t :=
    (s.pad.cell g k v t).pull Prod.fst *
    (s.rail.part w p.size g.J 1 v ⟨g.n,t⟩).pluck ((s.side p).test v ⟨g.n,t⟩)
  bg t := s.rail.ticket w p.size g.J 1 ⟨g.n,t⟩ + s.pad.bg g t

lemma side_test (v : B.V) (t) : (s.side p).test v t = (p.test v t).reix (.prodAssoc ..) := rfl

lemma close (k l v t) :
    ((s.amp w p g c).signal k l v t).close = ((s.song w p).tone g.J k 1 l v ⟨g.n,t⟩).line := by
  simp only [amp, song, Tone.struck, part, side_test]
  exact (pluck_pair (A := s.rail.I _) (B := s.pad.row _) (S := D) _ _ _).symm

lemma rent (k l v t) (hk : 0 < k) (P : HeckeWeil.T.Price Arena2 (B.tariff v l ⟨g.n,t⟩)) :
    ((s.song w p).tone g.J k 1 l v ⟨g.n,t⟩).rent P =
      s.rail.ticket w p.size g.J 1 ⟨g.n,t⟩ + (s.pad.cell g k v t).rent P := by
  apply real_eq
  simp only [song, Tone.struck, part]
  rw [cap_pair (A := s.row _) (B := s.rail.I _) (C := s.pad.row _)
      (f := Prod.fst) (g := Prod.snd) Function.bijective_id, cost_mul,
    s.rail.cost w p.size P g.pos one_pos, WithBot.coe_add, rent_coe (s.good.live g hk P)]

lemma tokens [RunFacts] (k l v) :
    (s.amp w p g c).tokens k l v =
      Bell.pull _ Prod.fst (s.pad.tokens g k l v) := by
  simp only [Amp.tokens, Pad.tokens, map_prod, Stage.pull_token, amp]

variable [RunFacts] [Chime.API] {δ : ℝ}

lemma works (hc : s.rail.Realizes (s.side p) w g c δ) :
    (s.amp w p g c).Works (s.song w p) δ where
  final := ((Config.final_pull _).mpr (s.good.final g)).add hc.final
  fits i j := Pad.fit_pull (s.good.fits g i j) Prod.fst
  sep u v h h' h'' :=
    Prod.ext (s.good.sep _ _ _ ((Config.same_pull _).mp (Config.same_add.mp h).1) h') h''
  charge σ := by
    simp only [amp, song, map_add, Config.charge_pull, s.good.charge, zero_add,
      Pad.fee, add_sub_cancel_right]
    exact hc.charge σ
  exposes k l hk ok v := by
    refine ⟨s.close w p g c k l v, ?_, fun S M => ?_⟩
    · simp only [tokens]
      dsimp only [amp]
      simp only [Stage.raise_mul, Stage.raise_pull, s.good.bell g hk ok, map_mul, map_add,
        enc_add, ← Config.pull_scale, enc_pull, ← hc.bell]
      exact mul_right_comm ..
    · refine (s.good.rent g hk ok v S M).congr fun t => ?_
      simp only [s.rent w p g k l v t hk, amp, RankCircuits.Mean.add, RankCircuits.Mean.const,
        add_sub_add_left_eq_sub]

theorem dynamic : (s.song w p).Dynamic :=
  ⟨s.pad.list, fun _ hJ _ hδ =>
    (s.rail.eventually_realizes (s.side p) w hJ hδ).mono fun _ h R =>
      let ⟨c,hc⟩ := h R
      ⟨_, s.works w p _ c hc⟩⟩

end Show
end OAI.NumberTheory.BSD.C02.Rehearsal
