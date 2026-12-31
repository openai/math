module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SimultaneousObservation.Statement
import OAI.MathematicalPhysics.NavierStokes.StableCascade.SimultaneousObservation.Sampler.Finite
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.Analysis.AsymptoticField.NI
import OAI.Analysis.AsymptoticField.Entropy.Basic

/-!
# Simultaneous observation (Paper IV §CA.3–4)

* `scan`: internal near-right-inverse for each tuner, on the required
  interval.
* `Schedule`: menus of triples of increment targets; every entry gives
  a null. The raw representative used for `-base` is dyadic relative
  to the width, so scalar calibration goes through.
* `flatten`: sample one menu index per row. Any small variation of
  the challenged reading implies dot-base equals slope times base up
  to small and sparse errors.
* This is just what is needed to spring the simultaneous sign test
  (`matrix_sign`).
-/

open OAI.Analysis.AsymptoticField.Entropy
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.SimultaneousObservation

open Analysis.AsymptoticField
open scoped FastCol

namespace Params

variable [Scale] (C : Params)

open Sampler

/-! ## Simultaneous sign lemma -/

theorem rank_of_lowApprox {x : ∀ i, C.Rect i} {M : C.Mat} (hx : Represents x M)
    (h : Ev i, LowApprox (x i) (scalePower (0.005 * C.q) i) (scalePower (-10 * C.p) i)) :
    ∃ P, C.LowRank P ∧ ‖M - P‖ ≤ Real.exp (-10 * C.p) := by
  unfold LowApprox at h
  nonstandard at h
  obtain ⟨k, A, B, hk, he⟩ := h
  let y (i : ℕ) : C.Rect i := fun r j => ∑ l, A i r l * B i j l
  have hg : x - y ≼ scalePower (-10 * C.p) := Growth.of_le_scalePower he
  have hy : PolyGrowth y :=
    sub_sub_cancel x y ▸ hx.poly.sub hg.polyGrowth
  have hr := DCol.represents_lift hy
  refine ⟨_, ⟨k, A, B, ?_, hr⟩, (hx.sub hr).norm_le_exp_iff.mpr hg⟩

  have hlog := (Growth.refl (scalePower (0.005 * C.q))).mul (Growth.const (Real.log 2)⁻¹)
  rw [mul_one] at hlog
  have hb := growth_iff_le_scalePower.mp hlog (0.009 * C.q) (by linarith only [C.q_pos])
  internal i
  rw [div_eq_mul_inv] at hk
  exact hk.trans ((le_abs_self _).trans hb)

/-- One sign vector simultaneously handles a low-entropy family of (matrix,
offset) pairs. If it produces a sufficiently small observation then that
matrix must be close to low rank. -/
theorem matrix_sign {S : Set (C.Mat × C.Y)} (h : LowBits (0.002 * C.q) S) :
    ∃ s : C.Sign, ∀ M g, (M, g) ∈ S → ‖C.matSign M s - g‖ ≤ Real.exp (-15 * C.p) →
      ∃ P, C.LowRank P ∧ ‖M - P‖ ≤ Real.exp (-10 * C.p) := by
  obtain ⟨pool, hp, hcover⟩ := h
  have hex : Ev i, ∃ a : C.ColIx i → Bool, ∀ x ∈ pool i,
      ‖applySign x.1 a - x.2‖ ≤ scalePower (-10 * C.p) i →
        LowApprox x.1 (scalePower (0.005 * C.q) i) (scalePower (-10 * C.p) i) := by
    have hc := hp.card_lt (e := 0.005 * C.q) (by linarith only [C.q_pos])
    internal i
    exact matrix Prod.fst Prod.snd (scalePower_pos _ i).le hc
  obtain ⟨a, ha⟩ := holds_exists_dep.mp hex
  refine ⟨Ultra.mk a, fun M g hm he => ?_⟩
  obtain ⟨x, hx, hr⟩ := hcover _ hm
  have he' := ((C.represents_matSign hr.fst (Ultra.represents_mk a)).sub hr.snd).eventually_lt
    (r := -10 * C.p) (he.trans_lt (Real.exp_lt_exp.mpr (by linarith only [C.p_pos])))
  apply C.rank_of_lowApprox hr.fst
  internal i
  exact ha _ hx he'.le

/-! ## Sparse exceptions

Addresses in a short list, a real value at each, and a default value. Decoding this
low-entropy information into a whole column allows adding sparse
errors to the offset in the sign lemma.
-/

namespace Exceptions

abbrev length (i : ℕ) := ⌊scalePower (0.002 * C.q) i⌋₊
abbrev Index (i : ℕ) := Fin (length C i)
abbrev Addresses := Ultra (fun i => Index C i → C.Row i)
abbrev Values := ArrR (fun i => Option (Index C i))

def lookup {i : ℕ} (a : Index C i → C.Row i) (r : C.Row i) : Option (Index C i) :=
  if h : ∃ j, a j = r then some h.choose else none

def decode (x : Addresses C × Values C) : C.Y :=
  cpull (fun i => lookup C (reprSeq x.1 i)) x.2

theorem represents_decode {a : Addresses C} {v : Values C} {a₀ v₀}
    (ha : Represents a₀ a) (hv : Represents v₀ v) :
    Represents (fun i r => v₀ i (lookup C (a₀ i) r)) (decode C (a, v)) := by
  refine (hv.cpull _).congr ?_
  have h := Ultra.ev_eq ha (represents_reprSeq a)
  internal i
  rw [h]

/-- A low-entropy family containing all sparse offsets. -/
def family : Set C.Y := Set.range (decode C)

theorem bits : LowBits (0.002 * C.q) (family C) := by
  have hd : 0 ≤ 0.002 * C.q := by have := C.q_pos; positivity
  have hl : (fun i => (length C i : ℝ)) ≼ scalePower (0.002 * C.q) :=
    Growth.of_le_scalePower (holds_of_all fun _ =>
      (Real.norm_of_nonneg (Nat.cast_nonneg _)).trans_le (Nat.floor_le (scalePower_pos _ _).le))
  have ha : LowBits (0.002 * C.q) (Set.univ : Set (Addresses C)) := by
    refine ⟨fun _ => Finset.univ, FewBits.of_words hd hl C.rows_pg ?_ ?_,
      fun a _ => ⟨_, holds_of_all (fun _ => Finset.mem_univ _), represents_reprSeq a⟩⟩
    · exact holds_of_all fun i => Nat.one_le_cast.mpr (NeZero.pos (C.rows i))
    · internal i
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  have hv : LowBits (0.002 * C.q) (Set.univ : Set (Values C)) := by
    apply LowBits.of_finrank hd
    simp only [Module.finrank_pi, Fintype.card_option, Fintype.card_fin, Nat.cast_add,
      Nat.cast_one]
    exact hl.add (Growth.mono_scalePower (scalePower_zero.symm ▸ Growth.const _) hd)
  apply LowBits.range
  · rw [← Set.univ_prod_univ]
    exact ha.prod hv
  · exact ⟨fun _ x r => x.2 (lookup C x.1 r), fun _ _ _ h => represents_decode C h.fst h.snd⟩

/-- Trim sparse exceptional rows. -/
theorem trim {y₀ : ∀ i, C.Vec i} {y : C.Y} (hy : Represents y₀ y)
    {e : ℝ} {ε : RepresentativeSequence ℝ} (hε : ε ≼ scalePower e)
    (h : Ev i, ∃ bad : Finset (C.Row i), (bad.card : ℝ) ≤ scalePower (0.002 * C.q) i ∧
      ∀ r ∉ bad, |y₀ i r| ≤ ε i) :
    ∃ g ∈ family C, ‖y - g‖ ≤ Real.exp e := by
  have ha : Ev i, ∃ a : Index C i → C.Row i, ∀ r ∉ Set.range a, |y₀ i r| ≤ ε i := by
    internal i
    obtain ⟨bad, hb, h⟩ := h
    let f := bad.equivFin.toEmbedding.trans (Fin.castLEEmb (Nat.le_floor hb))
    refine ⟨Function.extend f Subtype.val (fun _ => 0), fun r hr => h r (fun hx => ?_)⟩
    exact hr ⟨f ⟨r, hx⟩, f.injective.extend_apply _ _ _⟩
  obtain ⟨a, ha⟩ := holds_exists_dep.mp ha
  let v (i : ℕ) (j : Option (Index C i)) := j.elim 0 (fun l => y₀ i (a i l))
  have hp : PolyGrowth v :=
    hy.poly.mono (holds_of_all fun i =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun
        | none => (norm_zero (E := ℝ)).trans_le (norm_nonneg _)
        | some l => norm_le_pi_norm (y₀ i) (a i l))
  have hd := represents_decode C (Ultra.represents_mk a) (DCol.represents_lift hp)
  refine ⟨_, ⟨_, rfl⟩, (hy.sub hd).norm_le_exp_iff.mpr (hε.mono ?_)⟩
  internal i
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun r => ?_
  change ‖y₀ i r - v i (lookup C (a i) r)‖ ≤ _
  unfold lookup
  split
  next hr =>
    change ‖y₀ i r - y₀ i (a i hr.choose)‖ ≤ _
    rw [hr.choose_spec, sub_self, norm_zero]
    exact norm_nonneg _
  next hr =>
    change ‖y₀ i r - 0‖ ≤ _
    rw [sub_zero]
    exact (ha r hr).trans (le_abs_self _)

end Exceptions

/-! ## Calibration -/

lemma represents_three {v : Fin 3 → C.Y} {x : Fin 3 → ∀ i, C.Vec i}
    (h : ∀ k, Represents (x k) (v k)) :
    Represents (fun i r => ∑ k, x k i r) (∑ k, v k) := by
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

/-! ### Requesting increments on each tuner -/

namespace Trial

variable {C} {Z : Type} {Z₀ : ℕ → Type}
variable (t : C.Trial Z)

def delta (i : ℕ) (r : C.Row i) (k : Fin 3) (v : C.Bit i → ℝ) (j : C.Bit i) : ℝ :=
  v j - v (reprSeq t.reset i r k)

lemma represents_adjust {v : C.Table} {c : C.Picks} {v₀ c₀}
    (hv : Represents v₀ v) (hc : Represents c₀ c) (k : Fin 3) :
    Represents (fun i r => t.delta i r k (v₀ i r) (c₀ i r k))
      (C.adjust v t.reset c k) :=
  (C.represents_select hv hc k).sub (C.represents_select hv (represents_reprSeq _) k)

def incr (i : ℕ) (r : C.Row i) (k : Fin 3) : C.Bit i → ℝ :=
  t.delta i r k (reprSeq (t.table k) i r)

def b (i : ℕ) : C.Vec i := fun r => t.incr i r 0 (reprSeq t.anchor i r 0)

lemma represents_b : Represents t.b t.width :=
  t.represents_adjust (represents_reprSeq _) (represents_reprSeq _) 0

/-- A fixed selection by target increment (honors reset and anchor). -/
def scan (i : ℕ) (r : C.Row i) (k : Fin 3) (x : ℝ) : C.Bit i :=
  if x = 0 then reprSeq t.reset i r k
  else if k = 0 ∧ x = t.b i r then reprSeq t.anchor i r k
  else (Finite.exists_min (fun j => |x - t.incr i r k j|)).choose

lemma scan_le (i : ℕ) (r : C.Row i) (k : Fin 3) (x : ℝ) (j : C.Bit i) :
    |x - t.incr i r k (t.scan i r k x)| ≤ |x - t.incr i r k j| := by
  unfold scan
  split
  · subst x
    rw [incr, delta, sub_self, sub_self, abs_zero]
    exact abs_nonneg _
  split
  next h =>
    obtain ⟨rfl, rfl⟩ := h
    rw [b, sub_self, abs_zero]
    exact abs_nonneg _
  exact (Finite.exists_min (fun p => |x - t.incr i r k p|)).choose_spec j

variable {t} [Model Z Z₀] {W : Set Z}

/-- Scan accepts the desired increment in Col. Even if the raw picks
jump discontinuously as targets vary. -/
lemma scan_accept (h : t.Regular W)
    {x : ∀ i, C.Vec i} (hx : Ev i, ∀ r, |x i r| ≤ 2 * t.b i r)
    (k : Fin 3) (c : ∀ i, C.Row i → Fin 3 → C.Bit i)
    (hc : ∀ i r, c i r k = t.scan i r k (x i r)) :
    Represents x (C.adjust (t.table k) t.reset (Ultra.mk c) k) := by
  refine ColArray.represents_iff.mpr fun r => ?_
  have hr := Ultra.represents_mk r
  have hb := (Represents.natCast 2).mul (t.represents_b.cget hr)
  have hp : PolyGrowth fun i => x i (r i) := by
    refine hb.poly.mono ?_
    internal i
    exact (hx (r i)).trans (le_abs_self _)
  have hu := DCol.represents_lift hp
  -- Compare to a setting that hits the target, up to rapid error.
  obtain ⟨bit, heq⟩ := h.span _ k _ (hu.abs.le hb (hx.mono fun i hi => hi (r i)))
  have hf := represents_reprSeq (t.table k)
  have hc' := (t.represents_adjust hf (Ultra.represents_mk c) k).cget hr
  have hj := (hf.cget hr).cget (represents_reprSeq bit)
  have hz := (C.represents_select hf (represents_reprSeq t.reset) k).cget hr
  have le := (hu.sub hc').abs.le (hu.sub (hj.sub hz)).abs
    (holds_of_all fun i => by rw [hc]; exact t.scan_le ..)
  rw [heq, sub_self, abs_zero, abs_nonpos_iff, sub_eq_zero] at le
  rwa [← le]

end Trial

/-! ### Scalar calibration schedules -/

def depth (i : ℕ) := ⌈scalePower (0.0001 * C.q) i⌉₊

lemma tail : Rapid (fun i => (2 : ℝ)⁻¹ ^ C.depth i) :=
  rapid_geom (by norm_num) (mul_pos (by norm_num) C.q_pos) (holds_of_all fun _ => Nat.le_ceil _)

abbrev Tag (i : ℕ) := Slot (C.depth i)

namespace Trial
variable {C} {Z : Type} {Z₀ : ℕ → Type}
variable (t : C.Trial Z)

structure Schedule where
  u : ∀ i, C.Vec i
  target : ∀ i, C.Row i → C.Tag i → Fin 3 → ℝ
  rep : Represents u (-t.base)
  good : Ev i, ∀ r, 0 < t.b i r ∧ Calibrates (u i r) (t.b i r) (target i r)

variable {t}

lemma schedule [Model Z Z₀] {W : Set Z} (h : t.Regular W) :
    Nonempty (Schedule t) := by
  let a := reprSeq (-t.base)
  have ha : Represents a (-t.base) := represents_reprSeq _
  have hm : Ev i, ∀ r, 0 < a i r ∧ a i r < t.b i r := by
    rw [holds_all_dep]
    intro r
    have hr := Ultra.represents_mk r
    have hx := ha.cget hr
    rw [cget_neg] at hx
    obtain ⟨hl, hu⟩ := h.margin (Ultra.mk r)
    exact (Represents.zero.lt hx hl).and (hx.lt (t.represents_b.cget hr) hu)
  have hex : Ev i, ∃ (u : C.Vec i) (v : C.Row i → C.Tag i → Fin 3 → ℝ),
      (∀ r, |u r - a i r| ≤ t.b i r * (2 : ℝ)⁻¹ ^ C.depth i) ∧
      ∀ r, 0 < t.b i r ∧ Calibrates (u r) (t.b i r) (v r) := by
    internal i
    choose u v hu hv using fun r =>
      calibrate (C.depth i) ⟨(hm r).1.le, (hm r).2.le⟩
    exact ⟨u, v, hu, fun r => ⟨(hm r).1.trans (hm r).2, hv r⟩⟩
  simp only [holds_exists_dep, holds_and] at hex
  obtain ⟨u, v, hu, hv⟩ := hex
  refine ⟨⟨u, v, ha.congr_rapid (t.represents_b.poly.mul_bound_rapid C.tail ?_), hv⟩⟩
  internal i
  refine (pi_norm_le_iff_of_nonempty _).mpr fun r => (hu r).trans ?_
  exact mul_le_mul ((le_abs_self _).trans (norm_le_pi_norm (t.b i) r))
    (le_abs_self _) (by positivity) (norm_nonneg _)

namespace Schedule
variable (m : t.Schedule)

def pick (i : ℕ) (r : C.Row i) (j : C.Tag i) (k : Fin 3) : C.Bit i :=
  t.scan i r k (m.target i r j k)

def picks (c : ∀ i, C.Row i → C.Tag i) : C.Picks :=
  Ultra.mk (fun i r => m.pick i r (c i r))

lemma null [Model Z Z₀] {W : Set Z} (h : t.Regular W)
    (c : ∀ i, C.Row i → C.Tag i) :
    t.read (m.picks c) = 0 := by
  rw [read, add_comm, add_eq_zero_iff_eq_neg]
  have hg := m.good
  have hp (k : Fin 3) : Represents (fun i r => m.target i r (c i r) k)
      (C.adjust (t.table k) t.reset (m.picks c) k) :=
    scan_accept h (hg.mono fun _ hi r => (hi r).2.reach _ _) _ _ (fun _ _ => rfl)
  refine ((C.represents_three hp).congr ?_).eq m.rep
  exact hg.mono fun _ hi => funext fun r => (hi r).2.sum _

end Schedule
end Trial

/-! ### Menu sampling and flattening -/

lemma tags : Ev i,
    scalePower (0.0018 * C.q) i * Fintype.card (C.Tag i) ≤ scalePower (0.002 * C.q) i := by
  have h := holds_le_scalePower (mul_pos (by norm_num : (0 : ℝ) < 0.0001) C.q_pos) 8
  internal i
  rw [show 0.002 * C.q = 0.0018 * C.q + (0.0001 * C.q + 0.0001 * C.q) by ring,
    scalePower_add_apply, scalePower_add_apply]
  refine mul_le_mul_of_nonneg_left ?_ (scalePower_pos _ _).le
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, depth]
  push_cast
  nlinarith only [h, Nat.ceil_lt_add_one (scalePower_pos (0.0001 * C.q) i).le]

lemma sample {X : ℕ → Type} {pool : ∀ i, Finset (X i)} (hp : FewBits C.d pool)
    (p : ∀ i, X i → C.Row i → C.Tag i → Prop) :
    Ev i, ∃ c : C.Row i → C.Tag i, ∀ x ∈ pool i, (∀ r, p i x r (c r)) →
      ∃ bad : Finset (C.Row i), (bad.card : ℝ) ≤ scalePower (0.002 * C.q) i ∧
        ∀ r ∉ bad, ∀ j, p i x r j := by
  have h := hp.card_lt (e := 0.0018 * C.q) (by unfold d; linarith only [C.q_pos])
  have hc := C.tags
  internal i
  obtain ⟨c, h⟩ := menu h (p i)
  refine ⟨c, fun x hx he => ?_⟩
  obtain ⟨bad, hb, he⟩ := h x hx he
  exact ⟨bad, hb.trans hc, he⟩

def price : ℝ := -C.t - 19 * C.p

lemma to_rows {x : ∀ i, C.Vec i} {y : C.Y} (hx : Represents x y)
    (hy : ‖y‖ < Real.exp C.price) :
    Ev i, ∀ r, |x i r| ≤ scalePower C.price i :=
  (hx.eventually_lt hy).mono fun i h r => (norm_le_pi_norm (x i) r).trans h.le

namespace Trial
variable {C} {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] {W : Set Z}
variable {t : C.Trial Z}

/-- Extract a nominal null and flatten the otherwise uncontrolled
variations up to sparse error. -/
theorem flatten (h : t.Regular W) (bits : LowBits C.d W) :
    ∃ picks, t.read picks = 0 ∧
      ∀ w ∈ W, ‖t.dotRead picks w‖ ≤ C.threshold →
      ∃ g ∈ Exceptions.family C,
        ‖t.dotBase w - chad (t.slope w) t.base - g‖ ≤ Real.exp C.price := by
  obtain ⟨m⟩ := schedule h
  obtain ⟨d, hd⟩ := h.niBase
  obtain ⟨f, hf⟩ := h.niTable
  obtain ⟨pool, hp, hpool⟩ := bits
  let output i (x : Z₀ i) r j := d i x r + ∑ k, t.delta i r k (f i x k r) (m.pick i r j k)
  obtain ⟨c, hc⟩ := holds_exists_dep.mp (C.sample hp
    (fun i x r j => |output i x r j| ≤ scalePower C.price i))
  refine ⟨_, m.null h c, fun w hw he => ?_⟩
  obtain ⟨x, hx, hr⟩ := hpool _ hw
  specialize hd hw hr
  specialize hf hw hr

  -- Small adjusted variation: our menu sample passes on this raw test.
  have ev : Ev i, ∀ r, |output i (x i) r (c i r)| ≤ scalePower C.price i := by
    apply C.to_rows (y := t.dotRead (m.picks c) w)
    · exact hd.add (C.represents_three
        (fun k => t.represents_adjust (hf k) (Ultra.represents_mk _) k))
    · refine he.trans_lt (Real.exp_lt_exp.mpr ?_)
      rw [price]
      linarith only [C.p_pos]

  let α := reprSeq (t.slope w)
  have hα : Represents α (t.slope w) := represents_reprSeq _
  have anchor : Ev i, ∀ r,
      |t.delta i r 0 (f i (x i) 0 r) (reprSeq t.anchor i r 0) -
        α i r * t.b i r| ≤ scalePower C.price i := by
    apply C.to_rows ((t.represents_adjust (hf 0)
      (represents_reprSeq t.anchor) 0).sub (hα.chad t.represents_b))
    rw [h.dotAnchor w hw, sub_self, norm_zero]
    exact Real.exp_pos _

  -- Aim for approximate equality off a short list; use the dyadic representative.
  have tol : (fun i => 6 * scalePower C.price i) ≼ scalePower C.price := by
    simpa only [one_mul] using! (Growth.const 6).mul (Growth.refl (scalePower C.price))
  rw [sub_eq_add_neg (t.dotBase w), ← map_neg]
  apply Exceptions.trim C (hd.add (hα.chad m.rep)) tol

  -- Outside the exceptions, all menu entries pass. Apply scalar calibration.
  have hg := m.good
  internal i
  obtain ⟨bad, hb, ht⟩ := hc _ hx ev
  refine ⟨bad, hb, fun r hr => ?_⟩
  obtain ⟨hb, hg⟩ := hg r
  refine hg.recover (fun k y => t.delta i r k (f i (x i) k r) (t.scan i r k y)) (d i (x i) r)
    (α i r) _ ?_ ?_ (ht r hr)
  · intro k
    rw [scan, ite_eq_left rfl, delta, sub_self]
  · rw [scan, ite_eq_right hb.ne', ite_eq_left ⟨rfl, rfl⟩]
    exact anchor r

end Trial

/-! ## The sign test on reference data -/

def offset (mean dotMean α g g' sparse : C.Y) : C.Y :=
  C.gain⁻¹ • (sparse -
    ((g' + C.gain • dotMean) - chad α (g + C.gain • mean)))

variable {C} {Z : Type} {Z₀ : ℕ → Type}

namespace Ref

def test (r : C.Ref Z) (x : Z × C.Y × C.Y × C.Y × C.Y) : C.Mat × C.Y :=
  let α := x.2.1
  (r.dotK x.1 - chad α r.K,
    C.offset r.mean (r.dotMean x.1) α x.2.2.1 x.2.2.2.1 x.2.2.2.2)

lemma bits [Model Z Z₀] {S : Set Z} {D : Set C.Y} {r : C.Ref Z}
    (h : r.Regular S) (hs : LowBits C.d S) (hd : LowBits C.d D) :
    LowBits (0.002 * C.q)
      (r.test '' (S ×ˢ D ×ˢ D ×ˢ D ×ˢ Exceptions.family C)) := by
  have le : C.d ≤ 0.002 * C.q := by unfold d; linarith only [C.q_pos]
  replace hd := hd.mono le
  apply ((hs.mono le).prod (hd.prod (hd.prod (hd.prod (Exceptions.bits C))))).image

  have hi := NearlyInternalOn.id (S := S ×ˢ D ×ˢ D ×ˢ D ×ˢ Exceptions.family C)
  have ha := hi.snd.fst
  have hK := h.niK.comp hi.fst (fun _ hx => hx.1)
  have hm := h.niMean.comp hi.fst (fun _ hx => hx.1)
  have hαK := ni_chad.after (ha.prod (.const r.K))
  have hp := hi.snd.snd.fst.add (.const (C.gain • r.mean))
  have hp' := hi.snd.snd.snd.fst.add ((NearlyInternalOn.const C.gain).smul hm)
  have hαp := ni_chad.after (ha.prod hp)
  have hsparse := hi.snd.snd.snd.snd
  exact (hK.sub hαK).prod ((NearlyInternalOn.const C.gain⁻¹).smul (hsparse.sub (hp'.sub hαp)))

end Ref

variable (C)

lemma scale {x : C.Y} (hx : ‖C.gain • x‖ ≤ Real.exp C.price) :
    ‖x‖ ≤ Real.exp (-15 * C.p) := by
  rw [norm_smul] at hx
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-C.t - 3 * C.p))
  refine le_trans (mul_le_mul_of_nonneg_right C.gain_lower (norm_nonneg _)) (hx.trans ?_)
  rw [price, ← Real.exp_add, Real.exp_le_exp]
  linarith only [C.p_pos]

/-- `y,y'` will be the two signed columns. Compare value and
variation, using the slope from flattening to eliminate the base. -/
lemma eliminate {y y' mean dotMean α g g' sparse b b' : C.Y}
    (hα : ‖α‖ ≤ Real.exp (1.01 * C.p))
    (hb : ‖b - (g + C.gain • (y + mean))‖ ≤ Real.exp (-C.t - 80 * C.p))
    (hb' : ‖b' - (g' + C.gain • (y' + dotMean))‖ ≤ Real.exp (-C.t - 80 * C.p))
    (hs : ‖b' - chad α b - sparse‖ ≤ Real.exp C.price) :
    ‖y' - chad α y - C.offset mean dotMean α g g' sparse‖ ≤ Real.exp (-15 * C.p) := by
  have h0 : C.gain ≠ 0 :=
    norm_pos_iff.mp ((Real.exp_pos _).trans_le C.gain_lower)
  apply C.scale
  have eqn : C.gain • (y' - chad α y - C.offset mean dotMean α g g' sparse) =
      (b' - chad α b - sparse) -
      ((b' - (g' + C.gain • (y' + dotMean))) - chad α (b - (g + C.gain • (y + mean)))) := by
    rw [offset, smul_sub, smul_inv_smul₀ h0]
    simp only [map_sub, map_add, map_smul, smul_add, smul_sub]
    abel
  rw [eqn]
  refine um_sub hs (um_sub (hb'.trans ?_) ?_)
  · rw [price, Real.exp_le_exp]
    linarith only [C.p_pos]
  · refine (chad_desc.bound _ _).trans
      ((mul_le_mul hα hb (norm_nonneg _) (Real.exp_pos _).le).trans ?_)
    rw [price, ← Real.exp_add, Real.exp_le_exp]
    linarith only [C.p_pos]

end Params

/-- Choose one sign to cover all regular challenged experiments; then
**after** seeing that experiment choose adjustments. These give a nominal
null. Smallness of the resulting observed variation implies the low-rank
conclusion on the corresponding reference test. As in §GC.e3 this
conclusion can now be used through a deterministic certificate.

The sets `S` and `W` need only contain *solved* trace data! In particular
`W` may depend on the sign and challenged plant (but not the tuner choices).
Local hypotheses (`Regular`, `Compared`) can be verified on bigger sets. -/
public theorem observe [Scale] {C : Params} {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
    {r : C.Ref Z} {S : Set Z} (reg : r.Regular S) (hs : LowBits C.d S)
    {D : Set C.Y} (hd : LowBits C.d D) :
    ∃ s : C.Sign, r.Wins S D s := by
  obtain ⟨s, hsign⟩ := C.matrix_sign (Params.Ref.bits reg hs hd)
  refine ⟨s, fun t W ht hW => ?_⟩

  obtain ⟨c, hnull, h⟩ := Params.Trial.flatten ht hW
  refine ⟨c, hnull, fun z hz w hw hc he => ?_⟩
  obtain ⟨sparse, hsp, he⟩ := h w hw he
  obtain ⟨g, hg, hb⟩ := hc.base
  obtain ⟨g', hg', hb'⟩ := hc.dotBase
  let α := t.slope w
  let offset := C.offset r.mean (r.dotMean z) α g g' sparse
  have test : ‖C.matSign (r.dotK z - chad α r.K) s - offset‖ ≤ Real.exp (-15 * C.p) := by
    rw [C.matSign_sub, C.matSign_chad]
    exact C.eliminate hc.slope_le hb hb' he
  obtain ⟨M, hM, hm⟩ := hsign _ _
    ⟨(z, α, g, g', sparse), ⟨hz, hc.slope_mem, hg, hg', hsp⟩, rfl⟩ test
  exact ⟨α, M, hc.slope_le, hM, hm⟩

end StableCascade.SimultaneousObservation

end

end OAI.MathematicalPhysics.NavierStokes
