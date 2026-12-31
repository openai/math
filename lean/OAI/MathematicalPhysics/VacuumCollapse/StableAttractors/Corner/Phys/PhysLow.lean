module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Phys.Recording
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Scatter
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpaceSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcXSym

/-!
# First three columns: the physical-space scattering calculation

Here the metric coefficients used in `Quartic.Low` are obtained by remodulation,
then restricting to a spatial slice.

1. Conversion of the solved equations.
2. Phase contributions through column three.
3. Far estimates and scattering conclusions.

These are **ordinary** lemmas (except input `film`); applied in
Shift internally, since the far estimates in the quartic computation
don't need uniformity in the high-frequency limit.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Phys

set_option autoImplicit false

open scoped Price

open ER Veil Focus Focus.Rows Filter Topology Quartic
open scoped Accelerate
set_option synthInstance.maxSize 512

/-! ## Conversion of equations

First the reality condition through rotation.
-/

variable {z : Tick} {u : Sheet}

section
variable {S : Set Pt} {v r s : Sheet}

def StarOn (S : Set Pt) (z : Tick) (u v : Sheet) : Prop :=
  ∀ i : Tone, i.tick ≤ z → ∀ x ∈ S, coef i.opp v x = star (coef i u x)

namespace StarOn

theorem as_same : StarOn S z u v ↔ Same S z v (dagger u) :=
  ⟨fun a i hi x hx => a i.opp (by simpa) x hx, fun b i hi _ hx => b i.opp (by simpa) hx⟩

theorem mul (a : StarOn S z u v) (b : StarOn S z r s) :
    StarOn S z (u*r) (v*s) := by
  rw [as_same, map_mul]
  exact (as_same.mp a).mul (as_same.mp b)

theorem const {a : W} (ha : ∀ x ∈ S, a x = star (a x)) :
    TrueTo S z (C a) := by
  intro i hi x hx
  have : i.opp = 0 ↔ i = 0 :=
    ⟨fun h => congrArg Tone.opp h, by rintro rfl; rfl⟩
  simp only [coef_C, this]
  split
  · exact ha _ hx
  · simp

theorem real (a : Pt → ℝ) : TrueTo S z (Face.const a) :=
  const (by simp)

theorem one : TrueTo S z 1 := const (by simp)

theorem sub (a : TrueTo S z u) (b : TrueTo S z r) : TrueTo S z (u-r) := by
  intro i hi x hx
  simp only [coef_sub, Pi.sub_apply, a i hi x hx, b i hi x hx, star_sub]

theorem add (a : TrueTo S z u) (b : TrueTo S z r) : TrueTo S z (u+r) := by
  intro i hi x hx
  simp only [coef_add, Pi.add_apply, a i hi x hx, b i hi x hx, star_add]

theorem pow (a : TrueTo S z u) (m : ℕ) : TrueTo S z (u^m) := by
  induction m with
  | zero => rw [pow_zero]; exact one
  | succ m ih => rw [pow_succ]; exact mul ih a

theorem exp (a : TrueTo S z u) (n : ℕ) (k : ℤ) :
    StarOn S z (expCut u n k) (expCut u n (-k)) := by
  intro i hi x hx
  simp only [expCut, coef_sum, Finset.sum_apply, star_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [coef_smul, coef_smul, Pi.smul_apply, Pi.smul_apply, pow a j i hi x hx]
  simp

theorem rotate_ok (p : TrueTo S z u) (a : TrueTo S z r) :
    TrueTo S z (rotate u r) := by
  have hub : ∀ x ∈ S, coef 0 u x = star (coef 0 u x) := p 0 bot_le
  intro i hi x hx
  rw [coef_rotate, coef_rotate, Tone.n_opp, Tone.k_opp,
    ((exp (sub p (const hub)) _ _).mul a) i hi x hx, star_mul']
  congr 1
  have h : (starRingEnd ℂ) _ = _ := (hub x hx).symm
  simp [rotor, ← Complex.exp_conj, h]

end StarOn
end

def still (δ : Bool) : Tone := ⟨0, 0, δ⟩

structure Film (h : Hub) (z : Tick) (c : Coil) : Prop extends Recording h z c where
  slot (s : Strand) (i : Tone) : i.tick ≤ z → SlotLaw h c s i
  rest (δ : Bool) : δ ≤ z.δ →
    ∀ l, Vanishes h.cyl (c.sing .inner l) (still δ) ∧
    ∀ x ∈ h.dom, coef (still δ) (c.bulk l) x =
      if δ then 0 else (h.g (h.ax.lab x) l : ℂ)

variable {h : Hub}

theorem film {K : Scale} {c : ℋ Coil} (hh : h.Good) (p : Coil.Works h K c z) :
    Ev (Film h z c) := by
  have a : Ev (∀ s (i : Tone), i.tick ≤ z → SlotLaw h c s i) := by
    refine Ev.forall_finite.mpr fun s => gather fun i hi => ?_
    match s with
    | .bg l => exact (p.bg i hi).slot l
    | .front .outer l => exact (p.outer i hi).slot l
    | .front .inner l => exact (p.inner i hi).slot l
  have r : Ev (∀ δ, δ ≤ z.δ → ∀ l, _ ∧ _) :=
    Ev.forall_finite.mpr fun δ => Ev.imp_iff.mpr fun hd => Ev.forall_finite.mpr fun l =>
      let i := still δ
      have hi : i.tick ≤ z := ⟨Nat.zero_le _, Ev.const_iff.mp hd⟩
      ((p.inner i hi).base l rfl).and ((p.bg i hi).base (.bulk l) rfl)
  evt [record hh p, a, r] with s a r
  exact ⟨s, a, r⟩

def g (h : Hub) (t : ℝ) : Ten ℝ := h.g (h.ax.pos t)

variable {c : Coil} {i : Tone} {x : Pt} {t : ℝ}

namespace Film
open StarOn
variable (f : Film h z c)
include f

theorem realSlot (s : Strand) : TrueTo (s.zone h) z (c s) :=
  fun i hi => (f.slot s i hi).1

theorem truth (l : Front) : TrueTo h.cyl z (c (.front .inner l)) :=
  f.realSlot (.front .inner l)

theorem real_offset : TrueTo h.cyl z (c.offset h) :=
  mul (real _) (add
    (mul (real _) (f.truth (.chi .incoming)))
    (mul (sub one (real _)) (f.truth (.chi .outgoing))))

theorem real_physical (l : IdS) : TrueTo h.cyl z (c.physical h l) :=
  rotate_ok f.real_offset
    (add
      (add ((f.realSlot (.bg (.bulk l))).lift .inner) (f.truth (.sing l)))
      (mul (real _) (f.truth (.amp l))))

theorem start {δ : Bool} (hd : δ ≤ z.δ) (hx : x ∈ h.cyl) (l : IdS) :
    coef (still δ) (c.physical h l) x =
      if δ then 0 else (g h (x 0) l : ℂ) := by
  have hi : (still δ).tick ≤ z := ⟨Nat.zero_le _, hd⟩
  obtain ⟨a, b⟩ := f.rest δ hd l
  rw [f.mean hi rfl l hx, Coil.slow, coef_add, Pi.add_apply, inset_low _ (Nat.zero_le _),
    a x hx, add_zero, b (X.cons (x 0) 0) (anchor_mem (f := .inner) (x := x) hx), Axis.lab_zero]
  rfl

end Film

theorem temporal (hh : h.Good) (ht : t ∈ h.times) : Temporal (unpack (g h t)) :=
  (hh.ax_clock (Hub.clocks_of_times ht)).at_pos.temporal

theorem frame (hh : h.Good) (ht : t ∈ h.times) :
    h.toAxis (X.cons t 0) = Low.J (g h t) := by
  rw [Hub.toAxis, Axis.lab_zero]
  exact (hh.ax_clock (Hub.clocks_of_times ht)).jac_localize

theorem frame_time (hh : h.Good) (ht : t ∈ h.times) (k : Fin 4) :
    Low.J (g h t) 0 k = if k = 0 then 1 else 0 := by
  rw [← frame hh ht]
  exact hh.toAxis_clock (Hub.dom_axial ht) _

/-- Sheet agrees with spatial series at this time, through this tick. -/
def Sync (t : ℝ) (z : Tick) (u : Sheet) (v : Low.Tune) :=
  ∀ d i, i.tick ≤ z → coef i u (X.cons t d) = coef i v d

theorem Sync.mul {r : Sheet} {v s : Low.Tune} (a : Sync t z u v) (b : Sync t z r s) :
    Sync t z (u*r) (v*s) := by
  intro d
  change EqThrough z ((u*r).atPt (X.cons t d)) ((v*s).atPt d)
  rw [atPt_mul, atPt_mul]
  exact EqThrough.mul (a d) (b d)

def slicePoly (t : ℝ) (z : Tick) : PolyRel Unit Sheet Low.Tune where
  rel _ a b := Sync t z (a ()) b
  zero _ _ _ _ := rfl
  rat _ _ _ _ := by rw [coef_algebraMap, coef_algebraMap]; split <;> rfl
  add a b d i hi := congrArg₂ (· + ·) (a d i hi) (b d i hi)
  mul := Sync.mul

theorem jacSlice (hh : h.Good) (ht : t ∈ h.times) (hz : z.n ≤ 3)
    (j : Fin 3) (k : Fin 4) :
    Sync t z (Face.inner.B h j k) (C (fun _ => (Low.J (g h t) j.succ k : ℂ))) := by
  intro d i hi
  rw [Face.B, inset_low _ (hi.1.trans hz),
    Face.const, coef_C, coef_C, ← frame hh ht]
  split <;> rfl

theorem softD (hh : h.Good) (a : Soft h.cyl z u) (k : Fin 4) :
    Soft h.cyl z (naturalD h k u) :=
  (softSweep hh).derivative (u := fun _ => u) a k

namespace Sync

variable {v : Low.Tune}

theorem space (p : Sync t z u v) (ht : t ∈ h.times) (a : Soft h.cyl z u) (j : Fin 3) :
    Sync t z (Focus.sdiff j.succ u) (Rows.map (pd j) v) := by
  intro d i hi
  have eq : coef i u ∘ X.cons t = coef i v := funext fun x => p x i hi
  rw [coef_map, ← eq]
  exact (pd_slice j ((a i hi (X.cons t d) ht).diff le_top)).symm

theorem derivative (hh : h.Good) (ht : t ∈ h.times) (hz : z.n ≤ 3)
    (a : Soft h.cyl z u) (p : Sync t z u v) (k : Fin 4) :
    Sync t z (naturalD h k u) (Low.D (g h t) k v) := by
  intro d i hi
  rw [naturalD, Low.D, coef_add, coef_add, Pi.add_apply, Pi.add_apply]
  congr 1
  · rw [frame_time hh ht]
    split
    · rw [one_smul, coef_add, period_low _ (Nat.lt_succ_iff.mpr (hi.1.trans hz)), zero_add]
      exact congrArg (_ * ·) (p d i hi)
    · simp
  rw [coef_sum, coef_sum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(jacSlice hh ht hz j k).mul (p.space ht a j) d i hi,
    coef_C_mul, coef_smul]
  exact (Complex.real_smul ..).symm

end Sync

def filmShot (h : Hub) (c : Coil) (t : ℝ) : Ten Low.Tune :=
  fun l => ⟨fun i => coef i (c.physical h l) ∘ X.cons t⟩

namespace Film
variable (f : Film h z c)
include f

theorem drive (ht : t ∈ h.times) (hz : z.n ≤ 3) (l : IdS) :
    Sync t z (c.physicalWave h l) ((Low.inp (g h t) (filmShot h c t)).num l) := by
  have port (j) : Sync t z (c.physicalPorts j) 0 := by
    intro d i hi
    rw [ports_low c (Nat.lt_succ_iff.mpr (hi.1.trans hz))]
    rfl
  let P := Low.inp (g h t) (filmShot h c t)
  have eq : driven P 0 = P.num := by simp [driven]
  change Sync t z _ (P.num l)
  rw [← eq]
  refine driven.polyrel (slicePoly t z) (fun _ => input h (c.physical h) c.physicalPorts) P ?_
    (fun _ j => c.physicalPorts (.drive j)) _ (fun j => port _) l
  have sync (j) : Sync t z (c.physical h j) (filmShot h c t j) := fun _ _ _ => rfl
  have first (j) := (sync j).derivative f.good ht hz (f.smooth j)
  intro b
  cases b with
  | g _ => exact sync _
  | p _ _ => exact first _ _
  | q _ _ _ =>
    exact (first _ _).derivative f.good ht hz (softD f.good (f.smooth _) _) _
  | data _ => exact port _

theorem solves (ht : t ∈ h.times) (hz : z.n ≤ 3) :
    Low.Solved (g h t) (filmShot h c t) z.n z.δ where
  temporal := temporal f.good ht
  base _ hd l := funext fun d => f.start hd (x := X.cons t d) ht l
  smooth i a b l d _ :=
    (f.smooth l i ⟨a, b⟩ (X.cons t d) ht).chain (cat_slice t d)
  real i a b l := funext fun d => f.real_physical l i ⟨a, b⟩ (X.cons t d) ht
  reduced i a b l := by
    have hi : i.tick ≤ z := ⟨a, b⟩
    exact funext fun d => (f.drive ht hz l d i hi).symm.trans (f.exact_field hi l _ ht)

end Film

/-! ## Signal to cubic order

Write `ghost` for phase shift minus its base value. Multiplying by it:
* at a top harmonic, we can only pick up its column-zero variation;
* at the fundamental harmonic in column three, we can also pick up column two.
These give the short recurrences below.
-/

def peak (n : ℕ) (δ : Bool) : Tone := ⟨n, 0, δ⟩
def third (δ : Bool) : Tone := ⟨2, 1, δ⟩
def mid (δ : Bool) : Tone := ⟨1, 1, δ⟩

def ghost (h : Hub) (c : Coil) : Sheet := c.offset h - C (base h c)
def beat (h : Hub) (c : Coil) := coef (still true) (c.offset h)
def swell (h : Hub) (c : Coil) (δ : Bool) := coef (mid δ) (c.offset h)
def wavelet (c : Coil) (l : IdS) (i : Tone) := coef i (c.amp .inner l)

variable {n : ℕ} {δ : Bool}

namespace Film
open Finset

/-- Possible variation bits at/below an output. -/
def bits : Bool → Finset Bool
  | false => {false}
  | true => {false, true}

theorem bits_iff {d e δ : Bool} :
    d.toNat + e.toNat = δ.toNat ↔ d ∈ bits δ ∧ (δ && !d) = e := by
  cases d <;> cases e <;> cases δ <;> decide

theorem split_mean (lo : i.m ≤ i.p)
    {b : ℕ} {d : Bool} (hb : b < i.m+1) (hd : d ∈ bits i.δ) :
    Tone.Mix ⟨b, b, d⟩ ⟨i.p-b, i.m-b, i.δ && !d⟩ i :=
  ⟨by simp only [Tone.n]; omega,
   by simp only [Tone.k]; omega,
   bits_iff.mpr ⟨hd, rfl⟩⟩

theorem of_split_mean {j r : Tone} (mix : Tone.Mix j r i) (k : j.k = 0) :
    j.m < i.m+1 ∧ j.δ ∈ bits i.δ ∧ (⟨j.m, j.m, j.δ⟩ : Tone) = j ∧
      (⟨i.p-j.m, i.m-j.m, i.δ && !j.δ⟩ : Tone) = r := by
  obtain ⟨hd, bit⟩ := bits_iff.mp mix.d
  have eq : j.m = j.p := Eq.symm (by simpa [Tone.k, sub_eq_zero] using k)
  rw [← mix.joint_eq] at hd bit ⊢
  exact ⟨Nat.lt_succ_of_le (Nat.le_add_right ..), hd, Tone.ext eq rfl rfl,
    Tone.ext (by simp [Tone.joint, eq]) (by simp [Tone.joint]) bit⟩

variable (f : Film h z c) (hx : x ∈ h.cyl)
include f hx

/-- On multiplying by the mean-only phase, pick out all possible mean
factors `⟨b, b, d⟩`; then cancel the constant-factor contribution. -/
theorem product (hi : i.tick ≤ z) (lo : i.m ≤ i.p) :
    coef i (ghost h c * u) x =
      (∑ b ∈ range (i.m+1), ∑ d ∈ bits i.δ, coef ⟨b, b, d⟩ (c.offset h) x *
        coef ⟨i.p-b, i.m-b, i.δ && !d⟩ u x) - coef ⟨0, 0, false⟩ (c.offset h) x * coef i u x := by
  rw [ghost, sub_mul, coef_sub, Pi.sub_apply, coef_C_mul]
  apply congrArg (· - _)
  rw [coef_mul, Finset.sum_apply, ← sum_product']
  symm
  rw [← Finset.sum_subset (filter_subset (fun p => p.1.k = 0) i.splits)]
  · refine sum_nbij
      (fun (b, d) => (⟨b, b, d⟩, ⟨i.p-b, i.m-b, i.δ && !d⟩))
      ?_ (fun _ _ _ _ e => congrArg (fun p => (p.1.m, p.1.δ)) e) ?_ (fun _ _ => rfl)
    · rintro ⟨b, d⟩ ht
      obtain ⟨bl, db⟩ := mem_product.mp ht
      exact mem_filter.mpr ⟨Tone.mem_splits.mpr (split_mean lo (mem_range.mp bl) db), sub_self _⟩
    · rintro ⟨j, r⟩ h
      obtain ⟨m, k⟩ := mem_filter.mp h
      obtain ⟨b, d, e, q⟩ := of_split_mean (Tone.mem_splits.mp m) k
      exact ⟨(j.m, j.δ), mem_product.mpr ⟨mem_range.mpr b, d⟩, Prod.ext e q⟩
  · intro a ha ne
    rw [Pi.mul_apply, f.spark.slow _ ((Tone.mem_splits.mp ha).le_left.trans hi)
      (fun h => ne (mem_filter.mpr ⟨ha, h⟩)) x hx, zero_mul]

theorem peak_f (hi : (peak n false).tick ≤ z) :
    coef (peak n false) (ghost h c * u) x = 0 := by
  rw [f.product hx hi (Nat.zero_le _)]
  simp [peak, bits]

theorem peak_t (hi : (peak n true).tick ≤ z) :
    coef (peak n true) (ghost h c * u) x =
      beat h c x * coef (peak n false) u x := by
  rw [f.product hx hi (Nat.zero_le _)]
  simp [peak, bits, beat, still]

theorem third_f (hi : (third false).tick ≤ z) :
    coef (third false) (ghost h c * u) x =
      swell h c false x * coef (peak 1 false) u x := by
  rw [f.product hx hi (by decide)]
  simp [third, bits, sum_range_succ, swell, mid, peak]

theorem third_t (hi : (third true).tick ≤ z) :
    coef (third true) (ghost h c * u) x =
      beat h c x * coef (third false) u x +
        (swell h c false x * coef (peak 1 true) u x +
          swell h c true x * coef (peak 1 false) u x) := by
  rw [f.product hx hi (by decide)]
  simp [third, bits, sum_range_succ, swell, mid, peak, beat, still, add_assoc]

omit f hx in
theorem exp_three (w u : Sheet) (hn : 2 ≤ n) (k : ℤ) :
    ∃ v, expCut w n k * u =
      u + w * ((Complex.I * k) • u + w * (((Complex.I * k)^2 / 2) • u + w * v)) := by
  have step (m : ℕ) (a : ℕ → ℂ) :
      (∑ j ∈ range (m+1), a j • (w^j : Sheet)) * u =
        a 0 • u + w * ((∑ j ∈ range m, a (j+1) • (w^j : Sheet)) * u) := by
    rw [sum_range_succ', add_comm, add_mul, pow_zero, smul_mul_assoc, one_mul,
      ← mul_assoc, mul_sum]
    simp only [pow_succ', mul_smul_comm]
  obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
  rw [expCut, step, step, step]
  simp only [Nat.reduceAdd, pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_one, Nat.cast_ofNat, div_one, one_smul]
  exact ⟨_, rfl⟩

variable (l : IdS)

omit f hx in
theorem signal_aux (h : Hub) (c : Coil) (hn : 1 ≤ i.n) :
    ∃ v, signal h c i l = wavelet c l i +
      coef i (ghost h c *
        ((Complex.I * i.k) • c.amp .inner l +
         ghost h c * (((Complex.I * i.k)^2 / 2) • c.amp .inner l + ghost h c * v))) := by
  obtain ⟨v, e⟩ := exp_three (ghost h c) (c.amp .inner l) (Nat.succ_le_succ hn) i.k
  exact ⟨v, congrArg (coef i) e⟩

theorem signal_f (hn : 1 ≤ n) (hi : (peak n false).tick ≤ z) :
    signal h c (peak n false) l x = wavelet c l (peak n false) x := by
  rw [(signal_aux (i := peak n false) l h c hn).choose_spec, Pi.add_apply,
    f.peak_f hx hi, add_zero]

theorem signal_t (hn : 1 ≤ n) (hi : (peak n true).tick ≤ z) :
    signal h c (peak n true) l x = wavelet c l (peak n true) x +
      Complex.I * n * beat h c x * wavelet c l (peak n false) x := by
  rw [(signal_aux (i := peak n true) l h c hn).choose_spec]
  simp only [Pi.add_apply, f.peak_t hx hi, coef_add, coef_smul,
    f.peak_f hx (n := n) ⟨hi.1, bot_le⟩, add_zero]
  simp [peak, Tone.k, wavelet, mul_left_comm, mul_assoc]

theorem signal_third_f (hi : (third false).tick ≤ z) :
    signal h c (third false) l x = wavelet c l (third false) x +
      Complex.I * swell h c false x * signal h c (peak 1 false) l x := by
  have a : (peak 1 false).tick ≤ z := le_trans (by decide) hi
  rw [(signal_aux (i := third false) l h c (by decide)).choose_spec, f.signal_f hx l le_rfl a]
  simp only [Pi.add_apply, f.third_f hx hi, coef_add, coef_smul, f.peak_f hx a, add_zero,
    show (third false).k = 1 from rfl]
  simp [wavelet, mul_left_comm, mul_assoc]

theorem signal_third_t (hi : (third true).tick ≤ z) :
    signal h c (third true) l x = wavelet c l (third true) x +
      Complex.I * beat h c x * wavelet c l (third false) x +
      Complex.I * swell h c false x * signal h c (peak 1 true) l x +
      Complex.I * swell h c true x * signal h c (peak 1 false) l x := by
  have a : (peak 1 false).tick ≤ z := le_trans (by decide) hi
  have b : (peak 1 true).tick ≤ z := le_trans (by decide) hi
  rw [(signal_aux (i := third true) l h c (by decide)).choose_spec, f.signal_f hx l le_rfl a,
    f.signal_t hx l le_rfl b]
  simp only [Pi.add_apply, f.third_t hx hi, f.third_f hx (le_trans (by decide) hi),
    coef_add, coef_smul, f.peak_t hx b, f.peak_f hx a, add_zero, Pi.smul_apply, smul_eq_mul,
    show (third true).k = 1 from rfl, wavelet]
  push_cast
  ring

end Film

/-! ## Physical coefficients modulo rapid errors -/

variable {p : Spot h} {B : Branch} {a b d : W} {e : ℝ}

/-- Equality modulo rapid conormal decay, at a nonstandard point. -/
def Tracks (p : Spot h) (a b : W) := p.Flat (a-b)

namespace Tracks

theorem trans (r : Tracks p a b) (s : Tracks p b d) : Tracks p a d := by
  unfold Tracks
  rw [← sub_add_sub_cancel a b]
  exact Point.Flat.add r s

theorem bound (r : Tracks p a b) (q : p.bound e b) : p.bound e a := by
  rw [← sub_add_cancel a b]
  exact (r e).add q

theorem germ (eq : Ev (a =ᶠ[𝓝 p.x] b)) : Tracks p a b :=
  Point.Flat.vanishes (by
    evt [eq]
    filter_upwards [eq] with x e
    simp [e])

theorem cyl (q : Set.EqOn a b h.cyl) : Tracks p a b :=
  germ (p.mem.mono fun hx => eq_germ q h.open_cyl hx.1)

theorem refl (p : Spot h) (a : W) : Tracks p a a :=
  cyl (fun _ _ => rfl)

theorem add {d' : W} (r : Tracks p a b) (s : Tracks p d d') : Tracks p (a+d) (b+d') := by
  unfold Tracks
  rw [add_sub_add_comm]
  exact Point.Flat.add r s

theorem sub {d' : W} (r : Tracks p a b) (s : Tracks p d d') : Tracks p (a-d) (b-d') := by
  unfold Tracks
  rw [sub_sub_sub_comm]
  exact Point.Flat.sub r s

theorem times (r : Tracks p a b) (q : p.bound e d) : Tracks p (d*a) (d*b) := by
  unfold Tracks
  rw [← mul_sub]
  exact Point.Flat.times r q

end Tracks

def ink (n : ℕ) : W := fun _ => Complex.I * n
def tint (y : Pt → ℝ) (n : ℕ) (B : Branch) : W :=
  ink n * fun x => (y (edge B x) : ℂ)

/-- The prescribed test shift in phase, read on caps. Here `beat`
is the order-zero variation in that phase. -/
structure Play (h : Hub) (z : Tick) (c : Coil) (y : Pt → ℝ) : Prop where
  reg : Regular ordinary h.unit y
  germ (B : Branch) (x : Pt) : z.δ = true → x ∈ rim h → h.aperture B x ≤ 1/4 →
    beat h c =ᶠ[𝓝 x] fun u => (y (edge B u) : ℂ)

variable {y : Pt → ℝ}

theorem Play.bound (q : Play h z c y) (p : Spot h) (n : ℕ) (B : Branch) :
    p.bound 0 (tint y n B) := by
  refine (Point.At.const _).mul0 ?_
  have a := ((q.reg.sgnPull B).clm Complex.ofRealCLM).estimates _ <|
    p.mem.mono fun hx => Hub.hat_unit (Face.cone hx)
  unfold Point.At
  simp only [Real.rpow_zero]
  exact a.comp (drift_hat p.pos).fits_one

namespace Film
variable (f : Film h z c)
include f

theorem heard (near : p.half B) (hi : i.tick ≤ z) (k : i.k ≠ 0) (l : IdS) :
    Tracks p (receive h c B i l) (signal h c i l) :=
  f.received hi k l p near

theorem hear_f (near : p.half B) (hi : (peak n false).tick ≤ z)
    (hn : 1 ≤ n) (l : IdS) :
    Tracks p (receive h c B (peak n false) l) (wavelet c l (peak n false)) :=
  (f.heard near hi (by simp [peak, Tone.k]; omega) l).trans
    (.cyl fun _ hx => f.signal_f hx l hn hi)

theorem play (q : Play h z c y) (near : p.half B) (vary : z.δ = true)
    (hi : i.tick ≤ z) (l : IdS) (n : ℕ) :
    Tracks p (ink n * beat h c * wavelet c l i) (tint y n B * wavelet c l i) := by
  by_cases off : Ev (1/4 < h.aperture B p.x)
  · have flat := f.amp_flat f.dim hi l (p := p) (by
      evt [near, p.mem, off] with a b e
      exact a.dark f.good (Face.cone b) e f.narrow)
    have a : Kind ordinary h (beat h c) :=
      f.spark.growth _ ⟨Nat.zero_le _, vary.ge⟩
    exact (flat.byKind ((Kind.const _).mul a)).sub (flat.times (q.bound p n B))
  · apply Tracks.germ
    rw [← Ev.not_iff] at off
    evt [off, p.mem] with a b
    exact ((EventuallyEq.refl _ (ink n)).mul
      (q.germ B _ vary b (not_lt.mp a))).mul .rfl

theorem hear_t (q : Play h z c y) (near : p.half B) (hi : (peak n true).tick ≤ z)
    (hn : 1 ≤ n) (l : IdS) :
    Tracks p (receive h c B (peak n true) l)
      (wavelet c l (peak n true) + tint y n B * wavelet c l (peak n false)) := by
  apply (f.heard near hi (by simp [peak, Tone.k]; omega) l).trans
  refine Tracks.trans ?_
    ((Tracks.refl _ _).add (f.play (i := peak n false) q near (top_le_iff.mp hi.2) ⟨hi.1, bot_le⟩ l n))
  exact .cyl fun _ hx => f.signal_t hx l hn hi

end Film

def iSwell (h : Hub) (c : Coil) (δ : Bool) : W :=
  (fun _ => Complex.I) * swell h c δ

/-- Received cubic, after the secular subtraction. See the corresponding
`Low.subPhase` and `Low.subPhaseVar`. -/
def cubic (h : Hub) (c : Coil) (B : Branch) (l : IdS) : W :=
  receive h c B (third false) l -
    iSwell h c false * receive h c B (peak 1 false) l

def cubicVar (h : Hub) (c : Coil) (B : Branch) (l : IdS) : W :=
  receive h c B (third true) l -
    iSwell h c false * receive h c B (peak 1 true) l -
    iSwell h c true * receive h c B (peak 1 false) l

namespace Film
variable (f : Film h ⟨3, true⟩ c)
include f

theorem secular (near : p.half B) (δ δ' : Bool) (l : IdS) :
    Tracks p (iSwell h c δ * receive h c B (peak 1 δ') l)
      (iSwell h c δ * signal h c (peak 1 δ') l) := by
  have a : Kind ordinary h (swell h c δ) :=
    f.spark.growth _ (by cases δ <;> decide)
  obtain ⟨_, r⟩ := a
  exact (f.heard near (by cases δ' <;> decide) (by cases δ' <;> decide) l).times
    ((Point.At.const _).mul0 (r p))

theorem cubic_f (near : p.half B) (l : IdS) :
    Tracks p (cubic h c B l) (wavelet c l (third false)) := by
  apply ((f.heard near (i := third false) (by decide) (by decide) l).sub (f.secular near _ _ _)).trans
  apply Tracks.cyl
  intro x hx
  simp [f.signal_third_f hx l (by decide), iSwell]

theorem cubic_t (q : Play h ⟨3, true⟩ c y) (near : p.half B) (l : IdS) :
    Tracks p (cubicVar h c B l - tint y 1 B * cubic h c B l)
      (wavelet c l (third true)) := by
  have a : Tracks p (cubicVar h c B l)
      (wavelet c l (third true) + tint y 1 B * wavelet c l (third false)) := by
    apply (((f.heard near (i := third true) le_rfl (by decide) l).sub
      (f.secular near _ _ _)).sub (f.secular near _ _ _)).trans
    refine Tracks.trans ?_ ((Tracks.refl _ _).add (f.play q near rfl (by decide) l 1))
    apply Tracks.cyl
    intro x hx
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply, iSwell, ink, Nat.cast_one, mul_one,
      f.signal_third_t hx l le_rfl]
    abel
  simpa using a.sub ((f.cubic_f near l).times (q.bound p 1 B))

end Film

/-! ## Radiation at the top harmonics through low order

Variation profiles include phase change: `glint_t`. In particular,
at step one this gives vanishing of an outgoing update: the
physical coefficient at that variation still solves the homogeneous
Helmholtz equation, and the phase contributions themselves respect
the radiation rule.
-/

variable {T U V : Trace}

def dye (y : Pt → ℝ) (n : ℕ) (T : Trace) : Trace :=
  fun x => (Complex.I * n * y x) • T x

theorem dye_neg (y : Pt → ℝ) (n : ℕ) (T : Trace) :
    dye y n (-T) = -dye y n T := by funext x; simp [dye]

theorem dye_zero (y : Pt → ℝ) (n : ℕ) : dye y n 0 = 0 := by funext x; simp [dye]

theorem TipCap.dye_cap (t : TipCap h T) (a : Regular ordinary h.unit y) (n : ℕ) :
    TipCap h (dye y n T) := by
  refine ⟨.pi fun i => ?_, fun x hx => by simp [dye, t.off x hx]⟩
  exact ((Regular.fixed (Complex.I*n)).mul (a.clm Complex.ofRealCLM)).mul (t.reg.apply i)

def Mute (h : Hub) (c : Coil) (i : Tone) :=
  ∀ l, Vanishes h.punct (c.amp .outer l) i

theorem Mute.pair (p : Mute h c i) : Pair h c i 0 0 :=
  pair_out .zero fun l x hx => by simp [liftTip_eq, p l x hx]

theorem Tracks.faint (r : Tracks p a b) (q : p.faint (b - d)) :
    p.faint (a - d) :=
  (r.sub (.refl _ _)).bound q

namespace Film
variable (f : Film h z c)
include f

theorem glint_f (hi : (peak n false).tick ≤ z) (lo : 1 ≤ n) (hn : n ≤ 3)
    (r : Pair h c (peak n false) T U) : Glint h c (peak n false) T U :=
  ⟨r.incoming, r.outgoing, fun _ l _ near =>
    (f.hear_f near hi lo l).faint (r.low f.toRecording hi hn near l)⟩

theorem glint_t (q : Play h z c y) (hi : (peak n true).tick ≤ z) (lo : 1 ≤ n) (hn : n ≤ 3)
    (r : Pair h c (peak n false) T U) (s : Pair h c (peak n true) 0 V) :
    Glint h c (peak n true) (dye y n T) (V + dye y n U) := by
  refine ⟨r.incoming.dye_cap q.reg n, s.outgoing.add (r.outgoing.dye_cap q.reg n), ?_⟩
  intro B l p near
  have h0 : (peak n false).tick ≤ z := ⟨hi.1, bot_le⟩
  have e : profile B (dye y n T) (V + dye y n U) l =
      profile B 0 V l + tint y n B * profile B T U l := by
    funext x
    cases B
    · simp [profile, labelField, oneSide, dye, tint, ink]
    · rfl
  apply (f.hear_t q near hi lo l).faint
  rw [e, add_sub_add_comm, ← mul_sub]
  exact (s.low f.toRecording hi hn near l).add
    ((q.bound p n B).mul0 (r.low f.toRecording h0 hn near l))

theorem free_t (hi : (peak 1 true).tick ≤ z) : Free h c (peak 1 true) := by
  refine f.free hi (by decide) fun l => ?_
  have p := muteSweep f.good variationLaw h.open_cyl Set.Subset.rfl
  refine p.force_ok (c := fun _ => c) ?_ ?_ l rfl
  · intro j i hlt hd x hx
    have n0 : i.n = 0 := Nat.eq_zero_of_not_pos fun a => hlt.not_ge ⟨a, hd.ge⟩
    have k : i.k = 0 := by have := i.admits; unfold Tone.Admits at *; omega
    have e : i = still true := Tone.ext' n0 k hd
    subst i
    exact f.start hi.2 hx j
  · intro b i a _ x _
    exact congrFun (ports_low c (a.1.trans_lt (by decide)) b) x

theorem step_one (q : Play h z c y) (hi : (peak 1 true).tick ≤ z)
    (r : Pair h c (peak 1 false) T (-T)) (s : Pair h c (peak 1 true) 0 V) :
    Set.EqOn V 0 h.unit := by
  have g := f.glint_t q hi le_rfl (by decide) r s
  rw [dye_neg] at g
  intro x hx
  simpa using g.profile_rule f.toRecording hi (by decide) (f.free_t hi) hx

end Film

/-! ## To the low-column scattering hypotheses -/

open Gauge

def side (v : X 3) (p : Spot h) := Ev (0 ≤ v ⬝ᵥ X.tail p.x)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem far {v : X 3} (ht : t ∈ h.times) (u : Pt → F)
    (hu : ∀ p : Spot h, side v p → p.At e u)
    {w : X 3 → F} (eq : ∀ x, w x = u (X.cons t x)) :
    Low.Far v e w := by
  rw [show w = u ∘ X.cons t from funext eq]
  intro x hx
  let p : Spot h := ⟨X.cons t x, hx.mono fun a => ⟨ht, by simpa [rad] using a.1⟩⟩
  have a := hu p (hx.mono fun a => by simpa [p] using a.2)
  unfold Point.At at a
  have tail z : X.tail (cost z) = fun _ => (rad z)⁻¹ := by
    funext j
    simp [X.tail, cost]
  simpa only [p, tail, rad, X.tail_cons] using Sym.xslice (t := t) (y := x) a

theorem side_half (hh : h.Good) (s : side ((- -B.sgn) • h.d) p) : p.half B := by
  rw [neg_neg, side] at s
  unfold Point.half
  evt [p.mem, s] with hx e
  exact half hh (Face.cone hx) e

theorem far_tensor {v : X 3} (ht : t ∈ h.times) (u : Ten W)
    (hu : ∀ l (p : Spot h), side v p → p.bound e (u l))
    {w : Low.Amp} (eq : ∀ x l, w x l = u l (X.cons t x)) :
    Low.Far v e w :=
  far ht (fun x l => u l x) (fun p s => Sym.pi fun l => hu l p s) fun x => funext (eq x)

theorem far_half (hh : h.Good) (ht : t ∈ h.times) (u : Ten W)
    (hu : ∀ l (p : Spot h), p.half B → p.bound e (u l))
    {w : Low.Amp} (eq : ∀ x l, w x l = u l (X.cons t x)) :
    Low.Far ((- -B.sgn) • h.d) e w :=
  far_tensor ht u (fun l p s => hu l p (side_half hh s)) eq

theorem edge_cons (B : Branch) (t : ℝ) (x : X 3) :
    edge B (X.cons t x) = X.cons t (Low.label (-B.sgn) x) := by
  simp [edge, dilate, hat, dir, Low.label]

theorem TipCap.slice_cap (r : TipCap h T) (hh : h.Good) (ht : t ∈ h.times) :
    Low.Cap h.d (T ∘ X.cons t) where
  smooth d hd := (Ev.const_iff.mp r.reg.cOn _ (cons_unit ht hd)).chain (cat_slice t d)
  loc d hd e := by
    apply r.off (cons_unit ht hd)
    rw [X.tail_cons]
    price only [chord hh hd, len_nonneg (d-h.d), e]

theorem field_slice (h : Hub) (c : Coil) (t : ℝ) (x : X 3) (l : IdS) (i : Tone) :
    Low.field (filmShot h c t) i.n i.k i.δ x l =
      coef i (c.physical h l) (X.cons t x) := by
  rw [Low.field, cell_self]
  rfl

theorem far_slice (h : Hub) (c : Coil) (B : Branch) (t : ℝ) (x : X 3) (l : IdS) (i : Tone) :
    Low.far (filmShot h c t) i.n i.k i.δ (-B.sgn) x l =
      receive h c B i l (X.cons t x) := by
  simp [Low.far, field_slice, receive, echo, rad, Complex.real_smul, mul_left_comm]

theorem out_slice (B : Branch) (U : Trace) (t : ℝ) (x : X 3) (l : IdS) :
    Low.out (-B.sgn) (U ∘ X.cons t) x l = profile B 0 U l (X.cons t x) := by
  cases B <;>
    norm_num [Low.out, profile, labelField, edge_cons, oneSide, Low.label, Branch.sgn]

theorem antipodal (B : Branch) (U : Trace) (t : ℝ) (x : X 3) (l : IdS) :
    (-B.sgn) • U (X.cons t (Low.label (-B.sgn) x)) l =
      profile B U (-U) l (X.cons t x) := by
  cases B <;> simp [profile, labelField, edge_cons, oneSide, Branch.sgn]

theorem Glint.second (p : Glint h c (peak 2 δ) 0 U)
    (hh : h.Good) (ht : t ∈ h.times) :
    Low.Second (filmShot h c t) δ h.d (U ∘ X.cons t) where
  radiation := p.outgoing.slice_cap hh ht
  error σ e := by
    obtain ⟨B, rfl⟩ := View.sign e
    refine far_half hh ht _ (p.fades B) ?_
    intro x l
    rw [Pi.sub_apply, Pi.sub_apply, out_slice]
    exact congrArg₂ (· - ·) (far_slice h c B t x l (peak 2 δ)) rfl

/-- A circular first tip and the corresponding outer wave data. -/
structure Source (h : Hub) (c : Coil) (T : Trace) : Prop where
  first : Pair h c (peak 1 false) T (-T)
  spin (x : Pt) : x ∈ h.unit → Circular (g h (x 0)) (X.tail x) (T x)

def initial (T : Trace) (y : Pt → ℝ) (δ : Bool) : Trace :=
  if δ then dye y 1 T else T

/-- Inputs after step one. -/
structure Event (h : Hub) (z : Tick) (c : Coil) (T : Trace) (y : Pt → ℝ) : Prop
    extends Film h z c where
  source : Source h c T
  pos : 1 ≤ z.n
  test : Play h z c y
  first_zero : z.δ = true → Mute h c (peak 1 true)

namespace Event
variable (s : Event h z c T y)
include s

theorem glint (d : δ ≤ z.δ) :
    Glint h c (peak 1 δ) (initial T y δ) (-initial T y δ) := by
  have i : (peak 1 δ).tick ≤ z := ⟨s.pos, d⟩
  cases δ
  · exact s.glint_f i le_rfl (by decide) s.source.first
  · simpa [dye_neg, initial] using
      s.glint_t s.test i le_rfl (by decide) s.source.first
        (s.first_zero (top_le_iff.mp d)).pair

theorem leading (ht : t ∈ h.times) :
    Low.Leading (g h t) (filmShot h c t) z.δ h.d (T ∘ X.cons t) (y ∘ X.cons t) where
  unit := s.good.label
  radiation := s.source.first.incoming.slice_cap s.good ht
  circular d hd := by simpa using s.source.spin _ (cons_unit ht hd)
  test d hd := (Ev.const_iff.mp s.test.reg.cOn _ (cons_unit ht hd)).chain (cat_slice t d)
  error σ e δ d := by
    obtain ⟨B, rfl⟩ := View.sign e
    refine far_half s.good ht _ ((s.glint d).fades B) ?_
    intro x l
    dsimp only [Function.comp_apply, Pi.sub_apply, Pi.smul_apply]
    refine congrArg₂ (· - ·) (far_slice h c B t x l (peak 1 δ)) ?_
    rw [← antipodal]
    cases δ <;> simp [initial, dye]

end Event

theorem step_two_glint (s : Event h ⟨2, δ⟩ c T y)
    (r : Glint h c (peak 2 δ) 0 U) : Set.EqOn U 0 h.unit := by
  intro x hx
  simpa using Low.second_zero (s.solves hx.1 (by show 2 ≤ 3; decide)) (s.leading hx.1)
    (r.second s.good hx.1) (X.tail x) hx.2

theorem step_two_f (f : Film h ⟨2, false⟩ c) (src : Source h c T)
    (r : Pair h c (peak 2 false) 0 U) : Set.EqOn U 0 h.unit :=
  step_two_glint (y := 0)
    ⟨f, src, by decide, ⟨.zero, fun _ _ e => by cases e⟩, fun e => by cases e⟩
    (f.glint_f le_rfl (by decide) (by decide) r)

theorem step_two_t (s : Event h ⟨2, true⟩ c T y)
    (p : Mute h c (peak 2 false)) (r : Pair h c (peak 2 true) 0 U) :
    Set.EqOn U 0 h.unit := by
  apply step_two_glint s
  simpa only [dye_zero, add_zero] using
    s.glint_t s.test le_rfl (by decide) (by decide) p.pair r

/-! ## Column three -/

def RowSilent (h : Hub) (c : Coil) (i : Tone) :=
  (∀ l, Vanishes h.dom (c (.bg l)) i) ∧
  (∀ l, Vanishes h.punct (c (.front .outer l)) i)

/-- Inputs at step three. -/
structure Response (h : Hub) (c : Coil) (T U : Trace) (y : Pt → ℝ) : Prop
    extends Event h ⟨3, true⟩ c T y where
  second (δ : Bool) : Mute h c (peak 2 δ)
  middle : RowSilent h c (mid true)
  end_pair : Pair h c (third true) 0 U

def cost2 (δ : Bool) : ℝ := if δ then -1+1/8 else 1/8

def phase2 (h : Hub) (c : Coil) (t : ℝ) (δ : Bool) (x : X 3) : ℝ :=
  (swell h c δ (X.cons t x)).re

namespace Response
variable (s : Response h c T U y)
include s

theorem basic (r : Read) (p : Spot h) (hi : i.tick ≤ ⟨3, true⟩) :
    p.bound (1/8) (coef i (c.read h .inner r)) :=
  (calm_low (s.read s.good r i hi) hi.1).bound s.good p

theorem mid_bound (p : Spot h) (δ : Bool) (r : Read)
    (off : Vanishes h.punct (c.read h .outer r) (mid true)) :
    p.bound (cost2 δ) (coef (mid δ) (c.read h .inner r)) := by
  cases δ
  · exact s.basic r p (by decide)
  obtain ⟨a, ha, q⟩ := s.lock
  exact faint_pair ⟨s.outer.read s.good r, s.read s.good r,
    q.read s.good ha s.outer s.toBare r⟩ s.good ha (by decide) (by decide) off p

theorem mix_off : Vanishes h.punct (c.mix h .outer) (mid true) := by
  intro x hx
  have a (B) : coef (mid true) (c.chi .outer B) x = 0 :=
    s.middle.2 (.chi B) x hx
  simp [Coil.mix, Face.const, sub_mul, coef_C_mul, a]

theorem far_mean (ht : t ∈ h.times) (δ : Bool) :
    Low.Far 0 (cost2 δ) (Low.field (filmShot h c t) 2 0 δ) := by
  refine far_tensor ht (fun l => coef (mid δ) (c.slow .inner l)) ?_ ?_
  · intro l p _
    rw [Coil.slow, coef_add]
    exact (s.mid_bound p δ (.bg (.bulk l)) fun x hx =>
      s.middle.1 (.bulk l) _ hx.1).add (s.mid_bound p δ (.front (.sing l))
        (s.middle.2 (.sing l)))
  intro x l
  exact (field_slice h c t x l (mid δ)).trans
    (s.mean (by cases δ <;> decide) rfl l (x := X.cons t x) ht)

omit s in
theorem far_re (ht : t ∈ h.times) (v : X 3) (u : W) (r : ℝ) (hu : ∀ p : Spot h, p.bound r u) :
    Low.Far v r (fun x => (u (X.cons t x)).re) :=
  far ht (fun x => (u x).re) (fun p _ => (hu p).clm Complex.reCLM) fun _ => rfl

theorem swell_bound (δ : Bool) (p : Spot h) :
    p.bound (1+cost2 δ) (swell h c δ) := by
  rw [swell, Coil.offset, Face.const, coef_C_mul]
  exact p.radius.mul (s.mid_bound p δ .mix s.mix_off)

theorem far_phase (ht : t ∈ h.times) (v : X 3) (δ : Bool) :
    Low.Far v (1+cost2 δ) (phase2 h c t δ) :=
  far_re ht v (swell h c δ) _ (s.swell_bound δ)

theorem phase_eq (ht : t ∈ h.times) (δ : Bool) (x : X 3) :
    Complex.I * phase2 h c t δ x = iSwell h c δ (X.cons t x) := by
  have a : swell h c δ (X.cons t x) = (starRingEnd ℂ) (swell h c δ (X.cons t x)) :=
    s.real_offset (mid δ) (by cases δ <;> decide) (X.cons t x) ht
  exact congrArg (Complex.I * ·) (Complex.conj_eq_iff_re.mp a.symm)

theorem sub_phase (ht : t ∈ h.times) (B : Branch) (x : X 3) (l : IdS) :
    Low.subPhase (filmShot h c t) (-B.sgn) (phase2 h c t false) x l =
      cubic h c B l (X.cons t x) := by
  simp only [Low.subPhase, cubic, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, s.phase_eq ht,
    smul_eq_mul]
  exact congrArg₂ (· - ·) (far_slice h c B t x l (third false))
    (congrArg₂ (· * ·) rfl (far_slice h c B t x l (peak 1 false)))

theorem sub_phase_var (ht : t ∈ h.times) (B : Branch) (x : X 3) (l : IdS) :
    Low.subPhaseVar (filmShot h c t) (-B.sgn) (phase2 h c t false) (phase2 h c t true) x l =
      cubicVar h c B l (X.cons t x) := by
  simp only [Low.subPhaseVar, cubicVar, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, s.phase_eq ht,
    smul_eq_mul]
  exact congrArg₂ (· - ·)
    (congrArg₂ (· - ·) (far_slice h c B t x l (third true))
      (congrArg₂ (· * ·) rfl (far_slice h c B t x l (peak 1 true))))
    (congrArg₂ (· * ·) rfl (far_slice h c B t x l (peak 1 false)))

theorem second_glint (δ : Bool) : Glint h c (peak 2 δ) 0 0 := by
  cases δ
  · exact s.glint_f (by decide) (by decide) (by decide) (s.second _).pair
  · simpa [dye_zero] using
      s.glint_t s.test (by decide) (by decide) (by decide)
        (s.second false).pair (s.second true).pair

theorem third_data (ht : t ∈ h.times) :
    Low.Third (filmShot h c t) h.d (y ∘ X.cons t) (U ∘ X.cons t) where
  second δ σ e := by
    simpa [Low.out] using ((s.second_glint δ).second s.good ht).error σ e
  mean := s.far_mean ht false
  variation := s.far_mean ht true
  radiation := s.end_pair.outgoing.slice_cap s.good ht
  error σ e := by
    obtain ⟨B, rfl⟩ := View.sign e
    refine ⟨phase2 h c t false, phase2 h c t true, s.far_phase ht _ false, ?_, ?_, ?_⟩
    · rw [show (1 : ℝ)/8 = 1+cost2 true by norm_num [cost2]]
      exact s.far_phase ht _ true
    · refine far_half s.good ht _ ?_ (s.sub_phase ht B)
      intro l p near
      exact (s.cubic_f near l).bound
        (s.basic (.front (.amp l)) p (i := third false) (by decide))
    · refine far_half s.good ht
        (fun l => cubicVar h c B l - tint y 1 B * cubic h c B l - profile B 0 U l) ?_ ?_
      · intro l p near
        exact (s.cubic_t s.test near l).faint
          (s.end_pair.low s.toRecording le_rfl le_rfl near l)
      intro x l
      simp [out_slice, s.sub_phase ht, s.sub_phase_var ht, tint, ink, edge_cons]

end Response

open MeasureTheory

/-- Gauge and intensity conclusions about the changed outgoing amplitude U. -/
def BurstLaw (h : Hub) (T : Trace) (y : Pt → ℝ) (U : Trace) :=
  (∀ x ∈ h.unit, Czero (g h (x 0)) (X.tail x) (U x)) ∧
  ∀ t ∈ h.times, ∀ w, COn ⊤ w (shell 3) →
    let H := T ∘ X.cons t
    device (g h t) H (y ∘ X.cons t) w =
      ∫ d, w d * intensity (g h t) (-H d) (U (X.cons t d)) ∂area 3

theorem Response.reaction (s : Response h c T U y) : BurstLaw h T y U := by
  have a t (ht : t ∈ h.times) :=
    Low.scatter (s.solves ht le_rfl) (s.leading ht) (s.third_data ht)
  refine ⟨fun x hx => ?_, fun t ht => (a t ht).2⟩
  simpa using (a _ hx.1).1 (X.tail x) hx.2

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Phys
