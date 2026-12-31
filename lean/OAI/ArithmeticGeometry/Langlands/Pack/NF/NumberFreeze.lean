module

public import OAI.ArithmeticGeometry.Langlands.Pack.NF.NumberGrowth
public import OAI.ArithmeticGeometry.Langlands.Pack.Ledger.Tipping
public import OAI.ArithmeticGeometry.Langlands.Pack.Escarp
public import OAI.ArithmeticGeometry.Langlands.Pack.NF.RatMotor
import OAI.ArithmeticGeometry.Langlands.Pack.NF.RatSpill
import OAI.ArithmeticGeometry.Langlands.Pack.NF.RatPad
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Freezing denominators in a number field

Given low LCM costs on some broad mask, the sweep cutoff gives a
single denominator off exponentially rare exceptions there. Under the
spill obstruction the mask can be full.
-/

public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Pack.NF

open Analysis.Langlands

open Filter Real

variable {E K : Type} [Field E] [NumberField E] [NontriviallyNormedField K]

@[expose] def ledger (t : Seq E) : Ledger (Axis E) Nat.Primes where
  r := tariff
  bill i p := due (coord (t p 1) i)

@[expose] def Frozen (t : Seq E) (S : Mask) :=
  ∃ (d : ℕ) (ε : ℝ), 0 < d ∧ 0 < ε ∧ ∀ᶠ T in atTop, ∃ exc : Ports,
    mass exc ≤ exp (-ε*T) ∧ ∀ p ∈ masked S (window T), p ∉ exc →
      IsIntegral ℤ ((d : E) * t p 1)

variable {t : Seq E} {s : Seq K} {b : PhaseBase K} {f : E →+* K}

theorem first_height (t : Seq E) (p) : htE (t p 1) ≤ B t (stamp p) :=
  B_ge _ ⟨one_pos,(tau_one p).le⟩

theorem fit (h : Poly (B t)) : (ledger t).Fit (B t) where
  mono := B_mono _
  one := B_one _
  bound _ p := (coord_cost _ _).trans (first_height t p)
  poly := h

theorem ready {M : ℝ} {Y : Ports} {p} (hp : p ∈ Y) (h : htE (t p 1) ≤ M) :
    Ready (t p 1) ((ledger t).total Y) M :=
  ⟨h, fun i => (ledger t).bill_le i hp⟩

section

private theorem next_stop {a : Pad K} (t : Fin a.digits → K) (u : K) (k : Fin a.layers)
    (h : a.reads b u t k ∨ a.stops b u t k.val) : a.stops b u t (k.val+1) := by
  intro x y e j
  have e' : a.same k.val x y := fun _ hi => e _ (Nat.lt_succ_of_lt hi)
  rcases h with ⟨_,h⟩ | h
  · have e₀ := h x y e' j
    rwa [e k (Nat.lt_succ_self _),sub_self] at e₀
  · exact h x y e' j

variable [Ground K] {C : ℝ}

theorem Realizes.spill (r : Realizes f s t) (motor : Motor f b C) :
    (ledger t).CanSpill (B t) b s := by
  have cp : 0 < C := lt_of_lt_of_le (by norm_num) motor.large
  refine ⟨C, cp, fun T ε he =>
    ⟨ε*T, band 0 (ε*T), he, band_card .., fun x hx => ?_, ?_⟩⟩
  · change _ ≤ stamp x
    by_contra! hh
    exact hx (mem_band.mpr ⟨(stamp_pos _).le, hh.le⟩)
  intro i c v M hC hT hB hw hn
  have hz : ∀ p ∈ band (T-1) (T+1), f (t p 1) = s p 1 ∧
      Ready (t p 1) ((ledger t).total (window T)) M := by
    intro p hp
    have pw : p ∈ window T := band_mono (by linarith) (by linarith) hp
    exact ⟨r p 1 one_pos, ready pw ((B_ge _ (band_range pw)).trans hB)⟩
  obtain ⟨a,valid,tot,depth⟩ := motor.spill (z := fun p => t p 1)
    hz i v le_rfl hw hn hT hC
  refine ⟨a,valid,?_⟩
  have np : 0 < c.amount tariff := v.positive
  have mp : 0 < M := cp.trans_le hC
  rw [depth,tot,abs_of_nonneg (by positivity)]
  exact le_rfl

private theorem play (r : Realizes f s t) (motor : Motor f b C)
    (c : Bell) (N : ℕ) (T M : ℝ) (S : Mask)
    (hC : C ≤ M) (hB : B t (T+10) ≤ M)
    (hw : (ledger t).price (masked S (window T)) ≤ M)
    (val : c.Valid T)
    (strike : ∃ x e, c.Strike N T (masked S (window T)) ((ledger t).level x) e) :
    ∃ a : Pad K, a.Valid ∧ c.Plays N T b s a ∧ a.digits = 1 ∧
      (a.margin = a.size ∧ a.depth = C*a.size ∧
        M ≤ a.size ∧ a.size ≤ 2*M ∧ (a.layers:ℝ) ≤ 2*a.size) := by
  let Y := masked S (window T)
  have cap p (hp : p ∈ Y) : htE (t p 1) ≤ M :=
    (B_ge _ (band_range (mem_masked.mp hp).1)).trans hB
  obtain ⟨⟨i,q⟩,e,h⟩ := strike
  obtain ⟨z,hz⟩ := val.filled
  obtain ⟨zy,ze⟩ := h.here z hz
  have active : q ∈ (due (coord (t z 1) i)).support :=
    Finsupp.mem_support_iff.mpr (ze.trans_ne h.high.ne')
  let R := tariff.rate q
  have bound : R ≤ M :=
    (tariff.rate_le active).trans ((coord_cost _ _).trans (cap z zy))
  have half : 1/2 ≤ R := tariff.floor q
  have rp : 0 < R := tariff.pos q
  let L := ⌈M/R⌉₊
  have floor : M ≤ L*R := (div_le_iff₀ rp).mp (Nat.le_ceil _)
  have upper : (L:ℝ) < M/R+1 :=
    Nat.ceil_lt_add_one (div_nonneg (rp.le.trans bound) rp.le)
  obtain ⟨a,v,l,n,size,mg,d,fire⟩ :=
    motor.pad i q L rfl (hC.trans floor) (hw.trans floor) e h.high
  refine ⟨a,v,?_,n,?_⟩
  · intro k
    obtain ⟨θ,permits,probe⟩ := fire k
    have ready' p (hp : p ∈ Y) :=
      ready hp ((cap p hp).trans floor)
    refine ⟨θ,permits,fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨py,pe⟩ := h.here p hp
      rw [← r p 1 one_pos]
      exact (probe _ (ready' p py)).1 pe
    · obtain ⟨py,pe,earlier⟩ := h.there p hp
      rw [← r p 1 one_pos]
      obtain ⟨read,stop⟩ := probe _ (ready' p py)
      refine ⟨next_stop _ _ _ ?_, fun h => stop (earlier h)⟩
      rcases pe.eq_or_lt with h|h
      · exact Or.inl (read h)
      · exact Or.inr (stop h)
  · rw [l,size]
    refine ⟨mg,d,floor,?_,?_⟩
    · change (L:ℝ)*R ≤ 2*M
      linarith only [(lt_div_iff₀ rp).mp (sub_lt_iff_lt_add.mpr upper), bound]
    · change (L:ℝ) ≤ 2*(L*R)
      linarith only [mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (α := ℝ) L)]

end

private theorem double_poly {B : ℝ → ℝ} (p : Poly B) : Poly (fun T => 2*B T) := by
  obtain ⟨m,h⟩ := p
  refine ⟨m+1, ?_⟩
  filter_upwards [h, eventually_ge_atTop 2] with T hb ht
  rw [pow_succ']
  exact (mul_le_mul_of_nonneg_left hb (by norm_num)).trans
    (mul_le_mul_of_nonneg_right ht (pow_nonneg (by linarith) _))

variable [Ground K]

theorem Realizes.frozen (r : Realizes f s t) (poly : Poly (B t))
    (hb : GoodPhase b) (no : NoShallow b s)
    (S : Mask) (time : Timely S (fun T => 2 * B t T))
    (cheap : (ledger t).Cheap S) :
    Frozen t S := by
  suffices Caps S (ledger t).level by
    obtain ⟨d,ε,εp,g⟩ := cheap.frozen this
    refine ⟨pay d, ε, pay_pos d, εp, ?_⟩
    filter_upwards [g] with T h
    obtain ⟨exc,h1,h2⟩ := h
    exact ⟨exc,h1, fun p hp he => integral_paid (h2 p hp he)⟩
  obtain ⟨C,h⟩ := motor f hb
  have cp := h.large
  obtain ⟨N,hn,no⟩ := no C (by linarith)
  refine caps_of_no_run _ ?_ ?_ (double_poly poly) ?_ time N hn ?_
  · exact fun _ _ hi => mul_le_mul_of_nonneg_left (B_mono _ hi) (by norm_num)
  · exact fun _ => mul_nonneg (by norm_num) (zero_le_one.trans (B_one _ _))
  · intro x p
    exact ((ledger t).r.level _ _).trans
      (mul_le_mul_of_nonneg_left ((fit poly).bound x.1 p) (by norm_num))
  intro I U T c run dense strike
  let m i := max (max C (B t (T i+10)))
    (max (T i ^ 2) ((ledger t).price (masked S (window (T i)))))
  obtain ⟨a,ha⟩ := witness ((run.valid.and strike).mono fun i hi =>
    play r h _ _ _ (m i) _ (le_max_of_le_left (le_max_left ..))
      (le_max_of_le_left (le_max_right ..)) (le_max_of_le_right (le_max_right ..)) hi.1 hi.2)
  obtain ⟨valid,ha⟩ := eventually_and.mp ha
  obtain ⟨plays,ha⟩ := eventually_and.mp ha
  obtain ⟨digit,ha⟩ := eventually_and.mp ha
  have ht := run.huge
  have ht' : Huge (U.cls (fun i => T i + 10)) := by growth [ht]
  have mod := poly.moderate (fun _ => zero_le_one.trans (B_one _ _)) ht'
  have small : Subpower (U.cls T).exp (U.cls m) := by
    growth [mod, ht, cheap I U T ht]
  obtain ⟨mg,ha⟩ := eventually_and.mp ha
  obtain ⟨d,ha⟩ := eventually_and.mp ha
  have s_small : Subpower (U.cls T).exp (U.cls (fun i => (a i).size)) := by
    growth [small, ha]
  refine no I U T a ?_ (run.sweep plays (Or.inl dense))
  refine ⟨⟨ht, valid, ?_, ?_⟩, digit.and (d.mono fun _ hi => hi.le), ?_⟩
  · growth [ha, s_small]
  · growth [mg, ht, ha]
  · growth [d, s_small]

end OAI.ArithmeticGeometry.Langlands.Pack.NF
