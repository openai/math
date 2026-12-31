module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.BandData.Twist
public import OAI.NumberTheory.Langlands.PulseScene
public import OAI.NumberTheory.Langlands.AdeleBase
public import OAI.NumberTheory.Langlands.SinglePrimeIdele

/-!
# Period along a band motion

At any slot, coordinate changes by `chars` on the split lines. Good
splittings persist. A power of the prime atom (possibly negative)
changes only that prime, by a complete-Frobenius exponent.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open LatticeModifications Period _root_.NumberField
open Matrix.GeneralLinearGroup

variable {ι κ J E : Type} [Field E] [NumberField E]

lemma clocks_mul (x y : J → Idele E) (j) :
    clocks (x*y) j = clocks x j + clocks y j := by simp [clocks, add_comm]

/-- Exponential weights taken here with a signed integral exponent per block. -/
def shift {p : Nat.Primes} (w : AbovePrime E p) (n : J → ℤ) (j : J) : Idele E :=
  w.atom ^ n j

lemma clocks_shift {p : Nat.Primes} (w : AbovePrime E p) (n : J → ℤ) (hw : w.val.ramIdx ℚ = 1)
    (j : J) :
    clocks (shift w n) j = - ((n j : ℝ) * (w.val.inertiaDeg ℚ * Real.log p.val)) := by
  simp [clocks, shift, w.time_atom hw]

namespace BandData

open Langlands

variable [Fintype ι] [DecidableEq ι]
variable (D : BandData ι κ J E)

def period (x : J → Idele E) : Period ι := fromAdele (D.moved x)


def scene (x : J → Idele E) : Scene ι E κ := ⟨D.lines, D.period x, D.sheet x⟩

def chart (v : Place E) (x : J → Idele E) : GL ι v.Comp :=
  map (algebraMap _ _) D.lines.coeff *
    map (Adele.eval v).toRingHom (map (Adele.map (algebraMap ℚ E)) (D.moved x))

lemma chart_finite {p : Nat.Primes} (v : AbovePrime E p) (x) :
    D.chart v.val.toPlace x = D.lines.chart v ((D.period x).fin p.val) := by
  unfold chart Lines.chart
  congr 1
  ext i j
  exact Adele.eval_map_rat_finite v _

lemma chart_infinite (v : InfinitePlace E) (x) :
    D.chart v.toPlace x = map (algebraMap _ _) D.lines.coeff *
      map (algebraMap _ _) (D.period x).real⁻¹ := by
  unfold chart period fromAdele
  congr 1
  rw [inv_inv]
  ext i j
  exact Adele.eval_map_rat_infinite v _

lemma moved_mul (x y) : D.moved (x*y) = D.twist x * D.moved y := by
  simp [moved, mul_assoc]

variable [Fintype κ] [Fintype J]

/-- Unramified splitter and split local lattice outside S. -/
structure Suited (S : Finset Nat.Primes) : Prop extends D.Valid where
  base {p : Nat.Primes} (hp : p ∉ S) (v : AbovePrime E p) : (D.scene 1).Good v

variable {D}
lemma Valid.chart_mul (h : D.Valid) (v : Place E) (x y) :
    D.chart v (x*y) = gdiag (fun i => Idele.eval v (D.chars x i)) * D.chart v y := by
  have e : map (algebraMap E v.Comp) D.lines.coeff = map (Adele.eval v).toRingHom D.coeff := by
    ext i j
    exact ((Adele.eval v).commutes _).symm
  unfold chart
  rw [e, moved_mul, map_mul, map_mul, ← mul_assoc, ← map_mul, h.diag,
    map_mul, map_gdiag, mul_assoc]
  rfl

lemma Suited.good_scene {S} (h : D.Suited S) {p : Nat.Primes} (hp : p ∉ S) (v : AbovePrime E p) (x) :
    (D.scene x).Good v := by
  refine ⟨(h.base hp v).unram, ?_⟩
  change D.lines.Splits v ((D.period x).fin p.val)
  obtain ⟨a, ha⟩ := (h.base hp v).splits
  refine ⟨(fun i => Idele.eval v.val.toPlace (D.chars x i)) * a, ?_⟩
  rw [map_mul, ← chart_finite, ← mul_one x, h.toValid.chart_mul, mul_one x,
      chart_finite, same_mul_left]
  exact ha


/-- Dependence only above the current rational slot. -/
lemma Valid.chart_congr (h : D.Valid) {v : Place E} {x : J → Idele E}
    (one : ∀ j (τ : Gal(E/ℚ)), x j (τ • v) = 1)
    (y) : D.chart v (x*y) = D.chart v y := by
  have hc : (fun i => Idele.eval v (D.chars x i)) = 1 := by
    funext i
    unfold chars
    rw [map_prod]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [map_prod]
    refine Finset.prod_eq_one fun τ _ => ?_
    rw [map_pow, Idele.eval_apply, Idele.map_apply _ (show v.restrict τ.toRingHom = τ⁻¹ • v by rfl),
      one, map_one, one_pow]
  rw [h.chart_mul, hc, map_one, one_mul]

lemma Valid.fin_congr (h : D.Valid) (p : Nat.Primes) {x : J → Idele E}
    (one : ∀ j (v : FinPlace E), v.p = p → x j v.toPlace = 1)
    (y) : (D.period (x*y)).fin p.val = (D.period y).fin p.val := by
  obtain ⟨v, hv⟩ := FinPlace.p_surjective (K := E) p
  let w : AbovePrime E p := ⟨v,hv⟩
  have hc : D.chart w.val.toPlace (x*y) = D.chart w.val.toPlace y := by
    apply h.chart_congr
    intro j τ
    rw [Place.smul_finite]
    exact one j _ (by rw [FinPlace.smul_def, FinPlace.p_restrict, w.property])
  rw [chart_finite, chart_finite] at hc
  refine glMap_injective _ ?_ (mul_left_cancel hc)
  exact RingHom.injective _

lemma Valid.real_congr (h : D.Valid) {x : J → Idele E}
    (one : ∀ j (v : InfinitePlace E), x j v.toPlace = 1)
    (y) : (D.period (x*y)).real = (D.period y).real := by
  let v : InfinitePlace E := Classical.arbitrary _
  have hc : D.chart v.toPlace (x*y) = D.chart v.toPlace y := by
    apply h.chart_congr
    intro j τ
    rw [Place.smul_infinite]
    exact one j _
  rw [chart_infinite, chart_infinite] at hc
  exact inv_injective <| glMap_injective _ (algebraMap ℝ v.toPlace.Comp).injective (mul_left_cancel hc)

variable {p : Nat.Primes} (w : AbovePrime E p) (n : J → ℤ)

lemma Valid.fin_shift (h : D.Valid) (x) (q : Nat.Primes) (hqp : q ≠ p) :
    (D.period (shift w n * x)).fin q.val = (D.period x).fin q.val := by
  refine h.fin_congr q ?_ x
  intro j v hv
  have ne : v.toPlace ≠ w.val.toPlace :=
    fun e => hqp (by rw [← hv, Place.finite.inj e, w.property])
  rw [shift, AbovePrime.atom, ← Idele.eval_apply, map_zpow, Idele.eval_apply,
    Idele.single_of_ne ne, one_zpow]

lemma Valid.real_shift (h : D.Valid) (x) :
    (D.period (shift w n * x)).real = (D.period x).real := by
  refine h.real_congr ?_ x
  intro j v
  rw [shift, AbovePrime.atom, ← Idele.eval_apply, map_zpow, Idele.eval_apply,
    Idele.single_of_ne (by exact nofun), one_zpow]

variable [IsGalois ℚ E]

variable (D) in
/-- Effective exponent shift (viewed in conjugate slot). -/
def shrink (v : AbovePrime E p) (σ : Gal(E/ℚ)) (i : ι) : ℤ :=
  ∑ j, ∑ k ∈ Finset.range (v.val.inertiaDeg ℚ),
    n j * D.bands.mult j ((D.lines.perm (v.val.arFrob ℚ ^ k * σ))⁻¹ i)

lemma Valid.chart_shift (h : D.Valid) (v : AbovePrime E p) (hv : v.val.ramIdx ℚ = 1)
    (σ : Gal(E/ℚ)) (hs : σ • w.val = v.val) (x) :
    D.chart v.val.toPlace (shift w n * x) =
      gdiag (fun i => v.pUnit ^ D.shrink n v σ i) * D.chart v.val.toPlace x := by
  rw [h.chart_mul]
  congr 2
  funext i
  unfold chars shrink
  rw [map_prod, zpow_finset_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  simpa only [zpow_mul, zpow_natCast, shift, map_zpow] using
    w.eval_atom v hv (fun τ => n j * D.bands.mult j ((D.lines.perm τ)⁻¹ i)) σ hs

lemma Valid.matches_shift (h : D.Valid) (v : AbovePrime E p) (hv : v.val.ramIdx ℚ = 1)
    (σ : Gal(E/ℚ)) (hs : σ • w.val = v.val) (x) :
    D.lines.Matches v ((D.period x).fin p.val) ((D.period (shift w n * x)).fin p.val)
      (D.shrink n v σ) := by
  rw [Lines.Matches, ← chart_finite, ← chart_finite, h.chart_shift _ _ _ hv _ hs]
  exact Same.refl _

end BandData
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
