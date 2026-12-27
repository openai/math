module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Slope.Link
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Slope.Lift
import Mathlib.RingTheory.HahnSeries.PowerSeries
public import Mathlib.RingTheory.HahnSeries.Summable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.ZeroTest.Interpolation

/-!
The two derivations on ℂ((Q)). They act as expected on
period-one congruence modular expansions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace Slope

open HahnSeries

abbrev LS := HahnSeries ℤ ℂ

/-- Avoid diamond via HahnSeries.powerSeriesAlgebra. -/
scoped instance (priority := high) : Algebra ℂ LS := HahnSeries.instAlgebra

theorem ls_smul (c : ℂ) (b : LS) : c • b = algebraMap ℂ LS c * b := Algebra.smul_def c b

@[no_expose] def inc : CS →ₐ[ℂ] LS := ofPowerSeriesAlg ℤ ℂ

theorem inc_inj : Function.Injective inc := ofPowerSeries_injective

theorem inc_coeff (g : CS) (n : ℕ) :
    (inc g).coeff n = PowerSeries.coeff n g := ofPowerSeries_apply_coeff g n

theorem inc_neg (g : CS) {n : ℤ} (h : n < 0) : (inc g).coeff n = 0 := by
  change (ofPowerSeries ℤ ℂ g).coeff n = 0
  rw [ofPowerSeries_apply]
  apply _root_.HahnSeries.embDomain_of_notMem_range
  rintro ⟨k,rfl⟩
  exact not_lt_of_ge (Int.natCast_nonneg k) h

abbrev LA := inc CA
abbrev LX := inc CX
abbrev LY := inc CY
abbrev LF (a) := inc (CF a)
abbrev Tie (g : LS) := Link LA LX LY g

theorem LF_coeff (a) (n : ℕ) : (LF a).coeff n = a n :=
  (inc_coeff _ _).trans (coeff_F ..)

theorem LF_neg (a) {n : ℤ} (h : n < 0) : (LF a).coeff n = 0 := inc_neg _ h

theorem ind : LinearIndependent ℂ (m3 LA LX LY) := by
  have e : m3 LA LX LY = inc.toLinearMap ∘ C3 :=
    funext fun i => (map_m3 inc _ _ _ i).symm
  rw [e]
  exact ZeroTest.independent.map' _ (LinearMap.ker_eq_bot.mpr inc_inj)

theorem regular {S U : Finset Nat.Primes} {a : ℕ → ℤ} (h : Eigen S U a) :
    Regular LA LX LY (LF a) := ⟨ind, fun e => h.ne (inc_inj (e.trans (map_zero inc).symm))⟩

theorem tie {a : ℕ → ℤ} (dep : ¬ LinearIndependent ℂ (C4 a)) : Nonempty (Tie (LF a)) := by
  apply link
  have e : m4 LA LX LY (LF a) = inc.toLinearMap ∘ C4 a :=
    funext fun i => (map_m4 inc _ _ _ _ i).symm
  rw [e]
  exact fun h => dep (LinearIndependent.of_comp _ h)

/-- Weight and lowering derivations. -/
structure Wheel where
  W : Derivation ℂ LS LS
  L : Derivation ℂ LS LS
  Wa : W LA = 2 * LA
  Wx : W LX = 12 * LX
  Wy : W LY = 12 * LY
  La : L LA = 1
  Lx : L LX = 0
  Ly : L LY = 0

instance : Nonempty Wheel := by
  have : CharZero LS := by
    constructor
    intro m n h
    have : (m:ℂ) = n := (algebraMap ℂ LS).injective (by simpa)
    exact_mod_cast this
  obtain ⟨w,a,x,y⟩ := prescribe ind (2*LA) (12*LX) (12*LY)
  obtain ⟨l,b,h,g⟩ := prescribe ind 1 0 0
  exact ⟨⟨w,l,a,x,y,b,h,g⟩⟩

/-! ## Action on other forms -/

section

/-- Grid of exponents of monomials
X^(d−i) Y^i (X^k)^(d−j) g^(12j). -/
private def index (k d : ℕ) (i : Fin (d+1) × Fin (d+1)) : Quad :=
  ((0,d-i.1.val + k*(d-i.2.val),i.1),12*i.2.val)

private def degree (k : ℕ) (q : Quad) := 12 * uX q + 12 * uY q + k * uF q

private theorem index_degree (k d : ℕ) (i) : degree k (index k d i) = 12*(k+1)*d := by
  simp only [degree,index,uX,uY,uF]
  have t (n : Fin (d+1)) : d-n.val+n.val=d := by omega
  calc
    _ = 12*((d-i.1.val)+i.1.val + k*((d-i.2.val) + i.2.val)) := by ring
    _ = _ := by rw [t,t]; ring

variable {k N : ℕ} {g : ℍ → ℂ}

private theorem index_form (h : IsForm (Gamma N) (k:ℤ) g) {q : Quad} (e : uA q = 0) :
    IsForm (Gamma N) (degree k q) (m4 A X Y g q) := by
  rw [m4,m3,show q.1.1 = 0 from e,pow_zero,one_mul]
  unfold degree uX uY uF
  push_cast
  exact (((formX.mono le_top).pow _).mul ((formY.mono le_top).pow _)).mul (h.pow _)

private theorem pure_tie {b : CS} (e : Expansion b g) (hN : 0 < N)
    (hg : IsForm (Gamma N) (k:ℤ) g) :
    ∃ l : Tie (inc b), ∃ r, ∀ i, uA (l.q i) = 0 ∧ degree k (l.q i) = r := by
  have := NeZero.mk hN.ne'
  let d := Dim.rate N * (12*(k+1)+1)
  let w := 12*(k+1)*d
  let q := index k d
  have inj : Function.Injective q := by
    intro i j h
    simp only [q,index,Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  let v (i) : Dim.M N w := ⟨m4 A X Y g (q i), by
    have t := index_form hg (q:=q i) rfl
    rw [index_degree] at t
    exact t⟩
  have ex (i) : Expansion (m4 CA CX CY b (q i)) (v i) := (exp3 _).mul (e.pow _)
  suffices dep : ¬ LinearIndependent ℂ (fun i => m4 LA LX LY (inc b) (q i)) by
    obtain ⟨l,t⟩ := link_of_family (Q:=fun q => uA q = 0 ∧ degree k q = w)
      inj (fun _ => ⟨rfl,index_degree ..⟩) dep
    exact ⟨l,w,t⟩
  intro l
  have lv : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff] at l ⊢
    intro c z
    have t := congrArg Subtype.val z
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Submodule.coe_zero] at t
    have p := congrArg inc ((Expansion.sum (fun i _ => (ex i).smul (c i))).zero_iff.mpr t)
    simp only [map_sum,map_smul,map_m4,map_zero] at p
    exact l _ p
  obtain ⟨inst,bound⟩ := Dim.forms N w
  have le := lv.fintype_card_le_finrank.trans bound
  simp only [Fintype.card_prod,Fintype.card_fin] at le
  apply not_lt_of_ge le
  calc
    _ ≤ Dim.rate N * ((12*(k+1)+1)*(d+1)) := by
      unfold w
      gcongr
      nlinarith
    _ = d * (d+1) := (mul_assoc ..).symm
    _ < _ := by gcongr; omega

theorem Wheel.form (z : Wheel) {b : CS} (e : Expansion b g) (hN : 0 < N)
    (hg : IsForm (Gamma N) (k:ℤ) g) :
    z.W (inc b) = k * inc b ∧ z.L (inc b) = 0 := by
  rcases eq_or_ne (inc b) 0 with hz|hz
  · simp [hz]
  obtain ⟨l,r,t⟩ := pure_tie e hN hg
  have reg : Regular LA LX LY (inc b) := ⟨ind,hz⟩
  have wt (i) : Link.weight k (l.q i) = r := by
    rw [Link.weight,(t i).1, ← (t i).2,degree]
    push_cast
    ring
  refine ⟨?_,(l.lower_iff _ reg z.La z.Lx z.Ly).mpr
    (fun i j => (t i).1.trans (t j).1.symm)⟩
  rw [(l.weight_iff _ reg z.Wa z.Wx z.Wy k).mpr (fun i j => (wt i).trans (wt j).symm),
    Algebra.smul_def,map_natCast]

end

/-- Expansion of some modular form. -/
def Classic (k : ℕ) (b : LS) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∃ g, IsForm (Gamma N) (k:ℤ) g ∧ ∃ v, Expansion v g ∧ inc v = b

theorem Wheel.classic (z : Wheel) {k b} (h : Classic k b) :
    z.W b = k * b ∧ z.L b = 0 := by
  obtain ⟨N,hN,g,hg,v,e,rfl⟩ := h
  exact z.form e hN hg

/-- Effect of a Q-substitution on the reference triple. -/
structure Compatible (S : LS →ₐ[ℂ] LS) (k : ℂ) : Prop where
  ca : Classic 2 (S LA - k • LA)
  cx : Classic 12 (S LX)
  cy : Classic 12 (S LY)

theorem Compatible.transfer {S : LS →ₐ[ℂ] LS} {k} (h : Compatible S k)
    {b} (l : Tie b) (r : Regular LA LX LY b) (z : Wheel) :
    z.W (S b) = S (z.W b) ∧ z.L (S b) = k • S (z.L b) := by
  obtain ⟨wa,la⟩ := z.classic h.ca
  obtain ⟨wx,lx⟩ := z.classic h.cx
  obtain ⟨wy,ly⟩ := z.classic h.cy
  rw [map_sub,z.W.map_smul,z.Wa,mul_sub] at wa
  push_cast at wa wx wy
  rw [ls_smul,ls_smul,mul_left_comm (algebraMap ℂ LS k),sub_left_inj] at wa
  rw [map_sub,z.L.map_smul,z.La,sub_eq_zero] at la
  constructor
  · rw [← one_mul (S (z.W b))]
    apply l.transfer _ r
    · rw [wa,z.Wa,map_mul,map_ofNat,one_mul]
    · rw [wx,z.Wx,map_mul,map_ofNat,one_mul]
    · rw [wy,z.Wy,map_mul,map_ofNat,one_mul]
  · rw [ls_smul]
    apply l.transfer _ r
    · rw [la,z.La,map_one,ls_smul]
    · rw [lx,z.Lx,map_zero,mul_zero]
    · rw [ly,z.Ly,map_zero,mul_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Slope
