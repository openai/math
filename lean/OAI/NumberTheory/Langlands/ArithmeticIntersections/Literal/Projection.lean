module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Stages
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Roots
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Collar

/-!
# Disk projection of a lifted sheet with a good outer shell
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

open Filter Topology

open BLine Polynomial Study

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
variable {S : Study (Tilt p (Cp p))} {A : S.Star}

lemma alg_shell {r : ℝ} (hr : r < 1) : ∃ a ∈ algField p, r < ‖a‖ ∧ ‖a‖ < 1 := by
  obtain ⟨z,hz,hlt⟩ := NormedField.exists_norm_lt (Cp p) zero_lt_one
  let s := max r 0
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (le_max_right r 0) (max_lt hr zero_lt_one)
  obtain ⟨n,hn,hp⟩ := ((ht.eventually (gt_mem_nhds hz)).and (eventually_gt_atTop 0)).exists
  obtain ⟨x,rfl⟩ := IsAlgClosed.exists_pow_nat_eq z hp
  change s ^ n < ‖x ^ n‖ at hn
  rw [norm_pow] at hn hlt
  have hx : s < ‖x‖ := lt_of_not_ge (fun he => hn.not_ge (by gcongr))
  obtain ⟨a,ha,hd⟩ := exists_alg x ((le_max_right ..).trans_lt hx)
  rw [dist_comm] at hd
  refine ⟨a,ha,?_⟩
  rw [Ultra.norm_eq hd]
  exact ⟨(le_max_left ..).trans_lt hx, lt_of_not_ge fun h => hlt.not_ge (one_le_pow₀ h)⟩

structure Projection (L : Sheet A) where
  center : SheetDom A
  collar : Set (SheetDom A)
  t : SheetDom A → Cp p
  reg : L.Reg t
  over : ∀ᶠ E in stages p, L.Over E t
  norm_t (x) : ‖t x‖ ≤ 1
  P : Polynomial (Cp p)[X]
  monic : P.Monic
  degree_pos : 0 < P.natDegree
  coeff_le : PolyBound₂ P 1
  alg (i j) : (P.coeff i).coeff j ∈ algField p
  equation (x) : (baseEval P (t x)).eval (L.z x) = 0
  surj {a b c} : ‖a‖ ≤ 1 → (baseEval P a).eval b = 0 → (baseEval L.F b).eval c = 0 →
    ∃ x, t x = a ∧ L.z x = b ∧ L.u x = c
  α : Cp p
  α_alg : α ∈ algField p
  s : ℝ
  s_pos : 0 < s
  s_lt : s < 1
  norm_α : ‖α‖ = s
  inner : ‖t center‖ ≤ s
  d : ℝ
  d_pos : 0 < d
  d_le : d ≤ 9/10
  good (x) : s ≤ ‖t x‖ → ‖t x‖ < 1 → x ∈ collar ∧
    d ≤ ‖(derivative (baseEval P (t x))).eval (L.z x)‖

open Pole in
lemma projection (L : Sheet A) (x : SheetDom A)
    (V : Set (BLine K)) (hV : IsOpen V) (hb : ↑A.dom.bd ⊆ V) :
    ∃ π : Projection L, π.center = x ∧ π.collar = {y | pt y.val ∈ V} := by
  obtain ⟨c,hc,hi⟩ := L.offset x
  obtain ⟨d,hd,h⟩ := shell_deriv L hc
  obtain ⟨r,hr,h⟩ := shell_iff.mp ((collar L hV hb c).and h)
  obtain ⟨α,ha,hlo,hhi⟩ := alg_shell (p := p) (max_lt hr hi)
  obtain ⟨hr',hi'⟩ := max_lt_iff.mp hlo
  have n y := T_le L.base (c := c) hc.2 (L.maps y)
  refine ⟨{
    center := x
    collar := {y | pt y.val ∈ V}
    t := fun y => T L.base c (L.z y)
    reg := L.reg_T c
    over := L.over_T hc
    norm_t := n
    P := eqn L.base c
    monic := (Pole.monic _ _).1
    degree_pos := (Pole.monic _ _).2
    coeff_le := fun i j => (L.eqn_mem hc i j).2
    alg := fun i j => (L.eqn_mem hc i j).1
    equation := fun y => (fiber L.base hc.2 (n y)).mpr ⟨L.maps y,rfl⟩
    surj := ?_
    α := α
    α_alg := ha
    s := ‖α‖
    s_pos := (norm_nonneg _).trans_lt hi'
    s_lt := hhi
    norm_α := rfl
    inner := hi'.le
    d := min d (9/10)
    d_pos := by positivity
    d_le := min_le_right ..
    good := ?_
  },rfl,rfl⟩
  · intro a b u ha hb hu
    obtain ⟨hb',rfl⟩ := (fiber L.base hc.2 ha).mp hb
    obtain ⟨y,rfl,rfl⟩ := L.surj hb' hu
    exact ⟨y,rfl,rfl,rfl⟩
  · intro y hlo hhi
    obtain ⟨hy,hd⟩ := h y (hr'.trans_le hlo) hhi
    exact ⟨hy,(min_le_left ..).trans hd⟩

namespace Projection

variable {L : Sheet A} (π : Projection L) {a b c : Cp p}

def region := {x | ‖π.t x‖ ≤ π.s}

def Good (a : Cp p) : Prop := π.s ≤ ‖a‖ ∧ ‖a‖ < 1

lemma d_small : π.d ≤ 1 := π.d_le.trans (by norm_num)

lemma α_ne : π.α ≠ 0 := norm_pos_iff.mp (π.norm_α.symm ▸ π.s_pos)

lemma onto (ha : ‖a‖ ≤ 1) (hb : (baseEval π.P a).eval b = 0) :
    ∃ x, π.t x = a ∧ L.z x = b := by
  have h : 0 < (baseEval L.F b).natDegree :=
    L.degree_pos.trans_eq (L.monic.natDegree_map _).symm
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_root _ (natDegree_pos_iff_degree_pos.mp h).ne'
  obtain ⟨x,hx,hz,-⟩ := π.surj ha hb hc
  exact ⟨x,hx,hz⟩

lemma norm_z (ha : ‖a‖ ≤ 1) (hb : (baseEval π.P a).eval b = 0) : ‖b‖ ≤ 1 := by
  obtain ⟨x,-,rfl⟩ := π.onto ha hb
  exact L.norm_z x

lemma deriv_z (ha : π.Good a) (hb : (baseEval π.P a).eval b = 0) :
    π.d ≤ ‖(derivative (baseEval π.P a)).eval b‖ := by
  obtain ⟨x,rfl,rfl⟩ := π.onto ha.2.le hb
  exact (π.good x ha.1 ha.2).2

lemma deriv_u (ha : ‖a‖ ≤ 1) (hb : (baseEval π.P a).eval b = 0)
    (hc : (baseEval L.F b).eval c = 0) :
    π.d ≤ ‖(derivative (baseEval L.F b)).eval c‖ := by
  obtain ⟨x,rfl,rfl,rfl⟩ := π.surj ha hb hc
  exact π.d_le.trans (L.derivative x)

end Projection

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal
