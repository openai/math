module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Ostinato.Play

/-!
# Parameters for perturbations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter NumberField Thin Film
open scoped Topology ENNReal RealInnerProductSpace
open Real (log exp)

set_option autoImplicit false

open Ridge
namespace Ostinato
variable (s : Ostinato)

/-- Smallest frequency/axis-scale, lower bound. -/
def bpm := exp (-4) / 10^10

lemma bpm_pos : 0 < bpm := by unfold bpm; positivity

lemma speed {u : ℝ} (_hu : 0 < u) (ha : u * exp (-4) ≤ s.a) (i : Keys) :
    u ≤ s.mint.a i * bpm⁻¹ := by
  have k : u * bpm ≤ s.mint.a s.mint.root := by
    simp [mint,bpm,start,slotCount]
    linarith [s.ha]
  rw [← div_eq_mul_inv, le_div_iff₀ bpm_pos]
  by_cases h : i = s.mint.root
  · exact h ▸ k
  · exact k.trans (s.mint.lt h).le

def octaves := Fintype.card Keys * bpm⁻¹ * 100

lemma pads {u : ℝ} (hu : 0 < u) (ha : u * exp (-4) ≤ s.a) (G) :
    u * s.mint.pad G ≤ s.C.arch * (octaves * exp (-G)) := by
  rw [Mint.pad,Finset.mul_sum]
  have h : ∀ i : Keys, u * (1/s.mint.a i) ≤ bpm⁻¹ := by
    intro i
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (s.mint.ha i),mul_comm]
    exact s.speed hu ha i

  refine le_trans (b := ∑ _i : Keys, s.mint.C.arch * (bpm⁻¹ * (100 * exp (-G))))
    (Finset.sum_le_sum fun i _ => ?_) ?_
  · rw [mul_left_comm,← mul_assoc u]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h _) (by positivity))
      s.mint.C.arch_pos.le
  · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,octaves,
      show s.mint.C = s.C from rfl]
    exact le_of_eq (by ring)

lemma fine {u : ℝ} (hu : 0 < u) (ha : u * exp (-4) ≤ s.a)
    (k : s.P.d * (s.t:ℝ) * (octaves * exp (-(s.D * log 2))) ≤ s.loss) :
    u * (s.count * s.mint.pad (s.D * log 2)) ≤ s.loss * s.C.arch := by
  rw [mul_left_comm,s.count_eq,Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_left (s.pads hu ha _) (by positivity)).trans ?_
  linear_combination mul_le_mul_of_nonneg_left k s.C.arch_pos.le

lemma price {u : ℝ} (hu : 0 < u) (ha : u * exp (-4) ≤ s.a) :
    u * s.mint.rate ≤ 10 * s.D * log 2 * bpm⁻¹ := by
  let i := s.mint.root
  have h : 10 * s.D * log 2 = s.mint.Z i := by simp [Mint.Z,mint,i]
  rw [Mint.rate,h,← mul_div_assoc,mul_comm u, div_le_iff₀ (s.mint.ha _),
    mul_assoc (s.mint.Z i), mul_comm _ (s.mint.a _)]
  exact mul_le_mul_of_nonneg_left (s.speed hu ha i) (s.mint.Zpos _).le

end Ostinato

private lemma tempo_ratio : exp 0.61 ≤ 1.85 := by
  apply (Real.exp_bound' (by norm_num) (by norm_num) (n := 4) (by decide)).trans
  norm_num [Finset.sum_range_succ,Nat.factorial]

namespace Mesa
variable (m : Mesa)
open Ostinato

lemma perturb [VerticalSystem] [SaveAPI] {V : Venue}
    (T : Teller V) (land : m.P.F ∈ V.fields) (acc : T.Access m.P) (look : m.Look V)
    {u g : ℝ} (hu : 0 < u) (r n k t D : ℕ) (hk : 0 < k) (two : 0 < t → m.q.val = 2)
    (hd : 0 < D)
    {W B G : ℝ} (ww : 0 ≤ W) (pay : Film.Payload m.params k r n t D g W)
    (width : W + 5 ≤ B)
    (fee : m.P.d * (t:ℝ) * (octaves * exp (-(D * log 2))) ≤ k * exp (-g))
    (price : 0 < t → 10 * D * log 2 * bpm⁻¹ ≤ G) :
    Perturb (T.pack m.P m.o) m.P.d m.M u m.q r k n t g (k*exp (-g)) B G := by
  intro x y hx hxy _ h low high N Y Z hy hz ε he
  have ba : u*exp y ≤ 1.85*(u*exp x) := by
    rw [mul_left_comm 1.85]
    apply mul_le_mul_of_nonneg_left _ hu.le
    rw [← div_le_iff₀ (Real.exp_pos x), ← Real.exp_sub]
    exact (Real.exp_le_exp.mpr h).trans tempo_ratio

  let s : Ostinato := ⟨m,_,_,by positivity,
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hxy) hu,ba,k,hk,r,n,t,two,D,hd,g,W,ww,pay⟩
  have ha : u*exp (-4) ≤ s.a := by dsimp [s]; gcongr
  have le Y : low Y ↔ s.low.Has T Y := by
    unfold low Ridge.broad Teller.pack
    rw [forall_prop_of_true (show m.M < 2*m.M from m.C.lt)]
    simp only [Ostinato.low,s,C,Cone.broad,sub_eq_add_neg,Real.exp_add,mul_assoc]
  have eq M Z : high M Z ↔ Leaf.Has { s.high with N := M } T Z := by
    unfold high Ridge.broad Teller.pack
    rw [forall_prop_of_true (show m.M < 2*m.M from m.C.lt)]
    simp only [Ostinato.high,s,C,Cone.broad,mul_assoc]
  obtain ⟨Y',Z',loss,ly,hz',res⟩ := s.cadence land acc look hu (s.fine hu ha fee)
    (fun ht => (s.price hu ha).trans (price ht)) ((le Y).mp hy) ((eq _ _).mp hz) he
  simp_rw [← le] at ly
  refine ⟨s.stretch * s.N,Y',Z',loss,mul_pos s.stretch_pos s.posN,dvd_mul_left ..,
    ?_,ly,(eq _ _).mpr hz',res⟩
  rw [Nat.cast_mul,Real.log_mul (by exact_mod_cast s.stretch_pos.ne')
    (by exact_mod_cast s.posN.ne'),add_comm]
  exact add_le_add le_rfl (s.stretch_le.trans width)

structure Playable {O : Type} [CommRing O] (P : Params O) (K : ℝ) : Prop where
  lower : 1 ≤ K
  play {g : ℝ} : 100 ≤ g → ∀ {j : ℕ}, 0 < j →
    let L := P.p^j
    (∀ r n : ℕ, 0 < r → Film.Payload P L r n 0 0 g (K*L*g)) ∧
    (P.p = 2 →
      ∃ t : ℕ, L*g ≤ (t : ℝ) ∧ (t : ℝ) ≤ K*L*g ∧
      ∀ D : ℕ, K*g ≤ D → ∀ᶠ n in atTop, Film.Payload P L 1 n t D g K)

private lemma reset {r n k : ℕ} {g W}
    (h : Film.Payload m.params k r n 0 0 g W) :
    Film.Payload m.params k r n 0 1 g W := by
  intro a b ha hb ba Ω R low u hlow
  have : IsEmpty (Columns m.params 0) := ⟨fun j => Fin.elim0 j.2⟩
  simpa using h ha hb ba R low u hlow


variable [VerticalSystem] [SaveAPI] {V : Venue} {K C : ℝ}

lemma plain (T : Teller V) (land : m.P.F ∈ V.fields) (acc : T.Access m.P) (look : m.Look V)
    (h : Playable m.params K) (hc : K+5 ≤ C)
    {u g} (hu : 0 < u) (hg : 100 ≤ g) {r j n : ℕ} (hr : 0 < r) (hj : 0 < j) :
    let k := m.q.val^j
    Perturb (T.pack m.P m.o) m.P.d m.M u m.q r k n 0 g (k*exp (-g)) (C*k*g) 0 := by
  intro k
  have kn : 0 < k := pow_pos m.q.prop.pos _
  have kr : 1 ≤ (k:ℝ) := by exact_mod_cast kn
  have hk := h.lower
  have gp : 0 < g := by linarith
  refine m.perturb T land acc look hu _ _ _ 0 1 kn (by simp) Nat.one_pos
    (W := K*k*g) (by positivity) (m.reset ((h.play hg hj).1 _ _ hr))
    ?_ (by simp; positivity) (by simp)
  linear_combination (mul_le_mul_of_nonneg_right hc
    (show 0 ≤ k*g by positivity)) + 5* (one_le_mul_of_one_le_of_one_le kr
      (show 1 ≤ g by linarith))

def pace (d K : ℝ) := max K ((1+d*K*octaves) / log 2)

def margin (d K : ℝ) := max (K+5) (10*(pace d K + 1)*log 2*bpm⁻¹)

lemma marked (T : Teller V) (land : m.P.F ∈ V.fields) (acc : T.Access m.P) (look : m.Look V)
    (h : Playable m.params K) (hc : margin m.P.d K ≤ C)
    (two : m.q.val = 2)
    {u g} (hu : 0 < u) (hg : 100 ≤ g) {j : ℕ} (hj : 0 < j) :
    let k := m.q.val^j
    ∃ t : ℕ, k*g ≤ (t : ℝ) ∧ ∀ᶠ n in atTop, Perturb (T.pack m.P m.o) m.P.d m.M u m.q 1 k n t
      g (k*exp (-g)) C (C*g) := by
  intro k
  have kn : 0 < k := pow_pos m.q.prop.pos _
  have hk := h.lower
  have gp : 0 < g := by linarith
  have lp : 0 < log 2 := Real.log_pos (by norm_num)
  have bp := bpm_pos
  have on : 0 ≤ octaves := by unfold octaves; positivity
  let d := pace m.P.d K
  let D := ⌈d*g⌉₊
  have kd : K ≤ d := le_max_left ..
  have dp : 0 < d*g := mul_pos (by linarith) gp
  obtain ⟨t,tlo,ht,pt⟩ := (h.play hg hj).2 two
  refine ⟨t,tlo,(pt D ((mul_le_mul_of_nonneg_right kd gp.le).trans
    (Nat.le_ceil _))).mono (fun n pn => ?_)⟩
  refine m.perturb T land acc look hu _ _ _ _ D kn (fun _ => two)
    (Nat.ceil_pos.mpr dp) (by linarith) pn ((le_max_left ..).trans hc) ?_ (fun _ => ?_)

  · rw [← mul_assoc, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _),mul_assoc (k:ℝ),← Real.exp_add]
    have dd : 1 + m.P.d * K * octaves ≤ d * log 2 :=
      (div_le_iff₀ lp).mp (le_max_right ..)
    have fee : m.P.d * K * octaves * g ≤ exp (-g + D * log 2) := by
      linear_combination Real.add_one_le_exp (-g + D * log 2) +
        mul_le_mul_of_nonneg_right dd gp.le +
        mul_le_mul_of_nonneg_right (Nat.le_ceil (d*g)) lp.le
    change (t:ℝ) ≤ K*k*g at ht
    linear_combination
      mul_le_mul_of_nonneg_left ht (show 0 ≤ m.P.d * octaves by positivity) +
      mul_le_mul_of_nonneg_left fee (show 0 ≤ (k:ℝ) by positivity)
  · have dd : (D:ℝ) ≤ (d+1)*g :=
      (Nat.ceil_lt_add_one dp.le).le.trans (by linarith)
    have dd' : 10*(d+1)*log 2*bpm⁻¹ ≤ C := (le_max_right ..).trans hc
    linear_combination
      mul_le_mul_of_nonneg_left dd (show 0 ≤ 10*log 2*bpm⁻¹ by positivity) +
      mul_le_mul_of_nonneg_right dd' gp.le

end Mesa

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
