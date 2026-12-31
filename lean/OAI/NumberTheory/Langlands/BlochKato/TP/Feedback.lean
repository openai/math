module
import OAI.ArithmeticGeometry.Langlands.PadicAlg.PadicBall
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Chime
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Lever

/-!
# Lever feedback: phase annihilation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP
open Function Studio DC Local
variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable (F : Fabric R D) (e : ℝ →+o D) {p : ℕ} [Fact p.Prime]
variable {S T : List (ℝ →+o D)}
variable {K : Set D} {a b c d : D} {s t : ℝ}


namespace Local
open Studio.Fabric

/-- Mesh of lever frequencies. -/
def Lever.Covers (p : ℕ) (T : ℝ) (xs : List (ℝ × ℕ)) : Prop :=
  ∀ b ∈ Set.Icc (T/p) T, ∃ z ∈ xs, z.1 ≤ b ∧ b ≤ 1.01*z.1

namespace Lever

open ArithmeticGeometry.Langlands

def feedback {S : Type*} [Ring S] (op : ℕ → Nib Intpt → S) (xs : List (ℝ × ℕ)) : S :=
  (xs.map (fun z => 2^z.2 - build op z.1 z.2)).prod

theorem map_feedback {S S' : Type*} [Ring S] [Ring S'] (f : S →+* S')
    (op : ℕ → Nib Intpt → S) (xs) :
    f (feedback op xs) = feedback (fun i m => f (op i m)) xs := by
  simp [feedback,map_list_prod,List.map_map,Function.comp_def,map_build,map_ofNat]

theorem p_dvd_nat (n : ℕ) :
    (p : Light p) ∣ (n : Light p) - Light.teich (n : TiltO p) := by
  rw [← Light.red_eq_zero, map_sub, Light.red_teich, map_natCast, map_natCast, sub_self]

theorem sharp_nat (n : ℕ) :
    ‖(n : Cp p) - Tilt.sharp (n : TiltO p).val‖ ≤ (p:ℝ)⁻¹ := by
  let x : Ray p := Classical.ofNonempty
  have t := map_dvd ((Ainf.theta p (Cp p)).comp (Steps.eval x)) (p_dvd_nat (p:=p) n)
  rw [map_natCast,map_sub,map_natCast,RingHom.comp_apply] at t
  change _ ∣ _ - Ainf.theta p (Cp p) (WittVector.teichmuller p (n : TiltO p)) at t
  rw [Ainf.theta_teichmuller, PadicAlg.p_dvd] at t
  exact t

def jaunt (p : ℕ) [Fact p.Prime] (j : ℤ) (a : ℝ) (ha : 0 < a) (L : ℕ) : JumpData p where
  i := x a
  j := j
  l := 0
  w := w a
  l' := lo a
  w' := span a
  r := w a
  z := 2^L
  c := 2^L
  fits := by
    have e := aperture_pos (x a)
    unfold FitsMark w
    exact ⟨le_rfl, by linarith, by linarith⟩
  fits' := fits ha

theorem jaunt_good (j : ℤ) (a : ℝ) (ha : 0 < a) (L : ℕ)
    {d : ℝ} (hd : d ≤ a/20) (y : Ray p)
    (hl : a ≤ beat j y) (hu : beat j y ≤ 1.03*a) :
    (jaunt p j a ha L).Good d y := by
  have h := (aperture_bound ha).2
  constructor
  · change lo a < 0 + beat j y
    unfold lo
    linarith
  · change 0 + w a + beat j y < lo a + span a
    unfold w lo span
    linarith
  · change span a < beat j y - d
    unfold span
    linarith
  · change w a < beat j y - d
    unfold w
    linarith
  · change ‖y.face.eval (2^L) - Tilt.sharp (2^L : TiltO p).val‖ ≤ _
    rw [map_pow, map_ofNat]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using sharp_nat (p:=p) (2^L)

theorem slab_pick {T d : ℝ} (hT : 0 < T) (hd : d ≤ T/(100*p))
    {xs} (cov : Covers p T xs)
    {K : GField} {s : Finset ℝ} (i : Slab p K s)
    (mesh : i.hi - i.lo ≤ Real.log 1.01) :
    ∃ z ∈ xs, ∃ ha : 0 < z.1, ∃ j, ∀ y ∈ i.tile, (jaunt p j z.1 ha z.2).Good d y := by
  have gp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp := lt_trans zero_lt_one gp
  let r := Real.exp (-i.hi)
  have hr := Real.exp_pos (-i.hi)
  obtain ⟨j,hj,hj'⟩ := exists_mem_Ico_zpow (div_pos hT hr) gp
  rw [le_div_iff₀ hr] at hj
  rw [div_lt_iff₀ hr,zpow_add_one₀ hp.ne', mul_right_comm] at hj'
  let b := (p:ℝ)^j * r
  have hb : T/p ≤ b := (div_le_iff₀ hp).mpr hj'.le
  obtain ⟨z,hz,zl,zu⟩ := cov b ⟨hb,hj⟩
  have ha : 0 < z.1 := by linarith [div_pos hT hp]
  have hd' : d ≤ z.1/20 := by
    rw [mul_comm, ← div_div] at hd
    linarith
  refine ⟨z,hz,ha,j,fun y hy => jaunt_good _ _ _ _ hd' _ ?_ ?_⟩
  · exact zl.trans (mul_le_mul_of_nonneg_left (i.speed_mem hy).1.le (by positivity))
  · have hi : Real.exp (-i.lo) ≤ r * 1.01 := by
      rw [← Real.exp_log (show 0 < (1.01:ℝ) by norm_num)]
      unfold r
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith
    calc
      beat j y ≤ (p:ℝ)^j * (r * 1.01) :=
        mul_le_mul_of_nonneg_left ((i.speed_mem hy).2.trans hi) (by positivity)
      _ = b * 1.01 := (mul_assoc ..).symm
      _ ≤ _ := by linarith

theorem scalar_jaunt {S : Type*} [Ring S] {op : ℕ → Nib Intpt → S} (hp : PenRel op)
    (φ : Light p →+* S) (killed : (p : S) = 0) (U : Sector p)
    (hq : ∀ i n, Commute (φ U.ind) (op i n))
    (j : ℤ) (a : ℝ) (ha : 0 < a) (L : ℕ)
    (h : φ U.ind * (jaunt p j a ha L).left op =
      φ (U.ind * Light.teich (jaunt p j a ha L).value) * (jaunt p j a ha L).right op) :
    φ U.ind * build op a L = φ U.ind * 2^L := by
  let J := jaunt p j a ha L
  have val : φ (Light.teich J.value) = 2^L := by
    have e := map_dvd φ (p_dvd_nat (2^L))
    rw [map_natCast,killed,zero_dvd_iff,map_sub,map_natCast,
      sub_eq_zero,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat] at e
    rw [e]
    change φ (Light.teich (wind j (2^L))) = _
    rw [map_pow,map_ofNat]
  have clip : (jaunt p j a ha L).clip op = op (x a) (.read 0 (w a)) := by
    simp [JumpData.clip,jaunt,hp.bot]
  rw [JumpData.left,JumpData.right,clip,map_mul,val, mul_assoc] at h
  apply scalar hp a L _ (hq _)
  simp only [jaunt,hp.cross] at h
  exact h

lemma feedback_zero {S : Type*} [Ring S] (op : ℕ → Nib Intpt → S)
    (Q : S) (hc : ∀ xs, Commute Q (feedback op xs)) {xs}
    {z} (hz : z ∈ xs) (he : Q * build op z.1 z.2 = Q * 2^z.2) :
    Q * feedback op xs = 0 := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hz
  have a : Q * ((2 ^ z.2 - build op z.1 z.2) * feedback op r) = 0 := by
    rw [← mul_assoc,mul_sub,he,sub_self,zero_mul]
  rw [feedback,List.map_append,List.prod_append,List.map_cons,List.prod_cons,← mul_assoc]
  change Q * feedback op l * ((2 ^ z.2 - build op z.1 z.2) * feedback op r) = 0
  rw [(hc l).eq,mul_assoc,a,mul_zero]

end Lever

namespace Act
open Lever

variable {F} {G : Globe} {n : Pin →+o D} {A : Act G F n}
variable {l : Lit p F (timer p n)} {cl : Clear F n}

theorem Jump.feedback_zero (h : A.Jump cl l) (bright : A.Bright l)
    {T d : ℝ} (hT : 0 < T) (hd : 0 ≤ d) (hs : d ≤ T/(100*p))
    {xs} (cov : Lever.Covers p T xs)
    (guard : F.Guard K (timer p n d))
    (kill : (p : F.Op F K 0) = 0)
    {P} (hp : 0 ≤ n P) (cost : G.pays (feedback G.op xs) P) :
    A.op cost K = 0 := by
  let U : Spot p := ⊤
  have k : Focus F n U K := ⟨d,hd,guard⟩
  let val ys := feedback (G.opAt U) ys
  have map ys : A.here cl k (val ys) = feedback (A.pen cl k) ys :=
    map_feedback (A.here cl k) _ _
  suffices e : feedback (A.pen cl k) xs = 0 by
    have vx : (val xs : G.S) = feedback G.op xs :=
      map_feedback (G.subring U).subtype _ _
    revert cost
    rw [← vx]
    intro cost
    rw [← A.here_pay cl k (val xs) cost hp,map,e,Op.pay_zero]
  obtain ⟨s,-,mesh⟩ := Slab.exists_mesh p (Real.log_pos (show 1 < (1.01:ℝ) by norm_num))
  let φ := l.operator k.allSeen
  rw [← one_mul (feedback _ _), ← map_one φ, ← Slab.sum_ind p ⊥ s,map_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨z,hz,ha,j,hg⟩ := slab_pick hT hs cov i (mesh s le_rfl _ _)
  refine Lever.feedback_zero _ _ (fun ys => ?_) hz ?_
  · rw [← map]
    exact ((bright.here cl k _).operator_comm _ _).symm
  · exact scalar_jaunt (A.pen_rel cl k) φ kill i.tile
      (fun m r => ((bright.pen cl k m r).operator_comm _ _).symm)
      j z.1 ha z.2 (h.guard hd guard hg)

end Act
end Local

namespace Studio.Spools

variable (M : Coef)

theorem op_kill (S : Spools R D) (K) (n : ℕ) (h : ∀ x : M, n • x = 0) :
    (n : (S.F M).Op (S.F M) K 0) = 0 := by
  refine Fabric.Op.ext_diag fun d => ?_
  rw [← Fabric.Op.diagRing_apply,map_natCast,Fabric.Op.zero_diag,← nsmul_one]
  have e : n • AddMonoidHom.id M = 0 := AddMonoidHom.ext h
  have v := congrArg (fun f => S.slot f K d) e
  rw [S.slot_nsmul,S.slot_id,S.slot_zero] at v
  exact v

end Studio.Spools

namespace Local.Chimes

variable {S : Spools R D} {n : ℕ → Pin →+o D} {G : ℕ → Globe}
variable {C : Carillon S n G} (L : Chimes C)

include L

/-- Integral feedback operator vanishes on a slot guarded along a short
window, mod p, with no ambition of uniformity as p varies except in
the frequency coverage criterion. -/
theorem feedback_zero (i) {M : Coef} (kill : ∀ x : M, p • x = 0)
    {T d : ℝ} (hT : 0 < T) (hd : 0 ≤ d) (hs : d ≤ T/(100*p))
    {xs} (cov : Lever.Covers p T xs)
    (guard : (S.F M).Guard K (timer p (n i) d))
    {P} (hp : 0 ≤ n i P)
    (cost : (G i).pays (Lever.feedback (G i).op xs) P) :
    (C.act i M).op cost K = 0 :=
  (L.jump p i M kill).feedback_zero (L.bright i i _) hT hd hs cov guard
    (S.op_kill M K p kill) hp cost
