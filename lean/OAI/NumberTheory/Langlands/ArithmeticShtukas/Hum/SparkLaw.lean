module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum.Quell
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum.Spark
public import OAI.NumberTheory.Langlands.Rack.TransferAPI
import OAI.NumberTheory.Langlands.TitsMap
import OAI.NumberTheory.Langlands.LMS.Basic

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum
open Rack
universe u v
variable {C : Ac.{u}} [Tensor C] [Rows C] {S : LMS C} {A B : Row C} {Ω : Type v}
  {J : JensenTest Ω} {g : Gens S Ω} {d : Ω → ℝ} {e : ℝ} {x : Ω → S A}

lemma Glows.after (hx : Glows J g d e x) (F : S A → S B)
    (h0 : F 0 = 0) (hf : Isometry F)
    (hm : ∀ {x}, Mark J S g x → Mark J S g (fun i => F (x i))) :
    Glows J g d e (fun i => F (x i)) := by
  obtain ⟨ξ,r,y,m,deficit,close⟩ := hx
  refine ⟨titsMap F ξ, r, _, hm m, fun i => ?_, fun i => ?_⟩
  · rw [← h0, titsMap_busemann hf]
    exact deficit i
  · rw [titsMap_ray hf, hf.dist_eq]
    exact close i

lemma Spark.pad (hx : Spark J g d e x) (Q : Row C) :
    Spark J g d e (fun i => S.mul (x i) (0 : S Q)) := by
  obtain ⟨R,p,m,h⟩ := hx
  refine ⟨R,p,m, ?_⟩
  simp_rw [← S.act_mulAssoc]
  exact h.after (fun x => S.act _ (S.mul x 0))
    (by rw [S.mul_zero_zero, S.act_zero]) ((S.isometry_act _).comp (S.isometry_mul_left _ _))
    (fun mx => (mx.mul (Mark.const _)).act _)


variable [TransferAPI.{u,v}]

private lemma leg {τ} (hτ : J.Scale τ) (T : Transfer J (S A)) (ξ : Tits (S A)) :
    ∀ r : ℝ, 0 ≤ r →
    T (fun i => ξ.ray 0 (r * τ i)) = ξ.ray 0 (r * τ J.center) := by
  intro r hr
  have d1 (t : ℝ) (ht : 0 ≤ t) : dist (0 : S A) (ξ.ray 0 t) = t * dist ξ 0 := by
    simpa [abs_of_nonneg ht] using ξ.dist_ray 0 (s := 0) le_rfl ht
  have h0 i := mul_nonneg hr (hτ.nonneg i)
  have d2 i : dist (ξ.ray 0 (r * τ i)) (ξ.ray 0 r) =
      (r - r * τ i) * dist ξ 0 := by
    rw [dist_comm, ξ.dist_ray 0 hr (h0 i), abs_of_nonneg]
    exact sub_nonneg.mpr (mul_le_of_le_one_right hr (hτ.le_one i))
  refine (TransferAPI.result T).map_segment
    (HasBound.const 0) (HasBound.const (ξ.ray 0 r))
    (T.map_const _) (T.map_const _) (z := fun i => ξ.ray 0 (r * τ i))
    ?_ ?_ ?_
  · intro i
    rw [d2, d1 _ (h0 i), d1 _ hr]; ring
  · simp_rw [d1 _ (h0 _), mul_comm _ (dist ξ 0)]
    exact J.h.smul_mem _ (J.h.smul_mem r hτ.mem)
  · simp_rw [d2, mul_comm _ (dist ξ 0)]
    exact J.h.smul_mem _ (J.h.sub_mem (J.const_mem _) (J.h.smul_mem r hτ.mem))

variable [NatTransferWorks.{u,v}]

private lemma hush_norm {τ} (hτ : J.Scale τ) {a b : ℝ} (a0 : 0 < a)
    (ha : ∀ i, a ≤ τ i) (b0 : 0 < b) (e0 : 0 ≤ e)
    (hg : Joint J S g)
    (h : Glows J g (fun i => b * τ i) e x) :
    Hush J g x (4*e*(b*τ J.center)) := by
  obtain ⟨ξ,r,y,m,D,N⟩ := h
  have Nt i : dist (ξ.ray (y i) (2*b*τ i)) (x i) ≤ e*(b*τ i) := by
    rw [mul_assoc]; exact N i
  obtain ⟨P,hp⟩ := hg.panel
  let T := P.T.map A
  let u i := ξ.ray (y i) (2*b*τ i)
  obtain ⟨K,hK⟩ := (m.bounded hg).dist_le 0
  have K0 := dist_nonneg.trans (hK J.center)
  have bu i : dist (u i) 0 ≤ 2*b*dist ξ 0 + K := by
    refine (dist_triangle _ (y i) _).trans (add_le_add ?_ (hK _))
    have h0 := mul_nonneg (show 0 ≤ 2*b by positivity) (hτ.nonneg i)
    calc
      _ = 2*b*τ i * dist ξ 0 := by
        simpa [abs_of_nonneg h0] using ξ.dist_ray (y i) h0 (t := 0) le_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) (hτ.le_one i)) dist_nonneg
  have bu' : HasBound u := HasBound.of_dist_le bu
  have bx : HasBound x := by
    refine HasBound.of_dist_le (C := e*b+(2*b*dist ξ 0 + K)) (b := 0) fun i => ?_
    refine (dist_triangle _ (u i) _).trans (add_le_add ?_ (bu i))
    rw [dist_comm]
    exact (Nt i).trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right b0.le (hτ.le_one i)) e0)
  apply hush_of_move hp bx
  rw [dist_comm]
  refine (dist_triangle4 _ (T u) (u J.center) _).trans ?_
  have E : (fun i => e*(b*τ i)) ∈ J.h := J.h.smul_mem e (J.h.smul_mem b hτ.mem)
  suffices dist (T u) (u J.center) ≤ 2*e*(b*τ J.center) by
    rw [dist_comm _ (T u)]
    refine (add_le_add (add_le_add ((TransferAPI.result T).dist_le bu' bx E Nt)
      this) (Nt J.center)).trans ?_
    exact le_of_eq (by ring)
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (mul_nonneg b0.le hτ.pos.le))
  have hy i : dist (y i) 0 ≤ (K/a)*τ i := by
    refine (hK i).trans ?_
    calc
      _ = (K/a)*a := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (ha i) (by positivity)
  refine ((TransferAPI.result T).heat_estimate hτ (fun _ => ξ)
    (fun _ => rfl) (HasBound.const 0) hy (leg hτ T ξ)
    (P.sends_of_mem (m.panel P hp)) (show 0 ≤ 2*b by positivity)).trans ?_
  have R : (fun i => r*(b*τ i)) ∈ J.h := J.h.smul_mem r (J.h.smul_mem b hτ.mem)
  have R2 : (fun i => (r-e^2)*(b*τ i)) ∈ J.h :=
    J.h.smul_mem (r-e^2) (J.h.smul_mem b hτ.mem)
  have upper i : ξ.busemann 0 (y i) ≤ r*(b*τ i) := sub_nonneg.mp (D i).1
  have bs : HasBound (fun i => ξ.busemann 0 (y i)) :=
    (J.bounded R2).mono (J.bounded R)
      (fun i => by rw [sub_mul]; exact sub_le_comm.mp (D i).2) upper
  have A := J.source.mono bs (J.bounded R) upper
  rw [J.harmonic R] at A
  refine le_trans (mul_le_mul_of_nonneg_left ((sub_le_sub_right A _).trans (D J.center).2) ?_)
    (le_of_eq (by ring))
  exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) hτ.pos.le)

/-- An activation-calibrated spark pays four residual units in any probe. -/
lemma Spark.hush (h : Spark J g d e x) (hg : Joint J S g)
    (e0 : 0 ≤ e) (hd : d ∈ J.h) {lo : ℝ} (hl : 0 < lo) (lower : ∀ i, lo ≤ d i) :
    Hush J g x (4*e*d J.center) := by
  obtain ⟨R,p,m,h⟩ := h
  apply hush_unpad hg m
  obtain ⟨b, hb⟩ := (J.bounded hd).upper
  have b0 := hl.trans_le ((lower J.center).trans (hb _))
  let τ i := b⁻¹*d i
  have a := mul_pos (inv_pos.mpr b0) hl
  have la i : b⁻¹*lo ≤ τ i := mul_le_mul_of_nonneg_left (lower i) (by positivity)
  have ht : J.Scale τ := ⟨J.h.smul_mem _ hd, a.trans_le (la _),
    fun i => a.le.trans (la i), fun i => by
      rw [show τ i = d i / b from by unfold τ; ring]
      exact (div_le_one b0).mpr (hb i)⟩
  have E : d = fun i => b*τ i := funext fun i => by unfold τ; field_simp
  rw [E]
  rw [E] at h
  intro _ k l z hl hz
  exact hush_norm ht a la b0 e0 hg h k hl hz

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum
