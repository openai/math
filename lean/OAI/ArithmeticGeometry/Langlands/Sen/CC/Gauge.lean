module

public import OAI.ArithmeticGeometry.Langlands.Sen.CC.TowerGap
public import OAI.ArithmeticGeometry.Langlands.Sen.CC.Cocycle
import OAI.ArithmeticGeometry.Langlands.Sen.Iterate
import Mathlib.Tactic.NoncommRing

/-!
# Small gauge change

For a coefficient ring and closed subrings L ≤ U, use a gap
property for a selected group element. We are interested especially
in matrix rings.
-/

public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Sen.CC

open NumberTheory.Langlands

section

variable {G R : Type*} [Group G] [NormedRing R] [MulSemiringAction G R]

/-- Gap setup including a working smallness radius δ. -/
structure Setup (g : G) (L U : Subring R) (C δ : ℝ) : Prop where
  gap : Gap (E := R) (diff g) L U C
  iso (x : R) : ‖g • x‖ = ‖x‖
  low : ∀ ⦃x : R⦄, x ∈ L → g • x ∈ L
  high : ∀ ⦃x : R⦄, x ∈ U → g • x ∈ U
  le : L ≤ U
  cl : IsClosed (L : Set R)
  cu : IsClosed (U : Set R)
  ge : 1 ≤ C
  pos : 0 < δ
  lt : C * δ < 1

variable [IsUltrametricDist R] {g : G} {L U : Subring R} {C δ : ℝ}

namespace Setup

variable (h : Setup g L U C δ)
include h

/-- A morphism descends when the objects do. -/
lemma descend {a b x : R} (ha : a ∈ L) (hb : b ∈ L)
    (na : ‖a - 1‖ ≤ δ) (nb : ‖b - 1‖ ≤ δ)
    (hx : x ∈ U) (he : a * g • x = x * b) :
    x ∈ L := by
  have cpos := zero_lt_one.trans_le h.ge
  refine closed_improve h.cl ⟨0, L.zero_mem⟩ (mul_pos cpos h.pos) h.lt fun y hy hr ↦ ?_
  rw [dist_eq_norm] at hr
  let z := y * (b-1) - (a-1) * g • y
  have hz : z ∈ L := L.sub_mem (L.mul_mem hy (L.sub_mem hb L.one_mem))
    (L.mul_mem (L.sub_mem ha L.one_mem) (h.low hy))
  have hn : ‖diff g x - z‖ ≤ δ * ‖x-y‖ := by
    have eq : diff g x - z = (x-y) * (b-1) - (a-1) * g • (x-y) := by
      unfold z
      rw [diff_apply, smul_sub]
      simp only [sub_mul, mul_sub, one_mul, mul_one, he]
      abel
    rw [eq]
    refine sub_le ((norm_mul_le ..).trans ?_) ((norm_mul_le ..).trans ?_)
    · rw [mul_comm δ]
      exact mul_le_mul_of_nonneg_left nb (norm_nonneg _)
    · rw [h.iso]
      exact mul_le_mul_of_nonneg_right na (norm_nonneg _)
  obtain ⟨w, hw, ew⟩ := (h.gap x hx).lower (mul_pos h.pos hr) hz hn
  exact ⟨w, hw, by rwa [dist_eq_norm, dist_eq_norm, mul_assoc]⟩

omit [IsUltrametricDist R] in
private lemma mul_err {a b : R} {r : ℝ} (ha : ‖a‖ ≤ δ) (hb : ‖b‖ ≤ C * r) :
    ‖a * b‖ ≤ (C * δ) * r ∧ ‖b * a‖ ≤ (C * δ) * r := by
  rw [mul_comm C δ, mul_assoc]
  have hrs := mul_le_mul ha hb (norm_nonneg _) h.pos.le
  exact ⟨(norm_mul_le ..).trans hrs, (norm_mul_le ..).trans ((mul_comm ..).trans_le hrs)⟩

/-- Gauge change to descend a small action matrix. -/
lemma gauge [CompleteSpace R] {a : R} (ha : a ∈ U) (na : ‖a - 1‖ ≤ δ / C) :
    ∃ (v : Rˣ), v.val ∈ U ∧ ∃ b ∈ L, ‖b - 1‖ ≤ δ ∧ a * g • v.val = v.val * b := by
  have cpos := zero_lt_one.trans_le h.ge
  have δlt := (le_mul_of_one_le_left h.pos.le h.ge).trans_lt h.lt
  let P (w : R × R) (r : ℝ) :=
    w.1 ∈ U ∧ w.2 ∈ L ∧ ‖w.1 - 1‖ ≤ δ ∧ ‖w.2 - 1‖ ≤ δ ∧
      ‖a * g • w.1 - w.1 * w.2‖ ≤ r
  suffices ∃ w, P w 0 ∧ dist (1,1) w ≤ C * (δ / C) by
    obtain ⟨⟨x,b⟩,⟨hx,hb,nx,nb,e⟩,-⟩ := this
    have hu : ‖1 - x‖ < 1 := by rw [norm_sub_rev]; exact nx.trans_lt δlt
    have hx' : IsUnit x := by simpa using isUnit_one_sub_of_norm_lt_one hu
    exact ⟨hx'.unit, hx, b, hb, nb, sub_eq_zero.mp (norm_le_zero_iff.mp e)⟩
  have : IsUltrametricDist (R × R) := by
    refine ⟨fun x y z ↦ ?_⟩
    simp only [Prod.dist_eq]
    rw [max_max_max_comm]
    exact max_le_max (IsUltrametricDist.dist_triangle_max ..)
      (IsUltrametricDist.dist_triangle_max ..)
  refine iterate P (mul_pos cpos h.pos) h.lt (div_nonneg h.pos.le cpos.le) ?_ _ ?_ ?_
  · have iso : Isometry (fun x : R ↦ g • x) := Isometry.of_dist_eq fun x y ↦ by
      rw [dist_eq_norm, ← smul_sub, h.iso, dist_eq_norm]
    simp only [P, Set.ofPred_and]
    refine (h.cu.preimage continuous_fst.fst).inter ?_
    refine (h.cl.preimage continuous_fst.snd).inter ?_
    refine (isClosed_le (continuous_fst.fst.sub continuous_const).norm continuous_const).inter ?_
    refine (isClosed_le (continuous_fst.snd.sub continuous_const).norm continuous_const).inter ?_
    exact isClosed_le ((continuous_const.mul (iso.continuous.comp continuous_fst.fst)).sub
      (continuous_fst.fst.mul continuous_fst.snd)).norm continuous_snd
  · exact ⟨U.one_mem, L.one_mem, by simpa using h.pos.le, by simpa using h.pos.le, by simpa⟩
  · rintro ⟨x,b⟩ r hr hr' ⟨hx,hb,nx,nb,e⟩
    change ‖x - 1‖ ≤ δ at nx
    change ‖b - 1‖ ≤ δ at nb
    have he : a * g • x - x * b ∈ U :=
      U.sub_mem (U.mul_mem ha (h.high hx)) (U.mul_mem hx (h.le hb))
    obtain ⟨y,hy,z,hz,ee,ny,nz⟩ :=
      (h.gap _ he).upper hr e (mul_pos (mul_pos cpos h.pos) hr)
    have hδ := (le_div_iff₀' cpos).mp hr'
    have nx' : ‖(x-y) - 1‖ ≤ δ := by rw [sub_right_comm]; exact sub_le nx (ny.trans hδ)
    have nb' : ‖(b+z) - 1‖ ≤ δ := by rw [add_sub_right_comm]; exact add_le nb (nz.trans hδ)
    refine ⟨(x-y,b+z), ⟨U.sub_mem hx hy, L.add_mem hb hz, nx', nb', ?_⟩, ?_⟩
    · have eq : a * g • (x-y) - (x-y) * (b+z) =
          (a * g • x - x*b - (diff g y + z))
          - (a-1) * g • y + y * (b-1) - ((x-y)-1) * z := by
        rw [diff_apply, smul_sub]
        noncomm_ring
      rw [eq]
      refine sub_le (add_le (sub_le ee (h.mul_err ?_ ?_).1) (h.mul_err nb ny).2)
        (h.mul_err nx' nz).1
      · exact na.trans (div_le_self h.pos.le h.ge)
      · rwa [h.iso]
    · rw [Prod.dist_eq]
      simp only [dist_eq_norm, sub_sub_cancel, sub_add_cancel_left, norm_neg]
      exact max_le ny nz

end Setup

end

open FF
open scoped Analysis.Langlands.MNA
variable (d : Type) [Fintype d] [DecidableEq d]

section

variable {R K : Type} [CommRing K] [CommRing R] [Algebra K R]

@[expose]
def mats (S : Subalgebra K R) : Subring (Matrix d d R) where
  carrier := {x | ∀ i j, x i j ∈ S}
  zero_mem' _ _ := S.zero_mem
  add_mem' hx hy i j := S.add_mem (hx i j) (hy i j)
  neg_mem' hx i j := S.neg_mem (hx i j)
  one_mem' i j := by by_cases h : i = j <;> simp [Matrix.one_apply, h]
  mul_mem' hx hy i j := S.sum_mem (fun k _ ↦ S.mul_mem (hx i k) (hy k j))

lemma closed_mats [TopologicalSpace R] {S : Subalgebra K R} (hs : IsClosed (S : Set R)) :
    IsClosed (mats d S : Set (Matrix d d R)) := by
  change IsClosed {x : Matrix d d R | ∀ i j, x i j ∈ S}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    hs.preimage (continuous_id.matrix_elem i j)

end

variable [Theory] [Estimates] [AxAPI] [TiltDense]
  {p : ℕ} [hp : Fact p.Prime] {I : Region} [Good I]
  {n b : ℕ} {g : Gp p} {δ : ℝ}

lemma Step.setup (hg : Step g b) (h : High p I n) (pos : 0 < δ)
    (lt : (p : ℝ)^2 * δ < 1) :
    Setup g (mats d (stage p I (n+b))) (mats d (fixed p I)) ((p : ℝ)^2) δ where
  gap := (hg.gap h).diff_matrix d (sq_nonneg _)
  iso := norm_mat_smul g
  low _ hx i j := hg.stable h (hx i j)
  high _ hx i j := smul_mem_fixed (hx i j) _
  le _ hx i j := (h.mono (Nat.le_add_right n b)).le_fixed (hx i j)
  cl := closed_mats d (stage_closed ..)
  cu := closed_mats d closed_fixed
  ge := one_le_pow₀ (pone p).le
  pos := pos
  lt := lt

end OAI.ArithmeticGeometry.Langlands.Sen.CC
