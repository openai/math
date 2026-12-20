module

public import OAI.NumberTheory.EllipticRank.ANG.Mask.Wall
public import OAI.NumberTheory.EllipticRank.Apex.Wind.Rect

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits Spectrum DeskTheory Wind
open scoped NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {P : Setup K S}
variable {α β A : Type} {p : Nat.Primes}
variable {ι : Type} [Fintype ι] {a : Chart S ι} {k : Sector ι}

open DeskTheory.Proof Config Set
open scoped Classical

private def tilt (u : ℝ) (i : ι) (r : ℝ) :=
  r • coord (some i) - u • coord none

variable {u : ℝ}

private lemma tilt_ok (hu : 0 < u) (a : Chart S ι) (i : ι) (r : ℝ) (e : |r| = 1) :
    tilt u i r ≠ 0 ∧ flankFee (frame a) (dual ι (tilt u i r)) ≤ u⁻¹ := by
  let q := dual ι (tilt u i r)
  have eq : q = Scene.xy (-u) (PiLp.single 2 i r) := by
    apply ext_inner_right ℝ
    intro p
    rw [dual_inner]
    simp [tilt, WithLp.prod_inner_apply,Scene.xy,EuclideanSpace.inner_single_left]
    ring
  have fst : q.fst = -u := by rw [eq]; rfl
  have k : ‖q‖^2 = u^2 + 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2,eq]
    simp [Scene.xy,e]
  have lo : u ≤ ‖q‖ := by nlinarith only [k, norm_nonneg q]
  have hi : ‖q‖ ≤ u + 1 := by nlinarith only [k, hu]
  refine ⟨fun n => (norm_pos_iff.mp (hu.trans_le lo)) (by unfold q; rw [n,map_zero]), ?_⟩
  change (1 + q.fst / ‖q‖) / 2 ≤ _
  rw [fst,one_add_div (hu.trans_le lo).ne']

  have qp := hu.trans_le lo
  field_simp
  nlinarith only [lo,hu,hi]

variable [Nonempty ι]

private lemma tilts (hu : 0 < u) (a : Chart S ι)
    (box : k.carrier = rect 0 (fun _ => 2*u)) :
    ∃ N : Finset (Face ι), 0 ∉ N ∧
      (∀ p, p ∈ k.cone ↔ ∀ r ∈ N, r p ≤ 0) ∧
      (∑ r ∈ N, flankFee (frame a) (dual ι r)) ≤ 2*Fintype.card ι*u⁻¹ := by
  let g : Bool × ι → Face ι := fun w => tilt u w.2 (if w.1 then 1 else -1)
  let N := Finset.univ.image g
  have ok (r) (m : r ∈ N) : r ≠ 0 ∧ flankFee (frame a) (dual ι r) ≤ u⁻¹ := by
    obtain ⟨⟨b,i⟩,_,rfl⟩ := Finset.mem_image.mp m
    exact tilt_ok hu a i _ (by cases b <;> simp)
  refine ⟨N, fun m => (ok _ m).1 rfl, fun p => ?_,
    (Finset.sum_le_sum (fun _ m => (ok _ m).2)).trans ?_⟩
  · rw [Sector.cone_rect box]
    have w : p none * (2*u) / 2 = u * p none := by ring
    rw [Finset.forall_mem_image]
    simp [w,g,tilt,abs_le, forall_and]
    constructor
    · rintro ⟨_,l,h⟩; exact ⟨fun i => by linarith only [l i], h⟩
    · rintro ⟨l,h⟩
      refine ⟨nonneg_of_mul_nonneg_right ?_ hu, fun i => by linarith only [l i], h⟩
      let i : ι := Classical.ofNonempty
      linarith only [l i,h i]
  · rw [Finset.sum_const, nsmul_eq_mul]
    have m : N.card ≤ 2 * Fintype.card ι :=
      Finset.card_image_le.trans (by simp)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast m) (by positivity)

variable [WAPI] {C : Costs S K} {L : Kit C}

lemma broaden (hu : 0 < u) (box : k.carrier = rect 0 (fun _ => 2*u))
    (E : Estate L) (x : Desk L.setup α) (a : Chart S ι) :
    ∃ y : Desk L.setup α,
      x.Carries id y id ∧ y.ht ≤ x.ht ∧
      x.e - y.e ≤ 2*Fintype.card ι*u⁻¹ * Real.log (Nat.card α) ∧
      Hue a (Kit.st y) k id ∧ ∀ f, Haze a k y f := by
  obtain ⟨N,n,m,b⟩ := tilts hu a box
  obtain ⟨y,j,h,p,r⟩ := castwalls E x a N n m
  have log : 0 ≤ Real.log (Nat.card α) := by
    rcases Nat.eq_zero_or_pos (Nat.card α) with e | e
    · simp [e]
    exact Real.log_nonneg (by exact_mod_cast e)
  rw [show rangeLog (@id α) = Real.log (Nat.card α) from by simp [rangeLog]] at p
  exact ⟨y,j,h,p.trans (mul_le_mul_of_nonneg_right b log),r⟩

end OAI.NumberTheory.EllipticRank.ANG
