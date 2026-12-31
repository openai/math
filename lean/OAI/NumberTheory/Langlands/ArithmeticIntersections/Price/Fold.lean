module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Matched

/-!
# Synchronized sampling

One sampling operation in lane coordinates. Combined with a common reduction
factor (accommodating the mesh size), it preserves depth bounds on total
interaction per orbit. Also preserves matched-through criteria with a
controlled factor on the through depth.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open Set Real

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {v : FinPlace K}
    {a b a' b' : Profile Gal(K/ℚ)} {D : ℝ}

local notation "G" => Gal(K/ℚ)

lemma depthBound_iff_lane : DepthBound v a b D ↔
    ∀ (r : Lane v) (s t : Finset (Lane v)), ∀ x ∈ domain v,
      (∀ p ∈ s, r.Linked p ∧ a (p.point x) ≠ 0) →
      (∀ q ∈ t, r.Linked q ∧ b (q.point x) ≠ 0) →
      ∑ p ∈ s, ∑ q ∈ t, (a (p.point x) + b (q.point x))*p.touch ⊥ q x ≤ D := by
  classical
  have inj {x} (hx : x ∈ domain v) : Function.Injective (fun p : Lane v => p.point x) :=
    fun p q e => (p.point_inj q (by simp) hx hx e).2
  constructor
  · intro h r s t x hx hs ht
    let f := fun p : Lane v => p.point x
    refine le_trans ?_ (h (r.point x) (s.image f) (t.image f) ?_ ?_)

    · simp only [f,Finset.sum_image (inj hx).injOn,Lane.touch_bot,le_refl]
    · intro z hz
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨(r.orbit_point_iff p hx hx).mpr ⟨rfl,(hs p hp).1⟩, (hs p hp).2⟩
    · intro z hz
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨(r.orbit_point_iff p hx hx).mpr ⟨rfl,(ht p hp).1⟩, (ht p hp).2⟩
  · intro h z s t hs ht
    obtain ⟨r,x,hx,rfl⟩ := Lane.point_exists v z
    let f := fun p : Lane v => p.point x
    have lift (s : Finset (TimeGroup G)) (hs : ∀ y ∈ s, Orbit v (r.point x) y) :
        ∃ u : Finset (Lane v), u.image f = s := by
      refine ⟨s.preimage f (inj hx).injOn, ?_⟩
      ext y
      rw [Finset.mem_image]
      constructor
      · rintro ⟨p,hp,rfl⟩
        exact Finset.mem_preimage.mp hp
      · intro hy
        obtain ⟨p,w,hw,rfl⟩ := Lane.point_exists v y
        obtain ⟨rfl,-⟩ := (r.orbit_point_iff p hx hw).mp (hs _ hy)
        exact ⟨p,Finset.mem_preimage.mpr hy,rfl⟩

    obtain ⟨u,rfl⟩ := lift s (fun y hy => (hs y hy).1)
    obtain ⟨w,rfl⟩ := lift t (fun y hy => (ht y hy).1)
    refine le_trans ?_ (h r u w x hx ?_ ?_)
    · simp only [f,Finset.sum_image (inj hx).injOn,Lane.touch_bot,le_refl]
    · intro p hp
      obtain ⟨ho,hp⟩ := hs _ (Finset.mem_image_of_mem f hp)
      exact ⟨((r.orbit_point_iff p hx hx).mp ho).2,hp⟩
    · intro p hp
      obtain ⟨ho,hp⟩ := ht _ (Finset.mem_image_of_mem f hp)
      exact ⟨((r.orbit_point_iff p hx hx).mp ho).2,hp⟩

structure Fold (v : FinPlace K) where
  σ : ℝ → ℝ
  c : ℝ
  δ : ℝ
  maps : MapsTo σ (domain v) (domain v)
  close : ∀ x ∈ domain v, dist x (σ x) ≤ δ
  pos : 0 < c
  le_one : c ≤ 1
  small : c ≤ exp (-δ)

namespace Fold

variable (S : Fold v)

def Has (a a' : Profile G) : Prop :=
  ∀ p : Lane v, ∀ x ∈ domain v, a' (p.point x) = S.c * a (p.point (S.σ x))


private lemma touch (p q : Lane v) {x y} (h : dist x y ≤ S.δ) :
    S.c*p.touch ⊥ q x ≤ p.touch ⊥ q y := by
  rw [Lane.touch_exp _ _ _ x,Lane.touch_exp _ _ _ y,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Lane.touch_nonneg ..)
  apply le_trans (mul_le_mul_of_nonneg_right S.small (exp_pos _).le)
  rw [Real.dist_eq,abs_le] at h
  rw [← exp_add,exp_le_exp]
  linarith

lemma depth (ha : S.Has a a') (hb : S.Has b b') (h : DepthBound v a b D) :
    DepthBound v a' b' D := by
  rw [depthBound_iff_lane] at h ⊢
  intro r s t x hx hs ht
  refine le_trans ?_ (h r s t (S.σ x) (S.maps hx) ?_ ?_)
  · refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
    rw [ha _ _ hx,hb _ _ hx,← mul_add, mul_comm S.c,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (add_nonneg (a.nonneg _) (b.nonneg _))
    exact S.touch p q (S.close x hx)
  · intro p hp
    obtain ⟨hl,hp⟩ := hs p hp
    rw [ha _ _ hx] at hp
    exact ⟨hl,right_ne_zero_of_mul hp⟩
  · intro p hp
    obtain ⟨hl,hp⟩ := ht p hp
    rw [hb _ _ hx] at hp
    exact ⟨hl,right_ne_zero_of_mul hp⟩

lemma thin (ha : S.Has a a') (h : ThinOrbits v a) :
    ThinOrbits v a' := by
  intro x y ho hx hy
  obtain ⟨p,s,hs,rfl⟩ := Lane.point_exists v x
  obtain ⟨q,t,ht,rfl⟩ := Lane.point_exists v y
  obtain ⟨rfl,hl⟩ := (p.orbit_point_iff q hs ht).mp ho
  rw [ha p s hs] at hx
  rw [ha q s hs] at hy
  have k := S.maps hs
  have e := h _ _ ((p.orbit_point_iff q k k).mpr ⟨rfl,hl⟩)
    (right_ne_zero_of_mul hx) (right_ne_zero_of_mul hy)
  rw [(p.point_inj q (by simp) k k e).2]

lemma matched (ha : S.Has a a') (hb : S.Has b b') (h : MatchedThrough v a b D) (hp : 0 < D) :
    MatchedThrough v a' b' (S.c*S.c*D) := by
  intro x hx
  obtain ⟨p,s,hs,rfl⟩ := Lane.point_exists v x
  rw [ha _ _ hs] at hx
  obtain ⟨q,-,hle,hk⟩ := h.lane hp (S.maps hs) (right_ne_zero_of_mul hx)
  use q.point s
  rw [hb _ _ hs,ha _ _ hs,← Lane.touch_bot,← mul_sub,mul_assoc S.c,mul_assoc S.c]
  refine mul_le_mul_of_nonneg_left ?_ S.pos.le
  apply le_trans (mul_le_mul_of_nonneg_left hk S.pos.le)
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hle.le)

  exact S.touch p q ((dist_comm ..).trans_le (S.close s hs))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Fold
