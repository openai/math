module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Polar
import Mathlib.Analysis.Convex.Join
import OAI.NumberTheory.RankCircuits.PriceGeometry.Assembly

/-!
# Coning off an apex

If distances in an Ice between all points of a flat, and those to an apex,
agree with the Euclidean model, widths on flat+apex are exact Gaussian
(model apex off-flat here). We fill the convex join, proving distance rigidity.
-/

noncomputable section

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.RankCircuits
open scoped Classical RealInnerProductSpace
open OAI.NumberTheory.HeckeWeil.T (width)

namespace OAI.NumberTheory.BSD.RADCOM.TPM.Ice

variable {S : Type} (p : Ice S ℚ)

attribute [local instance] Geo.geometry

public lemma cat {a b c : S} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h : p.Between t a b c) (z : S) :
    p.dist c z ^ 2 ≤ (1-t)*p.dist a z ^ 2 + t*p.dist b z ^ 2 - t*(1-t)*p.dist a b ^ 2 :=
  Price.Geometry.cat p.price ht h z

lemma d_eq {W : Finset S → ℝ} (r : Price W (trivAV ℚ)) (x y : S) :
    (ofPrice r).dist x y = r.d x y :=
  ofPrice_width r (Finset.insert_nonempty ..)

public lemma fill {I : Type} (a b : I → S) (t : I → ℝ)
    (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (T : Type) (q : Ice T ℚ) (g : S → T) (z : I → T),
      (∀ s, (q.pull g).width s = p.width s) ∧
      (∀ x y, q.dist (g x) (g y) = p.dist x y) ∧
      ∀ i, q.Between (t i) (g (a i)) (g (b i)) (z i) := by
  obtain ⟨_,r,hr,h⟩ := Price.Geometry.insert_many p.price a b t ht
  have W (s) : ((ofPrice r).pull Sum.inl).width s = p.width s :=
    congrArg (fun x => WithBot.unbotD 0 x / Real.log 2) (hr _ _)
  refine ⟨_,ofPrice r,Sum.inl, Sum.inr,W,fun x y => ?_,fun i => ?_⟩
  · rw [← QPrice.pull_dist, QPrice.dist_eq,QPrice.dist_eq,W]
  · simp only [Between, d_eq]
    exact h i

public lemma zero_eq {x y : S} (h : p.dist x y = 0) (z : S) :
    p.dist x z = p.dist y z := by
  linarith only [p.dist_comm x y, h, p.dist_triangle x y z, p.dist_triangle y x z]

-- Compare Screen.Chart.quad.
lemma quad (A x B y : S) :
    p.dist A y ^ 2 + p.dist B x ^ 2 - p.dist x y ^ 2 -
      2 * (p.dist A x * p.dist B y) ≤ p.dist A B ^ 2 := by
  rcases (p.dist_nonneg A x).eq_or_lt with ha|ha
  · rw [← ha, p.zero_eq ha.symm, p.zero_eq ha.symm, p.dist_comm x B]
    linarith
  rcases (p.dist_nonneg B y).eq_or_lt with hb|hb
  · rw [← hb, p.zero_eq hb.symm, p.dist_comm y x, p.dist_comm A B, p.zero_eq hb.symm, p.dist_comm A y]
    linarith
  let t := p.dist B y / (p.dist A x + p.dist B y)
  have t0 : 0 < t := by unfold t; positivity
  have t1 : t < 1 := (div_lt_one (by positivity : 0 < p.dist A x + p.dist B y)).mpr (by linarith)
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨t0.le,t1.le⟩
  obtain ⟨T,q,g,z,-,hd,h⟩ := p.fill (fun i => cond i y B) (fun i => cond i A x) (fun _ => t) (fun _ => ht)
  have c := q.cat ht (h true) (z false)
  have a := q.cat ht (h false) (g y)
  have b := q.cat ht (h false) (g A)
  simp only [cond, hd] at a b c
  rw [q.dist_comm (g y), q.dist_comm (g A), p.dist_comm y A] at c
  rw [p.dist_comm B A, p.dist_comm x A] at b
  have u : (t*p.dist A x - (1-t)*p.dist B y)^2 = 0 := by unfold t; field_simp; ring
  have ts := sub_pos.mpr t1
  apply le_of_mul_le_mul_left _ (mul_pos t0 ts)
  linear_combination c + (1-t) * a + t * b + u + sq_nonneg (q.dist (z true) (z false))

open AffineMap (lineMap)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma stewart (x y z : E) (t : ℝ) :
    dist (lineMap x y t) z ^ 2 =
      (1-t)*dist x z ^ 2 + t*dist y z ^ 2 - t*(1-t)*dist x y ^ 2 := by
  simp only [AffineMap.lineMap_apply_module, dist_eq_norm, ← real_inner_self_eq_norm_sq,
    inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  simp only [real_inner_comm]
  ring

variable {f : E → S} (flat : ∀ x y, p.dist (f x) (f y) = dist x y)
include flat

public lemma between_flat (x y : E) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    p.Between t (f x) (f y) (f (lineMap x y t)) := by
  simp only [Between, flat]
  rw [dist_comm x (lineMap x y t), dist_lineMap_left, dist_lineMap_right,
    Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  exact ⟨rfl,rfl⟩

lemma snug (Y : S) (v : E) (r : ℝ)
    (le : ∀ x, p.dist (f x) Y ^ 2 ≤ dist x v ^ 2 + r)
    (o : E) (eq : p.dist (f o) Y ^ 2 = dist o v ^ 2 + r) (x : E) :
    p.dist (f x) Y ^ 2 = dist x v ^ 2 + r := by
  let y := o+o-x
  have e : lineMap x y (1/2 : ℝ) = o := by rw [AffineMap.lineMap_apply_module]; dsimp [y]; module
  have ht : (1/2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have c := p.cat ht (p.between_flat flat x y ht) Y
  rw [e, eq, flat, ← e, stewart] at c
  exact le_antisymm (le x) (by linarith only [c,le y])

omit flat

@[expose] public def low (x : E) : Duet E ℝ := .toLp _ (x,0)

omit [InnerProductSpace ℝ E] in
public lemma low_dist_sq (x : E) (a : Duet E ℝ) :
    dist (low x) a ^ 2 = dist x a.fst ^ 2 + a.snd ^ 2 := by
  simp [Duet.dist_sq, low]

def chord (f : E → S) (Y : S) (A a : Duet E ℝ) (y : S) : Prop :=
  ∃ x, ∃ t ∈ Set.Icc (0:ℝ) 1, a = lineMap (low x) A t ∧ p.Between t (f x) Y y

variable {p} {Y y z : S} {A a b : Duet E ℝ}
variable (hi : ∀ x, p.dist (f x) Y ^ 2 = dist (low x) A ^ 2)

lemma chord.abs_mul (h : p.chord f Y A a y) (k : p.chord f Y A b z) :
    |a.snd| * |b.snd| = a.snd * b.snd := by
  obtain ⟨x,t,⟨ht,-⟩,rfl,-⟩ := h
  obtain ⟨w,u,⟨hu,-⟩,rfl,-⟩ := k
  rw [← abs_mul]
  apply abs_of_nonneg
  simpa [AffineMap.lineMap_apply_module, low] using
    (show 0 ≤ t * A.snd * (u * A.snd) by
      rw [show t * A.snd * (u * A.snd) = t * u * A.snd^2 by ring]; positivity)

include hi flat

lemma chord.near (h : p.chord f Y A a y) (w) :
    p.dist (f w) y ^ 2 = dist (low w) a ^ 2 := by
  obtain ⟨x,t,ht,rfl,h⟩ := h
  rw [low_dist_sq]
  refine p.snug flat y _ _ (fun v => ?_) x ?_ w
  · rw [← low_dist_sq, dist_comm, stewart, p.dist_comm]
    refine (p.cat ht h _).trans_eq ?_
    rw [p.dist_comm Y, flat, hi, hi, dist_comm A, low_dist_sq x (low v)]
    simp [low]
  · rw [← low_dist_sq, dist_comm, dist_lineMap_left, Real.norm_of_nonneg ht.1, h.1,
      mul_pow, hi, mul_pow]

lemma chord.rigid (h : p.chord f Y A a y) (k : p.chord f Y A b z) :
    p.dist y z = dist a b := by
  rw [← sq_eq_sq₀ (p.dist_nonneg ..) dist_nonneg]
  apply le_antisymm
  · have e : p.dist Y z ^ 2 = dist A b ^ 2 := by
      obtain ⟨w,u,hu,rfl,k⟩ := k
      rw [p.dist_comm Y, dist_comm, dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.mpr hu.2),
        k.2, mul_pow, hi, mul_pow]
    obtain ⟨x,t,ht,rfl,h⟩ := h
    rw [stewart]
    refine (p.cat ht h z).trans_eq ?_
    rw [k.near flat hi, e, hi]
  · have e {a y} (h : p.chord f Y A a y) : p.dist y (f a.fst) = |a.snd| := by
      rw [← sq_eq_sq₀ (p.dist_nonneg ..) (abs_nonneg _), p.dist_comm, h.near flat hi, low_dist_sq]
      simp
    refine le_trans (le_of_eq ?_) (p.quad y (f a.fst) z (f b.fst))
    rw [e h, e k, h.abs_mul k, p.dist_comm y, h.near flat hi, p.dist_comm z, k.near flat hi, flat,
      low_dist_sq, low_dist_sq, dist_comm b.fst, Duet.dist_sq a b, Real.dist_eq, sq_abs]
    ring

public lemma prism [FiniteDimensional ℝ E] [DecidableEq S] [DecidableEq (Duet E ℝ)]
    (hA : A.snd ≠ 0) {s : Finset E} (hs : s.Nonempty) :
    p.width (s.image f) = width (s.image low) ∧
    p.width (insert Y (s.image f)) = width (insert A (s.image low)) := by
  let C := convexJoin ℝ (Set.range low) {A}
  have hc : Convex ℝ C := by
    refine Convex.convexJoin ?_ (convex_singleton _)
    rintro _ ⟨x,rfl⟩ _ ⟨v,rfl⟩ α β - - -
    exact ⟨α • x + β • v, by apply WithLp.ofLp_injective; ext <;> simp [low]⟩
  have l (x : E) : low x ∈ C :=
    mem_convexJoin.mpr ⟨_,⟨x,rfl⟩,_,rfl,left_mem_segment ..⟩
  have u : A ∈ C :=
    mem_convexJoin.mpr ⟨_,⟨0,rfl⟩,_,rfl,right_mem_segment ..⟩
  obtain ⟨T,q,g,j,W,D,J⟩ := p.fill (fun i : E × Set.Icc (0 : ℝ) 1 => f i.1) (fun _ => Y)
    (fun i => i.2.val) (fun i => i.2.prop)
  have ex (a : Duet E ℝ) : ∃ y, (a ∈ C → q.chord (g ∘ f) (g Y) A a y) ∧
      (∀ x, a = low x → y = g (f x)) ∧ (a = A → y = g Y) := by
    by_cases ha : a ∈ Set.range low
    · obtain ⟨x,rfl⟩ := ha
      exact ⟨g (f x), fun _ => ⟨x,0, by simp, by simp, by simp [Between,dist_self]⟩,
        fun v e => congrArg (g ∘ f) (congrArg WithLp.fst e),
        fun e => (hA (congrArg WithLp.snd e.symm)).elim⟩
    have n {y : T} (x) (e : a = low x) : y = g (f x) := (ha ⟨x,e.symm⟩).elim
    by_cases hb : a = A
    · exact ⟨_, fun _ => ⟨0,1, by simp, by simp [hb], by simp [Between,dist_self]⟩,
        n, fun _ => rfl⟩
    by_cases ht : a ∈ C
    · obtain ⟨_,⟨x,rfl⟩,_,rfl',hs⟩ := mem_convexJoin.mp ht
      rw [Set.mem_singleton_iff] at rfl'
      rw [rfl', segment_eq_image_lineMap] at hs
      obtain ⟨t,ht',e⟩ := hs
      exact ⟨_,fun _ => ⟨x,t,ht',e.symm,J ⟨x,t,ht'⟩⟩, n, fun e => (hb e).elim⟩
    · exact ⟨g Y, fun e => (ht e).elim,n,fun _ => rfl⟩
  choose lift h l' u' using ex
  have iso (a) (ha : a ∈ C) (b) (hb : b ∈ C) : q.dist (lift a) (lift b) = dist a b :=
    chord.rigid (fun _ _ => (D ..).trans (flat ..)) (fun x => by rw [D,hi])
      (h a ha) (h b hb)
  have sl : (↑(s.image low) : Set (Duet E ℝ)) ⊆ C := by
    rw [Finset.coe_image]; rintro _ ⟨x,-,rfl⟩; exact l x
  have su : (↑(insert A (s.image low) : Finset _) : Set (Duet E ℝ)) ⊆ C := by
    rw [Finset.coe_insert]; exact Set.insert_subset u sl
  have e : lift ∘ low = g ∘ f := funext fun x => l' _ _ rfl
  constructor
  · rw [← W, QPrice.pull_width, Finset.image_image,
      ← q.gaussian hc lift iso (hs.image low) sl, Finset.image_image, e]
  · rw [← W, QPrice.pull_width, ← q.gaussian hc lift iso (Finset.insert_nonempty ..) su,
      Finset.image_insert, Finset.image_insert, Finset.image_image, Finset.image_image, e, u' A rfl]

end OAI.NumberTheory.BSD.RADCOM.TPM.Ice
