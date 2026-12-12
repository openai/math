import Mathlib.Analysis.Complex.ExponentialBounds
import OAI.Geometry.Manifold.Gluing.Rounding

/-!
Derivative bounds control the height of a rounded corner. The two iterated heights agree when the
largest and smallest coordinates are sufficiently far apart.
-/

namespace OAI.Geometry.Manifold.Gluing.Rounding

open Function Filter Set _root_.Topology Metric
open scoped ContDiff _root_.Topology NNReal
noncomputable section

namespace Height
variable (h : ℝ × ℝ → ℝ)

abbrev hx (a b : ℝ) := fderiv ℝ h (a, b) (1, 0)

abbrev hy (a b : ℝ) := fderiv ℝ h (a, b) (0, 1)

abbrev diagDeriv (a b : ℝ) := fderiv ℝ h (a, b) (1, 1)

lemma diagDeriv_eq_add (a b : ℝ) : diagDeriv h a b = hx h a b + hy h a b :=
 by simpa using map_add (fderiv ℝ h (a,b)) (1,0) (0,1)

structure DerivativeBounds (h : ℝ × ℝ → ℝ) : Prop where
  smooth {a b : ℝ} (p : 0 < a) (q : 0 < b) : ContDiffAt ℝ ∞ h (a, b)
  pos {a b : ℝ} (p : 0 < a) (q : 0 < b) : 0 < h (a, b)
  dx {a b : ℝ} (p : 0 < a) (q : 0 < b) : hx h a b ∈ Icc (-5/4 : ℝ) 3
  dy {a b : ℝ} (p : 0 < a) (q : 0 < b) : hy h a b ∈ Icc (-5/4 : ℝ) 3
  diag {a b : ℝ} (p : 0 < a) (q : 0 < b) : diagDeriv h a b ∈ Icc (19/20 : ℝ) (33/20)

local notation "Cube" => ℝ × ℝ × ℝ

abbrev left (p : Cube) := h ( h (p.1, p.2.1), p.2.2)

abbrev right (p : Cube) := h (p.1, h p.2)

variable {h}

private lemma weighted_deriv_bounds {x y : ℝ} (a : ℝ) (hx : x ∈ Icc (-5/4 : ℝ) 3)
    (hy : y ∈ Icc (-5/4 : ℝ) 3)
    (hm : x+y ∈ Icc (19/20 : ℝ) (33/20)) (ha : a ∈ Icc (19/20 : ℝ) (33/20)) :
    a*x+y ∈ Icc (1/8 : ℝ) (18/5) := by
  have P := hx.1; have Q := hx.2; have K := hy.1; have L := hy.2
  have u := ha.1; have v := ha.2; have m := hm.1; have n := hm.2
  rcases le_or_gt 1 a with H|H
  · constructor
    · nlinarith
    nlinarith
  constructor
  · nlinarith
  nlinarith

lemma fderiv_apply {d e : ℝ} (a b : ℝ) :
    fderiv ℝ h (a, b) (d, e) = d*(hx h a b) + e*(hy h a b) := by
   rw [show ((d, e) : ℝ×ℝ) = d • ((1 : ℝ), (0 : ℝ)) + e • ((0 : ℝ),
         (1 : ℝ)) by simp, map_add, map_smul, map_smul]
   rfl

namespace DerivativeBounds
variable (H : DerivativeBounds h)
include H
lemma hasDerivAt_comp {p q : ℝ→ℝ} {a b c : ℝ}
    (s : 0 < p c) (t : 0 < q c) (P : HasDerivAt p a c) (Q : HasDerivAt q b c) :
   HasDerivAt (fun x => h (p x, q x)) (a*hx h (p c) (q c)+b*hy h (p c) (q c)) c := by
 rw [← fderiv_apply]
 exact (((H.smooth s t).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt c
    (P.prodMk Q))

lemma hasDerivAt_diag {a b : ℝ} (p : 0 < a) (q : 0 < b) :
    HasDerivAt (fun t => h (a+t, b+t)) (diagDeriv h a b) 0 := by
 simpa [Height.diagDeriv, diagDeriv_eq_add] using H.hasDerivAt_comp (c := 0) (p := fun x => a+x)
   (q := fun x => b+x) (by simpa) (by simpa)
   ((hasDerivAt_id' _).const_add _) ((hasDerivAt_id' _).const_add _)
-- Derivative lower bounds at all +x,+y.
lemma left_diag_bounds {a b c : ℝ} (s : 0 < a) (t : 0 < b) (u : 0 < c) :
   ∃ d : ℝ, d ∈ Icc (1/8 : ℝ) (18/5) ∧ HasDerivAt (fun x => left h (a+x, b+x, c+x)) d 0 := by
  let d := diagDeriv h a b
  refine ⟨d * hx h (h (a, b)) c+hy h (h (a, b)) c, ?_, ?_⟩
  · apply weighted_deriv_bounds d (H.dx (H.pos s t) u) (H.dy (H.pos s t) u) _ (H.diag s t)
    rw [← diagDeriv_eq_add]; exact H.diag (H.pos s t) u
  refine (show HasDerivAt ((fun x => h (h (a+x, b+x), c+x))) _ (0 : ℝ) from ?_)
  have k := H.hasDerivAt_diag s t
  convert! H.hasDerivAt_comp (p := (fun x => h (a+x, b+x))) (q := fun x => c+x) (a := d) (c := 0)
     (by simpa using H.pos s t) (by simpa) k ((hasDerivAt_id' _).const_add _) using 1
  simp [d]

lemma right_diag_bounds {a b c : ℝ} (s : 0 < a) (t : 0 < b) (u : 0 < c) :
   ∃ d : ℝ, d ∈ Icc (1/8 : ℝ) (18/5) ∧ HasDerivAt (fun x => right h (a+x, b+x, c+x)) d 0 := by
  let d := diagDeriv h b c
  refine ⟨d * hy h a (h (b, c))+hx h a (h (b, c)), weighted_deriv_bounds d (H.dy s (H.pos t u))
      (H.dx s (H.pos t u)) ?_ (H.diag t u), ?_⟩
  · rw [add_comm, ← diagDeriv_eq_add]; exact H.diag s (H.pos t u)
  have k := H.hasDerivAt_diag t u
  convert H.hasDerivAt_comp (p := fun x => a+x) (q := fun x => h (b+x, c+x)) (b := d) (c := 0)
       (by simpa) (by simpa using H.pos t u) ((hasDerivAt_id' _).const_add _) k using 1
  simp [d, add_comm]

end DerivativeBounds
end Height

end

end OAI.Geometry.Manifold.Gluing.Rounding

namespace OAI.Geometry.Manifold.Gluing.Rounding

open Function Filter Set _root_.Topology Metric
open scoped ContDiff _root_.Topology NNReal

noncomputable section

namespace Height
variable {h : ℝ×ℝ → ℝ}
namespace DerivativeBounds
variable (H : DerivativeBounds h)
include H
lemma hasDerivAt_diag_shift {a b c : ℝ} (p : 0 < a+c) (q : 0 < b+c) :
    HasDerivAt (fun t => h (a+t, b+t)) (diagDeriv h (a+c) (b+c)) c := by
  simp only [diagDeriv_eq_add]; convert H.hasDerivAt_comp (p := fun t => a+t) (a := 1) (b := 1) (q := fun t => b+t) (c := c) p q
    ((hasDerivAt_id' _).const_add _) ((hasDerivAt_id' _).const_add _) using 1
  ring

local notation "ℋ" => Ici (0:ℝ)

lemma h_bounds (z : ContinuousOn h (ℋ ×ˢ ℋ))
    (s : ∀ x : ℝ, 0 ≤ x → h (x, 0) = 0) (t : ∀ x : ℝ, 0 ≤ x → h (0, x) = 0)
    {a b : ℝ} (p : 0 ≤ a)(q : 0 ≤ b) : h (a, b) ∈ Icc (19/20*min a b) (33/20*min a b) := by
  rcases le_or_gt a b with k|k
  · rw [min_eq_left k]
    rcases eq_or_lt_of_le p with g|g
    · subst a; simp only [t b q]; constructor <;> norm_num
    let d := b-a
    have D : 0 ≤ d := sub_nonneg.mpr k
    let f (x : ℝ) := h (0+x, d+x)
    have n := exists_hasDerivAt_eq_slope f (fun x => diagDeriv h x (d+x)) g (z.comp
      (show Continuous (fun x:ℝ=>(0+x,d+x)) by fun_prop).continuousOn (fun x k => ⟨by simp only [mem_Ici,zero_add]; exact k.1,add_nonneg D k.1⟩))
      (fun x hx => by
        rw [show diagDeriv h x (d+x) = diagDeriv h (0+x) (d+x) by rw[zero_add]]
        exact H.hasDerivAt_diag_shift (by rw [zero_add]; exact hx.1) (by linarith [D,show 0<x from hx.1]))
    obtain ⟨x, hx, t'⟩ := n
    rw [show f 0 = 0 from by simp [f, t _ D], show f a = h (a, b) by dsimp only [f, d]; congr 2 <;> ring, sub_zero, sub_zero, eq_div_iff g.ne'] at t'
    obtain ⟨u, v⟩ := H.diag hx.1 (show 0 < d+x by linarith [D, hx.1])
    constructor <;> nlinarith
  · rw [min_eq_right k.le]
    rcases q.eq_or_lt with g|g
    · subst b; simp only [s a p]; constructor <;> norm_num
    let d := a-b
    have D : 0 ≤ d := sub_nonneg.mpr k.le
    let f (x : ℝ) := h (d+x, x)
    have n := exists_hasDerivAt_eq_slope f (fun x => diagDeriv h (d+x) x) g (z.comp
      (show Continuous (fun x : ℝ=>(d+x,x)) by fun_prop).continuousOn (fun x k => ⟨add_nonneg D k.1,k.1⟩))
      (fun x hx => by
        simpa only [zero_add] using (H.hasDerivAt_diag_shift (c:=x) (b:=0) (a:=d) (by linarith [D,show 0<x from hx.1]) (by rw [zero_add]; exact hx.1)))
    obtain ⟨x, hx, t'⟩ := n
    rw [show f 0 =
        0 by simpa [f] using s d D, show f b = h (a, b) from congrArg h (Prod.ext (sub_add_cancel _ _) rfl), sub_zero, sub_zero, eq_div_iff g.ne'] at t'
    obtain ⟨u, v⟩ := H.diag (show 0 < d+x by linarith[D, hx.1]) hx.1
    constructor <;> nlinarith

lemma iterated_bounds (z : ContinuousOn h (ℋ ×ˢ ℋ))
    (s : ∀ x : ℝ, 0 ≤ x → h (x, 0) = 0) (t : ∀ x : ℝ, 0 ≤ x → h (0, x) = 0)
    {a b c : ℝ} (p : 0 ≤ a)(q : 0 ≤ b) (r : 0 ≤ c) :
    let m := min (min a b) c
    left h (a, b, c) ∈ Icc ( (19/20)^2 * m ) ((33/20)^2 * m) ∧
      right h (a, b, c) ∈ Icc ((19/20)^2 * m) ((33/20)^2 * m) := by
 intro m
 have u := H.h_bounds z s t p q
 have v := H.h_bounds z s t q r
 have e := le_min p q
 have f := le_min q r
 have k := H.h_bounds z s t (a := h (a, b)) (by linarith [u.1]) r
 have l := H.h_bounds z s t p (b := h (b, c)) (by linarith [v.1])
 have x (a b c m : ℝ) (n : 0 ≤ a) (q : 0 ≤ b) (e : 19/20*a ≤ c) (f : c ≤ 33/20*a)
     (k : m ∈ Icc (19/20*min b c) (33/20*min b c)) :
      m ∈ Icc ((19/20)^2*min a b) ((33/20)^2 *min a b) := by
   have d : 19/20 * min a b ≤ min b c := by
     rw [le_min_iff]; constructor <;> nlinarith [min_le_left a b, min_le_right a b]
   have e : min b c ≤ 33/20 * min a b := by
     rcases le_total a b with h|h
     rw [min_eq_left h]; linarith [min_le_right b c]
     rw [min_eq_right h]; linarith [min_le_left b c]
   constructor <;> nlinarith [k.1, k.2]
 constructor
 · exact x _ _ _ _ e r u.1 u.2 ((min_comm c (h (a, b))) ▸ k)
 have D := x _ _ _ _ f p v.1 v.2 l
 rwa [min_comm (min b c) a, ← min_assoc a] at D

end DerivativeBounds
end Height

end

end OAI.Geometry.Manifold.Gluing.Rounding

namespace OAI.Geometry.Manifold.Gluing.Rounding

open Function Filter Set _root_.Topology Metric
open scoped ContDiff _root_.Topology NNReal

noncomputable section

namespace Height
variable {h : ℝ×ℝ → ℝ}

def height (x : ℝ×ℝ) : ℝ := (roundQuadrant (x.1.toNNReal, x.2.toNNReal)).2

lemma continuous_height : Continuous height := NNReal.continuous_coe.comp <|
  (continuous_snd.comp continuous_roundQuadrant).comp
    ((continuous_real_toNNReal.comp continuous_fst).prodMk
    (continuous_real_toNNReal.comp continuous_snd))

@[simp] lemma height_zero_right (x : ℝ) : height (x, 0) = 0 := by simp [height]

@[simp] lemma height_zero_left (x : ℝ) : height (0, x) = 0 := by simp [height]

lemma height_eq_snd (X Y : ℝ≥0) : height ((X : ℝ), (Y : ℝ)) = (roundQuadrant (X, Y)).2 := by
  rw [height]; simp

lemma height_of_pos {x y : ℝ} (a : 0 < x) (b : 0 < y) : height (x, y) = (polarMap (x, y)).2 := by
 have p := Real.toNNReal_pos.mpr a
 have q := Real.toNNReal_pos.mpr b
 convert! congrArg Prod.snd (roundQuadrant_eq_polarMap (x.toNNReal, y.toNNReal) ⟨p, q⟩) using 1
 dsimp [quadrantVal]; rw [max_eq_left a.le, max_eq_left b.le]

lemma height_derivBounds (H : DerivativeBounds (fun x => (polarMap x).2)) :
    DerivativeBounds height := by
 have E{x y : ℝ}(a : 0 < x)(b : 0 < y) : height =ᶠ[𝓝 (x, y)] fun t => (polarMap t).2 := by
   filter_upwards [prod_mem_nhds (lt_mem_nhds a) (lt_mem_nhds b)] with t ht
   exact height_of_pos (x := t.1) (y := t.2) ht.1 ht.2
 refine ⟨fun a b => ContDiffAt.congr_of_eventuallyEq (H.smooth a b) (E a b), by
   intro t x a b; rw[height_of_pos a b]; exact H.pos a b, ?_, ?_, ?_⟩
 all_goals intro t x a b; try first | dsimp only [hx] | dsimp only [hy] | dsimp only [diagDeriv]
 all_goals rw [(E a b).fderiv_eq]; first | exact H.dx a b | exact H.dy a b | exact H.diag a b

end Height

end

end OAI.Geometry.Manifold.Gluing.Rounding

namespace OAI.Geometry.Manifold.Gluing.Rounding.Height

noncomputable section
open Set Filter Function _root_.Topology
open scoped NNReal

variable {h : ℝ × ℝ → ℝ}
variable {x y z : ℝ} (X : 0 ≤ x) (Y : 0 ≤ y) (Z : 0 ≤ z)

structure FlatBounds (h : ℝ × ℝ → ℝ) : Prop where
 bounds {x y : ℝ} : 0 ≤ x → 0 ≤ y → h (x, y) ∈ Icc (19/20*min x y) (33/20*min x y)
 west {x y : ℝ} : 0 ≤ x → 0 ≤ y → 4*x ≤ y → h (x, y) = x
 east {x y : ℝ} : 0 ≤ x → 0 ≤ y → 4*y ≤ x → h (x, y) = y

variable (P : FlatBounds h)
include X Y P
lemma FlatBounds.nonneg : 0 ≤ h (x, y) := by linarith [P.bounds X Y|>.1, le_min X Y]
include Z
lemma FlatBounds.max_left (a : y ≤ x) (_b : z ≤ x) (k : min y z *64 ≤ x) :
    h (h (x, y), z) = h (x, h (y, z)) := by
 rw [P.east X (P.nonneg Y Z) (by linarith [P.bounds Y Z|>.2])]
 rcases le_or_gt (4*y) x with L|L
 · rw [P.east X Y L]

 have m : z ≤ y := le_of_not_gt (fun p => by rw [min_eq_left p.le] at k; linarith)
 have R : h (y, z) = z := P.east Y Z (by rw[min_eq_right m]at k; linarith)
 have V := (P.bounds X Y).1
 rw [min_eq_right a] at V; rw[min_eq_right m] at k
 rw [R, P.east (P.nonneg X Y) Z (by linarith)]

lemma FlatBounds.max_right (a : y ≤ z) (b : x ≤ z) (k : min x y *64 ≤ z) :
    h (h (x, y), z) = h (x, h (y, z)) := by
 let g (x : ℝ×ℝ) := h x.swap
 have G : FlatBounds g :=
   ⟨by intro x y X Y; rw[min_comm x]; exact P.bounds Y X, fun x y => P.east y x, fun x y => P.west y x⟩
 rw [min_comm] at k
 exact (G.max_left Z Y X a b k).symm

lemma FlatBounds.max_middle (a : x ≤ y) (b : z ≤ y) (k : min x z *64 ≤ y) :
    h (h (x, y), z) = h (x, h (y, z)) := by
 rcases le_or_gt (4*x) y with L|L
 · rw[P.west X Y L]
   rcases le_or_gt (4*z) y with U|U
   · rw [P.east Y Z U]
   have m : x ≤ z := le_of_not_gt (fun p => by rw[min_eq_right p.le]at k; linarith)
   rw[min_eq_left m]at k
   have v := (P.bounds Y Z).1
   rw[min_eq_right b]at v
   rw [P.west X Z (by linarith), P.west X (P.nonneg Y Z) (by linarith)]
 have m : z ≤ x := le_of_not_gt (fun p => by rw[min_eq_left p.le]at k; linarith)
 rw[min_eq_right m]at k
 have v := (P.bounds X Y).1
 rw[min_eq_left a]at v
 rw [P.east Y Z (by linarith), P.east (P.nonneg X Y) Z (by linarith), P.east X Z (by linarith)]

lemma FlatBounds.assoc_of_separated (k : min (min x y) z *64 ≤ max (max x y) z) :
    left h (x, y, z) = right h (x, y, z) := by
 rcases le_or_gt y x with L|L
 · rw [max_eq_left L, min_eq_right L]at k
   rcases le_total x z with U|U
   · rw [max_eq_right U, min_eq_left (L.trans U)]at k
     exact P.max_right X Y Z (L.trans U) U (by rwa[min_eq_right L])
   rw[max_eq_left U]at k
   exact P.max_left X Y Z L U k
 rw[max_eq_right L.le, min_eq_left L.le]at k
 rcases le_total z y with U|U
 · rw[max_eq_left U]at k
   exact P.max_middle X Y Z L.le U k
 rw[max_eq_right U, min_eq_left (L.le.trans U)]at k
 exact P.max_right X Y Z U (L.le.trans U) (by rwa[min_eq_left L.le])

omit X Y Z P in
lemma height_flatBounds (P : DerivativeBounds height) : FlatBounds height := by
 have C : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_three]
 refine ⟨P.h_bounds continuous_height.continuousOn (fun x _ => height_zero_right x)
     (fun x _ => height_zero_left x), ?_, ?_⟩
 · intro x y X Y h
   rcases eq_or_lt_of_le X with p|p
   · subst x; simp
   rcases eq_or_lt_of_le Y with q|q
   · linarith
   rw [height_of_pos p q]; exact ((polarMap_spec p q).out_unique (nearY p q (by nlinarith))).2
 intro x y X Y h
 rcases eq_or_lt_of_le Y with q|q
 · subst y; simp
 rcases eq_or_lt_of_le X with p|p
 · linarith
 rw [height_of_pos p q]; exact ((polarMap_spec p q).out_unique (nearX p q (by nlinarith))).2

omit P in
lemma DerivativeBounds.assoc_of_separated (E : DerivativeBounds height)
    (k : 80*left height (x, y, z) ≤ max (max x y) z ∨
      80*right height (x, y, z) ≤ max (max x y) z) :
   left height (x, y, z) = right height (x, y, z) := by
 have r := E.iterated_bounds continuous_height.continuousOn (fun x _ => height_zero_right x)
    (fun x _ => height_zero_left x) X Y Z
 have m := le_min (le_min X Y) Z
 apply (height_flatBounds E).assoc_of_separated X Y Z
 rcases k with h|h
 nlinarith [r.1.1]
 nlinarith [r.2.1]

end

end OAI.Geometry.Manifold.Gluing.Rounding.Height
