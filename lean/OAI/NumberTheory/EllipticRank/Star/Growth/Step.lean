module

public import OAI.NumberTheory.EllipticRank.Star.Growth.Fire
public import OAI.NumberTheory.EllipticRank.Star.Clone.Compact
public import OAI.NumberTheory.EllipticRank.Star.Growth.Rigid
public import OAI.NumberTheory.EllipticRank.Star.Hub

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

namespace Growth
open OAI.NumberTheory.RankCircuits.Modular OAI.NumberTheory.ExtendedRiemannHypothesis

open Clone Capacity Twist
variable {P : Type} [MetricSpace P] {o : P}

theorem flats_tripod : Flats Tripod 0 := by
  intro x y
  obtain ⟨r,s,h,g,g'⟩ := Hub.pair_line x y
  exact ⟨ℝ,inferInstance,inferInstance,Hub.line r s,(Hub.isometry_line h).dist_eq,
    Hub.line_zero r s,g,g'⟩

private lemma down [Price.Geometry] (rich : Rich P) (fl : Flats P o)
    {I : Type} [Fintype I] [Nonempty I] (w : I → Duo P ℝ) (hw : ∀ i, (w i).snd ≤ 0)
    {D : ℝ} (hD : D < 1) :
    ∃ p : MPrice (Duo P ℝ), (∀ x y, p.d x y = dist x y) ∧
      ∀ N, Hit p.price w (duo o 1) D N := by
  let δ := (1-D)/2
  have d : 0 < δ := by unfold δ; linarith
  let q (i : I) := (dist o (w i).fst ^ 2 + (w i).snd ^ 2) / (2*δ)
  obtain ⟨B,hB⟩ := (Set.finite_range fun i => max (q i) (-(w i).snd)).bddAbove
  obtain ⟨H,hH⟩ := exists_gt (max 0 B)
  obtain ⟨h0,hB'⟩ := max_lt_iff.mp hH
  refine rich.ahead.fire (fl.mul flats_inner) w _ (duo o (-H)) (add_pos h0 d) (fun i => ?_) ?_
  · obtain ⟨qi,wi⟩ := max_lt_iff.mp ((hB (Set.mem_range_self i)).trans_lt hB')
    unfold q at qi
    rw [div_lt_iff₀ (by positivity)] at qi
    refine ⟨dist_pos.mpr (fun e => ?_), le_of_sq_le_sq ?_ (add_pos h0 d).le⟩
    · have := congrArg WithLp.snd e
      change -H = _ at this
      linarith only [this,wi]
    · rw [duo_dist, Real.dist_eq, sq_abs]
      change dist o _ ^ 2 + (-H - (w i).snd)^2 ≤ _
      linear_combination qi + 2 * H * hw i + sq_nonneg δ
  · rw [duo_const_left, Real.dist_eq, abs_of_pos (by linarith)]
    unfold δ; linarith

private abbrev Stage (P : Type) := Duo P Tripod

private def cut (o : P) : Cut (Stage P) where
  left := {x | x.snd.dir = 1}
  right := {x | x.snd.dir = 2}
  disjoint := Set.disjoint_left.mpr (fun x h g =>
    (by decide : (1:Ray) ≠ 2) ((show x.snd.dir = 1 from h).symm.trans g))
  root := duo o 0
  left_out := (by decide : (0:Ray) ≠ 1)
  right_out := (by decide : (0:Ray) ≠ 2)

private def alt (x : Tripod) : ℝ := if x.dir = 0 then -x.radius else x.radius
private def fold (x : Stage P) := duo x.fst (alt x.snd)
private def tipT (o : P) (r : Ray) := duo o (Hub.ray r 1)

omit [MetricSpace P] in
private lemma fold_tip (o : P) (r : Ray) :
    fold (tipT o r) = duo o (if r = 0 then -1 else 1) := by
  change duo o (alt (Hub.ray r 1)) = _
  rw [alt, Hub.dir_ray _ zero_lt_one, Hub.radius_ray _ zero_le_one]

private lemma unit_tip (o : P) (r : Ray) :
    dist (fold (tipT o r)) (fold (cut o).root) = 1 := by
  have e : alt 0 = 0 := by simp [alt]
  rw [fold_tip, show fold (cut o).root = duo o 0 from congrArg (duo o) e, duo_const_left]
  split <;> norm_num

private lemma unfold_dist {x y : Stage P} (h : Together (cut o) x y) :
    dist (fold x) (fold y) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  change (x.snd.dir ≠ 2 ∧ y.snd.dir ≠ 2) ∨ (x.snd.dir ≠ 1 ∧ y.snd.dir ≠ 1) at h
  have g : x.snd.dir ≠ 0 → y.snd.dir ≠ 0 → x.snd.dir = y.snd.dir := by
    revert h; exact (by decide : ∀ a b : Ray, ((a ≠ 2 ∧ b ≠ 2) ∨ (a ≠ 1 ∧ b ≠ 1)) →
      a ≠ 0 → b ≠ 0 → a = b) _ _
  rw [fold,fold,duo_sq,duo_dist x,Real.dist_eq,sq_abs,alt,alt,Hub.dist_eq]
  apply congrArg (_ + ·)
  split_ifs with a b e e b e e
  · rw [sq_abs]; ring
  · exact (e (a.trans b.symm)).elim
  · exact (b (e.symm.trans a)).elim
  · ring
  · exact (a (e.trans b)).elim
  · ring
  · rw [sq_abs]
  · exact (e (g a b)).elim

private lemma ready [Price.Geometry] (rich : Rich P) (fl : Flats P o) :
    Ready (cut o) (fun x y => dist (fold x) (fold y)) (tipT o 1) (tipT o 2) (tipT o 0) := by
  have dir r : (tipT o r).snd.dir = r := Hub.dir_ray r zero_lt_one
  refine ⟨?_,?_,?_,?_,unit_tip o _,unit_tip o _,unit_tip o _, ?_⟩
  · change (tipT o 1).snd.dir ≠ 2
    rw [dir]; decide
  · change (tipT o 2).snd.dir ≠ 1
    rw [dir]; decide
  · change ¬ ((tipT o 0).snd.dir = 1 ∨ (tipT o 0).snd.dir = 2)
    rw [dir]; decide
  · rw [fold_tip,fold_tip,ite_eq_right (by decide),ite_eq_right (by decide),dist_self]
  · intro I _ _ f hf D hD
    have nonpos (i) : (fold (f i)).snd ≤ 0 := by
      have g := (by decide : ∀ r : Ray, ¬ (r = 1 ∨ r = 2) → r = 0) (f i).snd.dir (hf i)
      change alt _ ≤ _
      rw [alt, ite_eq_left g]
      exact neg_nonpos.mpr (f i).snd.radius_nonneg
    obtain ⟨p,pd,hit⟩ := down rich fl (fold ∘ f) nonpos hD
    refine ⟨p.pull fold, by simp [pd], fun N => (hit_pull (p := p.price) ..).mpr ?_⟩
    rw [fold_tip,ite_eq_right (by decide)]
    exact hit N

private lemma avoid {r s : Ray} (h : r ≠ s) (z : (0:Ray) ≠ s) {t : ℝ} (ht : 0 ≤ t) :
    (Hub.line r s t).dir ≠ s := by
  rcases ht.eq_or_lt with e | g
  · rw [← e,Hub.line_zero]; exact z
  rw [Hub.line_nonneg _ _ ht,Hub.dir_ray _ g]; exact h

variable [Price.Geometry]

private lemma fill (fl : Flats P o) (p : MPrice (Stage P))
    (iso : ∀ x y, Together (cut o) x y → p.d x y = dist x y)
    (tips : p.d (tipT o 1) (tipT o 2) = 2)
    (x y : Stage P) (hx : x.snd.dir = 1) (hy : y.snd.dir = 2) :
    p.d x y = dist x y := by
  obtain ⟨V,_,_,j,dj,j0,⟨a,ja⟩,b,jb⟩ := fl x.fst y.fst
  let L := Hub.line (1:Ray) 2
  let f (z : Duo V ℝ) : Stage P := duo (j z.fst) (L z.snd)
  have fe u v : dist (f u) (f v) = dist u v := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    unfold f L
    rw [duo_sq,dj,(Hub.isometry_line (by decide : (1:Ray) ≠ 2)).dist_eq,duo_dist u]
  have a1 (t : ℝ) (h : 0 ≤ t) : (L t).dir ≠ 2 := avoid (by decide) (by decide) h
  have a2 (t : ℝ) (h : t ≤ 0) : (L t).dir ≠ 1 := by
    rw [← neg_neg t, show L = Hub.line 1 2 from rfl, Hub.line_neg]
    exact avoid (by decide) (by decide) (neg_nonneg.mpr h)
  have fmk z t : f (duo z t) = duo (j z) (Hub.line 1 2 t) := rfl
  have fx : f (duo a x.snd.radius) = x := by
    rw [fmk, ja, Hub.line_nonneg _ _ x.snd.radius_nonneg, ← hx, Hub.ray_radius]; rfl
  have fy : f (duo b (-y.snd.radius)) = y := by
    rw [fmk, jb, Hub.line_neg, Hub.line_nonneg _ _ y.snd.radius_nonneg, ← hy, Hub.ray_radius]; rfl
  rw [← fx, ← fy, fe]
  refine rigid (k := fun z => z.snd) (a := duo 0 1) (b := duo 0 (-1))
    (by fun_prop) ?_ ?_ zero_lt_one (neg_lt_zero.mpr zero_lt_one)
    ?_ _ _ x.snd.radius_nonneg (neg_nonpos.mpr y.snd.radius_nonneg)
  · exact fun u v hu hv => (iso _ _ (.inl ⟨a1 _ hu, a1 _ hv⟩)).trans (fe u v)
  · exact fun u v hu hv => (iso _ _ (.inr ⟨a2 _ hu, a2 _ hv⟩)).trans (fe u v)
  · rw [fmk,fmk,Hub.line_neg,Hub.line_nonneg _ _ zero_le_one,
      Hub.line_nonneg _ _ zero_le_one,j0,duo_const_left]
    exact tips.trans (by norm_num [Real.dist_eq])

private lemma grow (rich : Rich P) (fl : Flats P o) :
    ∃ p : MPrice (Stage P), ∀ x y, p.d x y = dist x y := by
  obtain ⟨p,his,tips⟩ := (ready rich fl).clone
  have iso x y h := (his x y h).trans (unfold_dist h)
  refine ⟨p, fun x y => ?_⟩
  have cases : ∀ a b : Ray,
      ((a ≠ 2 ∧ b ≠ 2) ∨ (a ≠ 1 ∧ b ≠ 1)) ∨ (a = 1 ∧ b = 2) ∨ (b = 1 ∧ a = 2) := by decide
  rcases cases x.snd.dir y.snd.dir with h|h|h
  · exact iso x y h
  · exact fill fl p iso tips x y h.1 h.2
  · rw [p.d_comm,dist_comm]
    exact fill fl p iso tips y x h.1 h.2

theorem Rich.step (rich : Rich P) (fl : Flats P o) : Rich (Duo P Tripod) := by
  intro E _ _ _
  obtain ⟨p,hp⟩ := grow (rich.ahead (E := E)) (fl.mul flats_inner)
  let e (x : Duo (Duo P Tripod) E) := duo (duo x.fst.fst x.snd) x.fst.snd
  refine ⟨p.pull e, fun x y => ?_⟩
  rw [MPrice.pull_d,hp]
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  unfold e
  rw [duo_sq,duo_sq,duo_dist x, duo_dist x.fst]; ring

end Growth
end OAI.NumberTheory.EllipticRank.Star
