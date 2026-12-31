module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Hub.Away
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Level
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Ix.IndexOp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Sp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.LevelLaws
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Taper
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Projecting the tapered levels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

variable {R : Arith} {A : Palettes R} {K : Set GField} {m W w : ℝ}
  {x : Hub R} {p : Nat.Primes} {F : GField} {r : Request F} {u : Taper}
  {i : Ix}

theorem Hub.projG_L (hx : x.toNode.Valid m W) (hi : 0 ≤ i) {j} (hj : 0 ≤ j) {d}
    (hd : i ⊔ j = i + d) :
    (x.projG i).push (x.L j) = (x.child i).L d := by
  have he : (x.projG i).push (x.L i) = ⊥ := by
    rw [← ker_projG hx hi]
    exact bot_unique (Mor.push_le_iff.mpr (Mor.pull_bot _).ge)
  change _ = (x.projG i).push (x.L (i + d))
  rw [← hd, hx.sup hi hj, Mor.push_sup, he, bot_sup_eq]

namespace Taper.Fits

variable (hu : u.Fits r p.val (u.t + w)) (hi : Hop W w i)
  (ht : u.t = i p)

include hu in theorem projected : u.dropped.Fits r p.val w := by
  have := hu.dropped
  rwa [add_sub_cancel_left] at this

include hu hi ht

theorem source : u.Fits r p.val W :=
  hu.mono (by rw [ht, ← hi.sub_degree]; linarith [Ix.le_degree hi.nn p])

theorem sup_index {s} (hs : s ≤ 1) :
    i ⊔ u.index p s = i + u.dropped.index p s := by
  rw [Taper.index, Ix.sup_single hi.nn, ← ht, ← hu.dropped_index hs,
    add_sub_cancel_right, max_eq_left (indexAt_nonneg ..)]
  rfl

end Taper.Fits

namespace Hub.Foundation

variable (hx : x.Foundation A K m W)
  (hu : u.Fits r p.val (u.t + w)) (hi : Hop W w i) (ht : u.t = i p)
  (k : ℤ) (h : F.G)

include hx hu hi ht

theorem push_level {s} (hs : s ≤ 1) :
    (x.projG i).push (x.level u r p k h s) =
      (x.child i).level u.dropped r p k h s := by
  rw [level, Mor.push_sup,
    projG_L hx.works.toValid hi.nn (u.index_nonneg _ _) (hu.sup_index hi ht hs)]
  rfl

variable [(A.P.spec p).Good]

theorem push_sp_level (hF : F ∈ K) {s} (hs : s ∈ Set.Icc (0:ℝ) 1) {a b : ℝ} (hab : a ≤ b) :
    ((A.P.reduce p a b).map (x.proj i)).push
      (A.P.sp p a b x.X (x.level u r p k h s)) =
    A.P.sp p a b (x.child i).X ((x.child i).level u.dropped r p k h s) := by
  let j := u.index p s
  have hj : 0 ≤ j := u.index_nonneg _ _
  let f := u.piece r p.val k h s

  -- The step f fits together with the joint index.
  have hfit : (j ⊔ i).degree + f.mass < W := by
    have hp := hu.projected
    have drop := hp.mass_lt hs.1
    rw [hp.mass_eq k h, Taper.dropped_piece] at drop
    rw [sup_comm, hu.sup_index hi ht hs.2, map_add, Taper.degree_index, add_assoc]
    exact add_lt_of_lt_sub_left (hi.sub_degree.symm ▸ drop)

  have hv : 0 < W - j.degree := by
    have := Ix.degree_le (le_sup_left (a := j) (b := i))
    linarith [f.mass_nonneg]
  have hop : Hop W (W - j.degree) j := ⟨hj, hv.le, rfl⟩
  let d := (j ⊔ i) - j
  have hd : 0 ≤ d := sub_nonneg.mpr le_sup_left
  have hda : j ⊔ i = j + d := (add_sub_cancel j _).symm
  have hdp : d p = 0 := by
    have : i p ≤ j p := by
      dsimp only [j]
      rw [← ht, Taper.index, Finsupp.single_eq_same, ← hu.dropped_index hs.2]
      exact le_add_of_nonneg_left (Taper.indexAt_nonneg ..)
    dsimp only [d]
    rw [Finsupp.sub_apply, Finsupp.sup_apply, sup_eq_left.mpr this, sub_self]

  rw [← hx.push_level hu hi ht k h hs.2]
  have hker : (x.X.map (x.child j).X (x.proj j)).ker = x.L j :=
    ker_projG hx.works.toValid hj
  apply Sp.push_across (A.P.spec p) a b _ _ hx.works.neutral
    (hx.child hi).neutral (proj_epic x i) (x.child j).X (proj_epic x j)
  · rw [hker]
    exact hx.works.clear hj
  · rw [hker]
    exact le_sup_left
  · have tolevel :
        (x.projG j).push (x.level u r p k h s) = (x.child j).slot F f := by
      have e := projG_L hx.works.toValid hj hj (d := 0) (by simp)
      rw [(hx.child hop).toValid.L_zero] at e
      rw [level, Mor.push_sup, e, bot_sup_eq]
      rfl
    rw [show (x.X.map (x.child i).X (x.proj i)).ker = x.L i from
      ker_projG hx.works.toValid hi.nn,
      show x.X.map (x.child j).X (x.proj j) = x.projG j from rfl, tolevel,
      projG_L hx.works.toValid hj hi.nn hda, inf_comm]
    apply (hx.away hop hv).disjoint hd hdp hF (hu.piece_step k h s) _ hab
    rw [hda, map_add] at hfit
    change d.degree + f.mass ≤ W - j.degree
    linarith

end Hub.Foundation

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
