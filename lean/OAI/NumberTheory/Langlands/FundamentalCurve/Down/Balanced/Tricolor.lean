module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Paycheck
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.GramTools

/-! Polarization formula and plane prices. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED Spindle Var RankUpper Matrix

variable {M : ModeAlg} {w : Tree}

namespace Balanced

variable {f : Price M w} (hf : Balanced f) (b : Grip M w)
include hf

theorem shot (r s : ℝ) (W) :
    f (b.shot r s) W = r^2 * f b.x W + s^2 * f b.y W + (2*r*s) * f.mid b W := by
  rw [show f (b.shot r s) W = _ from (hf.legal W).shot b r s]
  simp [Price.mid]
  ring

private theorem shoot_null (r s : ℝ) {k l : ℤ} (h : k*r + l*s = 0)
    (u : w.pos → GaussRat) :
    f (b.shot r s) (Width.sq (bothRow (k • u) (l • u))) = 0 := by
  classical
  have gain : Gain (f (b.shot r s)) := hf.pos b r s
  let n (i : w.pos) (j : w.channel) : ℤ :=
    if j.1 = i then (if j.2 = 0 then k else l) else 0
  rw [show bothRow (k • u) (l • u) =
      ∑ i, u i • (fun j => (n i j : GaussRat)) by
        funext j
        by_cases hj : j.2 = 0 <;>
          simp [bothRow, hj, Finset.sum_apply, n, mul_comm]]
  refine gain.null_sum _ _ fun i _ => gain.null_smul (hf.across _ (n i) ?_) _
  intro v hv i'
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
  by_cases hi : i' = i
  · subst i'
    simp [Fin.sum_univ_two,n,castRay_apply]
    linear_combination x i * h
  · simp [n,hi]

theorem chromatic : Chromatic (f b.x) (f b.y) (f.mid b) where
  gain r s u := by simpa [hf.shot b r s] using hf.pos b r s u
  first v := by simpa using hf.shoot_null b 1 0 (k := 0) (l := 1) (by norm_num) v
  second v := by simpa using hf.shoot_null b 0 1 (k := 1) (l := 0) (by norm_num) v
  mixed v := by
    have h := hf.shoot_null b 1 1 (k := 1) (l := -1) (by norm_num) v
    rw [hf.shot] at h
    simpa using h

theorem formula (r s : ℝ) (u v : w.pos → GaussRat) :
    let x := fun z => f b.x (Width.sq (bothRow z 0))
    f (b.shot r s) (Width.sq (bothRow u v)) =
      r^2 * x u + s^2 * x v + (r*s) * (x (u+v) - x u - x v) := by
  have c := hf.chromatic b
  have h := c.plus u v
  dsimp only at *
  rw [hf.shot, ← h, c.of_first u v, c.of_second u v, c.same]
  ring

/-- Formula with exact contraction over rational directions. -/
theorem contract (r s : ℚ) (u v : w.pos → GaussRat) :
    f (b.shot r s) (Width.sq (bothRow u v)) =
      f b.x (Width.sq (bothRow (r • u + s • v) 0)) := by
  let p := bothRow u 0
  let q := bothRow v 0
  rw [hf.formula, show bothRow (r • u + s • v) 0 = r • p + s • q by
    funext i; simp [p,q,bothRow]; split <;> simp]
  dsimp only
  rw [show bothRow (u+v) 0 = p + q by funext i; simp [p,q,bothRow]; split <;> simp]
  change _ = f b.x (Width.sq (r • p + s • q))
  rw [show Width.sq (r • p + s • q) =
      (r^2) • Width.sq p + (s^2) • Width.sq q +
      (r*s) • (Width.sq (p+q) - Width.sq p - Width.sq q) by
        apply Subtype.ext; apply Matrix.ext; intro i j
        simp [Algebra.smul_def]
        ring]
  simp [p,q, Rat.smul_def]

/-- Coefficients for an arbitrary real plane width, signed rows. -/
theorem plane (r s : ℝ) (x : w.pos → ℤ) (W : Width (Fin 2))
    (hr : ∀ i j, (W.val i j).im = 0)
    (L : Matrix (Fin 2) w.channel GaussRat)
    (hL : ∀ i j k, L i (j,k) = if i=k then (x j : GaussRat) else 0) :
    f (b.shot r s) (W.pull L) =
      (r^2 * (W.val 0 0).re + s^2 * (W.val 1 1).re + 2*r*s * (W.val 0 1).re) *
        f b.x (wall x) := by
  let X := Width.sq ![(1 : GaussRat),0]
  let Y := Width.sq ![(0 : GaussRat),1]
  let Z := Width.sq ![(1 : GaussRat),1]
  have rev : (W.val 1 0).re = (W.val 0 1).re := by
    simpa using congrArg QuadraticAlgebra.re (W.hermitian.apply 0 1)
  have split : W = (W.val 0 0).re • X + (W.val 1 1).re • Y +
      (W.val 0 1).re • (Z-X-Y) := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> ext <;> simp [X,Y,Z,hr,rev]
  let u := fun i => (x i : GaussRat)
  have wx : ![1,0] ᵥ* L = bothRow u 0 := by
    apply funext
    rintro ⟨i,j⟩
    fin_cases j <;> simp [vecMul,dotProduct,hL,bothRow,u]
  have wy : ![0,1] ᵥ* L = bothRow 0 u := by
    apply funext
    rintro ⟨i,j⟩
    fin_cases j <;> simp [vecMul,dotProduct,hL,bothRow,u]
  have wz : ![1,1] ᵥ* L = bothRow u u := by
    apply funext
    rintro ⟨i,j⟩
    fin_cases j <;> simp [vecMul,dotProduct,hL,bothRow,u]
  change f _ (Width.pullLinear ℚ L W) = _
  conv_lhs => rw [split]
  simp only [map_add,map_smul,map_sub,X,Y,Z]
  simp only [Width.pullLinear_apply,Width.sq_pull,wx,wy,wz]
  rw [hf.formula, hf.formula, hf.formula]
  have double : bothRow (u+u) 0 = (2:ℚ) • bothRow u 0 := by
    rw [two_smul]; funext i; simp [bothRow]; split <;> simp
  have zer : bothRow 0 0 = (0 : w.channel → GaussRat) := by funext i; simp [bothRow]
  have eq : wall x = Width.sq (bothRow u 0) := by
    unfold wall
    congr
    funext i
    simp [draw,bothRow,u]
  simp only [double,zer,eq,zero_add,add_zero,Width.sq_smul,Width.sq_zero,map_smul,map_zero]
  simp only [Rat.smul_def,Rat.cast_pow,Rat.cast_ofNat]
  ring

end Balanced
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
