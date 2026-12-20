module
public import OAI.NumberTheory.EllipticRank.Apex.Prism.Scale
public import OAI.NumberTheory.EllipticRank.Apex.ACT.Knot

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

open OAI.NumberTheory.RankCircuits Spectrum
open scoped Pointwise

variable {S : Scene} {a : Chart S ι} {T : Tint}

namespace Laser

/-- With positive weight this compares bin centers to the target `χ(p)/w`:
closer is better. -/
def ray (i : T.Bin) (w : ℝ) (χ : Face ι) (p : Space ι) :=
  2*T.c i*χ (mom ι p) - (T.c i)^2*w

/-- Prepend a score level to select the bin. -/
def score {γ : Type} (i : T.Bin) (w : ℝ) (χ : Face ι) (X : Spot ι γ)
    (p : Space ι) : Tone :=
  (ray i w χ p, X.s (u i p), X.t (u i p))

lemma score_cont {γ : Type} {X : Spot ι γ} (i : T.Bin) (w : ℝ) (χ : Face ι) (h : X.Good) :
    Continuous (score i w χ X) := by
  exact (show Continuous (ray i w χ) by unfold ray; fun_prop).prodMk
    ((h.cs.comp (continuous_u i)).prodMk (h.ct.comp (continuous_u i)))

variable {i j k : T.Bin} {p q : Space ι} {χ : Face ι}

lemma ray_add (i : T.Bin) (χ : Face ι) (p q) :
    ray i T.w χ p + ray i 1 χ q = ray i (T.w+1) χ (p+q) := by
  simp [ray]
  ring

lemma ray_select (g : T.Good) {w : ℝ} (hw : 0 < w)
    (hx : |χ (u i p) - w| ≤ w*T.h/2) (ne : i ≠ k) :
    ray k w χ p < ray i w χ p := by
  let x := χ (mom ι p)/w
  have repr (j : T.Bin) : ray j w χ p = tangent (T.c j) x * w := by
    unfold ray tangent x
    field_simp
  rw [repr,repr]
  refine mul_lt_mul_of_pos_right (tangent_lt ?_) hw
  refine lt_of_le_of_lt ?_ (g.gap ne)
  have e : |χ (u i p)/w - 1| ≤ T.h/2 := by cash
  have xt : x - T.c i = T.c i * (χ (u i p)/w - 1) := by
    unfold x
    conv_lhs => rw [← c_u i p,map_smul,smul_eq_mul]
    ring
  rw [xt,abs_mul,abs_of_pos (T.c_pos i)]
  calc
    _ ≤ 2 * (T.c i * (T.h/2)) := by have := T.c_pos i; gcongr
    _ ≤ _ := by cash [T.c_pos i,g.tiny]

variable {G : Grouping A} {X : Spot ι G.X} {Y : Spot ι G.Y}
variable {Z : Spot ι G.Z} {a₁ a₂ : ℝ}

/-- Selection of a common bin by the prepended score. Compare with using
bin `k` everywhere; in the zero-weight case X already has bin `k` by
rigidity, so we don't need a separate comparison on X. -/
lemma trace (g : T.Good)
    (gx : Facet.GoodX G T χ a₁ X) (gy : Facet.GoodY G T χ a₂ Y)
    (gz : Facet.GoodZ G T Z)
    (hx : u i p ∈ X.D) (hy : u j q ∈ Y.D) (hz : u k (p+q) ∈ Z.D)
    (h : ray i T.w χ p + ray j 1 χ q ≤ ray k (T.w+1) χ (p+q)) :
    i = k ∧ j = k := by
  rw [← ray_add] at h
  have y (ne : j ≠ k) := ray_select g zero_lt_one
    (by simpa using gy.aim _ hy : |χ (u j q)-1| ≤ 1*T.h/2) ne
  have y' : ray k 1 χ q ≤ ray j 1 χ q := by
    by_cases e : j = k
    · exact le_of_eq (by rw [e])
    · exact (y e).le
  have x : i = k := by
    rcases g.w_nonneg.eq_or_lt with w | w
    · exact g.rigid (gx.rig w.symm _ hx) (gy.shell _ hy) (gz.rig w.symm _ hz)
        (by rw [fst_u,fst_u,fst_u]; rfl) w.symm
    · by_contra ne
      exact h.not_gt (add_lt_add_of_lt_of_le (ray_select g w (gx.aim w _ hx) ne) y')
  refine ⟨x,?_⟩
  rw [x,add_le_add_iff_left] at h
  by_contra ne
  exact h.not_gt (y ne)

end Laser
end OAI.NumberTheory.EllipticRank.Apex
