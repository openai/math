module
public import OAI.NumberTheory.BSD.AG.Widths.Axis
public import Mathlib.Analysis.Quaternion

@[expose] public section
noncomputable section

open scoped Quaternion

namespace OAI.NumberTheory.BSD.C12

structure Shadow where
  Pt : Type*
  ax : Pt → Axis
  score : Pt → ℝ
  pair : Pt → Pt → ℍ
  herm {x y} : ax x ≠ ax y → star (pair x y) = pair y x
  clone (x : Pt) (s : Scope) :
    ∃ y, ax y ∉ s ∧ (ax y).color = (ax x).color ∧ score y = score x ∧
      ∀ z, ax x ≠ ax z → ax y ≠ ax z → pair y z = pair x z
  rad (x y z) (c : ℝ) :
    ax x ≠ ax y → ax x ≠ ax z → ax y ≠ ax z →
    score x + c^2 * score y - 2*c*(pair x y).re = 0 →
    pair x z = c • pair y z

namespace Shadow
variable (S : Shadow)

structure Twin (x y : S.Pt) : Prop where
  color : (S.ax y).color = (S.ax x).color
  score : S.score y = S.score x
  pair (z : S.Pt) : S.ax x ≠ S.ax z → S.ax y ≠ S.ax z → S.pair y z = S.pair x z

theorem Twin.refl (x : S.Pt) : S.Twin x x := ⟨rfl, rfl, fun _ _ _ => rfl⟩

theorem twin (x : S.Pt) (s : Scope) : ∃ y, S.ax y ∉ s ∧ S.Twin x y := by
  obtain ⟨y, hy, a, b, c⟩ := S.clone x s
  exact ⟨y, hy, a, b, c⟩

@[no_expose]
def row (x y : S.Pt) : ℍ :=
  S.pair (S.twin x {S.ax y}).choose y

def Clean (x : S.Pt) : Prop :=
  (S.row x x).re = S.score x

variable {S} {x y x' y' : S.Pt}

lemma Twin.cross (hx : S.Twin x x') (hy : S.Twin y y')
    (a : S.ax x' ≠ S.ax y') (b : S.ax x' ≠ S.ax y) (c : S.ax y' ≠ S.ax x) :
    S.pair x' y = star (S.pair y' x) := by
  rw [S.herm c, ← hx.pair y' c.symm a, ← S.herm a.symm, hy.pair x' b.symm a.symm, S.herm b.symm]

theorem Twin.row_pair (hx : S.Twin x x') (h : S.ax x' ≠ S.ax y) :
    S.row x y = S.pair x' y := by
  let x₀ := (S.twin x {S.ax y}).choose
  obtain ⟨a, hx₀⟩ : S.ax x₀ ≠ S.ax y ∧ S.Twin x x₀ := by
    exact ⟨fun h => (S.twin x {S.ax y}).choose_spec.1 (Finset.mem_singleton.mpr h),
      (S.twin x {S.ax y}).choose_spec.2⟩
  obtain ⟨y', hy, e⟩ := S.twin y {S.ax x, S.ax x', S.ax x₀}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  exact (hx₀.cross e (Ne.symm hy.2.2) a hy.1).trans (hx.cross e (Ne.symm hy.2.1) h hy.1).symm

variable (S)

theorem row_pair (h : S.ax x ≠ S.ax y) : S.row x y = S.pair x y :=
  (Twin.refl ..).row_pair h

theorem row_herm (x y : S.Pt) : star (S.row x y) = S.row y x := by
  obtain ⟨x', hx, a⟩ := S.twin x {S.ax y}
  obtain ⟨y', hy, b⟩ := S.twin y {S.ax x, S.ax x'}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx hy
  rw [a.row_pair hx, b.row_pair hy.1, a.cross b (Ne.symm hy.2) hx hy.1, star_star]

theorem row_self (x : S.Pt) : S.row x x = ((S.row x x).re : ℍ) :=
  Quaternion.star_eq_self.mp (S.row_herm x x)

variable {S}

theorem Twin.row (hx : S.Twin x x') : S.row x' = S.row x := by
  funext y
  obtain ⟨y', hy, t⟩ := S.twin y {S.ax x, S.ax x'}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  rw [← S.row_herm y x', ← S.row_herm y x, t.row_pair hy.1, t.row_pair hy.2,
    S.herm hy.1, S.herm hy.2, hx.pair y' (Ne.symm hy.1) (Ne.symm hy.2)]

theorem Twin.row_right (hy : S.Twin y y') (x : S.Pt) : S.row x y' = S.row x y := by
  rw [← S.row_herm, hy.row, S.row_herm]

theorem Clean.self (hx : S.Clean x) : S.row x x = (S.score x : ℍ) :=
  (S.row_self x).trans (congrArg _ hx)

variable (S)

theorem row_rad {x y : S.Pt} {c : ℝ}
    (h : S.score x + c^2 * S.score y - 2*c*(S.row x y).re = 0) :
    S.row x = c • S.row y := by
  funext z
  obtain ⟨x', hx, a⟩ := S.twin x {S.ax z}
  obtain ⟨y', hy, b⟩ := S.twin y {S.ax z, S.ax x'}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx hy
  rw [Pi.smul_apply, a.row_pair hx, b.row_pair hy.1]
  apply S.rad _ _ _ _ (Ne.symm hy.2) hx hy.1
  rwa [a.score, b.score, ← a.row_pair (Ne.symm hy.2), b.row_right]

theorem row_eq {x y : S.Pt}
    (h : S.score x + S.score y - 2*(S.row x y).re = 0) :
    S.row x = S.row y := by
  rw [S.row_rad (x:=x) (y:=y) (c:=1) (by simpa), one_smul]

/-- Testing against a fresh copy suffices, useful for geometric operations. -/
theorem test_fresh (s : Scope) (p : (S.Pt → ℍ) → Prop)
    (h : ∀ z : S.Pt, S.ax z ∉ s → p (S.row · z)) (z : S.Pt) : p (S.row · z) := by
  obtain ⟨z', hz, a⟩ := S.twin z s
  simpa only [a.row_right] using h z' hz

theorem add_fresh {x y z : S.Pt} (h : S.ax x ≠ S.ax y)
    (score : S.score z = S.score x + S.score y + 2 * (S.pair x y).re)
    (add : ∀ w, S.ax w ≠ S.ax x → S.ax w ≠ S.ax y → S.ax w ≠ S.ax z →
      S.pair z w = S.pair x w + S.pair y w)
    (hx : S.Clean x) (hy : S.Clean y) :
    S.Clean z ∧ S.row z = S.row x + S.row y := by
  have e (w) : S.row z w = S.row x w + S.row y w := by
    refine S.test_fresh {S.ax x, S.ax y, S.ax z} (fun f => f z = f x + f y) ?_ w
    intro w hw
    dsimp only
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    rw [S.row_pair (Ne.symm hw.1), S.row_pair (Ne.symm hw.2.1), S.row_pair (Ne.symm hw.2.2)]
    exact add w hw.1 hw.2.1 hw.2.2
  refine ⟨?_, funext e⟩
  rw [Clean, e, ← S.row_herm z x, ← S.row_herm z y, e, e, ← S.row_herm x y, score,
    S.row_pair h]
  simp only [Quaternion.re_add, Quaternion.re_star]
  unfold Clean at hx hy
  rw [hx, hy]
  ring

theorem link_fresh {x y : S.Pt} {q : ℍ} (hq : q * star q = 1)
    (score : S.score y = S.score x) (s : Scope)
    (link : ∀ w, S.ax w ≠ S.ax x → S.ax w ≠ S.ax y → S.ax w ∉ s →
      S.pair y w = q * S.pair x w)
    (hx : S.Clean x) :
    S.Clean y ∧ S.row y = q • S.row x := by
  have e (w) : S.row y w = q * S.row x w := by
    refine S.test_fresh (insert (S.ax x) (insert (S.ax y) s)) (fun f => f y = q * f x) ?_ w
    intro w hw
    dsimp only
    simp only [Finset.mem_insert, not_or] at hw
    rw [S.row_pair (Ne.symm hw.1), S.row_pair (Ne.symm hw.2.1)]
    exact link w hw.1 hw.2.1 hw.2.2
  refine ⟨?_, funext e⟩
  rw [Clean, e, ← S.row_herm y x, e, star_mul, S.row_herm x x, hx.self,
    Quaternion.coe_commutes, ← mul_assoc, hq, one_mul, Quaternion.re_coe, score]

end Shadow
end OAI.NumberTheory.BSD.C12
