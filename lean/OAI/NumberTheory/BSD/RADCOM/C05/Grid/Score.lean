module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Scales
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Sections
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Rigidity
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.TestOps
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Balanced

/-!
# Spectator invariance, score estimates

For two apart shapes and a grid on their sum, assume a criterion of
compatibility between them: freezing the completed sections grid at
any node and width of the first shape always gives a grid on the second.
Then for any fixed score on the first shape, the value after freezing
at a point and width of the second shape does not depend on that
choice (with appropriate mass).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet
open scoped Classical

variable {T : Tower} {C : Sheet} {k : Kinds}
variable {s t : Shape k} {W : Grid T C} {m : ℝ}
variable {F P Q : Face} {A B : HMat ℕ}

section Spectator
namespace ResTest

/-- Agreement on nodes suffices for agreement of test lengths. -/
private theorem len_agree [C.Length] {Z : Grid T C} {nodes : Face → Prop}
    (h : W.AgreeNodes nodes Z) {τ : ResTest} (v : τ.Valid nodes) (A) :
    τ.len W A = τ.len Z A := by
  exact v.len_congr (fun _ n => congrFun (h.X n) _) (fun _ _ n _ _ => by rw [h.res n])

private theorem entry_hom [C.Linear KB] {τ : ResTest} (v : τ.Valid s.Node)
    (h : s.Apart t) (g : W.Laws ((s+t).all false)) (ha : s.Valid false A)
    (j : τ.β) (i : τ.α) :
    (W.freeze (τ.src i) A).Hom (t.dom false) (W.freeze (τ.tgt j) A)
      (fun P B => τ.entry (W.freeze P B) A j i) := by
  have a := ha.mono (s.fits_add_left t)
  have r := (h.all_freeze (v.src i).face a).pre (t.dom_le_all _)
  have d := (h.all_freeze (v.tgt j).face a).pre (t.dom_le_all _)
  simp only [entry, Grid.freeze_X, Grid.freeze_res, Finset.union_comm _ (τ.src i),
    Finset.union_comm _ (τ.tgt j), add_comm _ A]
  cases c : τ.coef j i with
  | zero =>
      exact Grid.Hom.zero (g.typed.freeze r) (g.typed.freeze d)
  | pos =>
      exact g.cross_res r d (v.refines (by simp [c]))
  | neg =>
      exact (g.cross_res r d (v.refines (by simp [c]))).neg

private theorem factor [C.Length] [C.Ranked] [C.Reg] [C.Linear KB]
    [T.BasicLaws] [HMat.RegionTheory]
    {τ : ResTest} (v : τ.Valid s.Node)
    (h : s.Apart t) (g : W.Laws ((s+t).all false)) (ha : s.Valid false A)
    (bi : ∀ ⦃F⦄, s.Node F → (W.freeze F A).IsGrid t false (m * s.cap F A)) :
    ∃ c : ℝ, ∀ ⦃P B⦄, t.Node P → t.Valid false B →
      τ.len (W.freeze P B) A = c * t.cap P B := by
  let := Fintype.ofFinite τ.α
  let := Fintype.ofFinite τ.β
  have src (i) := bi (v.src i)
  have tgt (j) := bi (v.tgt j)
  have a := Grid.stack_stacked .canon (fun i => (src i).typed)
  have b := Grid.stack_stacked .canon (fun j => (tgt j).typed)
  have mat := a.mat b
    (φ := fun j i P B => τ.entry (W.freeze P B) A j i)
    (entry_hom v h g ha)
  obtain ⟨c, k⟩ := mat.stableGrid_ker (a.isGrid src) (b.isGrid tgt)
  refine ⟨c, ?_⟩
  intro P B hp hb
  rw [← k.len_eq hp hb]
  simp only [len, ker, matrix, domain, range, Grid.freeze_X, Grid.stackAt,
    StackShape.canon_make, Finset.union_comm P, add_comm B]

end ResTest

variable [T.Laws] [C.Length] [C.Complete] [C.HonestMeets] [C.Ab] [C.Linear KB]
variable [Grid.SectionsTheory] [HMat.RegionTheory]

theorem ScoreTest.Balanced.spectator {S : ScoreTest} (v : S.Balanced s)
    (h : s.Apart t) (g : W.IsGrid (s+t) false m)
    (bi : ∀ ⦃F⦄, s.Node F →
      ((W.sections (s+t)).freeze F S.A).IsGrid t false (m * s.cap F S.A))
    (hp : t.Point P) (ha : t.Valid false A) (hq : t.Point Q) (hb : t.Valid false B) :
    S.eval (W.freeze P A) (m * t.cap P A) = S.eval (W.freeze Q B) (m * t.cap Q B) := by
  obtain ⟨c, f⟩ := ResTest.factor v.valid h g.sections_regular.toLaws v.width bi
  have e {P B} (p : t.Point P) (b : t.Valid false B) :
      S.test.len (W.freeze P B) S.A / (m * t.cap P B) = c / m := by
    have z := (W.agree_sections (s+t)).freeze P B
      (d' := s.Node) (fun _ n => by rw [Finset.union_comm]; exact h.node_left n p)
    rw [← ResTest.len_agree z v.valid, f p.node b,
      mul_div_mul_right c m (p.cap_pos B).ne']
  rw [eval, eval, e hp ha, e hq hb]

end Spectator

/-! ## Estimates -/

namespace ResTest

/-- Capacity bound on restriction kernel length, divided by mass. -/
def capSum (τ : ResTest) (s : Shape k) (A : HMat ℕ) : ℝ :=
  ∑ᶠ i, s.cap (τ.src i) A

variable {τ : ResTest}

theorem Valid.capSum_nonneg [HMat.RegionTheory] (h : τ.Valid s.Node) (A) :
    0 ≤ τ.capSum s A := by
  let := Fintype.ofFinite τ.α
  rw [capSum, finsum_eq_sum_of_fintype]
  exact Finset.sum_nonneg (fun i _ => (h.src i).face.cap_nonneg A)

theorem Valid.len_le_capSum [C.Length] [C.Linear KB] {rw : Bool}
    (h : τ.Valid s.Node) (g : W.IsGrid s rw m) (ha : s.Valid rw A) :
    τ.len W A ≤ m * τ.capSum s A := by
  let := Fintype.ofFinite τ.α
  refine (len_bound ..).trans_eq ?_
  rw [capSum, finsum_eq_sum_of_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => g.rk (h.src i) ha

end ResTest

namespace ScoreTest

/-- Positive bound on absolute score. -/
def bound (S : ScoreTest) (s : Shape k) : ℝ :=
  |S.scale| * |S.test.capSum s S.A| + |S.offset| + 1

theorem bound_pos (S : ScoreTest) (s : Shape k) : 0 < S.bound s := by
  unfold bound
  positivity

namespace Balanced

variable [C.Length] [C.Linear KB] {S : ScoreTest}

theorem abs_eval_le [HMat.RegionTheory] (v : S.Balanced s) (g : W.IsGrid s false m) :
    |S.eval W m| ≤ S.bound s := by
  have nn := v.valid.capSum_nonneg S.A
  have ratio : S.test.len W S.A / m ≤ S.test.capSum s S.A := by
    rcases g.mass_nonneg.eq_or_lt with rfl | pos
    · simpa using nn
    rw [div_le_iff₀ pos, mul_comm]
    exact v.valid.len_le_capSum g v.width
  refine (abs_add_le ..).trans (le_add_of_le_of_nonneg ?_ zero_le_one)
  rw [abs_mul, abs_of_nonneg nn,
    abs_of_nonneg (div_nonneg (ResTest.len_nonneg ..) g.mass_nonneg)]
  exact add_le_add (mul_le_mul_of_nonneg_left ratio (abs_nonneg _)) le_rfl

theorem mass_eval (v : S.Balanced s) (g : W.IsGrid s false m) :
    m * S.eval W m = S.scale * S.test.len W S.A + m * S.offset := by
  rw [eval, mul_add, mul_left_comm]
  by_cases hm : m = 0
  · subst m
    have h := v.valid.len_le_capSum g v.width
    rw [zero_mul] at h
    rw [le_antisymm h (ResTest.len_nonneg ..), zero_mul]
  · rw [mul_div_cancel₀ _ hm]

theorem filtration [T.BasicLaws] [C.Ab] [C.Ranked] [HMat.RegionTheory]
    (v : S.Balanced s) (g : W.IsGrid s false m)
    {n U} (u : W.StableGrid s false n U) :
    m * S.eval W m ≤
      n * S.eval (W.sub U) n + (m-n) * S.eval (W.quot U) (m-n) := by
  rw [v.mass_eval g, v.mass_eval u.sub, v.mass_eval (u.quot g)]
  have h := mul_le_mul_of_nonneg_left
    (ResTest.Valid.len_le_add_quot (D := s.dom false) v.valid g.typed v.width u.toStable)
    v.nonneg
  linarith

omit [C.Linear KB] in
theorem iso (v : S.Balanced s) {Z f} (i : W.Iso (s.dom false) Z f) (m : ℝ) :
    S.eval W m = S.eval Z m := by
  rw [eval, eval, ResTest.Valid.len_iso v.valid i v.width]

variable [C.Tensor] [C.Rectangle] [C.ProductLength] {X : C.Ob}

theorem tensorLeft (v : S.Balanced s) (g : W.IsGrid s false m) (hx : X.rk ≠ 0) :
    S.eval (W.tensorLeft X) (X.rk * m) = S.eval W m := by
  rw [eval, eval, ResTest.Valid.len_tensorLeft v.valid g.typed v.width, mul_div_mul_left _ _ hx]

theorem tensorRight (v : S.Balanced s) (g : W.IsGrid s false m) (hx : X.rk ≠ 0) :
    S.eval (W.tensorRight X) (m * X.rk) = S.eval W m := by
  rw [eval, eval, ResTest.Valid.len_tensorRight v.valid g.typed v.width, mul_div_mul_right _ _ hx]

end Balanced
end ScoreTest

/-- Quantitative detection. To be supplied via ultraproducts. -/
class ScoreDetection : Prop where
  detect {k : Kinds} {s : Shape k} {S : ScoreTest} (balanced : S.Balanced s)
      (T : Tower) [T.Laws] {C : Sheet} [C.Length] [C.Complete] [C.HonestMeets] [C.Ab]
      [C.Linear KB] [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Compatible KB]
      (scales : Scales C) {ε : ℝ} (pos : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ ⦃W : Grid T C⦄ ⦃m⦄, W.IsGrid s false m → 0 < m →
      ε ≤ S.eval W m → W.ratio s m ∅ s.I ≤ 1 - δ

theorem ScoreTest.Balanced.detect [ScoreDetection] {S : ScoreTest}
    (v : S.Balanced s) (T : Tower) [T.Laws]
    [C.Length] [C.Complete] [C.HonestMeets] [C.Ab]
    [C.Linear KB] [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Compatible KB]
    (scales : Scales C) {ε : ℝ} (pos : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ ⦃W : Grid T C⦄ ⦃m⦄, W.IsGrid s false m → 0 < m →
      ε ≤ S.eval W m → W.ratio s m ∅ s.I ≤ 1 - δ :=
  ScoreDetection.detect v T scales pos

end OAI.NumberTheory.BSD.RADCOM.C05
