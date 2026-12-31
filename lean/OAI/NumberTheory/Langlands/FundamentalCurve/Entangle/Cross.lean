module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Lift

@[expose] public section

open Set Filter Matrix Topology
open scoped Matrix.Norms.Elementwise
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

variable {ι : Type} [Fintype ι]
variable (κ : Fin 2 → ℝ) (g : Form (Test ι))

lemma cross_exists : ∃ f : Form (Test ι), SeesSym f ∧
    ∀ a b x y, f (probe a x) (probe b y) =
      (if a=b then κ a * g (mix a x y) (mix a x y) else 0) := by
  let L (a : Fin 2) (x : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] Test ι :=
    ⟨⟨mix a x,by simp⟩,by intros; exact mix_smul2 ..⟩
  let h (a : Fin 2) (x : ι → ℝ) (b : Fin 2) := (if a=b then κ a else 0) • g.pull (L a x)
  have e a b x y : h a x b y y =
      (if a=b then κ a * g (mix a x y) (mix a x y) else 0) := by
    simp only [h,Form.smul_app,Form.pull_app]
    split
    · rfl
    · exact zero_mul _
  obtain ⟨f,hs,hf⟩ := probe_biquadratic_exists h (by
    intro a b x y
    rw [e,e,mix_comm]
    by_cases he : a=b
    · subst b; rfl
    · rw [ite_eq_right he,ite_eq_right (Ne.symm he)])
  exact ⟨f,hs,fun _ _ _ _ => (hf ..).trans (e ..)⟩

/-- The interaction correction. -/
def cross : Form (Test ι) := (cross_exists κ g).choose

lemma sees_cross : SeesSym (cross κ g) := (cross_exists κ g).choose_spec.1

@[simp] lemma cross_probe (a b : Fin 2) (x y : ι → ℝ) :
    cross κ g (probe a x) (probe b y) =
      (if a=b then κ a * g (mix a x y) (mix a x y) else 0) :=
  (cross_exists κ g).choose_spec.2 a b x y

lemma cross_add (h : Form (Test ι)) : cross κ (g+h) = cross κ g + cross κ h := by
  apply (sees_cross _ _).ext ((sees_cross _ _).add (sees_cross _ _))
  intro a b x y; simp only [cross_probe,Form.add_app]
  split <;> ring

lemma cross_smul (c : ℝ) : cross κ (c • g) = c • cross κ g := by
  apply (sees_cross _ _).ext ((sees_cross _ _).smul c)
  intro a b x y; simp only [cross_probe,Form.smul_app]
  split <;> ring

def crossLin : Form (Test ι) →ₗ[ℝ] Form (Test ι) where
  toFun := cross κ
  map_add' := cross_add κ
  map_smul' _ _ := cross_smul ..

lemma cross_sub (h : Form (Test ι)) : cross κ (g-h) = cross κ g - cross κ h :=
  (crossLin κ).map_sub _ _

lemma cross_pull {j : Type} [Fintype j] (C : Fin 2 → Matrix ι j ℝ) :
    cross κ (g.pull (substitute C)) = (cross κ g).pull (substitute C) := by
  apply (sees_cross _ _).ext ((sees_cross _ _).pull C)
  intro a b x y
  simp only [cross_probe, Form.pull_app, substitute_probe, substitute_mix]
  split
  · subst b; rfl
  · rfl

variable {κ g}

lemma SeesSym.nonneg (hs : SeesSym g)
    (h : ∀ a b x y, 0 ≤ g (probe a x) (probe b y))
    {X Y} (hx : X ∈ tests ι) (hy : Y ∈ tests ι) : 0 ≤ g X Y := by
  rw [←hs,←hs.right]
  apply tests_induction (p:=fun Z => 0 ≤ g Z (sym Y)) hx
  · intro _ _ h1 h2; rw [Form.add1]; exact add_nonneg h1 h2
  intro a x
  apply tests_induction (p:=fun Z => 0 ≤ g (probe a x) Z) hy
  · intro _ _ h1 h2; rw [Form.add2]; exact add_nonneg h1 h2
  · exact fun _ _ => h ..

lemma cross_nonneg (hk : ∀ a, 0 ≤ κ a) (hg : ∀ X, 0 ≤ g X X)
    {X Y} (hx : X ∈ tests ι) (hy : Y ∈ tests ι) : 0 ≤ cross κ g X Y :=
  (sees_cross _ _).nonneg (by
    intro a b x y; rw [cross_probe]; split
    · exact mul_nonneg (hk _) (hg _)
    · exact le_rfl) hx hy

lemma cross_mono (hk : ∀ a, 0 ≤ κ a) {f : Form (Test ι)} (h : ∀ X, f X X ≤ g X X)
    {X Y} (hx : X ∈ tests ι) (hy : Y ∈ tests ι) : cross κ f X Y ≤ cross κ g X Y := by
  have d (X) : 0 ≤ (g-f) X X := sub_nonneg.mpr (h _)
  have := cross_nonneg hk d hx hy
  rwa [cross_sub,Form.sub_app,sub_nonneg] at this

-- joint continuity from probes
lemma SeesSym.tendsto {I : Type*} {l : Filter I} {f : I → Form (Test ι)}
    (hg : SeesSym g) (hf : ∀ i, SeesSym (f i))
    (h : ∀ a b x y, Tendsto (fun i => f i (probe a x) (probe b y)) l
      (𝓝 (g (probe a x) (probe b y)))) : Tendsto f l (𝓝 g) := by
  let p X Y := Tendsto (fun i => f i X Y) l (𝓝 (g X Y))
  rw [Form.tendsto_iff]
  intro X Y
  suffices p (sym X) (sym Y) by
    simpa only [p,hg _ _,hg.right,hf _ _ _,(hf _).right] using this
  apply test_induction (p:=fun X => p X (sym Y)) X
  · unfold p; intro _ _ h1 h2; simp only [Form.sub1]; exact h1.sub h2
  intro a x
  apply test_induction
  · unfold p; intro _ _ h1 h2; simp only [Form.sub2]; exact h1.sub h2
  · exact fun _ _ => h ..

@[fun_prop] lemma continuous_cross {A : Type*} [TopologicalSpace A]
    {k : A → Fin 2 → ℝ} {f : A → Form (Test ι)} (hk : Continuous k) (hf : Continuous f) :
    Continuous (fun x => cross (k x) (f x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply (sees_cross _ _).tendsto (fun _ => sees_cross _ _)
  intro a b u v
  simp only [cross_probe]
  split
  · exact ((continuous_apply a).comp hk).continuousAt.mul
      (((Form.cont ..).comp hf).continuousAt)
  · exact tendsto_const_nhds

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
