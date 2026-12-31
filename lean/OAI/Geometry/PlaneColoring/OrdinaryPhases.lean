module
public import OAI.Geometry.PlaneColoring.CircleWords
public import OAI.Geometry.PlaneColoring.Cover.BeamDefinitions
public import OAI.Geometry.PlaneColoring.Cover.PersistenceAndRecurrence
import OAI.Geometry.PlaneColoring.Cover.BeamProbe

/-!
# Ordinary phases

Every phase has a punctured neighborhood consisting of ordinary phases.
-/

@[expose] public section

namespace OAI.Geometry.PlaneColoring
open Set Filter _root_.Topology
open scoped InnerProductSpace

namespace Words

/-- A tangent at the perpendicular implies tangents on either side of it. -/
def Split (P : ℝ → Prop) (d : ℝ) : Prop :=
  P (d + 3/2) →
    (∃ θ, ⟪ray θ, ray d⟫_ℝ < 0 ∧ P θ) ∧ (∃ θ, 0 < ⟪ray θ, ray d⟫_ℝ ∧ P θ)

private lemma eventually_of_pairwise (a : ℝ) {q : ℝ → Prop}
    (h : ∀ u v, u < v → v < u + 1 → ¬ q u → ¬ q v → False) :
    ∀ᶠ x in 𝓝[≠] a, q x := by
  by_contra hbad
  have hf := not_eventually.mp hbad
  have near : Ioo (a-1/2) (a+1/2) ∈ 𝓝[≠] a :=
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨u, (hu : ¬ q u), ⟨lo,hi⟩, (ne : u ≠ a)⟩ :=
    (hf.and_eventually ((eventually_mem_set.mpr near).and eventually_mem_nhdsWithin)).exists
  obtain ⟨v, hv, ⟨lo',hi'⟩, hne⟩ := (hf.and_eventually
    ((eventually_mem_set.mpr near).and (eventually_ne_nhdsWithin ne.symm))).exists

  rcases hne.lt_or_gt with lt | gt
  · exact h v u lt (by linarith) hv hu
  · exact h u v gt (by linarith) hu hv

lemma eventually_split (P : ℝ → Prop) (a k : ℝ) :
    ∀ᶠ x in 𝓝[≠] a, Split P (x + k) := by
  simp_rw [Split, imp_and, eventually_and]
  constructor
  · apply eventually_of_pairwise
    intro u v lt hv hu hn
    have pv := (Classical.not_imp.mp hn).1
    refine (Classical.not_imp.mp hu).2 ⟨_, ?_, pv⟩
    rw [inner_ray_neg (abs_le.mpr (by constructor <;> linarith))]
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  · apply eventually_of_pairwise
    intro u v lt hv hu hn
    have pu := (Classical.not_imp.mp hu).1
    refine (Classical.not_imp.mp hn).2 ⟨_, ?_, pu⟩
    rw [inner_ray_pos (abs_le.mpr (by constructor <;> linarith)), abs_lt]
    constructor <;> linarith

end Words
namespace Cover
open Words

structure OrdinaryDir (H : Cover) (x : ℂ) (d : ℝ) : Prop where
  tangent (c) : Split (H.Tangent x c) d
  through (c) : Split (H.ThroughTangent x c) d
  noR (a b) : H.Edge x a b → ¬ H.R (x + ray d) a b

def Ordinary (H : Cover) (x : ℂ) (θ : ℝ) : Prop :=
  ∀ k : ℤ, H.OrdinaryDir x (θ + k)

variable {H : Cover} {x : ℂ} {θ d : ℝ}

lemma OrdinaryDir.congr (h : H.OrdinaryDir x d) (e : ray d = ray θ) :
    H.OrdinaryDir x θ := by
  have e' : ray (θ + 3/2) = ray (d + 3/2) := by simp only [ray_add, e]
  constructor
  · intro c hc
    rw [← e]
    exact h.tangent c (hc.congr e')
  · intro c hc
    rw [← e]
    exact h.through c (hc.congr e')
  · rw [← e]
    exact h.noR

lemma Ordinary.add (h : H.Ordinary x θ) (k : ℤ) : H.Ordinary x (θ + k) := by
  intro j
  simpa [add_assoc] using h (k+j)

lemma Ordinary.add_nat (h : H.Ordinary x θ) (k : ℕ) : H.Ordinary x (θ + k) := by
  simpa using h.add k

lemma Ordinary.dir_nat (h : H.Ordinary x θ) (k : ℕ) : H.OrdinaryDir x (θ + k) := by
  simpa using h k

variable (H) (x)

private lemma eventually_dir (θ k : ℝ) : ∀ᶠ y in 𝓝[≠] θ, H.OrdinaryDir x (y+k) := by
  have noR : ∀ᶠ y in 𝓝[≠] θ, ∀ a b, H.Edge x a b → ¬ H.R (x + ray (y+k)) a b := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    apply eventually_of_pairwise
    intro u v huv hv hu hn
    push Not at hu hn
    have e := hu.2.unique (dist_add_ray' ..) hu.1 hn.2 (dist_add_ray' ..)

    have eq := ray_inj (by rw [abs_lt]; constructor <;> linarith) (add_left_cancel e)
    linarith
  filter_upwards [noR,
    eventually_all.mpr (fun c => eventually_split (H.Tangent x c) θ k),
    eventually_all.mpr (fun c => eventually_split (H.ThroughTangent x c) θ k)]
    with y h h' h''
  exact ⟨h', h'', h⟩

lemma eventually_ordinary (θ : ℝ) : ∀ᶠ y in 𝓝[≠] θ, H.Ordinary x y := by
  filter_upwards [eventually_all.mpr (fun k : Hex => H.eventually_dir x θ k.val)]
    with y h k
  exact (h k).congr (ray_hex y k)

lemma eventually_ordinary_germ (θ t) : ∀ᶠ y in germ θ t, H.Ordinary x y := by
  apply (H.eventually_ordinary x θ).filter_mono
  cases t
  · exact nhdsLT_le_nhdsNE θ
  · exact nhdsGT_le_nhdsNE θ

lemma plot_exists_ordinary {w : Word} (h : H.plot x θ w) :
    ∃ θ, H.Ordinary x θ ∧ H.plot x θ w :=
  ((H.eventually_ordinary x θ).and
    (((H.plot x).eventually h).filter_mono nhdsWithin_le_nhds)).exists

end Cover
end OAI.Geometry.PlaneColoring
