module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Array
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.BlendBasic

/-!
# Joint convexity for sensors

Generic canvas for more general motions (records moving independently;
arbitrary l.s.c. positive-part profiles). Combine with background products,
and use

* `Samples.Blend.price` for generic, `Scene.Blend.price` for local convexity;
* `Samples.price_vert`, `Scene.price_vert` for translation invariance.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF

variable {N I J W L : Type} [Finite L]

lemma Samples.Blend.finprod {B : Samples N} {wt : Weight J} [Finite J]
    {s : Finset I} {x : I → B.Pack L} {y : J → I → B.Pack L}
    (h : ∀ i ∈ s, B.Blend wt (x i) (fun j => y j i)) :
    B.Blend wt (∏ i ∈ s, x i) (fun j => ∏ i ∈ s, y j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using B.blend_one (L := L) wt
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun k hk => h _ (Finset.mem_insert_of_mem hk))

variable [VerticalSystem] [Nontrivial N]

def canvas (B : Samples N)
    (a : Apt N) (y : I → L → AlgClosure ℚ) (u : W → Plane) (f : I → Plane → ℝ) :
    B.Pack L :=
  fun p i => (sense (B.loc p i) a (fun j l => B.emb p i (y j l)) u f).val

variable [TestAPI]

lemma Samples.blend_canvas (B : Samples N)
    [Finite J] (wt : Weight J)
    (a : Apt N) (y : I → L → AlgClosure ℚ)
    {u : J → W → Plane} {u₀ : W → Plane} (hu : ∀ k, u₀ k = wt.bary (fun j => u j k))
    {f : J → I → Plane → ℝ} {f₀ : I → Plane → ℝ}
    (hf : ∀ j i, IsDepth (f j i)) (hf₀ : ∀ i, IsDepth (f₀ i))
    (h : ∀ i q, f₀ i q ≤ wt.bary (fun j => f j i q)) :
    B.Blend wt (canvas B a y u₀ f₀) (fun j => canvas B a y (u j) (f j)) := by
  intro p k
  unfold canvas sense
  apply Scene.Blend.supState
  · apply Scene.Blend.iSupState
    exact fun z => (B.loc p k).D.blend_record wt a _ (hu z)
  · apply Scene.Blend.iSupState
    intro i
    apply LocalScene.blend_test _ (Reading.valid_physical _) (hf₀ i) _ _ _ _ (wt.bary_const 0).symm
      (fun j => hf j i)
    exact Filter.Eventually.of_forall fun q => (h i q).trans
      (wt.bary_mono fun _ => le_posPart _)

/-- Explanation of what translating the canvas does: move recorded
sites and the testing center. -/
lemma vert_sense {p : ℕ} [Fact p.Prime] (c : LocalScene p N)
    (b : ℝ) (a : Apt N) (y : I → L → QpBar p) (u : W → Plane)
    {f : I → Plane → ℝ} (hf : ∀ i, IsDepth (f i)) :
    c.D.vertState b (sense c a y u f) =
      (⨆ j, c.D.record (higher b (a.site (u j))) id) ⊔
      (⨆ i, c.test a b (Reading.physical (letter ∘ y i)) (f i)) := by
  simp only [sense, map_sup, OrderIso.map_iSup, Scene.vert_record]
  congr 1
  exact iSup_congr fun i => by
    rw [LocalScene.vert_test c (Reading.valid_physical _) (hf i), zero_add]

namespace Wide.Cluster

variable (r : Cluster N L) (B : Samples N)

/-- Cluster with movable relative record sites and profiles.
At the sensor's own scaled sites and profiles this is `readAt`. -/
def paint (c : ℝ) (s : r.X → ℝ) (u : r.W → Plane) (f : r.I → Plane → ℝ) :=
  B.pull r.symbol (B.vert c
    (canvas B r.apt (includeY r.F r.y) u f * B.score 0 id s))

omit [TestAPI] in
lemma vert_paint (t c : ℝ) (s u f) :
    B.vert t (paint r B c s u f) = paint r B (c + t) s u f := by
  simp only [paint, Samples.vert_pull, Samples.vert_vert]

lemma blend_paint [Finite J] (wt : Weight J)
    {c : J → ℝ} {c₀} (hc : c₀ = wt.bary c)
    {s : J → r.X → ℝ} {s₀} (hs : s₀ = wt.bary s)
    {u : J → r.W → Plane} {u₀ : r.W → Plane} (hu : ∀ k, u₀ k = wt.bary (fun j => u j k))
    {f : J → r.I → Plane → ℝ} {f₀ : r.I → Plane → ℝ}
    (hf : ∀ j i, IsDepth (f j i)) (hf₀ : ∀ i, IsDepth (f₀ i))
    (h : ∀ i q, f₀ i q ≤ wt.bary (fun j => f j i q)) :
    B.Blend wt (paint r B c₀ s₀ u₀ f₀) (fun j => paint r B (c j) (s j) (u j) (f j)) := by
  unfold paint
  apply Samples.Blend.pull
  apply Samples.Blend.vert _ hc
  apply Samples.Blend.mul (B.blend_canvas wt _ _ hu hf hf₀ h)
  simpa only [Apt.site_zero] using B.blend_score wt r.apt id (wt.bary_const 0).symm hs

end Wide.Cluster
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
