module

public import OAI.NumberTheory.BSD.C06.Frame.Pattern
public import OAI.NumberTheory.BSD.C06.Poly.Defs

@[expose] public section
noncomputable section

set_option autoImplicit false
open Topology

namespace OAI.NumberTheory.BSD.C06.Frame

variable {σ τ υ : Type}

/-- Diagonal width. -/
abbrev diagW (s : Scope) (x : Axis → ℝ) : Width :=
  FMat.diag s fun i => x i

/-- Default width. -/
def dflt (s : Scope) : Width := diagW s (fun _ => 1 / 2)

/-- Expected diagonal polynomial. -/
def diagVal (u : Pattern σ) (x : Axis → ℝ) : ℝ :=
  ∏ a ∈ u.edges, (x a.1.a + x a.1.b)

/-- State space for the Euler label. -/
structure Good (σ : Type) where
  poly : Pattern σ → EP.Poly
  on (u) : (poly u).On u.scope
  nonneg (u) : (poly u).Nonneg 0
  rename {u : Pattern σ} {f} : Renames u.scope f → ∀ W,
    poly (u.rename f) (pullW (graphW u.scope f) W) = poly u W
  split {u v : Pattern σ} : Disjoint u.scope v.scope →
    EP.Split u.scope v.scope (poly (u ∪ v)) (poly u) (poly v)
  diag (u) (x : Axis → ℝ) : poly u (diagW u.scope x) = diagVal u x

namespace Good

variable {F G : Good σ} {u v : Pattern σ}

lemma poly_injective : Function.Injective (poly (σ := σ)) := by
  rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ rfl
  rfl

@[ext] lemma ext (h : ∀ u, F.poly u = G.poly u) : F = G :=
  poly_injective (funext h)

instance : TopologicalSpace (Good σ) := .induced poly inferInstance

lemma isEmbedding_poly : IsEmbedding (poly (σ := σ)) :=
  ⟨⟨rfl⟩, poly_injective⟩

lemma continuous_poly (u : Pattern σ) : Continuous (fun F : Good σ => F.poly u) :=
  (continuous_apply _).comp isEmbedding_poly.continuous

lemma continuous_eval (u : Pattern σ) (W : Width) :
    Continuous (fun F : Good σ => F.poly u W) :=
  (EP.Poly.continuous_eval W).comp (continuous_poly u)

instance : T2Space (Good σ) := isEmbedding_poly.t2Space

instance : MeasurableSpace (Good σ) := borel (Good σ)

instance : BorelSpace (Good σ) := ⟨rfl⟩

end Good

lemma diagVal_congr (u : Pattern σ) {x y : Axis → ℝ} (he : Set.EqOn x y u.scope) :
    diagVal u x = diagVal u y := by
  apply Finset.prod_congr rfl
  intro a ha
  have h := Pattern.scope_sub ha
  rw [he (h a.1.a_mem), he (h a.1.b_mem)]

lemma diagVal_half (u : Pattern σ) :
    diagVal u (fun _ => 1 / 2) = 1 := by simp only [diagVal, add_halves, Finset.prod_const_one]

@[simp] lemma diagVal_empty (x : Axis → ℝ) :
    diagVal (∅ : Pattern σ) x = 1 := by simp [diagVal]

@[simp] lemma diagVal_single (e : Edge) (i : σ) (x : Axis → ℝ) :
    diagVal (Pattern.single e i) x = x e.a + x e.b := by simp [diagVal]

lemma diagVal_union {u v : Pattern σ} (d : Disjoint u.scope v.scope) (x : Axis → ℝ) :
    diagVal (u ∪ v) x = diagVal u x * diagVal v x := by
  classical
  rw [diagVal, Pattern.edges_union d, Finset.prod_union (Pattern.disjoint_edges d)]
  rfl

lemma diagVal_rename {u : Pattern σ} {f} (hf : Renames u.scope f) (x : Axis → ℝ) :
    diagVal (u.rename f) x = diagVal u (x ∘ f) := by
  classical
  rw [diagVal, Pattern.edges_rename hf, Finset.prod_image (Pattern.rename_injOn hf)]
  apply Finset.prod_congr rfl
  intro a ha
  have hg := hf.mono (Pattern.scope_sub ha)
  simp only [Edge.rename_a hg, Edge.rename_b hg, Function.comp_apply]

@[simp] lemma diagVal_map (u : Pattern σ) (k : σ → τ) (x : Axis → ℝ) :
    diagVal (u.map k) x = diagVal u x := by
  classical
  rw [diagVal, Pattern.edges_map, Finset.prod_image (u.map_injOn k)]
  rfl

namespace Good

lemma normalized (F : Good σ) (u : Pattern σ) :
    F.poly u (dflt u.scope) = 1 := by rw [dflt, F.diag, diagVal_half]

/-- Restrict a good state by relabeling along a map on letters. -/
def res (F : Good σ) (k : τ → σ) : Good τ where
  poly u := F.poly (u.map k)
  on u := by simpa only [Pattern.scope_map] using F.on (u.map k)
  nonneg u := F.nonneg _
  rename {u f} hf W := by
    rw [Pattern.map_rename]
    simpa only [Pattern.scope_map] using
      F.rename (u := u.map k) (f := f) (by rwa [Pattern.scope_map]) W
  split {u v} d := by
    rw [Pattern.map_union]
    simpa only [Pattern.scope_map] using
      F.split (u := u.map k) (v := v.map k) (by simpa using d)
  diag u x := by simpa using F.diag (u.map k) x

@[simp] lemma res_poly (F : Good σ) (k : τ → σ) (u : Pattern τ) :
    (F.res k).poly u = F.poly (u.map k) := rfl

@[simp] lemma res_id (F : Good σ) : F.res id = F :=
  Good.ext fun _ => by simp

lemma res_comp (F : Good σ) (k : τ → σ) (l : υ → τ) :
    F.res (k ∘ l) = (F.res k).res l :=
  Good.ext fun _ => by simp [Pattern.map_comp]

lemma continuous_res (k : τ → σ) : Continuous (fun F : Good σ => F.res k) :=
  isEmbedding_poly.continuous_iff.mpr
    (continuous_pi fun u => continuous_poly (u.map k))

end Good

class GoodCompact : Prop where
  compact (σ : Type) : CompactSpace (Good σ)
  metrizable (σ : Type) [Countable σ] : TopologicalSpace.MetrizableSpace (Good σ)

attribute [instance] GoodCompact.compact GoodCompact.metrizable

end OAI.NumberTheory.BSD.C06.Frame
