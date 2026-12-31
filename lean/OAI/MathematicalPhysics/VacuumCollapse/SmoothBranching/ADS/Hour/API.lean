module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineContrast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.DiskRelabel

/-!
# Normalizing the early comparison gauge

Companion result on comparison gauges in all reflecting experiments. For comparisons `Scale.Good`,
`Scale.Fits`, `Scale.Agrees` respectively, we can additionally use
charts in which even the compactified metric `defZ² g` induces **the**
prescribed cylindrical representative (not just conformal).

This requires allowing reparametrization of the disk in those comparisons.
No change to the data sets is needed.

Use `API.normalize` once with `b = R.a` for the reference comparison at an
index of the sequence, then on any number of corresponding
examples. The **same** new chart works for all precisions k paid for
by n; so e.g. one reference gauge choice along the sequence for all
fixed-order limits. We also give tools for using a single gauge
per datum even across experiments, and for the alternatives of
quotienting by relabelings or checking distinction of data even
up to isometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Hour

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Matrix.Norms.Elementwise

def level (t : ℝ) : Set (V 4) :=
  tx t '' disk

/-- A new slab chart in X, normalized on the wall in the marked
coordinates. Its spatial reparametrization from the old chart keeps
the early-time region unchanged (slice by slice). -/
structure Chart (T : ℝ) (X : Universe) (b : Rep)
    (H : V 4 → V 4) (a : Rep) : Prop where
  levels : ∀ t ∈ Icc 0 T, BijOn H (level t) (level t)
  chart : ∃ D f,
    earlySlab T ⊆ D ∧ b.Thread D ∧ b.wall.Good ∞ D ∧
    b.wall.Emb X.W ∞ D X.U f ∧ EqOn (f ∘ tx 0) X.σ disk ∧
    ∃ S, earlySlab T ⊆ S ∧ a.Thread S ∧ a.wall.Good ∞ S ∧
      a.wall.Emb b.wall ∞ S D H ∧ a.wall.Emb X.W ∞ S X.U (f ∘ H) ∧
      (∀ q, cylMap q ∈ S → a.wall.h.first cyl cylMap q = cylMetric q)

/-- Estimates for the new comparison, including the reference one.
For stress / charge / time estimates use the originals without change. -/
structure Fits (k : ℕ) (R : Scale) (a : Rep) : Prop where
  small : ∀ p ∈ earlySlab R.T₀, jnorm k (a - bg) p ≤ Scale.tol k
  eps_lower : ∀ j ≤ k, R.E ^ (1 / 2 + Scale.tol k) ≤ a.eps j
  eps_upper : ∀ j ≤ k, R.E ^ (1 / 2 - Scale.tol k) ≥ a.eps j
  gap : ∀ j ≤ k, 1 ≤ j → (k : ℝ) ≤ R.T₀ * (a.eps j) ^ 2

/-- Actual regular gauge with exact representative. -/
structure Exact (a : Rep) : Prop extends Rep.Germ a where
  induced : ∃ D, sheet ⊆ D ∧ a.wall.Good ∞ D ∧
    ∀ q, cylMap q ∈ D → a.wall.h.first cyl cylMap q = cylMetric q

class API : Prop where
  normalize :
    ∃ (N : Rep → Rep) (H : Rep → V 4 → V 4), ∀ k : ℕ, ∀ᶠ n in atTop,
      ∀ R : Scale, R.Good n → ∀ X b, R.Fits n X b →
        Chart R.T₀ X b (H b) (N b) ∧
        Fits k R (N b) ∧
        (R.Agrees n X b → ∀ p ∈ earlySlab R.T₀, jnorm k (N b - N R.a) p ≤ R.E ^ k)

  action : DiskRelabel.API

  /-- In particular, the data in the normalized chart (i.e. taking
  the new coordinates as the labeling) belong to the saturation of
  any data set containing the original. -/
  relabel {T : ℝ} {X : Universe} {b H a} :
    0 ≤ T → X.Dev → Chart T X b H a → ∃ φ,
      DiskRelabel φ ∧ EqOn (H ∘ tx 0) (tx 0 ∘ φ) disk ∧
      a.Germ ∧ a.data = DiskRelabel.act φ X.data

  /-- Near background, any actual gauge can be continuously normalized
  without changing disk orbit. Thus using jet neighborhoods among exact
  gauges also gives the same topology mod relabeling. -/
  near :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : Rep → Rep,
      (∀ a, Rep.Germ a → Rep.size (a - bg) 1 < δ → Exact (N a) ∧
        ∃ φ, DiskRelabel φ ∧ (N a).data = DiskRelabel.act φ a.data) ∧
      ∀ (k : ℕ) (B : ℝ), ∃ C : ℝ, ∀ a b, Rep.Germ a → Rep.Germ b →
        Rep.size (a - bg) (k + 1) ≤ B → Rep.size (b - bg) (k + 1) ≤ B →
        Rep.size (N a - N b) k ≤ C * Rep.size (a - b) (k + 1)

  /-- The contrast observable is intrinsic, also on the interior alone. -/
  grade_scalar {d : IData} :
    d.Admissible →
    d.grade = limsup (fun x : interior disk => -Coord.scalar d.h x / 6) (cocompact _)
  grade_isometry {a b : IData} {φ} :
    a.Admissible → b.Admissible → ContDiffOn ℝ ∞ φ (interior disk) →
    BijOn φ (interior disk) (interior disk) →
    EqOn b.h (Coord.pullback φ a.h) (interior disk) → b.grade = a.grade
  grade_relabel {d : IData} {φ} :
    d.Admissible → DiskRelabel φ → (DiskRelabel.act φ d).grade = d.grade

  /-- Choose just *one* gauge across the whole experiment for a datum,
  even if quotienting (then also one choice of data representative):
  take S a singleton or a disk orbit. Prioritize the reference gauge.
  Here X is any occurrence (for this S). We may need to use a disk
  relabeling for X if S is not a singleton. -/
  selectOne (R : ℕ → Scale)
    (good : ∀ n, (R n).Good (n + 1)) (sep : ∀ n, (R (n + 1)).E < (R n).E / 2)
    (S : Set IData)
    (orbit : ∀ a ∈ S, a.Admissible → ∀ d ∈ S, d.Admissible →
      ∃ φ, DiskRelabel φ ∧ DiskRelabel.act φ d = a) :
    ∃ b, ∀ n ≥ 1, ((R n).ref.data ∈ S → b = (R n).a) ∧
      ∀ X : Universe, X.data ∈ S → (R n).Comp (n + 1) X →
        ∃ φ, DiskRelabel φ ∧ (S.Subsingleton → φ = id) ∧
          (R n).Agrees (n + 1) { X with σ := X.σ ∘ φ } b

/-- One gauge per datum across all experiments. Also use these choices
as the input gauges to `normalize` if using the normalized variant. -/
lemma API.selector (h : API) (R : ℕ → Scale)
    (good : ∀ n, (R n).Good (n + 1)) (sep : ∀ n, (R (n + 1)).E < (R n).E / 2) :
    ∃ b : IData → Rep, ∀ n ≥ 1,
      b (R n).ref.data = (R n).a ∧
        ∀ X, (R n).Comp (n + 1) X → (R n).Agrees (n + 1) X (b X.data) := by
  have := h.action
  choose b hb using fun d => h.selectOne R good sep {d} (by
    intro x hx _ y hy had
    exact ⟨id, DiskRelabel.API.refl,
      (DiskRelabel.API.act_self DiskRelabel.API.refl had (fun _ _ => rfl)).trans
        (subsingleton_singleton hy hx)⟩)
  refine ⟨b, fun n hn => ⟨(hb _ n hn).1 rfl, fun X hc => ?_⟩⟩
  obtain ⟨φ, -, hφ, ha⟩ := (hb X.data n hn).2 X rfl hc
  rw [hφ subsingleton_singleton] at ha
  exact ha

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Hour
