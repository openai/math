module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.CCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Impl.Extend
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Ring

/-!
# W disk interpolation, primary results

Basic results for holes and W disk operation. Implementation elsewhere.
See also `Disk` for helpers and morphisms, `Limit` for inheritance.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal

namespace W
variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
variable {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
  {ι : Type} [Finite ι] [Nonempty ι]
variable {R : Type} [TopologicalSpace R] [Surface R]

/-! Solutions -/

lemma solve_lip (H : Config S ι) (x : ι → X) :
    ∃ L, LipschitzWith L (solve H x) := Impl.solve_lip H x

lemma solve_close (H : Config S ι) {x y : ι → X} {d : ℝ} (h : ∀ i, dist (x i) (y i) ≤ d)
    (z : S) :
    dist (solve H x z) (solve H y z) ≤ d := Impl.solve_close H h z

lemma on_solve (H : Config S ι) (x : ι → X) :
    On (solve H x) H.free := Impl.on_solve H x

lemma eq_solve (H : Config S ι) (x : ι → X) {f : S → X} (hc : Continuous f)
    (hf : On f H.free) (he : ∀ i, ∀ z ∈ (H.hole i).disk, f z = x i) :
    f = solve H x := Impl.eq_solve H x hc hf he

/-! Disk operation -/

@[simp] lemma at_const (x : X) (r : R) :
    At (fun _ => x) r := Impl.at_const x r

lemma At.dist {f g : R → X} {r} (hf : At f r) (hg : At g r) :
    SubAt (fun z => dist (f z) (g z)) r := Impl.at_dist hf hg

lemma At.mix {x y : X} {φ : R → ℝ} {r} (h : HarmAt φ r)
    (hφ : ∀ᶠ z in 𝓝 r, φ z ∈ Icc (0:ℝ) 1) :
    At (fun z => mix (φ z) x y) r := Impl.at_mix h hφ

lemma IsDisk.dist_le {f g : ℂ → X} (hf : IsDisk f) (hg : IsDisk g) {d : ℝ}
    (hb : ∀ z ∈ edge, dist (f z) (g z) ≤ d) :
    ∀ z ∈ disk, dist (f z) (g z) ≤ d := Impl.disk_dist_le hf hg hb

lemma extend_isDisk {b : ℂ → X} (hb : ContinuousOn b edge) :
    IsDisk (extend b) := Impl.extend_isDisk hb

lemma extend_edge {b : ℂ → X} (hb : ContinuousOn b edge) :
    EqOn (extend b) b edge := Impl.extend_edge hb

lemma center_dist {a b : ℂ → X} (ha : ContinuousOn a edge) (hb : ContinuousOn b edge) :
    dist (center a) (center b) ≤ Real.circleAverage (fun z => dist (a z) (b z)) 0 1 :=
  Impl.center_dist ha hb

lemma extend_nice {b : ℂ → X} {L} (hb : LipschitzOnWith L b edge) :
    ∀ z ∈ inner, NiceAt (extend b) z := Impl.extend_nice hb

lemma at_of_center {f : R → X} {r} {U : Set R} (hr : U ∈ 𝓝 r) (hc : ContinuousOn f U)
    (hm : ∀ p : ℂ → R, HolOn p disk → MapsTo p disk U → center (f ∘ p) = f (p 0)) :
    At f r := Impl.at_of_center hr hc hm

/-- A fixed sequence of sampling recipes for W disks. -/
noncomputable def stencil : ℕ → Stencil := Impl.stencil

lemma stencil_tendsto {b : ℂ → X} (hb : ContinuousOn b edge) :
    TendstoUniformlyOn (fun n => (stencil n).apply b) (extend b) atTop disk :=
  Impl.stencil_tendsto hb

/-! Stable subsets -/

lemma Stable.solve_mem {s : Set X} (h : Stable s)
    (H : Config S ι) {x : ι → X} (hx : ∀ i, x i ∈ s) (z : S) :
    solve H x z ∈ s := Impl.solve_mem h H hx z

/-! Hole cost -/

lemma j_nonneg (H : Config S ι) (x : ι → X) : 0 ≤ j H x := Impl.j_nonneg H x

lemma j_continuous (H : Config S ι) : Continuous (j H : (ι → X) → ℝ) := Impl.j_continuous H

lemma j_mix (H : Config S ι) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (x y : ι → X) :
    j H (fun i => mix t (x i) (y i)) ≤ (1-t) * j H x + t * j H y :=
  Impl.j_mix H ht x y

variable {T : Type} [MetricSpace T] [Surface T] [GoodMetric T] [CompactSpace T] [ConnectedSpace T]
  {κ : Type} [Finite κ] [Nonempty κ]

lemma j_solve_le (H : Config S ι) (G : Config T κ) (x : κ → ι → X)
    {d : ℝ} (h : ∀ a, j H (x a) ≤ d) (z : T) :
    j H (fun i => solve G (fun a => x a i) z) ≤ d :=
  Impl.j_solve_le H G x h z

lemma At.j (H : Config S ι) {f : ι → R → X} {r} (h : ∀ i, At (f i) r) :
    SubAt (fun z => j H (fun i => f i z)) r := Impl.at_j H h

lemma j_center_le (H : Config S ι) (b : ℂ → ι → X)
    (hb : ContinuousOn b edge) :
    j H (fun i => center (fun z => b z i)) ≤
      Real.circleAverage (fun z => j H (b z)) 0 1 :=
  Impl.j_center_le H b hb

end W
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
