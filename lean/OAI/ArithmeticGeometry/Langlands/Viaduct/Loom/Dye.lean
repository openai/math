module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Loom.Place
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Loom.Anchor
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Core
import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Stamp
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.PairInd
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # Pins as weighted cuts

Read internally (`read`) or through a measured family of couplings
(`wash`). `Fine`: pin tests ≤ rank against common cuts. `Capped`:
likewise after tensor amplification.
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Loom

open NumberTheory.Langlands

open scoped Ac
open Badge Grid MeasureTheory

set_option autoImplicit false

variable {W : Ac.{0}} [Tensor W] {H L B : WireSys W} {X Y : W}
  {Ω : Type} [TopologicalSpace Ω] {J : Joint H L Ω}
  {i : B.Emb H} {j : B.Emb L}

structure Dye (H : WireSys W) (X : W) where
  w : H.pred X
  k : ℝ
  nonneg : 0 ≤ k

namespace Dye
variable (d : Dye H X)

def mass := d.k * rk d.w

def read := ink d.w d.k

def Fine (i : B.Emb H) : Prop := ∀ z, d.read (i z) ≤ rk z

abbrev Capped (i : B.Emb H) : Prop := Badge.Capped i d.w d.k

def port (p : Port X Y) : Dye H Y := ⟨H.ten.port p d.w, d.k, d.nonneg⟩

def mask (a : H.pred X) : Dye H X := ⟨d.w ⊓ a, d.k, d.nonneg⟩

theorem read_top : d.read ⊤ = d.mass := by rw [read, ink, inf_top_eq, mass]

theorem mass_nonneg : 0 ≤ d.mass := mul_nonneg d.nonneg (H.rk_nonneg d.w)

theorem mass_le (h : d.Fine i) (hx : B.mass X = 1) : d.mass ≤ 1 := by
  simpa only [i.app_top, read_top, B.rk_top, hx] using h ⊤

private theorem fine_iff : d.Fine i ↔ Seal i d.w d.k := by
  unfold Fine Seal read ink
  simp only [inf_comm d.w]

theorem fine (h : d.Capped i) : d.Fine i := by
  rw [fine_iff]
  simpa only [TensorPP.port_refl] using Badge.Capped.seal h (.refl X)

theorem capped_port (h : d.Capped i) (p : Port X Y) : (d.port p).Capped i :=
  Badge.Capped.port h p

theorem mass_port (p : Port X Y) (hx : H.mass X = 1) (hy : H.mass Y = 1) :
    (d.port p).mass = d.mass := by
  simp only [port, mass, rk_port_one p hx hy]

theorem read_port (p : Port X Y) (hx : H.mass X = 1) (hy : H.mass Y = 1) (x : H.pred X) :
    (d.port p).read (H.ten.port p x) = d.read x := by
  simp only [read, ink, port, ← TensorPP.port_inf, rk_port_one p hx hy]

theorem read_mask (a x) : (d.mask a).read x = d.read (x ⊓ a) := by
  simp only [read, ink, mask, inf_assoc, inf_comm a x]

theorem mask_fine (h : d.Fine i) (a) : (d.mask a).Fine i := by
  intro z
  rw [read_mask]
  exact (ink_mono _ d.nonneg inf_le_left).trans (h z)

section
variable (J)

/-- Cross-reading at one outcome. -/
def wash (y : L.pred X) (ω : Ω) :=
  ink (J.left ω d.w) d.k (J.right ω y)

theorem continuous_wash (y) : Continuous (d.wash J y) :=
  (J.overlap d.w y).const_mul d.k

theorem wash_nonneg (y ω) : 0 ≤ d.wash J y ω := mul_nonneg d.nonneg ((J.world ω).rk_nonneg _)

theorem wash_mono {y z} (h : y ≤ z) (ω) : d.wash J y ω ≤ d.wash J z ω :=
  ink_mono _ d.nonneg ((J.right ω).app_le_app.mpr h)

theorem wash_supermod (ω) : Supermodular (fun y => d.wash J y ω) := by
  intro y z
  simp only [wash, RawPP.Hom.app_sup, RawPP.Hom.app_inf]
  exact ink_supermod _ d.nonneg ..

theorem wash_top (ω) : d.wash J ⊤ ω = d.mass := by
  rw [wash, ink, (J.right ω).app_top, inf_top_eq, (J.left ω).rk_app, mass]

theorem wash_le (y ω) : d.wash J y ω ≤ d.mass :=
  (d.wash_mono J le_top ω).trans (d.wash_top J ω).le

theorem wash_port (p : Port X Y) (hx : H.mass X = 1) (hy : H.mass Y = 1) (y) :
    (d.port p).wash J (L.ten.port p y) = d.wash J y := by
  funext ω
  simp only [port, wash, ink, emb_port, ← TensorPP.port_inf,
    rk_port_one p (emb_one (J.left ω) hx) (emb_one (J.left ω) hy)]

theorem wash_disjoint {ι : Type} {R : ι → W} {u : Sleeve R X} {s t}
    (hd : Placed u s d.w) {y : L.pred X} (hy : Placed u t y)
    (hx : H.mass X = 1) (h : Disjoint s t) (ω) :
    d.wash J y ω = d.mass * rk y := by
  rw [wash, ink, mass, (hd.emb (J.left ω)).disjoint (hy.emb (J.right ω))
    (emb_one (J.left ω) hx) h, (J.left ω).rk_app, (J.right ω).rk_app, mul_assoc]

end

theorem wash_agree (h : J.Agree i j) (z ω) : d.wash J (j z) ω = d.read (i z) := by
  rw [wash, ink, ← h ω z, ← (J.left ω).app_inf, (J.left ω).rk_app]
  rfl

theorem integrable [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {v : Measure Ω} [IsFiniteMeasure v] (J : Joint H L Ω) (y) :
    Integrable (d.wash J y) v :=
  .of_bound (d.continuous_wash J y).aestronglyMeasurable d.mass
    (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (d.wash_nonneg J y ω)]
      exact d.wash_le ..)

variable [H.Complete]

def score := (Score.ind d.w).scale d.k

theorem bounded : d.score.Bounded := (Score.bounded_ind _).scale _

theorem pair (x) : d.score.pair (.ind x) = d.read x := by
  rw [score, Score.scale_pair _ _ d.nonneg, Score.ind_pair_ind]
  rfl

theorem mean : d.score.mean = d.mass := by rw [← Score.pair_ind_top, d.pair, d.read_top]

theorem thin_iff : Thin i d.score 1 ↔ d.Fine i := by simp only [Thin, Fine, pair, one_mul]

variable [L.Complete]

theorem joint_pair (J : Joint H L Ω) (y ω) : J.pair ω d.score (.ind y) = d.wash J y ω := by
  rw [Joint.pair, score, RankHom.mapScore_scale, RankHom.mapScore_ind,
    RankHom.mapScore_ind, Score.scale_pair _ _ d.nonneg, Score.ind_pair_ind]
  rfl

theorem tested [MeasurableSpace Ω] {v : Measure Ω} (ht : J.Test i v)
    (h : d.Fine i) (y) : ∫ ω, d.wash J y ω ∂v ≤ rk y := by
  simpa only [joint_pair, one_mul] using ht d.bounded (d.thin_iff.mpr h) y

end Dye
end OAI.ArithmeticGeometry.Langlands.Viaduct.Loom
