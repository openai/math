module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Loom.Bobbin
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Event
public import OAI.ArithmeticGeometry.Langlands.Viaduct.TierAPI
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Stability
import OAI.ArithmeticGeometry.Langlands.Viaduct.Loom.Edges
import OAI.ArithmeticGeometry.Langlands.Viaduct.Loom.Weave
import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The fiber argument

Proves `FiberKit`, assuming the Tier, Opt, Mosaic, Badge and Coda
inputs.
-/

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Loom

open NumberTheory.Langlands

open scoped Ac
open Badge _root_.MeasureTheory

set_option autoImplicit false

section

variable {W : Ac.{0}} [Tensor W] {H L B : WireSys W} {X : W}
  {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω]
  {v : Measure Ω} {E : Set Ω} {J : Joint H L Ω}
  {i : B.Emb H} {j : B.Emb L}

variable [H.Complete]

theorem Dye.positive (d : Dye H X) : 0 ≤ d.score := by
  have h := ((Score.inRange_ind d.w).scale d.nonneg).1
  rw [mul_zero] at h
  exact h

variable [TierKit] [B.Attained]

theorem Dye.capped (d : Dye H X) (h : Thin i d.score 1) : d.Capped i := by
  intro Y z
  rw [inf_comm]
  have h' := TierKit.thin_cyl Y d.bounded h
  rw [Dye.score, RankHom.mapScore_scale, RankHom.mapScore_ind] at h'
  let u : Dye H (X ⊗ₒ Y) := ⟨H.ten.cyl Y d.w, d.k, d.nonneg⟩
  exact u.thin_iff.mp h' z

variable [L.Complete] [OpensMeasurableSpace Ω] [IsProbabilityMeasure v]

theorem bobbins (ht : J.Test i v) (hr : Readings J i v E) :
    ∀ δ > 0, ∃ X, ∃ a : Bobbin H L X, a.Sound J i v E δ := by
  intro δ hδ
  obtain ⟨X, x, y, k, hk, hx, hm, hy, hf, h⟩ := hr δ hδ
  let d : Dye H X := ⟨x, k, hk⟩
  change _ ≤ ∫ ω in E, J.pair ω d.score _ ∂v at h
  simp only [Dye.joint_pair] at h
  have hy' : v.real E - δ ≤ rk y :=
    (h.trans (setIntegral_le_integral (d.integrable J y) (.of_forall (d.wash_nonneg J y)))).trans
      (d.tested ht (d.thin_iff.mp hf) y)
  exact ⟨X, ⟨d, y⟩, hx, d.capped hf, hm, abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add'.mpr hy, sub_le_comm.mp hy'⟩, h⟩

variable [B.HasTransverse] [CompactSpace Ω]

theorem shadows (ht : J.swap.Test j v) (ha : J.Agree i j) : Shadows J i j v := by
  intro X d hd
  have hL := d.bounded.l2.l1
  have hp : (proj j d.score).InRange 0 1 :=
    ⟨TierKit.nonneg j hL d.positive, (TierKit.thin_iff j hL).mp (d.thin_iff.mpr hd)⟩
  refine ⟨_, hp.mapScore (i.rankHom X), ?_, ?_, ?_⟩
  · rw [RankHom.mean_mapScore, i.rankHom_scale, one_mul, TierKit.mean j hL, d.mean]
  · intro t
    refine ⟨(proj j d.score).ge t, rfl, ?_⟩
    rw [← i.rankHom_apply, ← RankHom.mapScore_ind, RankHom.pair_mapScore,
      i.rankHom_scale, one_mul, ← TierKit.threshold j hL t, d.pair]
  · intro x
    simpa only [Dye.joint_pair] using TierKit.single ht ha.swap d.bounded (Score.bounded_ind x)

variable [H.Independent] [L.Independent]

/-- Both Loom outputs from readings. -/
public theorem twills (hp : Packs B.mass) (ha : J.Agree i j) (ht : J.Test i v)
    (hE : MeasurableSet E) (hc : Readings J i v E) (hr : Readings J.swap j v E) :
    ∃ p : Bolts B, ∃ f,
      Mosaic.Fabric f (v.real E) ∧ Mosaic.Decorated f (v.real E) ∧
      Arrives f p ∧ Twills J i j v E p := by
  have ht' := TierKit.test_swap ht ha
  exact weave hp hE ha ht (bobbins ht' hr) (bobbins ht hc)
    (fun _ _ h₁ h₂ => Shadows.link (shadows ht' ha) h₁ h₂)

theorem no_event [B.Independent]
    (law : Mosaic.Theorem) (stab : Stability) (obs : Coda.Obstruction)
    (hp : Packs B.mass) (hs : B.AllSplit) (hu : UniversalTransverse B.mass) (ha : J.Agree i j) :
    ¬ ReadingEvent J i j := by
  rintro ⟨v, _, ht, E, hE, he₀, he₁, hc, hr⟩
  obtain ⟨p, f, fabric, dec, arrives, tw⟩ := twills hp ha ht hE hc hr
  obtain ⟨μ, array⟩ := law fabric dec
  obtain ⟨q, presents, flickers⟩ := stab hp hu j array p arrives tw.sticks
  exact obs hp hs he₀ he₁ fabric array j q presents flickers

end

public theorem fiber [TierKit] [OptKit]
    (law : Mosaic.Theorem) (stab : Stability) (obs : Coda.Obstruction) : FiberKit where
  fiber hp hs hu ha ht hi hj ω hω := by
    by_contra h
    refine no_event law stab obs ?_ hs hu ha (OptKit.produce ha ht hi hj ω hω h)
    intro R hR
    obtain ⟨X, hx, p, apart⟩ := hp R hR
    exact ⟨X, hx, ⟨⟨p, apart⟩⟩⟩

end OAI.ArithmeticGeometry.Langlands.Viaduct.Loom
