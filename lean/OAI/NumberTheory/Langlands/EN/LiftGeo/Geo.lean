module

public import OAI.NumberTheory.Langlands.EN.LiftGeo
public import OAI.NumberTheory.Langlands.EN.UltraGeo
public import OAI.NumberTheory.Langlands.Row.Limit.RegLimit
public import OAI.NumberTheory.Langlands.LabLens.Mirror
public import OAI.NumberTheory.Langlands.LMS.VLimitAPI
public import OAI.NumberTheory.Langlands.LMS.ResizeAPI
import OAI.NumberTheory.Langlands.LMS.Resize.ResizeGaussian
import OAI.NumberTheory.Langlands.LMS.VLimitDyadicCenter
import OAI.NumberTheory.Langlands.BT.Limit.Rep.LimitGaussZero
import OAI.NumberTheory.Langlands.LimitResidual

/-!
# The pointwise Gaussian geometry through ultralimits
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN.LiftGeo
open ProbabilityTheory Filter Topology LMS Lab

variable {I : Type} {F : LabelFamily I} {K : LabelKit} {E : LabLens F K} {s : ULScale I}
    {Gs : (i : I) → Geo (F.K i)} {G : Geo K} (U : GeoUL E s Gs G)
    {C : I → Ac.{0}} [∀ i, Tensor (C i)] [∀ i, Rows (C i)]
    {D : Ac.{0}} [Tensor D] [Rows D]
    {Ss Ts : ∀ i, LMS (C i)} {T : LMS D}
    {Ps : ∀ i, SGFun (F.K i).groupoid (Row.core (C i))}
    {P : SGFun K.groupoid (Row.core D)}
    {R : Row.Limit F.U.ultra C D} (h : R.RegLimit E.sgMirror Ps P)
    (V : VLimit R Ts T) (Ls : ∀ i, LiftGeo (Gs i) (Ss i) (Ps i))
    (r : ∀ i, Resize (S := Ss i) 0 (s.distFactor i) (Ts i))

def Compat (L : LiftGeo G T P) : Prop :=
  ∀ ⦃A⦄ ⦃a : E.Cursor A⦄ ⦃xs x⦄, U.RepAt a xs x →
    (V.row (h.rep a.sg)).Rep (fun i => r i ((Ls i).map (xs i))) (L.map x)

/-! Criterion for tightness and Gaussianity at a single state. -/

section Criterion
variable {U h V Ls r}

lemma tight_gauss {A} {a : E.Cursor A} {xs x} (hx : U.RepAt a xs x)
    {y} (hy : (V.row (h.rep a.sg)).Rep (fun i => r i ((Ls i).map (xs i))) y)
    (ht : ∀ i, (Ls i).Tight (xs i))
    (hg : ∀ i, displacement 0 ((Ls i).map (xs i)) =
      gaussianReal 0 (dist (xs i) 0 ^ 2).toNNReal) :
    dist y 0 = dist x 0 ∧ displacement 0 y = gaussianReal 0 (dist x 0 ^ 2).toNNReal := by
  unfold Tight at ht
  obtain ⟨he, hs⟩ := hy.gauss_zero (.of_forall fun i => (r i).gaussian_apply _
    (by rw [hg i, ht i]))
  have ed : dist y 0 = dist x 0 :=
    tendsto_nhds_unique (hy.strong_iff.mp hs) ((hx.dist (U.zeroAt _)).congr fun i => by
      dsimp only
      rw [(r i).dist_zero]
      change _ = _ * dist _ 0
      rw [ht i, s.distFactor_mul])
  rw [he, ed]
  exact ⟨rfl, rfl⟩

/-- If the target lift is tight at x then compatibility is strong. -/
lemma Compat.strong {L} (hc : Compat U h V Ls r L)
    {A} {a : E.Cursor A} {xs x} (hx : U.RepAt a xs x) (ht : L.Tight x) :
    (V.row (h.rep a.sg)).Strong (fun i => r i ((Ls i).map (xs i))) (L.map x) := by
  let hz := (V.row (h.rep a.sg)).rep_zero
  have hy := hc hx
  obtain ⟨d, hd⟩ := hy.bounded.exists_tendsto_dist hz.bounded
  have hle : d ≤ dist x 0 := by
    apply le_of_tendsto_of_tendsto' hd (hx.dist (U.zeroAt _))
    intro i
    have hi := ((Ls i).hasResidual _).dist_le (xs i) 0
    rw [(Ls i).map_zero] at hi
    rw [(r i).dist_zero, ← s.distFactor_mul]
    exact mul_le_mul_of_nonneg_left hi (s.distFactor i).coe_nonneg
  have he := le_antisymm (hy.dist_le hz hd) (hle.trans ht.ge)
  exact hy.strong_iff.mpr (by rw [he]; exact hd)

end Criterion

theorem ultra : ∃ L, Compat U h V Ls r L := by
  choose m hm hc using fun A =>
    BT.Limit.residual_limit (U.space (E.base A)) (V.row (h.rep (E.base A).sg))
      (fun i x => r i ((Ls i).map x))
      (fun i => by rw [(Ls i).map_zero]; exact (r i).map_center _)
      (fun i => HasScaledResidual.of_scale ((Ls i).hasResidual _) _
        (s.distFactor i).coe_nonneg (r i).dist_eq)
  have hc' {A} {a : E.Cursor A} {xs x} (hx : U.RepAt a xs x) :
      (V.row (h.rep a.sg)).Rep (fun i => r i ((Ls i).map (xs i))) (m A x) := by
    obtain rfl := a.eq_base
    exact hc A hx
  have anchor_ok (A) (t : ℝ) : dist (m A (anchor G A t)) 0 = dist (anchor G A t) 0 ∧
      displacement 0 (m A (anchor G A t)) = gaussianReal 0 (dist (anchor G A t) 0 ^ 2).toNNReal := by
    have e : Tendsto (fun i => t * s.T i / s.T i) F.U.f (𝓝 t) :=
      tendsto_const_nhds.congr (fun i => (mul_div_cancel_right₀ _ (s.T_pos i).ne').symm)
    have hx := U.anchorAt (E.base A) (ts := fun i => t * s.T i) e
    exact tight_gauss (h := h) hx (hc' hx) (fun i => (Ls i).dist_anchor ..)
      (fun i => (Ls i).gaussian_anchor ..)
  refine ⟨{
    map := m _
    centered := ?_
    dim := h.dim
    map_zero := ?_
    map_push := ?_
    map_tens := ?_
    hasResidual := hm
    dist_anchor := fun A t => (anchor_ok A t).1
    gaussian_anchor := fun A t => (anchor_ok A t).2
  }, fun _ _ _ _ hx => hc' hx⟩
  · intro A x
    obtain ⟨xs, hx⟩ := U.exists_rep x
    exact V.centered_of_ae_dyadic (hc' hx) (.of_forall fun i =>
      ((r i).centered_apply _).mpr ((Ls i).centered _))
  · intro A
    apply (hc' (U.zero A)).unique
    refine (V.row _).rep_zero.congr (.of_forall fun i => ?_)
    rw [(Ls i).map_zero]
    exact ((r i).map_center _).symm
  · intro A B e x
    obtain ⟨xs, hx⟩ := U.exists_repAt (E.base A) x
    obtain ⟨f, hf, he⟩ := LabLens.sgMirror_mark (E.base A) (E.base B) e
    apply (hc' (hx.pushIfAt _ e f hf)).unique
    apply V.rep_act_ae _ (hc' hx)
    filter_upwards [he, h.iso (E.base A).sg (E.base B).sg e] with i ⟨g,hg,hg'⟩ hi
    refine ⟨_, hi _ hg', ?_⟩
    rw [← hg, pushIf_gate, (Ls i).map_push, (r i).map_act]
  · intro A B x y
    obtain ⟨xs, hx⟩ := U.exists_repAt (E.base A) x
    obtain ⟨ys, hy⟩ := U.exists_repAt (E.base B) y
    apply (hc' (hx.tens hy)).unique
    apply V.rep_act_ae _ (V.rep_mul (hc' hx) (hc' hy))
    filter_upwards [h.mul (E.base A).sg (E.base B).sg] with i hi
    refine ⟨_, hi, ?_⟩
    rw [(Ls i).map_tens, (r i).map_act, (r i).map_mul]

end OAI.NumberTheory.Langlands.EN.LiftGeo
