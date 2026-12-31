module

public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
public import OAI.Analysis.AsymptoticField.AnalyticDisc.Family
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscCol
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMap
public import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.Glue
import OAI.Analysis.AsymptoticField.KSet
import OAI.Analysis.AsymptoticField.MVT
import OAI.Analysis.AsymptoticField.Representatives

/-!
# Rigidity on a ball as a derivative criterion

Package the line-disc criterion as a way to use `RigOn`. Testing
all discs in a ball composes conveniently.

* From a derivative cap (`JetBound`, `RegularOn`) get `RigOn` the open ball.
* Conversely, rigidity and boundedness on the ball give the derivative cap,
  given near-internality.
* For a globally nearly-internal map, rigidity on all balls of a fixed
  radius gives global regularity.
* Also width plots: `WDisc` tests the variation, not the size.
  Its relation to jets is spelled out at the end.

Also the diagonal lemma, to vary a spatial argument and a parameter
simultaneously.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

public section

namespace AnalyticDisc
open Set Metric

variable [Scale]

section

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-! ## Discs through a point, with controlled width -/

namespace WDisc

variable {x : X} {r s : ℝ} {p q : 𝓡 → X}

theorem const (x : X) (hr : 0 ≤ r) : WDisc x r (fun _ => x) :=
  ⟨rfl, .const x, fun _ _ => by simpa⟩

theorem mono (h : WDisc x r p) (hrs : r ≤ s) : WDisc x s p :=
  ⟨h.center, h.disc, fun _ hz => (h.width hz).trans hrs⟩

theorem congr (h : WDisc x r p) (e : ∀ z, ‖z‖ < 1 → p z = q z) :
    WDisc x r q :=
  ⟨(e _ (by simp)).symm.trans h.center, h.disc.congr e, fun _ hz => e _ hz ▸ h.width hz⟩

theorem nonneg (h : WDisc x r p) : 0 ≤ r :=
  (norm_nonneg _).trans (h.width (z := 0) (by simp))

theorem map (h : WDisc x r p) (f : X →L[𝓡] Y) {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ x, ‖f x‖ ≤ c * ‖x‖) :
    WDisc (f x) (c * r) (fun z => f (p z)) := by
  refine ⟨congrArg _ h.center, h.disc.map f, ?_⟩
  intro z hz
  rw [← f.map_sub]
  exact (hf _).trans (mul_le_mul_of_nonneg_left (h.width hz) hc)

theorem map_unit (h : WDisc x r p) (f : X →L[𝓡] Y)
    (hf : ∀ x, ‖f x‖ ≤ ‖x‖) :
    WDisc (f x) r (fun z => f (p z)) := by
  simpa using h.map f (show (0 : ℝ) ≤ 1 from zero_le_one) (by simpa)

theorem prodMk (h : WDisc x r p) {y : Y} {q} (g : WDisc y r q) :
    WDisc (x, y) r (fun z => (p z, q z)) :=
  ⟨congrArg₂ _ h.center g.center, h.disc.prodMk g.disc,
    fun _ hz => max_le (h.width hz) (g.width hz)⟩

theorem fst {x : X × Y} {p} (h : WDisc x r p) :
    WDisc x.1 r (fun z => (p z).1) :=
  h.map_unit (ContinuousLinearMap.fst ..) (fun _ => le_max_left ..)

theorem snd {x : X × Y} {p} (h : WDisc x r p) :
    WDisc x.2 r (fun z => (p z).2) :=
  h.map_unit (ContinuousLinearMap.snd ..) (fun _ => le_max_right ..)

theorem const_smul (h : WDisc x r p) (c : 𝓡) :
    WDisc (c • x) (‖c‖ * r) (fun z => c • p z) :=
  h.map (c • ContinuousLinearMap.id 𝓡 X) (norm_nonneg _) (fun _ => norm_smul_le ..)

theorem const_mul {x : 𝓡} {p} (h : WDisc x r p) (c : 𝓡) :
    WDisc (c * x) (‖c‖ * r) (fun z => c * p z) :=
  h.const_smul c

theorem bdisc_sub (h : WDisc x r p) : BDisc (fun z => p z - x) r :=
  (h.disc.sub (.const _)).bdisc (fun _ hz => h.width hz)

theorem of_sub (h : BDisc (fun z => p z - x) r) (he : p 0 = x) : WDisc x r p :=
  ⟨he, (h.disc.add (.const x)).congr fun _ _ => sub_add_cancel .., fun _ => h.norm_le⟩

theorem line (x : X) {v : X} (hv : ‖v‖ ≤ r) : WDisc x r (fun z => x + z • v) := by
  refine ⟨by simp, Disc.line x v, ?_⟩
  intro z hz
  rw [add_sub_cancel_left]
  exact um_smul_left hz.le hv

theorem affine (x : 𝓡) {v : 𝓡} (hv : ‖v‖ ≤ r) : WDisc x r (fun z => x + z * v) :=
  line x hv

variable [IsUltrametricDist X]

theorem add (h : WDisc x r p) {y} (g : WDisc y r q) :
    WDisc (x + y) r (fun z => p z + q z) := by
  refine ⟨congrArg₂ _ h.center g.center, h.disc.add g.disc, ?_⟩
  intro z hz
  rw [add_sub_add_comm]
  exact um_add (h.width hz) (g.width hz)

theorem const_add (h : WDisc x r p) (y : X) :
    WDisc (y + x) r (fun z => y + p z) :=
  (const _ h.nonneg).add h

theorem bdisc (h : WDisc x r p) (hx : ‖x‖ ≤ r) : BDisc p r :=
  h.disc.bdisc fun _ hz => um_pass (h.width hz) hx

theorem of_bdisc (h : BDisc p r) (he : p 0 = x) : WDisc x r p :=
  ⟨he, h.disc, fun _ hz => by
    rw [← he]
    exact um_sub (h.norm_le hz) (h.norm_le (by simp))⟩

theorem norm_sub_le [CompleteSpace X] (h : WDisc x r p) {z w : 𝓡}
    (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) : ‖p z - p w‖ ≤ ‖z - w‖ * r := by
  simpa using h.bdisc_sub.norm_sub_le hz hw

theorem lipschitz [CompleteSpace X] (h : WDisc x r p) {z}
    (hz : ‖z‖ < 1) : ‖p z - x‖ ≤ ‖z‖ * r := by
  simpa [h.center] using h.norm_sub_le hz (w := 0) (by simp)

theorem lt [CompleteSpace X] (h : WDisc x r p) (hr : 0 < r) {z}
    (hz : ‖z‖ < 1) : ‖p z - x‖ < r :=
  (h.lipschitz hz).trans_lt (mul_lt_of_lt_one_left hr hz)

end WDisc

theorem WDisc.norm_sub_of_line [CompleteSpace Y] [IsUltrametricDist Y]
    {f : X → Y} {x y : X} {r A : ℝ}
    (hf : ∀ v : X, ‖v‖ ≤ r → WDisc (f x) A (fun z => f (x + z • v)))
    (hy : ‖y - x‖ < r) :
    ‖f y - f x‖ ≤ ‖y - x‖ / r * A := by
  have hr := (norm_nonneg _).trans_lt hy
  obtain ⟨t, v, he, ht, hv⟩ := NormSurj.normalize 𝓡 hr (y - x)
  simpa only [← he, add_sub_cancel, ht] using
    (hf v hv).lipschitz (ht.trans_lt ((div_lt_one hr).2 hy))

/-! ## Rigidity on the ball -/

theorem disc_diag_of_rigOn [IsUltrametricDist Y] [CompleteSpace Y]
    {f : 𝓡 → X → Y} {U : Set X} {A : ℝ}
    (hx : ∀ z, ‖z‖ < 1 → RigOn (f z) U)
    (hz : ∀ x ∈ U, Disc (fun z => f z x))
    (hb : ∀ z, ‖z‖ < 1 → ∀ x ∈ U, ‖f z x‖ ≤ A)
    {p : 𝓡 → X} (hp : Disc p) (hm : ∀ z, ‖z‖ < 1 → p z ∈ U) :
    Disc (fun z => f z (p z)) := by
  exact (BDisc.diag (g := fun z w => f z (p w))
    (fun w hw => (hz _ (hm w hw)).bdisc fun z h => hb z h _ (hm w hw))
    (fun z h => (hx z h hp hm).bdisc fun w hw => hb z h _ (hm w hw))).disc

/-- Lines move inside the ball of their rate. -/
theorem discRegion_ball [IsUltrametricDist X] {r R : ℝ} {x : X}
    (hr : 0 < r) (hle : r ≤ R) :
    DiscRegion 𝓡 (ball x R) {v : X | ‖v‖ ≤ r} where
  nhds := um_box_mem_nhds hr
  add_smul {y v} hy hv {t} ht := by
    rw [IsUltrametricDist.ball_eq_of_mem hy, mem_ball_iff_norm, add_sub_cancel_left]
    exact (norm_smul_le_of_le le_rfl (show ‖v‖ ≤ r from hv)).trans_lt
      ((mul_lt_of_lt_one_left hr ht).trans_le hle)

theorem RigOn.discMap {U P : Set X} {f : X → Y}
    {A : ℝ} (hf : RigOn f U) (hb : ∀ x ∈ U, ‖f x‖ ≤ A) (h : DiscRegion 𝓡 U P) :
    DiscMap 𝓡 U P f A := by
  intro x hx v hv
  exact (hf (Disc.line x v)
    (fun _ hz => h.add_smul hx hv hz)).bdisc fun _ hz =>
      hb _ (h.add_smul hx hv hz)

theorem DiscMap.rigOn_ball [IsUltrametricDist X] [CompleteSpace X]
    [IsUltrametricDist Y] [CompleteSpace Y]
    {f : X → Y} {A r : ℝ} {x : X}
    (h : DiscMap 𝓡 (ball x r) {v : X | ‖v‖ ≤ r} f A)
    (hr : 0 < r) :
    RigOn f (ball x r) := by
  intro p hp hm
  have hd : BDisc (fun z => p z - x) r :=
    (hp.sub (.const x)).bdisc fun z hz => by
      rw [← dist_eq_norm]
      exact (mem_ball.mp (hm z hz)).le
  have h' := h.bdisc_apply (x := x) (discRegion_ball hr le_rfl) hd (by
    simpa using hm 0 (by simp))
  simpa using h'.disc

end

/-! ## Rigidity versus jets -/

variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

attribute [local instance] ModelVectorSpace.complete ModelVectorSpace.ultraDist

variable {x : X} {f : X → Y} {A r : ℝ}

theorem rigOn_ball_of_cjet (hr : 0 < r) (hf : RegularOn f (ball x r))
    (hj : ∀ y ∈ ball x r, JetBound {v | ‖v‖ ≤ r} f y A) :
    RigOn f (ball x r) :=
  (DiscMap.of_cjet (discRegion_ball hr le_rfl) hf hj).rigOn_ball hr

section
variable [FiniteDimensional 𝓡 X]

theorem cjet_of_rigOn_ball (hr : 0 < r) (h : RigOn f (ball x r))
    (hf : NearlyInternalOn f (ball x r)) (hb : ∀ y ∈ ball x r, ‖f y‖ ≤ A) :
    JetBound {v | ‖v‖ ≤ r} f x A :=
  (h.discMap hb (discRegion_ball hr le_rfl)).cjet
    (discRegion_ball hr le_rfl) hf (mem_ball_self hr)

/-- A uniform radius suffices for globalization; bounds can depend on
the ambient ball and are automatic by near-internality. -/
theorem regular_of_line_disc (hr : 0 < r) (hf : NearlyInternal f)
    (hd : ∀ x v : X, ‖v‖ ≤ r → Disc (fun z => f (x + z • v))) :
    Regular f := by
  have local_ball (R : ℝ) (hle : r ≤ R) : RegularOn f (ball 0 R) := by
    obtain ⟨A, _, hA⟩ := hf.exists_bound (isBounded_ball (x := 0) (r := R))
    have hu := discRegion_ball (x := (0 : X)) hr hle
    have hh : DiscMap 𝓡 (ball 0 R) {v : X | ‖v‖ ≤ r} f A :=
      fun _ hx v hv => (hd _ v hv).bdisc fun _ hz =>
        hA _ (hu.add_smul hx hv hz)
    exact hh.regOn hu (hf.mono (subset_univ _))
  refine (regularOn_iUnion ?_ (fun n : ℕ => local_ball (max r n) (le_max_left ..))).mono ?_
  · exact fun _ => .ball ..
  · intro x _
    obtain ⟨n, hn⟩ := exists_nat_gt (dist x 0)
    exact mem_iUnion.mpr ⟨n, lt_of_lt_of_le hn (le_max_right ..)⟩

theorem regular_of_rigOn_ball (hr : 0 < r) (hf : NearlyInternal f)
    (hd : ∀ x, RigOn f (ball x r)) : Regular f := by
  refine regular_of_line_disc hr hf fun x v hv => ?_
  exact hd x (Disc.line x v)
    fun _ hz => (discRegion_ball hr le_rfl).add_smul (mem_ball_self hr) hv hz

end

/-!
## Width plots versus jets on a ball

On the sharp ball of radius r, testing on lines for analyticity with variation
≤ A is enough to test on width-r plots, and is reflected (for NI functions)
in the offset jets.
-/

variable {p : 𝓡 → X}

theorem WDisc.bdisc_of_cjet (hp : WDisc x r p)
    (hr : 0 < r) (hf : RegularOn f (ball x r))
    (hj : ∀ y ∈ ball x r, JetBound (closedBall 0 r) f y A) :
    BDisc (fun z => f (p z)) A := by
  rw [← um_box_eq] at hj
  have hm (z) (hz : ‖z‖ < 1) : p z ∈ ball x r := mem_ball_iff_norm.mpr (hp.lt hr hz)
  exact (rigOn_ball_of_cjet hr hf hj hp.disc hm).bdisc fun z hz => (hj _ (hm z hz)).norm

theorem WDisc.of_cjet (hp : WDisc x r p)
    (hr : 0 < r) (hf : RegularOn f (ball x r))
    (hj : ∀ y ∈ ball x r, JetBound (closedBall 0 r) f y A) :
    WDisc (f x) A (fun z => f (p z)) :=
  of_bdisc (hp.bdisc_of_cjet hr hf hj) (congrArg f hp.center)

theorem cjet_center_ball
    (hf : RegularOn f (ball x r))
    (hj : ∀ y ∈ ball x r, JetBound (closedBall 0 r) (fun z => f z - f y) y A) :
    ∀ y ∈ ball x r, JetBound (closedBall 0 r) (fun z => f z - f x) y A := by
  intro y hy
  have gm z (hz : z ∈ ball x r) : PositiveOrderJetBound (closedBall 0 r) f z {v | ‖v‖ ≤ A} := by
    simpa only [sub_add_cancel] using (hj z hz).map.add_const (f z)
  refine ((gm y hy).sub_const (f x)).cjet ?_
  have hs t ht := seg_ball hy (t := t) ht
  have hv := mem_closedBall_zero_iff.mpr (mem_ball_iff_norm.mp hy).le
  exact hf.step_to isOpen_ball hs fun t ht => ((gm _ (hs t ht)).cjet_dirDerivWithin hv).norm

theorem WDisc.of_cjet_offset (hp : WDisc x r p)
    (hr : 0 < r) (hf : RegularOn f (ball x r))
    (hj : ∀ y ∈ ball x r, JetBound (closedBall 0 r) (fun z => f z - f y) y A) :
    WDisc (f x) A (fun z => f (p z)) :=
  of_sub (hp.bdisc_of_cjet hr (hf.sub (.const _)) (cjet_center_ball hf hj)) (congrArg f hp.center)

theorem cjet_offset_of_line [FiniteDimensional 𝓡 X] (hr : 0 < r)
    (hn : NearlyInternalOn f (ball x r))
    (hf : ∀ y ∈ ball x r, ∀ v : X, ‖v‖ ≤ r →
      WDisc (f y) A (fun z => f (y + z • v))) :
    JetBound (closedBall 0 r) (fun z => f z - f x) x A := by
  let hu := discRegion_ball (x := x) hr le_rfl
  have hx := hf x (mem_ball_self hr)
  have ha := (hx 0 (norm_zero.trans_le hr.le)).nonneg
  rw [← um_box_eq]
  refine DiscMap.cjet ?_ hu (hn.sub (.const _)) (mem_ball_self hr)
  intro y hy v hv
  refine ((hf y hy v hv).disc.sub (.const _)).bdisc fun z hz => ?_
  have hs := mem_ball_iff_norm.mp (hu.add_smul hy hv hz)
  exact (WDisc.norm_sub_of_line hx hs).trans (mul_le_of_le_one_left ha
    ((div_lt_one hr).2 hs).le)

end AnalyticDisc

end

end OAI.Analysis.AsymptoticField
