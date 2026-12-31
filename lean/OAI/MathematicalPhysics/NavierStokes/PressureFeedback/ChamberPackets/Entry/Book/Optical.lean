module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Entry.Shutter
public import OAI.Analysis.Calculus.JetBounds.VectorCalculus

/-!
# Compiling ledger-aligned prices along calibrated registrations (RN.d2–3)

Through a calibrated near-identity registration we can convert spectral
prices to packet prices.

* `Price`: cost of a physical field — jets, plus packet rendering of
  its values as seen through the lens.
* `Calibrated`: registration follows the optical graph on the aperture
  with exponential precision.
* `Calibrated.compile`: packet cost after trimming and registering.
* `Mirror`: both ledger relabelings have spectral and physical estimates,
  and we use that to get prices (in particular of the physical launches).
* `seam_cost`: accounting for the fact that trimming does *not* commute
  with curl on the viscous side.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.Entry

open LayerGeneration VortexLayer Set Function Filter
open scoped ContDiff Topology FastNormed FastVector FastPacket

namespace Book

variable {p : ChamberPackets.CostBounds}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Prices -/

/-- Looking through graph `γ` (map in wall physical space; on the
aperture, look at `γ (T (l.sample x))`). -/
structure Price (b : Book p) (γ : R3 → R3) (f : R3 → E) (A : ℝ) : Prop where
  floor : 1 ≤ A
  jet : J p 400 f A
  image : ∃ w, b.Hard 390 w A ∧
    ∀ x ∈ b.core, dist (f (γ (b.sample x))) (w (b.c.e x)) ≤ A / p.x 1.18

variable [p.Ready] {b : Book p} {γ : R3 → R3} {A B : ℝ}

namespace Price

variable {f g : R3 → E}

lemma weaken (hf : b.Price γ f A) (h : A ≤ B) : b.Price γ f B where
  floor := hf.floor.trans h
  jet := hf.jet.weaken h
  image :=
    let ⟨_, hw, ew⟩ := hf.image
    ⟨_, hw.weaken h, fun x hx => by spend [ew x hx, h, hf.floor]⟩

lemma zero_image (ha : 1 ≤ A) (hj : J p 400 f A)
    (hz : ∀ x ∈ b.core, f (γ (b.sample x)) = 0) :
    b.Price γ f A :=
  ⟨ha, hj, 0, Ball.zero' (by spend [ha]), fun x hx => by
    rw [hz x hx, Pi.zero_apply, dist_self]; spend [ha]⟩

lemma shutter [b.Ok] (hf : b.Price γ f A)
    (he : ∀ x ∈ b.core, b.χ (γ (b.sample x)) = 1) :
    b.Price γ (b.χ • f) (p.L * A) where
  floor := by spend [hf.floor]
  jet := b.χ_jet.smul hf.jet
  image := by
    obtain ⟨w, hw, ew⟩ := (hf.weaken (show A ≤ p.L * A by spend [hf.floor])).image
    exact ⟨w, hw, fun x hx => by rw [Pi.smul_apply', he x hx, one_smul]; exact ew x hx⟩

omit [p.Ready] in
lemma sub [CompleteSpace E] (hf : b.Price γ f A) (hg : b.Price γ g B) :
    b.Price γ (f - g) (A + B) where
  floor := by spend [hf.floor, hg.floor]
  jet := hf.jet.sub hg.jet
  image := by
    obtain ⟨w, hw, ew⟩ := hf.image
    obtain ⟨v, hv, ev⟩ := hg.image
    refine ⟨w - v, hw.sub hv, fun x hx => ?_⟩
    rw [add_div]
    exact (dist_sub_sub_le ..).trans (add_le_add (ew x hx) (ev x hx))

lemma clm_comp [b.Ok] {f g : R3 → R3 →L[ℝ] R3}
    (hf : b.Price γ f A) (hg : b.Price γ g B) :
    b.Price γ (fun x => (f x).comp (g x)) (p.a 880.15 * (A * B)) where
  floor := by spend [hf.floor, hg.floor]
  jet := (hf.jet.clm_comp hg.jet).weaken (by spend [hf.floor, hg.floor])
  image := by
    obtain ⟨w, hw, ew⟩ := hf.image
    obtain ⟨v, hv, ev⟩ := hg.image
    refine ⟨fun x => (w x).comp (v x), hw.clm_comp hv b.cam Slot.ok_zero (by decide),
      fun x hx => ?_⟩
    apply (dist_triangle _ ((w (b.c.e x)).comp (g (γ (b.sample x)))) _).trans
    rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.sub_comp,
      ← ContinuousLinearMap.comp_sub]
    apply (add_le_add (ContinuousLinearMap.opNorm_comp_le ..)
      (ContinuousLinearMap.opNorm_comp_le ..)).trans
    rw [← dist_eq_norm, ← dist_eq_norm]
    spend [ew x hx, ev x hx, hg.jet.value (γ (b.sample x)),
      (hw.jet (by decide)).value (b.c.e x), hf.floor, hg.floor]

end Price

/-! ### From sampling to prices -/

variable [b.Ok]

section
variable (b)

abbrev screen := b.c.C.cut 155

omit [p.Ready] in
lemma seen {x} (hx : x ∈ b.core) : b.screen x = 1 :=
  (b.cam.C.one mask_level (b.cam.C.mono (by norm_num) hx)).eq_of_nhds

lemma hard_push {g : World → E}
    (hg : Packet b.c 390 (b.c.w 0) p.M (fun _ => g) A A)
    (hl : Lives g (b.c.C 160)) (hz : Zoned g (b.c.W 100)) :
    b.Hard 390 (b.c.push (slice g 0)) A := by
  refine Ball.core 0 le_rfl (hg.degree_zero b.cam) (fun _ =>
    hl.mono (b.cam.C.mono (by norm_num))) fun _ => ?_
  change Zoned _ (b.c.W (100 + 0))
  rwa [add_zero]

omit [p.Ready] in
lemma lower [CompleteSpace E] {g : World → E}
    (hg : LensPacket b.c p.M g A) :
    Packet b.c 390 (b.c.w 0) p.M (fun _ => g) A A :=
  hg.lower_rate_through (b.cam.weights.law 0) b.frame.stage.mono

lemma price [CompleteSpace E] {f : R3 → E}
    (ha : 1 ≤ A) (hj : J p 400 f A)
    (ht : Taken b.c (fun x => b.screen x • f (γ (b.sample x))) A) :
    b.Price γ f A := by
  obtain ⟨g, pg, lg, zg, eg⟩ := ht
  refine ⟨ha, hj, _, b.hard_push (b.lower pg) lg zg, fun x hx => ?_⟩
  rw [b.cam.push_e _ (b.cam.C.mono (by norm_num) hx)]
  simpa [slice, b.seen hx] using eg x

end

/-! ### Exponential patch -/

variable {k : ℕ}

/-- Extend a packet approximation on a buffer around the core to an
*exact* packet price for a globally physically controlled field.
Interpolate to make the error a "bad" atom; the outer extension costs
an exterior atom. -/
private lemma patch [CompleteSpace E] (hk : k ≤ 370) {w f : R3 → E}
    (hw : b.Hard 390 w A)
    (hf : Strong p (k + 1) (fun _ => f) (p.a 887 * A))
    (he : ∀ x ∈ b.core, dist (f (b.c.e x)) (w (b.c.e x)) ≤ A / p.x 1.15) :
    b.Hard k f (p.a 888 * A) := by
  have ha := hw.nonneg
  let m := b.c.push (b.c.C.cut 120)
  have hi : 120 ∈ levels := by constructor <;> norm_num
  have hs : b.c.C (120 + p.tick) ⊆ b.core :=
    b.cam.C.mono (p.tick_room (by norm_num))
  have hm : Strong p (k + 1) (fun _ => m) (p.a 886) :=
    ((b.cam.C.plus hi (hs.trans (b.cam.C.mono (by norm_num))) b.cam b.jac Slot.ok_zero
      (k := k) (by omega)).scaled.strong b.cam Slot.ok_zero (by omega)).weaken (by spend [])
  have h : b.Hard k (m • (f - w)) A := by
    refine Ball.bad (((hm.smul (hf.sub ((hw.order (by omega)).strong b.cam Slot.ok_zero
      (by omega)))).interp (by omega) (B := A / p.x 1.14) ?_).weaken
        (by spend [ha, Slot.ok_zero.le_eps p]))
    intro t y
    rw [norm_smul, Pi.sub_apply, Pi.sub_apply, ← dist_eq_norm]
    by_cases hy : m y = 0
    · rw [hy]; spend [ha]
    obtain ⟨x, hx, rfl⟩ := b.cam.push_support _ hy
    spend [ha, he x (hs (b.cam.C.supp hi hx)), hm.norm_le t (b.c.e x)]
  refine ((h.add (hw.order (by omega))).patch (hf.order (by omega)) b.cam Slot.ok_zero
    (by omega) ?_).weaken (by spend [ha])
  intro x hx
  change x ∈ b.c.C (100 - 0) at hx
  have h1 : m =ᶠ[𝓝 (b.c.e x)] 1 :=
    b.cam.C.push_one b.cam.toChartOk hi (hs.trans (b.cam.C.mono (by norm_num)))
      (b.cam.C.mono (by norm_num) hx)
  filter_upwards [b.cam.e.continuous.continuousAt.eventually h1] with _ h1 _
  rw [Pi.smul_apply', h1, Pi.one_apply, one_smul, Pi.sub_apply, sub_add_cancel]

/-! ## Registration -/

def X (d : R3 → R3) := id + d

lemma dist_self_X (d : R3 → R3) (y) : dist (X d y) y = ‖d y‖ := by
  simp [dist_eq_norm, X]

abbrev mapRate (b : Book p) := (b.W ^ 100000)⁻¹

/-- A registration displacement — through a *global* near-identity
map `X d`, with important smallness including the full differential,
both at packet level. Its exponential agreement on the aperture lets
us follow the aligned spectra. -/
structure Calibrated (b : Book p) (k : ℕ) (γ d : R3 → R3) : Prop where
  order : k ≤ 370
  move : PlusBall b.c (k + 1) slot (fun _ => d) b.mapRate
  kept : b.w.In 0 (fun _ => d)
  anchor (x) : x ∈ b.core →
    dist (X d (b.c.e x)) (γ (b.sample x)) ≤ (p.x 1.165)⁻¹

namespace Calibrated

variable {d : R3 → R3}

omit [p.Ready] in
lemma smooth (h : b.Calibrated k γ d) : ContDiff ℝ ∞ (X d) :=
  contDiff_id.add ((h.move.good b.cam).smooth 0)

omit [p.Ready] in
lemma deriv (h : b.Calibrated k γ d) :
    fderiv ℝ (X d) = (fun _ => (1 : Mat 3 3)) + fderiv ℝ d := by
  funext x
  simp only [X, fderiv_add (differentiableAt_id) (h.move.diff b.cam 0 x),
    fderiv_id, Pi.add_apply]; rfl

lemma differential (h : b.Calibrated k γ d) :
    b.Soft (k + 1) (fderiv ℝ (X d)) (p.a 881) := by
  rw [h.deriv]
  have hk := h.order
  exact ((Ball.const b.cam soft_slot (by omega) (1 : Mat 3 3)).add h.move.grad).weaken
    (by rw [norm_one]; spend [])

lemma hjet_X (h : b.Calibrated k γ d) (x) :
    jetSeminorm (k + 2) 1 p.V⁻¹ (X d) x ≤ p.a 882 * p.V⁻¹ := by
  have hk := h.order
  have ht := ((h.differential.strong b.cam soft_slot (by omega)).sharp 0).jetOn.everywhere x
  exact jetSeminorm_le_fderiv.trans (by spend [ht.2])

lemma inner (h : b.Calibrated k γ d) (x) (hx : x ∈ b.core) :
    ‖γ (b.sample x)‖ < 1.665 * b.D := by
  rw [← dist_zero_right]
  apply (dist_triangle4 _ (X d (b.c.e x)) (b.c.e x) _).trans_lt
  rw [dist_zero_right, dist_self_X, dist_comm]
  have hk := h.order
  have hd := (h.move.ball.strong b.cam soft_slot (by omega)).norm_le 0 (b.c.e x)
  apply (add_le_add (add_le_add (h.anchor x hx) hd) (b.inside (b.core_sub hx))).trans_lt
  rw [← lt_sub_iff_add_lt, ← sub_mul, show (1.665 : ℝ) - 1.4 = 0.265 by norm_num]
  spend [b.radius]

omit [p.Ready] [b.Ok] [NormedSpace ℝ E] in
lemma compact_comp (h : b.Calibrated k γ d) {y : R3 → E}
    (hy : b.w.In 0 (fun _ => y)) :
    b.w.In 0 (fun _ => y ∘ X d) :=
  fun t _ hx => by simp [X, h.kept 0 _ hx, hy t _ hx]

/-! ### Compiling the price -/

variable [CompleteSpace E] {f y : R3 → E}

lemma compile_imprint (h : b.Calibrated k γ d) (hf : b.Price γ f A)
    (hy : Imprint p f y) :
    b.Hard k (y ∘ X d) (p.a 888 * A) := by
  have hk := h.order
  obtain ⟨w, hw, ew⟩ := hf.image
  refine patch hk hw (Strong.static (hy.smooth.comp h.smooth) ?_) ?_
  · -- Physical jets
    have hc := ((hy.error.add_back (hf.jet.order (by decide))).scale
      (show 1 ≤ p.a 882 by spend []))
    have hj : J p (k + 2) (y ∘ X d) (p.a 884 * A) :=
      fun x _ => (((hc.order (by omega)).everywhere _).comp'
        (h.smooth.of_le (nat_le_infty _)).contDiffAt (h.hjet_X _)).weaken
          (by spend [hf.floor])
    exact (hj.sharp (by omega)).weaken (by spend [hf.floor])
  · -- Screen through the lens
    intro x hx
    apply (dist_triangle4 _ (f (X d (b.c.e x))) (f (γ (b.sample x))) _).trans
    rw [Function.comp_apply]
    spend [hf.floor, hy.error.dist_le (X d (b.c.e x)),
      hf.jet.lip (X d (b.c.e x)) (γ (b.sample x)), h.anchor x hx, ew x hx]

/-- Given a calibrated registration, we can price a physical trim
after registering it globally (before any Piola factors). Note
we require `move` control only at the looser `Soft` tier, but re-enter
at the tighter `Hard` tier. Indeed we use just its physical jet bounds:
on the aperture, we *don't* need to feed a displacement packet into
a spectral formula for the trim; the alignment knows what's there. -/
lemma compile (h : b.Calibrated k γ d) (hf : b.Price γ f A) (hy : b.Trim f y) :
    b.Hard k (y ∘ X d) (p.a 889 * A) :=
  (h.compile_imprint (hf.shutter fun x hx => b.χ_one (h.inner x hx).le)
    hy.imprint).weaken (by spend [hf.floor])

/-! ### Form pullbacks -/

variable {u : R3 → R3}

omit [p.Ready] in
lemma pull_seal (h : b.Calibrated k γ d) (hu : Seal b.c u) :
    Seal b.c (pullTwo (X d) u) where
  compact := (h.compact_comp hu.compact).clm _
  div := by
    funext x
    rw [coordDivergence_pullTwo (h.smooth.of_le (show (2 : ℕ∞ω) ≤ ∞ from nat_le_infty 2)).contDiffAt
      (hu.smooth.differentiable (by simp) _), hu.div]
    simp
  smooth := contDiff_pullTwo h.smooth hu.smooth (by simp)

private lemma adj_price (h : b.Calibrated 360 γ d) :
    b.Soft 350 (fun x => adjug (fderiv ℝ (X d) x) - 1) (p.a 882 * b.mapRate) := by
  have hd := h.move.grad.order (show 350 ≤ _ by decide)
  have hl := hd.map_le _ linAdj_norm
  have hq := hd.bilin_le (adjug₃CLM ℝ) hd b.cam soft_slot (by decide) norm_adjug₃CLM_le
  rw [h.deriv]
  refine ((hl.add hq).weaken (by spend [])).congr fun _ x => ?_
  rw [Pi.add_apply, ← linAdj_add, ← adjug₃CLM_self]

lemma two_sub (h : b.Calibrated 360 γ d) (hu : b.Soft 350 (u ∘ X d) A) :
    b.Soft 350 (pullTwo (X d) u - u ∘ X d) (p.a 883 * b.mapRate * A) := by
  refine ((h.adj_price.clm hu b.cam soft_slot (by decide)).weaken
    (by spend [hu.nonneg])).congr fun _ _ => ?_
  rw [Pi.sub_apply, pullTwo, ofRealMat_real, jacobian_eq_fderiv]; rfl

lemma one_sub (h : b.Calibrated 360 γ d) (hu : b.Soft 350 (u ∘ X d) A) :
    b.Soft 350 (pullOne (X d) u - u ∘ X d) (p.a 883 * b.mapRate * A) := by
  refine (((h.move.grad.order (by decide)).transp.clm hu b.cam soft_slot (by decide)).weaken
    (by spend [hu.nonneg])).congr fun _ _ => ?_
  rw [Pi.sub_apply, pullOne, ofRealMat_real, jacobian_eq_fderiv, h.deriv, Pi.add_apply, transp_add,
    transp_one]
  exact add_sub_cancel_left ..

lemma pull (h : b.Calibrated 360 γ d) (hu : b.Soft 350 (u ∘ X d) A) :
    b.Soft 350 (pullTwo (X d) u) (p.a 883 * A) := by
  rw [← sub_add_cancel (pullTwo (X d) u) (u ∘ X d)]
  exact ((h.two_sub hu).add hu).weaken (by spend [hu.nonneg])

end Calibrated
end

/-!
## Recovering prices from the ledger

This includes *physical* sharpness through both registrations of
the ledger, and a key ingredient for viscous vs Euler matching:
the near-identity relabeling between them is covered through its
differential.
-/

variable [p.Ready] (b : Book p) [b.Ok]

abbrev Cover {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Covered (F := E) b.bank b.P b.Λ b.k

/-- Common setup for undoing a ledger relabeling of physical positions.
In particular a relabeled field covered at sharp ledger cost
yields sharp physical jets and prices of the *original* field (`Mirror.price`).
-/
structure Mirror (γ : R3 ≃ R3) : Prop where
  reg : Registration b.bank b.P b.k γ
  derivative : b.Cover (fderiv ℝ γ)
  inverse : b.Cover (inverter γ)

omit [p.Ready] in
lemma visc : b.Mirror b.Γ :=
  ⟨b.ledger.γ, b.ledger.jacobian.visc, b.ledger.inverse.visc⟩

omit [p.Ready] in
lemma euler : b.Mirror b.Γe :=
  ⟨b.ledger.γe, b.ledger.jacobian.euler, b.ledger.inverse.euler⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : R3 → E}

omit [p.Ready] in
lemma cover (h : b.Cover f) : J p 400 f (p.a 880) := by
  have hv := h.size.order (b.count (show 400 ≤ 500 by decide))
  rwa [b.color.V, b.color.reg] at hv

namespace Mirror

variable {b} {γ : R3 ≃ R3}

section
omit [p.Ready]

lemma cont (h : b.Mirror γ) : ContDiff ℝ (↑(400 : ℕ)) γ :=
  h.reg.cont.of_le (by
    exact_mod_cast (b.count (show 400 ≤ 500 by decide)).trans (Nat.le_succ _))

lemma symm (h : b.Mirror γ) : ContDiff ℝ (↑(400 : ℕ)) γ.symm :=
  h.reg.symm.of_le (by
    exact_mod_cast (b.count (show 400 ≤ 500 by decide)).trans (Nat.le_succ _))

lemma left (h : b.Mirror γ) (y) :
    (fderiv ℝ γ.symm y).comp (fderiv ℝ γ (γ.symm y)) = ContinuousLinearMap.id ℝ R3 := by
  simpa using (fderiv_comp (γ.symm y) (h.symm.differentiable (by norm_num) _)
    (h.cont.differentiable (by norm_num) _)).symm

lemma inv (h : b.Mirror γ) (y) :
    inverter γ (γ.symm y) = fderiv ℝ γ.symm y := by
  refine ContinuousLinearMap.inverse_eq ?_ (h.left y)
  simpa using (fderiv_comp y (h.cont.differentiable (by norm_num) _)
    (h.symm.differentiable (by norm_num) _)).symm

end

lemma hjet_symm (h : b.Mirror γ) (y) :
    jetSeminorm 400 1 (p.V⁻¹ / p.a 882) γ.symm y ≤ p.V⁻¹ := by
  have hv := ((b.cover h.derivative).order (show 399 ≤ 400 by decide)).everywhere (γ.symm y)
  have hγ : jetSeminorm 400 1 p.V⁻¹ γ (γ.symm y) ≤ p.V⁻¹ * p.a 880 :=
    jetSeminorm_le_fderiv.trans (by spend [hv.2])
  have hL : LeftInverse (fderiv ℝ γ.symm y) (fderiv ℝ γ (γ.symm y)) :=
    fun _ => DFunLike.congr_fun (h.left y) _
  have hi := (b.cover h.inverse).value (γ.symm y)
  rw [h.inv] at hi
  exact (jetSeminorm_rightInverse h.cont.contDiffAt h.symm.contDiffAt
    (.of_forall γ.apply_symm_apply) hγ hL hi (s := p.V⁻¹ / p.a 881)
    (by spend []) (by spend []) (by spend []) (by spend [])).trans (by spend [])

lemma backward [CompleteSpace E] (h : b.Mirror γ) (hf : b.Cover f) :
    b.Price γ (f ∘ γ.symm) (p.a 883) := by
  apply b.price (by spend [])
  · have hj : JetBoundOn 400 1 (p.V⁻¹ / p.a 882) (f ∘ γ.symm) univ (p.a 880) :=
      fun y _ => ((b.cover hf).everywhere _).comp' h.symm.contDiffAt (h.hjet_symm y)
    exact ((hj.scale (show 1 ≤ p.a 882 by spend [])).shrink (by spend [])).weaken
      (by spend [])
  · simp only [Function.comp_apply, γ.symm_apply_apply]
    exact (b.sampling.sharp hf.spectrum).mono (by spend [])

lemma price [CompleteSpace E] (h : b.Mirror γ) (hf : b.Cover (f ∘ γ)) :
    b.Price γ f (p.a 883) := by
  simpa only [comp_assoc, Equiv.self_comp_symm, comp_id] using h.backward hf

end Mirror
end

/-! ### Relative relabeling -/

/-- From Euler physical coordinates to viscous physical coordinates in
the registration. This is just the displacement. -/
def Δ := (⇑b.Γ - ⇑b.Γe) ∘ b.Γe.symm

omit [b.Ok] [p.Ready] in
lemma Δ_eq (x) : x + b.Δ x = b.Γ (b.Γe.symm x) := by simp [Δ]

omit [p.Ready] in
lemma Δ_small (x) : ‖b.Δ x‖ ≤ b.ε := by
  simpa only [Δ, comp_apply, Pi.sub_apply, sub_sub_sub_cancel_right] using
    (b.ledger.position.close.everywhere (b.Γe.symm x)).norm_le

omit [p.Ready] in
lemma ε_nonneg : 0 ≤ b.ε := (norm_nonneg _).trans (b.Δ_small 0)

lemma Δ_price : b.Price b.Γe b.Δ (p.a 884) := by
  have eq :
      b.Δ = ((fun x => b.Γ x - x) ∘ b.Γe.symm) -
        ((fun x => b.Γe x - x) ∘ b.Γe.symm) := by
    funext; simp [Δ]
  rw [eq]
  exact ((b.euler.backward b.ledger.position.visc).sub
    (b.euler.backward b.ledger.position.euler)).weaken (by spend [])

omit [p.Ready] in
private lemma dΔ :
    fderiv ℝ b.Δ = fun x =>
      (fderiv ℝ b.Γ (b.Γe.symm x) - fderiv ℝ b.Γe (b.Γe.symm x)).comp
        (inverter b.Γe (b.Γe.symm x)) := by
  have h := b.visc.cont.differentiable (by norm_num)
  have he := b.euler.cont.differentiable (by norm_num)
  funext x
  rw [Δ, fderiv_comp x ((h.sub he) _) (b.euler.symm.differentiable (by norm_num) _),
    fderiv_sub (h _) (he _), b.euler.inv]

lemma dΔ_small (x) : ‖fderiv ℝ b.Δ x‖ ≤ b.ε * p.a 880 := by
  rw [b.dΔ]
  exact (ContinuousLinearMap.opNorm_comp_le ..).trans
    (mul_le_mul_of_nonneg (b.ledger.jacobian.close.everywhere _).norm_le
      ((b.cover b.euler.inverse).value _) (norm_nonneg _) (by spend []))

/-- Needed for the differential cost of the viscous registration.
Relabel along the *Euler* map and pay no differentiation loss. -/
lemma dΔ_price : b.Price b.Γe (fderiv ℝ b.Δ) (p.a 884) := by
  rw [b.dΔ]
  exact (((b.euler.backward b.visc.derivative).sub
    (b.euler.backward b.euler.derivative)).clm_comp (b.euler.backward b.euler.inverse)).weaken
      (by spend [])

omit [p.Ready] in
lemma Δ_zero {x} (hx : x ∈ b.box) (h : 0.1 * b.D ≤ ‖x‖) : b.Δ x = 0 := by
  obtain ⟨e, e'⟩ := b.fixed hx h
  have ey : b.Γe.symm x = x := b.Γe.injective (by rw [Equiv.apply_symm_apply, e'])
  simp only [Δ, comp_apply, Pi.sub_apply, ey, e, e', sub_self]

variable {b} in
lemma Trim.imprint_dΔ {v} (hv : b.Trim b.Δ v) :
    Imprint p (b.χ • fderiv ℝ b.Δ) (fderiv ℝ v) := by
  refine ⟨hv.smooth.fderiv_right (by simp), ?_⟩
  rw [show fderiv ℝ v - _ = fderiv ℝ (v - b.χ • b.Δ) from ?_]
  · exact ((hv.error.derivative (by decide)).order (by decide)).weaken (by spend [])
  funext x
  have dd := b.Δ_price.jet.diff x
  have dc := b.χ_jet.diff x
  rw [fderiv_sub (hv.smooth.differentiable (by simp) _) (dc.smul dd),
    Pi.sub_apply, fderiv_smul dc dd, Pi.smul_apply']
  by_cases h : fderiv ℝ b.χ x = 0
  · simp [h]
  obtain ⟨hx, hx'⟩ := b.χ_front h
  simp [b.Δ_zero hx hx']

/-! ## Launch prices -/

/-- A matched ledger field (both sides), now seeing its packet price. -/
structure Pair (f g : R3 → R3) : Prop where
  left : b.Price b.Γ f (p.a 883)
  right : b.Price b.Γe g (p.a 883)
  relation (x) : dist (f (x + b.Δ x)) (g x) ≤ b.ε

private lemma pair {f g : R3 → R3} (h : Matched b.bank b.P b.Λ b.k b.ε
    (f ∘ b.Γ) (g ∘ b.Γe)) :
    b.Pair f g where
  left := b.visc.price h.visc
  right := b.euler.price h.euler
  relation x := by
    rw [b.Δ_eq, dist_eq_norm]
    simpa only [Pi.sub_apply, comp_apply, Equiv.apply_symm_apply] using
      (h.close.everywhere (b.Γe.symm x)).norm_le

lemma base : b.Pair b.Ω b.ω := b.pair b.ledger.vorticity

lemma potential : b.Pair b.φ b.π := b.pair b.ledger.potential

/-- The relative relabeling in the period box, extended by identity. -/
def shift := X (b.χ • b.Δ)

lemma Pair.shift_match {b : Book p} [b.Ok] {f g} (h : b.Pair f g) (x) :
    dist ((b.χ • f) (b.shift x)) ((b.χ • g) x) ≤ b.ε := by
  rw [shift, X, Pi.smul_apply', Pi.smul_apply', Pi.add_apply, id_eq, Pi.smul_apply']
  by_cases hz : b.χ x = 0
  · simpa [hz] using b.ε_nonneg
  have he := h.relation x
  rcases le_total (0.1 * b.D) ‖x‖ with hx | hx
  · rw [b.Δ_zero (b.χ_box hz) hx] at he ⊢
    rw [add_zero] at he
    rw [smul_zero, add_zero, dist_smul₀]
    exact (mul_le_of_le_one_left dist_nonneg (b.χ_le x)).trans he
  have hi := norm_add_le x (b.Δ x)
  rw [b.χ_one (show ‖x‖ ≤ _ by spend [hx, b.pos]), one_smul,
    b.χ_one (hi.trans (by spend [hx, b.Δ_small x, b.fee, b.radius])), one_smul, one_smul]
  exact he

/-! ### Basic prices: physical viscous launches -/

private lemma basic {f : R3 → R3} (hj : JetBoundOn 400 1 1 f univ (1000000 * b.bank.loose))
    (h : BasicBand b.bank b.P b.Λ b.k (f ∘ b.Γ)) :
    b.Price b.Γ f (p.big 928.01) := by
  have hj : J p 400 f (p.big 928.01) :=
    (hj.shrink (by spend [])).weaken (by spend [b.color.loose])
  have ht := b.sampling.basic h
  exact b.price (by spend []) hj ht

lemma first : b.Price b.Γ b.δ (p.big 928.01) :=
  b.basic b.guest.goods.first b.ledger.first

lemma second : b.Price b.Γ b.δ₂ (p.big 928.01) :=
  b.basic b.guest.goods.second b.ledger.second

/-! ### Curl seam

Trimming does not commute with curl. We pay for this discrepancy
*before* pulling back either form. The accuracy of the trims identifies
the discrepancy with a genuine seam field — which costs little, even
though the two terms in the difference can be very expensive. -/

private def seam (x : R3) := -cross (grad b.χ x) (b.φ x)

private lemma χ_gradient : J p 400 (grad b.χ) p.L := by
  have h := (Wall.shutter_holder (q := 1.665) (r := 1.67) b.radius (by norm_num) (by norm_num)
    (show 401 ≤ 501 by decide) 0).jetOn.grad (by norm_num)
  exact (h.shrink (by norm_num; spend [])).weaken (by norm_num [pdCost]; spend [])

omit [p.Ready] [b.Ok] in
lemma χ_grad {x} (h : fderiv ℝ b.χ x = 0) : grad b.χ x = 0 := by
  ext i
  change fderiv ℝ _ _ _ = 0
  rw [h]
  rfl

private lemma seam_small (x) : ‖b.seam x‖ ≤ p.L * b.ε := by
  rw [seam, norm_neg]
  by_cases h : fderiv ℝ b.χ x = 0
  · rw [b.χ_grad h]; simp; spend [b.ε_nonneg]
  obtain ⟨hx, hx'⟩ := b.χ_front h
  have hr := b.potential.relation x
  rw [b.Δ_zero hx hx', add_zero, (b.exterior hx hx').1.eq_of_nhds, Pi.zero_apply,
    dist_zero_right] at hr
  exact (norm_cross_le ..).trans (by spend [b.χ_gradient.value x, hr])

private lemma seam_price {k d} (h : b.Calibrated k b.Γ d) :
    b.Price b.Γ b.seam (p.a 884) := by
  refine .zero_image (by spend []) ((b.χ_gradient.cross b.potential.left.jet).neg.weaken
    (by spend [])) fun x hx => ?_
  have h0 := (b.χ_around (h.inner x hx)).fderiv_eq (𝕜 := ℝ)
  rw [seam, b.χ_grad (h0.trans (by simp))]
  simp

variable {b} {w a : R3 → R3}

private lemma seam_imprint (hd : b.Trim b.δ w) (ha : b.Trim b.φ a) :
    Imprint p b.seam (w - curl a) where
  smooth := hd.smooth.sub (contDiff_curl ha.smooth (by simp))
  error := by
    have e : (w - curl a - b.seam) =
        (fun x => (w - b.χ • b.δ) x - curl (a - b.χ • b.φ) x) := by
      funext x
      have dc := b.χ_jet.diff x
      have dp := b.potential.left.jet.diff x
      have hy : curl (b.χ • b.φ) x = _ := curl_smul dc dp
      have hs : curl (a - b.χ • b.φ) x = curl a x - curl (b.χ • b.φ) x :=
        curl_op.sub (ha.smooth.differentiable (by simp) x) (dc.smul dp)
      rw [hs, hy, show curl b.φ = b.δ from b.ledger.tangent]
      simp only [Pi.sub_apply, Pi.smul_apply', seam]
      abel
    rw [e]
    exact ((hd.error.order (by decide)).sub
      ((ha.error.order (by decide)).curl (by spend []))).weaken
        (by norm_num [pdCost]; spend [])

lemma seam_cost {d} (h : b.Calibrated 360 b.Γ d)
    (hd : b.Trim b.δ w) (ha : b.Trim b.φ a) :
    b.Soft 350 (pullTwo (X d) (w - curl a)) (p.a 883 * b.packetRate) := by
  have hi := seam_imprint hd ha
  apply h.pull
  refine (h.compile_imprint (b.seam_price h) hi).suppress (by decide) (by decide)
    (by spend []) fun x => ?_
  rw [comp_apply]
  apply (norm_le_norm_sub_add _ (b.seam (X d x))).trans
  rw [← dist_eq_norm]
  spend [hi.error.dist_le (X d x), b.seam_small (X d x), b.fee]

end Book
end PressureFeedback.ChamberPackets.Entry

end

end OAI.MathematicalPhysics.NavierStokes
