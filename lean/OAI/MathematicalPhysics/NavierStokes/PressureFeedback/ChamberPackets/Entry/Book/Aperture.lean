module
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Entry.Book.Optical
import OAI.Analysis.VectorCalculus.LieDerivative

/-!
# Registration on the aperture and preparing the launches (RN.d, RN.j1)

* `Early`: calibrated Euler registration (rapid displacement).
* Adjust it for the viscous relative shift.
* `Aperture.good`: viscous-side registration and compact launches.
* `MainTerm`: leading potential for the first launch; its symbol
  (under an orientation condition); its curl price via a proxy
  from the Euler ledger.
* `registration`: numerical theorem including the decomposition
  needed for packet stability.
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
variable [p.Ready] (b : Book p) [b.Ok]

/-! ## Calibrated registration

### Euler step -/

private lemma photograph :
    Taken b.c (fun x => b.screen x • b.Γe (b.sample x)) (p.a 881) := by
  have h := b.sampling.sharp b.ledger.position.euler.spectrum
  have h' := (h.add (b.sampling.sharp b.ledger.reference)).mono (B := p.a 881) (by spend [])
  simpa only [comp_apply, ← smul_add, sub_add_cancel] using h'

/-- On the aperture the desired matching is already in both symbols.
Simply take their difference, *through a common wide cutoff*. -/
private lemma expose :
    ∃ d, b.Hard 390 d (p.a 899.1) ∧ support d ⊆ b.c.e '' b.c.C 200 ∧
      ∀ x ∈ b.c.C 200, dist (d (b.c.e x)) (b.screen x • (b.Γe (b.sample x) - b.c.e x)) ≤
        (p.x 1.175)⁻¹ := by
  obtain ⟨g, pg, lg, zg, eg⟩ := b.photograph
  obtain ⟨w, pw, zw, ew⟩ := b.frame.stage.packet
  let u := fun v => g v - b.screen v.1 • w v
  have lu : Lives u (b.c.C 160) :=
    lg.sub fun x hx _ => by
      have e : b.screen x = 0 := by_contra fun hn => hx (mask_supp b.cam hn)
      simp only [e, zero_smul]
  have hw := b.cam.weights.law 0
  have hd : b.Hard 390 (b.c.push (slice u 0)) (p.a 899.1) :=
    (b.hard_push ((b.lower pg).sub
      (pw.mask b.cam.C mask_level hw (by decide) (by omega)) hw) lu
      (zg.sub (zw.mask b.screen))).weaken (by spend [])
  refine ⟨_, hd, (b.cam.push_support _).trans (image_mono
    ((lu.support _).trans (b.cam.C.mono (by norm_num)))), fun x hx => ?_⟩
  rw [b.cam.push_e _ (b.cam.C.mono (by norm_num) hx)]
  simp only [slice, u, ew x hx, smul_sub, dist_sub_right]
  rw [dist_comm]
  spend [eg x]

/-- Sharper version of `Calibrated` available on the Euler side. -/
structure Early (d : R3 → R3) : Prop where
  move : PlusBall b.c 371 slot (fun _ => d) b.packetRate
  kept : b.w.In 0 (fun _ => d)
  anchor (x) : x ∈ b.core → dist (X d (b.c.e x)) (b.Γe (b.sample x)) ≤ (p.x 1.175)⁻¹
  near {R} : b.High R → ∀ y, ‖d y‖ ≤ (R ^ 90)⁻¹

private lemma early : ∃ d, b.Early d := by
  obtain ⟨d, hd, hs, he⟩ := b.expose
  have near {R} (h : b.High R) (y) : ‖d y‖ ≤ (R ^ 90)⁻¹ := by
    by_cases hy : d y = 0
    · rw [hy]; spend [h.range]
    obtain ⟨x, hx, rfl⟩ := hs hy
    apply (norm_le_norm_sub_add _ (b.screen x • (b.Γe (b.sample x) - b.c.e x))).trans
    rw [← dist_eq_norm, norm_smul, ← dist_eq_norm]
    have hm := b.cam.C.mem mask_level x
    spend [h.range, he x hx, h.chart x hx, hm.1, hm.2]
  refine ⟨d, ?_, ?_, ?_, near⟩
  · exact ((hd.fast (by decide) (by decide) (by spend []) (fun x => by spend [near b.high x])).plus
      b.cam b.jac soft_slot (by decide)).weaken (by spend [])
  · exact b.kept hs
  intro x hx
  have hr := he x (b.core_sub hx)
  rw [b.seen hx, one_smul] at hr
  simpa [X, dist_eq_norm, sub_sub_eq_add_sub, add_comm] using hr

variable {b}

lemma Early.calibrated {d} (h : b.Early d) : b.Calibrated 370 b.Γe d :=
  ⟨le_rfl, h.move.weaken (by spend []), h.kept, fun x hx => by spend [h.anchor x hx]⟩

/-- The model tracks shuttered Euler vorticity globally. -/
lemma model_close (b : Book p) [b.Ok] (x) :
    dist (b.η x) ((b.χ • b.ω) x) ≤ (p.big 950)⁻¹ := by
  by_cases hx : x ∈ b.box
  · rw [(b.euler_box hx).2.eq_of_nhds]
    exact b.comparison x hx
  rw [Pi.smul_apply', show b.χ x = 0 from not_ne_iff.mp (mt b.χ_box hx), zero_smul]
  have h := not_le.mp (mt b.in_box hx)
  have hs := b.frame.model.supp.trans (image_mono
    ((b.active_sub (by norm_num)).trans b.core_sub))
  rw [show b.η x = 0 from b.kept hs 0 x (by unfold Wall.rim; linarith only [h, b.pos])]
  spend []

/-! ### Aperture data -/

/-- Raw material for registration and preparing the launches. -/
structure Aperture (b : Book p) where
  /-- Early (Euler) registration displacement. -/
  e : R3 → R3
  early : b.Early e
  /-- Trim of Δ: used to adjust to the viscous map. -/
  v : R3 → R3
  adjust : b.Trim b.Δ v
  vbase : R3 → R3
  vfirst : R3 → R3
  vsecond : R3 → R3
  /-- Trim of viscous potential. -/
  a : R3 → R3
  base : b.Sealed b.Ω vbase
  first : b.Sealed b.δ vfirst
  second : b.Sealed b.δ₂ vsecond
  potential : b.Trim b.φ a

lemma aperture (b : Book p) [b.Ok] : Nonempty b.Aperture := by
  obtain ⟨e, h⟩ := b.early
  obtain ⟨u, hu⟩ := b.trim (b.Δ_price.jet.weaken (by spend []))
  obtain ⟨v, hv⟩ := b.sealed (b.base.left.jet.weaken (by spend [])) b.guest.tail.base
  obtain ⟨w, hw⟩ := b.sealed (b.first.jet.weaken (by spend [])) b.guest.tail.first
  obtain ⟨z, hz⟩ := b.sealed (b.second.jet.weaken (by spend [])) b.guest.tail.second
  obtain ⟨a, ha⟩ := b.trim (b.potential.left.jet.weaken (by spend []))
  exact ⟨e, h, u, hu, v, w, z, a, hv, hw, hz, ha⟩

/-- Pay Lipschitz cost (including the viscous frequency) to move the
shuttered physical field. Used only on very short distances. -/
private lemma Trim.land {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u f : R3 → E} {A} (hu : b.Trim f u) (hj : J p 400 f A) (y z) :
    dist (u y) ((b.χ • f) z) ≤ (p.x 1.17)⁻¹ + p.L * A * p.V * dist y z :=
  (dist_triangle ..).trans (add_le_add (hu.error.dist_le _) (J.lip (b.χ_jet.smul hj) y z))

namespace Aperture

variable (s : b.Aperture)

/-! ### Adjusting to the viscous registration

Compose the early registration with the relative shift, trimmed. We
need sharp smallness of its differential. We cannot obtain that by
packet differentiation routed through a viscous-scale bound, as the
small parameter coming from `ε` need not pay a factor `V`. Instead
compile the analytic differential *itself* with the sharp Euler-side
price `dΔ_price` and suppress from through-value smallness.
-/

abbrev Xe := X s.e

def d := s.e + s.v ∘ s.Xe

abbrev Xv := X s.d

private lemma discount {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {e : R3 → R3} {f y : R3 → E} (h : b.Calibrated 370 b.Γe e)
    (hf : b.Price b.Γe f (p.a 884)) (hy : Imprint p (b.χ • f) y)
    (hs : ∀ x, ‖f x‖ ≤ (b.W ^ (10 ^ 18 : ℕ))⁻¹) :
    b.Soft 362 (y ∘ X e) b.packetRate := by
  have hm := hf.shutter fun x hx => b.χ_one (h.inner x hx).le
  refine (h.compile_imprint hm hy).suppress (by decide) (by decide) (by spend []) fun x => ?_
  rw [comp_apply]
  apply (norm_le_norm_sub_add _ ((b.χ • f) (X e x))).trans
  have ht : ‖(b.χ • f) (X e x)‖ ≤ _ :=
    (norm_smul_le ..).trans (mul_le_mul (b.χ_le _) (hs _) (norm_nonneg _) zero_le_one)
  rw [← dist_eq_norm]
  spend [hy.error.dist_le (X e x), ht]

private lemma movement :
    PlusBall b.c 361 slot (fun _ => s.d) b.mapRate := by
  have h := s.early
  have hv := s.adjust
  have hc := h.calibrated
  have hy := discount hc b.Δ_price hv.imprint (fun x => by spend [b.Δ_small x, b.fee])
  have hd := discount hc b.dΔ_price hv.imprint_dΔ (fun x => by spend [b.dΔ_small x, b.fee])
  have hu : PlusBall b.c 361 slot (fun _ => s.v ∘ s.Xe) (p.a 882 * b.packetRate) :=
    ⟨hy.weaken (by spend []),
      (((hd.order (by decide)).clm_comp (hc.differential.order (by decide)) b.cam soft_slot
        (by decide)).congr (fun _ x => fderiv_comp x (hv.smooth.differentiable (by simp) _)
          (hc.smooth.differentiable (by simp) _))).weaken (by spend [])⟩
  exact ((h.move.order (by decide)).add hu b.cam).weaken (by spend [])

private lemma track (y z) :
    dist (s.Xv y) (b.shift z) ≤ (p.x 1.17)⁻¹ + p.V ^ 2 * dist (s.Xe y) z := by
  have he : s.Xv y = s.Xe y + s.v (s.Xe y) := (add_assoc ..).symm
  rw [he, shift, X, Pi.add_apply, id_eq]
  exact (dist_add_add_le ..).trans
    ((add_le_add le_rfl (s.adjust.land b.Δ_price.jet _ _)).trans (by
      rw [add_left_comm]
      exact add_le_add le_rfl (by spend [])))

lemma calibrated : b.Calibrated 360 b.Γ s.d where
  order := by decide
  move := s.movement
  kept := s.early.kept.add (s.early.calibrated.compact_comp s.adjust.kept)
  anchor x hx := by
    have he : b.shift (b.Γe (b.sample x)) = b.Γ (b.sample x) := by
      rw [shift, X, Pi.add_apply, id_eq, Pi.smul_apply',
        b.χ_one (s.early.calibrated.inner x hx).le, one_smul,
        b.Δ_eq, Equiv.symm_apply_apply]
    rw [← he]
    exact (s.track ..).trans (by spend [s.early.anchor x hx])

/-! ## Preparing compact launches -/

def register : Register where
  d := s.d
  ξ := pullTwo s.Xv s.vbase
  first := pullTwo s.Xv s.vfirst
  second := pullTwo s.Xv s.vsecond

/-- Track globally. Crucially, pay the viscous-scale lip for moving
to the shifted, *not* to the original position. -/
lemma comparison {f g u : R3 → R3}
    (h : b.Pair f g) (hu : b.Trim f u) (y) :
    dist (u (s.Xv y)) ((b.χ • g) y) ≤ (b.W ^ (10 ^ 19 : ℕ))⁻¹ := by
  have ht := s.track y y
  rw [dist_self_X] at ht
  exact (dist_triangle ..).trans
    ((add_le_add (hu.land h.left.jet _ _) (h.shift_match y)).trans
      (by spend [ht, s.early.near b.high y, b.fee]))

private lemma stock_launch {f v : R3 → R3} (hf : b.Price b.Γ f (p.big 928.01))
    (hv : b.Sealed f v) :
    Register.Stock b.c (pullTwo s.Xv v) :=
  ⟨s.calibrated.pull_seal hv.toSeal,
    (s.calibrated.pull (s.calibrated.compile hf hv.toTrim).soft).weaken (by spend [])⟩

/-- Register all three, including sharp matching of the base. -/
lemma good : s.register.Good b.c b.W b.η b.P.L (.atTime b.P.f b.ex.C) where
  first := s.stock_launch b.first s.first
  second := s.stock_launch b.second s.second
  physical := ⟨s.base.one b.guest.tail.base, s.first.one b.guest.tail.first,
    s.second.one b.guest.tail.second⟩
  base := {
    compact := s.calibrated.kept
    sealed := s.calibrated.pull_seal s.base.toSeal
    d := (s.calibrated.move.order (by decide)).weaken (by unfold tiny; spend [])
    close := by
      -- Before the form pullback factor.
      have hy := s.calibrated.compile b.base.left s.base.toTrim
      have h : b.Soft 350 (s.vbase ∘ s.Xv - b.η) b.packetRate :=
        Hard.suppress (hy.sub (b.model.order (by decide))) (by decide) (by decide) (by spend [])
          (fun x => by
            change ‖s.vbase (s.Xv x) - _‖ ≤ _
            rw [← dist_eq_norm]
            exact (dist_triangle_right _ _ ((b.χ • b.ω) x)).trans
              (by spend [s.comparison b.base s.base.toTrim x, b.model_close x]))
      -- Include the form factor.
      rw [← sub_add_sub_cancel s.register.ξ (s.vbase ∘ s.Xv) b.η]
      exact ((s.calibrated.two_sub hy.soft).add h).weaken (by unfold tiny; spend []) }

/-! ## Fast matching of Euler fields

Euler-side trims through the Euler registration give packet
approximations with rapid accuracy in physical coordinates.
Assemble one for the curl of the shuttered potential — its
sharp cost does not follow simply by differentiating the potential.
-/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

include s in
lemma rapid {f : R3 → E} (hf : b.Price b.Γe f (p.a 883)) :
    ∃ g, b.Hard 370 g (p.a 890) ∧ b.w.In 0 (fun _ => g) ∧
      ∀ {R}, b.High R → ∀ y, dist (g y) ((b.χ • f) y) ≤ (R ^ 80)⁻¹ := by
  obtain ⟨u, hu⟩ := b.trim (hf.jet.weaken (by spend []))
  have hc := s.early.calibrated
  refine ⟨_, (hc.compile hf hu).weaken (by spend []), hc.compact_comp hu.kept,
    fun h y => ?_⟩
  exact (hu.land hf.jet _ _).trans (by rw [dist_self_X]; spend [h.range, s.early.near h y])

private lemma clm_close {f : R3 → Mat 3 3} {g : R3 → R3}
    (hf : b.Hard 370 f (p.a 899)) (hg : b.Hard 370 g (p.a 899))
    {f₀ : Mat 3 3} {g₀ : R3} {x}
    (ef : dist (f x) f₀ ≤ (p.big 943)⁻¹) (eg : dist (g x) g₀ ≤ (p.big 943)⁻¹) :
    dist (f₀ g₀) (f x (g x)) ≤ (p.big 942)⁻¹ := by
  apply (dist_triangle _ (f x g₀) _).trans
  rw [dist_comm, dist_eq_norm, ← sub_apply, dist_comm]
  apply (add_le_add ((f x - f₀).le_opNorm _) ((f x).dist_le_opNorm _ _)).trans
  rw [← dist_eq_norm]
  have h := norm_le_norm_sub_add g₀ (g x)
  rw [← dist_eq_norm, dist_comm] at h
  spend [ef, eg, h, (hf.jet (by decide)).value x, (hg.jet (by decide)).value x]

private lemma derivative (y) :
    dist (fderiv ℝ b.η y) (fderiv ℝ (b.χ • b.ω) y) ≤ (p.big 943)⁻¹ := by
  have hw : J p 400 (b.χ • b.ω) _ := b.χ_jet.smul b.base.right.jet
  have he : J p 2 (b.η - b.χ • b.ω) (p.big 945)⁻¹ :=
    (J.focus ((b.model.jet (by decide)).sub (hw.order (by decide))) (by spend [])
      (by decide) (by decide)
      (fun y => (dist_eq_norm ..).symm.trans_le (b.model_close y))).weaken (by spend [])
  rw [dist_eq_norm, ← fderiv_sub (b.model.smooth.differentiable (by simp) _)
    (J.diff hw _)]
  spend [(he.derivative (by decide)).value y]

private lemma curl_shutter :
    curl (b.χ • b.π) = b.χ • curl b.π := by
  funext x
  refine (curl_smul (b.χ_jet.diff x) (b.potential.right.jet.diff x)).trans ?_
  rw [Pi.smul_apply']
  by_cases h : fderiv ℝ b.χ x = 0
  · simp [b.χ_grad h]
  obtain ⟨hx, hx'⟩ := b.χ_front h
  rw [(b.exterior hx hx').1.eq_of_nhds]
  simp

omit [p.Ready] in
private lemma lie_shutter :
    b.χ • lieTwo b.Z b.ω =
      (fun x => (fderiv ℝ (b.χ • b.ω) x) ((b.χ • b.Z) x)) +
      (fun x => linAdj ((b.χ • fderiv ℝ b.Z) x) ((b.χ • b.ω) x)) := by
  funext x
  rw [Pi.add_apply, Pi.smul_apply', Pi.smul_apply', Pi.smul_apply',
    map_smul, map_smul, smul_apply, ← smul_add]
  by_cases hx : b.χ x = 0
  · rw [hx, zero_smul, zero_smul]
  have he := (b.euler_box (b.χ_box hx)).2
  rw [he.fderiv_eq, he.eq_of_nhds, lieTwo_op.apply, advect_eq_fderiv, jacobian_eq_fderiv]

include s in
/-- The covariant Euler ledger entry being
`curl π + Lie_2(Z,ω)`, debit the Lie derivative by pricing all its
ingredients, including the ordinary (not viscously scaled) derivative
of vorticity via the model. Here and below we'll use this proxy for
interpolation — only polynomial accuracy needed. -/
lemma curl_proxy :
    ∃ g, b.Hard 370 g (p.a 910) ∧
      ∀ x, dist (curl (b.χ • b.π) x) (g x) ≤ (p.big 941)⁻¹ := by
  obtain ⟨z, hz, -, ez⟩ := s.rapid (b.euler.price b.ledger.position_tan)
  obtain ⟨j, hj, -, ej⟩ := s.rapid (b.euler.price b.ledger.jacobian_tan)
  obtain ⟨c, hc, -, ec⟩ := s.rapid (f := curl b.π + lieTwo b.Z b.ω)
    (b.euler.price b.ledger.covariant_tan)
  have hj' : b.Hard 370 (fun x => linAdj (j x)) _ := hj.map_le linAdj linAdj_norm
  have hw := b.model.order (show 370 ≤ _ by decide)
  have hd : b.Hard 370 (fderiv ℝ b.η) _ := b.frame.model.ball.grad.order (by decide)
  have hl := (hd.clm hz b.cam Slot.ok_zero (by decide)).add
    (hj'.clm hw b.cam Slot.ok_zero (by decide))
  refine ⟨_, (hc.sub hl).weaken (by spend []), fun x => ?_⟩
  rw [smul_add, ← curl_shutter, lie_shutter] at ec
  have h := ec b.high x
  rw [Pi.add_apply, Pi.add_apply, dist_comm] at h
  have split (a u : R3) v w : dist a (u - v) ≤ dist (a + w) u + dist w v := by
    simpa using dist_sub_sub_le (a + w) w u v
  apply ((split ..).trans (add_le_add h (dist_add_add_le ..))).trans
  refine (add_le_add le_rfl (add_le_add
    (clm_close hd (hz.weaken (by spend [])) (derivative x) (by spend [ez b.high x]))
    (clm_close (hj'.weaken (by spend [])) hw ?_ (by spend [b.model_close x])))).trans
      (by spend [])
  exact (linAdj.dist_le_opNorm ..).trans (by spend [linAdj_norm, ej b.high x])

end Aperture
end

/-! ## first launch -/

variable (b : Book p)

/-- If we ask for an oriented launch (`mark`), the Euler potential
must live near the active patch. In a completely dark direction
(`dark`) we require the Euler potential to be negligible entirely.
Here "negligible" is at the requested precision `R`.

For this file these are just two propositional switches.
-/
structure Request (r : ℝ) (mark dark : Prop) (R : ℝ) : Prop where
  bound : |r| ≤ p.a 856
  high : b.High R
  active : mark → ∀ x ∈ b.box, x ∉ b.c.e '' b.active 0.05 →
    ‖r • b.π x‖ ≤ (R ^ 100)⁻¹
  zero : dark → ∀ x ∈ b.box, ‖r • b.π x‖ ≤ (R ^ 100)⁻¹

abbrev target (r : ℝ) := r • (b.χ • b.π)

/-- Leading potential. This is our replacement for the π of
RN.j1; see also its accuracy and curl cost below. -/
structure MainTerm (r : ℝ) (mark dark : Prop) (f : R3 → R3) : Prop where
  cost : b.Hard 370 f (p.a 899)
  kept : b.w.In 0 (fun _ => f)
  close {R} : b.Request r mark dark R → ∀ y, dist (f y) (b.target r y) ≤ R⁻¹

/-! ### Oriented symbol

This is for entrances where we have support information
on π. Our potential will have an *exact* sharp symbol, not only
for packet costing but also for quietness in probe.
-/

structure OrientedSymbol (g : World → R3) : Prop where
  packet : LensPacket b.c p.M g (p.a 880.15)
  lives : Lives g (b.active 1)
  zone : Zoned g (b.c.W 100)

variable [p.Ready] [b.Ok]

private abbrev edge := b.c.cabinCut 0.05

private lemma pitch : 0.05 ∈ Icc (0 : ℝ) 999 := by constructor <;> norm_num

private lemma edge_zero {x} (hx : x ∉ b.active 1) : b.edge x = 0 :=
  by_contra fun hn => hx (b.cam.cabinCut_supp pitch (p.tick_room (by norm_num)) hn)

private lemma masked {g : World → R3}
    (pg : LensPacket b.c p.M g (p.a 880.02))
    (zg : Zoned g (b.c.W 100)) :
    b.OrientedSymbol (fun v => b.edge v.1 • g v) where
  packet := by
    have hlevel : 0.05 ∈ levels := by constructor <;> norm_num
    have hw := carat_subrate p
    have ha := pg.mask b.cam.A hlevel hw (by decide) (by omega)
    have hb := pg.mask b.cam.B hlevel hw (by decide) (by omega)
    exact ((ha.add hb).weaken hw (by spend []) (by spend [])).congr fun _ _ => add_smul ..
  lives x hx _ := by simp [b.edge_zero hx]
  zone x hx y z := by simp only [zg x hx y z]

variable {r R : ℝ} {mark dark : Prop}

/-- Mask the sharp symbol from sampling the Euler potential, for
rapid accuracy. -/
private lemma expose_π (hr : |r| ≤ p.a 856) :
    ∃ g, b.OrientedSymbol g ∧ ∀ {R}, b.High R → ∀ x ∈ b.active 1,
      dist (g (x, 0)) (b.edge x • b.target r (b.c.e x)) ≤ (R ^ 10)⁻¹ := by
  obtain ⟨w, pw, -, zw, ew⟩ := b.sampling.sharp b.ledger.potential.euler.spectrum
  have ho : b.OrientedSymbol (fun v => b.edge v.1 • (r • w v)) := b.masked
    ((pw.const_smul (carat_subrate p) r).weaken (carat_subrate p) (by spend [hr]) (by spend [hr]))
    (fun x hx y z => by simp only [zw x hx y z])
  refine ⟨_, ho, fun h x hx => ?_⟩
  have hc := b.active_sub (by norm_num) hx
  have hb := b.core_sub hc
  have hm := b.cam.cabinCut_norm pitch x
  have hs : dist (w (x, 0)) (b.π (b.Γe (b.sample x))) ≤ p.a 880.01 / p.x 1.18 := by
    rw [dist_comm]
    have e := b.seen hc
    unfold screen at e
    simpa only [e, one_smul] using! ew x
  have ht := (dist_triangle _ _ _).trans (add_le_add hs
    (b.potential.right.jet.lip _ (b.c.e x)))
  change dist (b.edge x • (r • w (x, 0))) (b.edge x • (r • ((b.χ • b.π) (b.c.e x)))) ≤ _
  have hy : b.c.e x ∈ b.box :=
    b.in_box ((b.inside hb).trans (by linarith only [b.pos]))
  rw [(b.euler_box hy).1.eq_of_nhds, dist_smul₀, dist_smul₀]
  spend [hm, hr, ht, h.range, h.chart x hb]

omit [p.Ready] in
private lemma target_small (y) (hy : y ∈ b.box → ‖r • b.π y‖ ≤ R) (hR : 0 ≤ R) :
    ‖b.target r y‖ ≤ R := by
  by_cases hx : b.χ y = 0
  · rwa [target, Pi.smul_apply, Pi.smul_apply', hx, zero_smul, smul_zero, norm_zero]
  have hb := b.χ_box hx
  rw [target, Pi.smul_apply, (b.euler_box hb).1.eq_of_nhds]
  exact hy hb

abbrev face (g : World → R3) := b.c.push (slice g 0)

variable {b}

omit [p.Ready] in
lemma OrientedSymbol.support {g} (hg : b.OrientedSymbol g) :
    support (b.face g) ⊆ b.c.e '' b.active 1 :=
  (b.cam.push_support _).trans (image_mono (hg.lives.support 0))

private lemma oriented (hs : mark) (hr : |r| ≤ p.a 856) :
    ∃ g, b.OrientedSymbol g ∧ b.MainTerm r mark dark (b.face g) := by
  obtain ⟨g, hg, eg⟩ := b.expose_π hr
  have hc := b.active_sub (show 1 ≤ 1000 by norm_num)
  refine ⟨g, hg, ?_, ?_, ?_⟩
  · exact ((b.hard_push (b.lower hg.packet)
      (hg.lives.mono (hc.trans (b.cam.C.mono (by norm_num))))
      hg.zone).order (by decide)).weaken (by spend [])
  · exact b.kept (hg.support.trans (image_mono (hc.trans b.core_sub)))
  intro R h y
  have hl := h.high.range.1
  have hm : b.active 0.05 ⊆ b.active 1 := b.cam.cabins_mono (by norm_num)
  have ee {x} (hx : x ∈ b.active 1) :
      dist (b.face g (b.c.e x)) (b.edge x • b.target r (b.c.e x)) ≤ (R ^ 10)⁻¹ := by
    rw [face, b.cam.push_e _ (b.cam.C.mono (by norm_num) (hc hx))]
    exact eg h.high x hx
  -- On the inner patch it's unmasked; off the patch the target is rapid.
  by_cases hy : y ∈ b.c.e '' b.active 0.05
  · obtain ⟨x, hx, rfl⟩ := hy
    have hd := ee (hm hx)
    rw [show b.edge x = 1 from b.cam.cabinCut_one pitch hx, one_smul] at hd
    spend [hl, hd]
  have ht := b.target_small y (fun hb => h.active hs y hb hy) (by spend [hl])
  by_cases hz : b.face g y = 0
  · rw [hz, dist_zero_left]; spend [ht, hl]
  obtain ⟨x, hx, rfl⟩ := hg.support hz
  apply ((dist_triangle _ _ _).trans (add_le_add (ee hx) (dist_le_norm_add_norm ..))).trans
  rw [norm_smul]
  spend [ht, hl, b.cam.cabinCut_norm pitch x]

omit [b.Ok] in
private lemma OrientedSymbol.zero : b.OrientedSymbol 0 :=
  ⟨lens_price Packet.zero (by spend []), fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

variable (s : b.Aperture)

omit [p.Ready] in
private lemma OrientedSymbol.marked {g} (hg : b.OrientedSymbol g) :
    Marked b.c (b.face g) :=
  ⟨hg.support, _, ⟨hg.packet.order (by decide), hg.lives⟩, rfl⟩

include s in
private lemma main_term (mark dark : Prop) (hr : |r| ≤ p.a 856) :
    ∃ f, b.MainTerm r mark dark f ∧ (mark → Marked b.c f) ∧ (dark → f = 0) := by
  by_cases hd : dark
  · have hm : Marked b.c 0 := by
      rw [show (0 : R3 → R3) = b.face 0 from by funext; simp [face, Camera.push, slice]]
      exact OrientedSymbol.zero.marked
    refine ⟨0, ⟨Ball.zero' (by spend []), .zero, ?_⟩, fun _ => hm, fun _ => rfl⟩
    intro R h y
    rw [Pi.zero_apply, dist_zero_left]
    exact (b.target_small y (h.zero hd y) (by spend [h.high.range])).trans
      (by spend [h.high.range])
  by_cases hs : mark
  · obtain ⟨g, hg, eg⟩ := oriented (b := b) (dark := dark) hs hr
    exact ⟨_, eg, fun _ => hg.marked, fun h => (hd h).elim⟩
  -- Plain: Euler trim compiled through the early registration.
  obtain ⟨f, hf, hk, ef⟩ := s.rapid b.potential.right
  refine ⟨r • f, ⟨(hf.const_smul r).weaken (by spend [hr]),
    hk.const_smul r, ?_⟩, fun h => (hs h).elim, fun h => (hd h).elim⟩
  intro R h y
  rw [target, Pi.smul_apply, Pi.smul_apply, dist_smul₀]
  spend [hr, h.high.range, ef h.high y]

/-! ### Curl price

The rapid accuracy of our potential suffices for comparison
through derivatives. Thus its curl even has a packet approximation
(the proxy) with good price. Now interpolate this curl *error*
between a cheap value bound and the costly hard price after naive
packet differentiation. -/

variable {f : R3 → R3}

namespace MainTerm

private lemma error (hf : b.MainTerm r mark dark f) (h : b.Request r mark dark R) :
    J p 201 (f - b.target r) (R ^ (-0.0001 : ℝ)) := by
  have hw := b.χ_jet.smul b.potential.right.jet
  have hj := (hf.cost.jet (by decide)).sub ((hw.const_smul r).order (by decide))
  exact (J.focus hj (by spend [h.bound]) (by decide) (by decide)
    (fun y => (dist_eq_norm ..).symm.trans_le (hf.close h y))).weaken
      (by spend [h.high.range])

lemma accuracy (hf : b.MainTerm r mark dark f) (h : b.Request r mark dark R) :
    JetBoundOn 200 1 1 (f - r • b.π) b.box (R ^ (-0.00001 : ℝ)) := by
  intro y hy
  have e : f - r • b.π =ᶠ[𝓝 y] f - b.target r :=
    EventuallyEq.rfl.sub ((b.euler_box hy).1.symm.const_smul r)
  exact ((((hf.error h).unit.everywhere y).order (by decide)).weaken
    (by spend [h.high.range])).congr e

include s in
lemma curl_price (hf : b.MainTerm r mark dark f) (h : b.Request r mark dark R) :
    b.Soft 350 (curl f) (p.a 920) := by
  obtain ⟨u, hu, eu⟩ := s.curl_proxy
  have hr := h.bound
  have hc := (hf.cost.plus b.cam b.jac Slot.ok_zero (by decide)).curl
  have hd := hc.sub ((hu.const_smul r).order (by decide))
  have hs : b.Soft 350 (curl f - r • u) (p.big 933)⁻¹ := by
    refine Hard.fast hd (by decide) (by decide) (by spend [hr]) fun x => ?_
    have ht : Differentiable ℝ (b.target r) :=
      (b.χ_jet.diff.smul b.potential.right.jet.diff).const_smul _
    have herr := (((hf.error h).curl (by spend [])).everywhere x).norm_le
    have hs : curl (f - b.target r) x = curl f x - curl (b.target r) x :=
      curl_op.sub (hf.cost.smooth.differentiable (by simp) x) (ht x)
    rw [hs, ← dist_eq_norm] at herr
    change ‖curl f x - r • u x‖ ≤ _
    rw [← dist_eq_norm]
    apply ((dist_triangle _ _ _).trans (add_le_add herr le_rfl)).trans
    rw [show curl (b.target r) x = _ from curl_op.const_smul r (b.χ • b.π) x,
      dist_smul₀]
    norm_num [pdCost]
    spend [hr, h.high.range, eu x]
  rw [← sub_add_cancel (curl f) (r • u)]
  exact (hs.add (hu.soft.const_smul r)).weaken (by spend [hr])

/-! ### Residual

Finish by splitting the first launch as a small seam field plus
curl of our potential and a small remainder. -/

private lemma remainder (hf : b.MainTerm r mark dark f) (h : b.Request r mark dark R) :
    b.Soft 350 (r • pullOne s.Xv s.a - f) (tiny b.W) := by
  have ha := s.calibrated.compile b.potential.left s.potential
  have hr := h.bound
  have hq : b.Soft 350 (r • (s.a ∘ s.Xv) - f) b.packetRate := by
    refine Hard.suppress ((ha.const_smul r).sub (hf.cost.order (by decide)))
      (by decide) (by decide) (by spend [hr]) fun y => ?_
    change ‖r • s.a (s.Xv y) - f y‖ ≤ _
    rw [← dist_eq_norm]
    apply ((dist_triangle_right _ _ _).trans (add_le_add le_rfl (hf.close h y))).trans
    rw [target, Pi.smul_apply, dist_smul₀]
    spend [hr, s.comparison b.potential s.potential y, h.high.range]
  rw [← sub_add_sub_cancel _ (r • (s.a ∘ s.Xv)) _, ← smul_sub]
  exact (((s.calibrated.one_sub ha.soft).const_smul r).add hq).weaken
    (by unfold tiny; spend [hr])

private lemma leftover (hr : |r| ≤ p.a 856) :
    b.Soft 350 (r • pullTwo s.Xv (s.vfirst - curl s.a)) (tiny b.W) :=
  ((seam_cost s.calibrated s.first.toTrim s.potential).const_smul r).weaken
    (by unfold tiny; spend [hr])

private lemma split (r : ℝ) (f : R3 → R3) :
    r • s.register.first = r • pullTwo s.Xv (s.vfirst - curl s.a) +
      curl (f + (r • pullOne s.Xv s.a - f)) := by
  rw [add_sub_cancel]
  funext x
  have hc := (curl_op.const_smul r (pullOne s.Xv s.a) x)
  change curl (r • pullOne s.Xv s.a) x = _ at hc
  rw [Pi.add_apply, hc, curl_pullOne
    (s.calibrated.smooth.of_le (nat_le_infty 2)).contDiffAt
    (s.potential.smooth.differentiable (by simp) _)]
  simp [Aperture.register, pullTwo, Aperture.Xv, smul_sub]

private lemma hand (hf : b.MainTerm r mark dark f) (h : b.Request r mark dark R) :
    Hand b.c b.W (r • s.register.first) f := by
  have hk : b.w.In 0 (fun _ => pullOne s.Xv s.a) :=
    (s.calibrated.compact_comp s.potential.kept).clm _
  have hg := s.first.kept.sub s.potential.kept.curl
  exact ⟨⟨hf.cost.soft, hf.kept, curl_price s hf h⟩,
    _, _, split s r f,
    ⟨leftover s h.bound, ((s.calibrated.compact_comp hg).clm _).const_smul r⟩,
    ⟨remainder s hf h, (hk.const_smul r).sub hf.kept⟩⟩

end MainTerm

/-! ## Numerical theorem -/

variable (b)

/-- Impulse split with arbitrary accuracy control: one leading impulse
for the given scaling and switch settings, then it meets **every**
licensed precision `R` for these settings. We need that order: in the
replay we test all polynomial precisions. -/
structure Offer (ρ : Register) (r : ℝ) (mark dark : Prop) (f : R3 → R3) : Prop where
  hand : Hand b.c b.W (r • ρ.first) f
  marked : mark → Marked b.c f
  zero : dark → f = 0
  accuracy {R : ℝ} : b.Request r mark dark R →
    JetBoundOn 200 1 1 (f - r • b.π) b.box (R ^ (-0.00001 : ℝ))

structure Registration (ρ : Register) : Prop where
  good : ρ.Good b.c b.W b.η b.P.L (.atTime b.P.f b.ex.C)
  offer {r : ℝ} {mark dark : Prop} : b.Request r mark dark (p.big 950) →
    ∃ f, b.Offer ρ r mark dark f

theorem registration : ∃ ρ, b.Registration ρ := by
  obtain ⟨s⟩ := b.aperture
  refine ⟨s.register, s.good, ?_⟩
  intro r mark dark h
  obtain ⟨f, hf, hg, hz⟩ := main_term s mark dark h.bound
  exact ⟨f, MainTerm.hand s hf h, hg, hz, hf.accuracy⟩

end Book

end PressureFeedback.ChamberPackets.Entry

end

end OAI.MathematicalPhysics.NavierStokes
