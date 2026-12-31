module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.RN.Audit.RoughValidation
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.RN.Audit.Certify
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPersistence.ChamberPersistenceFilm


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.RN.Audit

open Set Metric Function VX Chamber
open scoped ContDiff FastNormed FastVector FastPacket

/-! ## Depositing -/

section

variable {p : CostBounds} {s : Schedule} {c : Camera p} {f : Staff} {W : ℝ}
variable {X Z V u v j : Wind} {A B : Chamber.Load}

/-- Label and periodic velocity agree through the working wall. -/
structure LinesUp (s : Schedule) (c : Camera p) (X V v : Wind) : Prop where
  good : Good V
  periodic : ∀ t ∈ s.I, SpatiallyPeriodic ∞ s.L (v t)
  matches' : ∀ t ∈ s.I, ∀ x ∈ c.work, V t x = v t (X t x)

lemma LinesUp.add {U} (h : LinesUp s c X V v) (k : LinesUp s c X U u) :
    LinesUp s c X (V + U) (v + u) :=
  ⟨h.good.add k.good, fun t ht => (h.periodic t ht).add (k.periodic t ht), fun t ht x hx =>
    congrArg₂ (· + ·) (h.matches' t ht x hx) (k.matches' t ht x hx)⟩

lemma LinesUp.speed (h : LinesUp s c X V v) (ha : Mellow s A) :
    LinesUp s c X (speed s A • V) (A.σ • v) := by
  refine ⟨ha.σ.smul h.good, fun t ht => (h.periodic t ht).smul (A.σ t), ?_⟩
  intro t ht x hx
  change A.σ (clip s.a s.b t) • V t x = _
  rw [clip_eq ht, h.matches' t ht x hx]
  rfl

/-- Decomposable relation between label current and periodic forcing. -/
structure Tagged (s : Schedule) (c : Camera p) (X j q : Wind) : Prop extends Label c j where
  curl : EqOn (rot (post s X j)) q s.I

def labelCurrent (s : Schedule) (X : Wind) (A : Chamber.Load) (V u : Wind) : Wind :=
  drive X V u - diffuse s X A u

variable [p.Ready] {I : Set ℝ} {η θ φ : Wind} {l : Loadout}

namespace Scene
variable (g : Scene s c f W X)
include g

lemma wrap_per (h : Role c u) (t) : SpatiallyPeriodic ∞ s.L (wrap s X u t) :=
  ChamberPersistence.per_room g.model (g.carryTwo_local h.compact t)
    ((g.mx.good_carry h.good).smooth _)

section
variable [KernelTheory]

lemma line_vortex (hu : Role c u) :
    LinesUp s c X (vortexX X u) (selfField s.L (wrap s X u)) := by
  refine ⟨(hu.light.drift g.mx).good, fun t _ => (g.wrap_per hu t).biotSavart g.model.pos, ?_⟩
  intro t _ x hx
  exact (ChamberPersistence.bs_room g.model (g.carryTwo_local hu.compact t)
    ((mem_closedBall_zero_iff.mp (g.inside t (mem_image_of_mem _ hx))).trans
      (by linarith [g.model.pos]))).symm

lemma line₀ (h : Role c η) (ha : Clean s A) :
    LinesUp s c X (velocity s X η A) (Chamber.vel s.L A (wrap s X η)) := by
  have hm := g.model.mellow ha
  refine LinesUp.add (v := A.H) ?_ ((g.line_vortex h).speed hm)
  exact ⟨hm.H.comp g.mx.good, ha.reg.ambient.slice, fun t ht _ _ =>
    congrFun (congrArg A.H (clip_eq ht)) _⟩

lemma line₁ (h : Role c η) (k : Role c θ) (ha : Clean s A) (hb : Clean s B) :
    LinesUp s c X (velocity₁ s X η A B θ) (Chamber.vel₁ s.L A (wrap s X η) B (wrap s X θ)) :=
  (g.line₀ h hb).add ((g.line_vortex k).speed (g.model.mellow ha))

lemma line₂ (h : Role c η) (k : Role c θ) (n : Role c φ) (el : Eligible s c f W l) :
    LinesUp s c X (velocity₂ s X η l θ φ)
      (Chamber.vel₂ s.L l.A (wrap s X η) l.A₁ (wrap s X θ) l.A₂ (wrap s X φ)) :=
  (g.line₁ h n el.climate.toClean el.second.toClean).add
    ((g.line_vortex k).speed (g.model.mellow el.first.toClean))

end

variable {t : ℝ}

lemma post_drive (hu : c.wall.In 1 u) (hv : LinesUp s c X V v) (ht : t ∈ s.I) :
    post s X (drive X V u) t = (v ⋏₃ wrap s X u) t := by
  funext y
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox g.model.pos y
  rw [post, wedge, wrap, ← periodize_perShift _ _ y k,
    ← (hv.periodic _ ht).per.perShift y k, ← periodize_perShift _ _ y k,
    (g.carryOne_local (hu.drive _ _) t).here g.model.pos hk,
    (g.carryTwo_local hu t).here g.model.pos hk,
    carryOne, g.mx.drive_eq, g.mx.placed_pullOne]
  change cross (V t _) (carryTwo X u t _) = _
  generalize y + perShift s.L k = z
  by_cases hz : z ∈ X t '' c.work
  · obtain ⟨x, hx, rfl⟩ := hz
    rw [g.mx.inv_apply, hv.matches' t ht x hx]
  · have e : carryTwo X u t z = 0 := by by_contra h; exact hz (g.carryTwo_work hu t h)
    simp [e]

lemma post_diffuse (hu : Role c u) (A) (ht : t ∈ s.I) :
    post s X (diffuse s X A u) t = A.ν t • curl (wrap s X u t) := by
  have e : carryOne X (diffuse s X A u) t = A.ν t • carryOne X (tension X (density X) u) t := by
    funext; simp [carryOne, placed, diffuse, visc, clip_eq ht]
  rw [post, wrap, e, carryOne, g.mx.tension_eq hu.good,
    g.mx.placed_pullOne, periodize_smul, curl_periodize g.model.pos g.half
      (g.carryTwo_local hu.compact t)]
  rfl

lemma tag {j : Wind} (h : Evolves c I u j) (ha : Clean s A) (hv : LinesUp s c X V v) :
    Tagged s c X (labelCurrent s X A V u) (rhs A v (wrap s X u)) := by
  have h₁ := h.compact.drive X V
  have h₂ := h.compact.diffuse s X A
  refine ⟨⟨(g.mx.good_drive hv.good h.good).sub (g.mx.good_diffuse h.good (g.model.mellow ha)),
    h₁.sub h₂⟩, fun t ht => ?_⟩
  rw [rot, labelCurrent, g.post_sub h₁ h₂, Pi.sub_apply, g.post_drive h.compact hv ht,
    g.post_diffuse h.toRole A ht]
  exact RHS.curl_flux ((hv.periodic _ ht).smooth.differentiable (by decide))
    ((g.wrap_per h.toRole t).smooth.of_le (by decide))
    (g.wrap_closed h.compact h.good h.closed t) (A.ν t)

lemma post_sum (hu : Label c u) (hv : Label c v) :
    rot (post s X (u + v)) = rot (post s X u) + rot (post s X v) := by
  rw [g.post_add hu.compact hv.compact]
  exact (g.good_post hu.compact hu.good).rot_add (g.good_post hv.compact hv.good)

lemma tag_sum {q r} (hu : Tagged s c X u q) (hv : Tagged s c X v r) :
    Tagged s c X (u + v) (q + r) :=
  ⟨hu.toLabel.add hv.toLabel, by
    rw [g.post_sum hu.toLabel hv.toLabel]
    exact fun _ ht => congrArg₂ (· + ·) (hu.curl ht) (hv.curl ht)⟩

/-- Depositing a preview component.
Evolution current plus label velocity term = tagged plus error.
The tagged current deposits to the target RHS; optional mist
accounts for frozen density. Add two further mist sources:
trajectory derivative minus velocity, and evolution solver error. -/
lemma deposit {k z q : Wind}
    (ht : Track s c X Z V)
    (hi : I ⊆ s.I) (ho : I.OrdConnected) (hic : IsCompact I)
    (hu : Evolves c I u j) (hk : Tagged s c X k q) (hz : Mist s c z)
    (e : drive X V u + j = k + z) :
    Delivered p s.L I (wrap s X u) q := by
  obtain ⟨a, ha, hac, haj, hd⟩ := hu.solves
  let d := drive X (Z - V) u
  have hm : Mist s c d := g.drive_mist ht hu.toRole
  let b := z + d + a
  have hb : Label c b := (hz.toLabel.add hm.toLabel).add ⟨ha, hac⟩
  have ej : drive X Z u + (j + a) = k + b := by
    unfold b d
    rw [drive_sub, ← add_assoc k, ← add_assoc k, ← e]
    abel
  have hj : Good (j + a) := by
    rw [← add_sub_cancel_left (drive X Z u) (j + a), ej]
    exact (hk.good.add hb.good).sub (g.mx.good_drive ht.good hu.good)
  have dt := ht.dt.mono hi
  have hc := g.wrap_cx hu.compact (g.mx.good.cxOn fun x => (dt x).cont)
    (hu.good.cxOn fun x => (hd x).cont)
  refine ⟨hc, fun t _ => g.wrap_closed hu.compact hu.good hu.closed t,
    ⟨g.model.pos, hc.cxRPer g.model.pos hic, fun t _ =>
      ((g.wrap_jet hu.compact ((hu.cost t).order (by decide))).order (by decide)).weaken
        (by unfold budget; spend [])⟩, ?_⟩
  have he : Cost s.L I 97 (post s X b) (p.x 1.1206)⁻¹ := by
    refine ⟨g.model.pos, g.post_cxR hb.compact hb.good, fun t hj => ?_⟩
    exact ((g.post_jet hb.compact
      (((hz.jet _ (hi hj)).add (hm.jet _ (hi hj))).add ((haj t).order (by decide)))).order
        (by decide)).weaken (by unfold error; spend [])
  refine ⟨_, he.rot.weaken (by spend []), ?_⟩
  have dt' := g.mx.dt_carry_current ht.good dt ho hu.good hu.closed hj hd
  rw [ej] at dt'
  have bp : HasDtR (wrap s X u) (rot (post s X (k + b))) I :=
    HasDtR.periodize_current dt' g.model.pos g.half
      (fun t _ => g.carryTwo_local hu.compact t)
      (fun t _ => g.carryOne_local (hk.compact.add hb.compact) t)
  rw [g.post_sum hk.toLabel hb] at bp
  exact bp.congr (eqOn_refl ..) (fun _ hj => congrArg₂ (· + ·) (hk.curl (hi hj)).symm rfl)

variable [KernelTheory]

lemma track (hb : Base s c f W A X η) (ha : Clean s A) :
    ∃ Z, Track s c X Z (velocity s X η A) := by
  obtain ⟨Z, hZ, hd, hj⟩ := hb.trajectories
  exact ⟨Z, hZ, hd, hj, g.mx.drift_vel hb.evolves.toRole.light (g.model.mellow ha)⟩

lemma base (hb : Base s c f W A X η) (ha : Clean s A)
    (hv : ∀ t ∈ s.I, |A.ν t| ≤ 16 * p.S) :
    Lead p s.L s.I A (wrap s X η) := by
  obtain ⟨Z, h⟩ := g.track hb ha
  have hu := hb.evolves.toRole
  refine ⟨g.deposit h (Subset.refl _) ordConnected_Icc isCompact_Icc hb.evolves
    (g.tag hb.evolves ha (g.line₀ hu ha)) (g.frozen_mist h hu (g.model.mellow ha) hv)
    (by unfold labelCurrent; abel), ?_⟩
  intro t _ x
  exact (norm_le_norm_sub_add _ (s.w t x)).trans
    ((add_le_add (g.near hu.compact (hb.close t) x) (ChamberPersistence.omega_norm g.model t x)).trans
      (by spend [g.voucher.low]))

lemma first (hb : Base s c f W A X η) (ha : Clean s A) (hc : Clean s B)
    (hi : I ⊆ s.I) (ho : I.OrdConnected) (hic : IsCompact I)
    (hk : First s c I X η A B θ) :
    Delivered p s.L I (wrap s X θ) (rhs₁ s.L A (wrap s X η) B (wrap s X θ)) := by
  obtain ⟨Z, h⟩ := g.track hb ha
  have hu := hb.evolves.toRole
  have hv := (show Evolves c I θ _ from hk).toRole
  exact g.deposit h hi ho hic hk
    (g.tag_sum (g.tag hk ha (g.line₀ hu ha))
      (g.tag hb.evolves hc (g.line₁ hu hv ha hc))) Mist.zero
    (by unfold flux₁ labelCurrent; abel)

lemma second (el : Eligible s c f W l) (hp : Preview s c f W l X η θ φ) :
    Delivered p s.L s.I (wrap s X φ)
      (rhs₂ s.L l.A (wrap s X η) l.A₁ (wrap s X θ) l.A₂ (wrap s X φ)) := by
  have ha := el.climate.toClean
  have hb := el.first.toClean
  obtain ⟨Z, h⟩ := g.track hp.base ha
  have hu := hp.base.evolves.toRole
  have hv := (show Evolves c _ θ _ from hp.first).toRole
  exact g.deposit h (Subset.refl _) ordConnected_Icc isCompact_Icc hp.second
    (g.tag_sum (g.tag hp.second ha (g.line₀ hu ha))
      (g.tag_sum (g.tag hp.first hb (g.line₁ hu hv ha hb))
        (g.tag hp.base.evolves el.second.toClean (g.line₂ hu hv hp.second.toRole el)))) Mist.zero
    (by unfold flux₂ labelCurrent; abel)

end Scene
end

variable {p : CostBounds} {s : Schedule} {c : Camera p} {f : Staff} {W : ℝ}
variable [p.Ready] {l : Loadout} {X u η θ φ : Wind}

/-! ## Launch and certification -/

lemma launch_scaled {Y ζ a : R3 → R3} (h : Start.One s.L c Y ζ a)
    (hx : Moves X) (he : X s.a = Y)
    {r : ℝ} (hr : |r| ≤ p.a 856) (hz : u s.a = r • ζ) :
    Launch p s.L (r • a) (wrap s X u s.a) := by
  refine ⟨h.smooth.smul r, by rw [coordDivergence_op.const_smul_pi, h.div, smul_zero], ?_⟩
  obtain ⟨w, _, rfl, hj⟩ := h.registration
  subst Y
  have e : carry (X s.a) (u s.a) = r • w := by
    conv_rhs => rw [← hx.carry_pullTwo s.a w]
    funext; simp [hz, carry, pullTwo]
  rw [wrap, carryTwo, e, periodize_smul, ← smul_sub]
  exact ((hj.order (by decide)).const_smul r).weaken (by spend [hr])

lemma launch {Y ζ a : R3 → R3} (h : Start.One s.L c Y ζ a)
    (hx : Moves X) (he : X s.a = Y) (hz : u s.a = ζ) :
    Launch p s.L a (wrap s X u s.a) := by
  rw [← one_smul ℝ a]
  exact launch_scaled h hx he (by spend []) (by rw [one_smul, hz])

/-- A preview certified at all three orders on the common trajectories. -/
structure Play (s : Schedule) (c : Camera p) (f : Staff) (W : ℝ) (l : Loadout)
    (X η θ φ : Wind) (n : Movie) : Prop where
  model : Model s c f
  eligible : Eligible s c f W l
  preview : Preview s c f W l X η θ φ
  cert : Certificate p s.L s.I l.A l.A₁ l.A₂
    (wrap s X η) (wrap s X θ) (wrap s X φ) n.w n.w₁ n.w₂

variable {R : Entry.Register} {D : Start}

lemma flight (hL : 0 < s.L) {A : Chamber.Load} (ha : Rider s c f A) : Flight p s.L s.I A :=
  (rider hL ha).weaken (by spend [])

theorem play [KernelTheory] [Chamber.SpeedTheory] [Chamber.SpeedJetTheory]
    [Chamber.PreserveCore] [Chamber.VarPairTheory] [Fund p]
    (m : Model s c f) (el : Eligible s c f W l)
    (hp : Preview s c f W l X η θ φ)
    (hs : Start.OK s.L c R D) (ho : Opens s R X η θ φ) :
    ∃ n, Play s c f W l X η θ φ n ∧ Start.Of s D n := by
  have g : Scene s c f W X := ⟨m, el.voucher, hp.base.fixtures⟩
  have cfg := config m el.voucher el.climate
  obtain ⟨w, z, y, h, hw, hz, hy⟩ := certify cfg (flight m.pos el.first) (flight m.pos el.second)
    (g.base hp.base el.climate.toClean cfg.reg.visc.le)
    (g.first hp.base el.climate.toClean el.first.toClean
      (Subset.refl _) ordConnected_Icc isCompact_Icc hp.first)
    (g.second el hp)
    (launch hs.base g.mx ho.pos ho.base)
    (launch hs.first g.mx ho.pos ho.first)
    (launch_scaled hs.second g.mx ho.pos (by spend []) ho.second)
  exact ⟨⟨w, z, y⟩, ⟨m, el, hp, h⟩, hw, hz, hy⟩

variable {z : Wind} {t : ℝ}

/-- The part of the comparison paying for stock and tails. -/
structure Follows (s : Schedule) (c : Camera p) (X z u : Wind) : Prop where
  closed : Closed s.I z
  role : Role c u
  gap : Cost s.L s.I 20 (z - wrap s X u) (p.x 1.11)⁻¹

lemma Follows.jet (h : Follows s c X z u) (g : Scene s c f W X) (ht : t ∈ s.I) :
    JetBoundOn 20 1 1 (z t) univ (p.big 928.8) := by
  rw [← sub_add_cancel (z t) (wrap s X u t)]
  exact ((h.gap.jet t ht).add ((g.wrap_jet h.role.compact
    ((h.role.cost t).order (by decide))).order (by decide))).weaken
    (by unfold budget; spend [])

lemma Follows.stock (h : Follows s c X z u) (g : Scene s c f W X) : Stock p s z :=
  ⟨h.closed, fun _ ht => ((h.jet g ht).sup_le univ_nonempty).trans (by spend [])⟩

lemma Follows.tail (h : Follows s c X z u) (g : Scene s c f W X) (ht : t ∈ s.I)
    {x} (hx : x ∈ LayerGeneration.cube 0 s.L) (hr : x ∉ workspace c f t) :
    ‖z t x‖ ≤ (p.x 1.11)⁻¹ := by
  have e : wrap s X u t x = 0 := by
    rw [wrap, periodize_of_coord g.model.pos (g.carryTwo_local h.role.compact t)]
    · by_contra hn
      exact hr (g.workspace_image t (g.carryTwo_work h.role.compact t hn))
    · intro i
      have : |x i| ≤ s.L / 2 := by simpa [abs_le] using hx i
      linarith [g.model.pos]
  simpa [e] using h.gap.le _ ht x

namespace Play
variable {n : Movie} (P : Play s c f W l X η θ φ n)
include P

omit [p.Ready] in
lemma scene : Scene s c f W X := ⟨P.model, P.eligible.voucher, P.preview.base.fixtures⟩

lemma cfg : Config p s.L s.a s.b l.A :=
  config P.model P.eligible.voucher P.eligible.climate

lemma base : Follows s c X n.w η :=
  ⟨P.cert.pass.steady.closed, P.preview.base.evolves.toRole,
    (P.cert.pass.close.order (by decide)).weaken (by spend [])⟩

lemma first : Follows s c X n.w₁ θ :=
  ⟨P.cert.closed₁, (show Evolves c _ _ _ from P.preview.first).toRole,
    (P.cert.close₁.order (by decide)).weaken (by spend [])⟩

lemma second : Follows s c X n.w₂ φ :=
  ⟨P.cert.closed₂, P.preview.second.toRole,
    (P.cert.close₂.order (by decide)).weaken (by spend [])⟩

lemma tails : Tails s c f n := fun _ ht _ hx hr =>
  ⟨P.base.tail P.scene ht hx hr, P.first.tail P.scene ht hx hr, P.second.tail P.scene ht hx hr⟩

lemma close (ht : t ∈ s.I) (x) : ‖n.w t x - s.w t x‖ ≤ (W ^ 130)⁻¹ :=
  (norm_sub_le_norm_sub_add_norm_sub _ (wrap s X η t x) _).trans
    ((add_le_add (P.base.gap.le _ ht x)
      (P.scene.near P.base.role.compact (P.preview.base.close t) x)).trans
        (by spend [P.eligible.voucher.low, P.eligible.voucher.high]))

lemma velocity [KernelTheory] [Fund p] (ht : t ∈ s.I) :
    bcNorm 1 (biotSavart s.L (n.w t) - biotSavart s.L (s.w t)) ≤ W⁻¹ := by
  have hw := P.cert.exact.cx.slice t ht
  have hz := ChamberPersistence.omega_per P.model t
  have hv := P.eligible.voucher
  rw [← biotSavart_sub hw.continuous hz.continuous (.inl P.model.pos)]
  have hj := low_log P.model.period
    ((((P.base.jet P.scene ht).order (by decide)).sub
      ((ChamberPersistence.omega_jet P.model t).order
        (by decide))).weaken (by spend [hv.low, hv.high]))
    (P.close ht)
  exact (hj.sup_le univ_nonempty).trans (by spend [hv.low])

end Play

/-! ## Restart -/

/-- Recover a label field from the periodization on the transported wall. -/
lemma Scene.unwrap (g : Scene s c f W X) (hu : c.wall.In 1 u)
    {M} (h : ∀ x, ‖wrap s X u t x‖ ≤ M) (x) :
    ‖u t x‖ ≤ p.a 881 * M := by
  have hm := (norm_nonneg _).trans (h 0)
  by_cases hx : x ∈ c.work
  · have hv := h (X t x)
    rw [wrap, periodize_of_coord g.model.pos (g.carryTwo_local hu t)] at hv
    · conv_lhs => rw [← g.mx.pullTwo_carry t (u t), pullTwo, jacobian_eq_fderiv, ofRealMat_real]
      exact (adjug (dx X t x)).le_of_opNorm_le_of_le
        ((norm_adjug₃_le _).trans (by spend [g.dx_norm t hx])) hv
    · exact fun i => (PiLp.norm_apply_le _ i).trans_lt ((mem_closedBall_zero_iff.mp
        (g.inside t (mem_image_of_mem _ hx))).trans_lt (by linarith [g.model.pos]))
  · rw [show u t x = 0 by by_contra h; exact hx (g.support hu t h), norm_zero]
    spend [hm]

lemma clean_zero : Clean s 0 :=
  ⟨⟨.const 0, .const 0, .zero⟩, fun _ _ => coordDivergence_op.zero⟩

namespace Play

variable {n : Movie} (P : Play s c f W l X η θ φ n)
include P

private lemma pre_restart {d τ} (hd : d ∈ s.I)
    (hτ : (p.x 0.0000001)⁻¹ ≤ τ) (hτ' : τ ≤ (p.big 928.7)⁻¹)
    (h : ∀ x, ‖n.w₁ d x‖ ≤ τ) (x) : ‖θ d x‖ ≤ τ ^ (0.5 : ℝ) := by
  have hw y : ‖wrap s X θ d y‖ ≤ 2 * τ := by
    apply (norm_le_norm_sub_add _ (n.w₁ d y)).trans
    rw [norm_sub_rev]
    exact (add_le_add (P.first.gap.le _ hd y) (h y)).trans (by spend [hτ])
  exact (P.scene.unwrap P.first.role.compact hw x).trans (by spend [hτ, hτ'])

variable [KernelTheory] [Chamber.VarPairTheory] [Fund p]

/-- Return to labels; preview recovers; validate again on the shorter interval. -/
lemma restarts : Restarts p s l.A₁ n.w₁ := by
  intro d hd cut τ hτ h t ht
  have sub : Icc d s.b ⊆ s.I := Icc_subset_Icc_left hd.1
  rcases le_total (p.big 928.7)⁻¹ τ with hτ' | hτ'
  · exact (((P.first.jet P.scene (sub ht)).order (by decide)).sup_le univ_nonempty).trans
      (by spend [hτ'])
  obtain ⟨v, hv, e, b⟩ := P.preview.recovers d hd τ ⟨hτ, hτ'⟩ (P.pre_restart hd hτ hτ' h)
  have hdv := P.scene.first P.preview.base P.eligible.climate.toClean clean_zero
    sub ordConnected_Icc isCompact_Icc hv
  have hi : JetBoundOn 32 1 1 (n.w₁ d - wrap s X v d) univ (p.x 1.119)⁻¹ := by
    rw [wrap, carryTwo, e]
    exact (P.cert.close₁.jet _ hd).order (by decide)
  have he := cut_tangent (P.cfg.mono hd.1 hd.2 le_rfl) (P.cert.pass.mono sub)
    ((flight P.model.pos P.eligible.first).mono sub) cut hdv
    (P.cert.exact.toLinearized.mono sub) hi
  have hj := P.scene.wrap_jet (show Evolves c _ _ _ from hv).compact
    ((b t).order (by decide))
  rw [← sub_add_cancel (n.w₁ t) (wrap s X v t)]
  exact ((((he.jet t ht).order (by decide)).add
    (hj.order (by decide))).sup_le univ_nonempty).trans (by unfold budget; spend [hτ, hτ'])

lemma revealed : Revealed p s W l n where
  quadratic := P.cert.exact
  stock := P.base.stock P.scene
  first := P.first.stock P.scene
  second := P.second.stock P.scene
  sup := P.cert.pass.steady.low
  close _ ht x := (P.close ht x).trans (by spend [P.eligible.voucher.low])
  velocity _ ht := P.velocity ht
  restart := P.restarts

end Play

/-! ## Compact momentum comparison -/

/-- Physical adjustment aligning carried fields, conserving label. -/
def nudge (X : Wind) (f : Staff) : Wind := fun t => X t ∘ invFun (f.Y₀ t)

namespace Scene
variable (g : Scene s c f W X)
include g

lemma nudge_gap (t y) : ‖nudge X f t y - y‖ ≤ voucherError W := by
  obtain ⟨x, rfl⟩ := (g.model.moves.bijective t).2 y
  rw [nudge, comp_apply, g.model.moves.inv_apply]
  exact (g.close ..).trans (by unfold discount voucherError; spend [g.voucher.low])

lemma nudge_deriv (t y) : ‖fderiv ℝ (nudge X f t) y - 1‖ ≤ voucherError W := by
  obtain ⟨x, rfl⟩ := (g.model.moves.bijective t).2 y
  rw [nudge, fderiv_comp _ (g.mx.good.diff ..) (g.model.moves.good_inv.diff ..),
    g.model.moves.fderiv_inv_apply, g.model.moves.inv_apply]
  change ‖dx X t x * (dx f.Y₀ t x).inverse - 1‖ ≤ _
  have : (dx f.Y₀ t x).det ≠ 0 := (g.model.moves.det_pos ..).ne'
  rw [← mat_mul_inverse this, ← sub_mul]
  by_cases hx : x ∈ c.work
  · apply (norm_mul_le ..).trans
    have := g.dx_close t x
    unfold discount at this
    unfold voucherError; spend [g.voucher.low, g.inv_y t hx, this]
  · have hd := (g.fixtures.here.dx.weaken g.model.rad (by norm_num : (1.72 : ℝ) ≤ 1.8)).support t
    rw [g.mx.good.dx_sub g.model.moves.good] at hd
    rw [show dx X t x - dx f.Y₀ t x = 0 by by_contra h; exact hx (hd h), zero_mul, norm_zero]
    unfold voucherError; spend [g.voucher.low]

lemma file {Ω m : Wind} (hθ : Role c θ) (h : Expresses c W θ m)
    (hc : ∀ t ∈ s.I, ∀ x, ‖Ω t x - wrap s X θ t x‖ ≤ (p.x 1.119)⁻¹) :
    ∃ report, Filed p s W Ω report ∧ Tags s f W m report := by
  obtain ⟨hm, hb, hp, a, q, hu, e, ha, hq⟩ := h
  let u := m + q
  have hd : ∀ t x, ‖u t x - m t x‖ ≤ discount W :=
    fun t x => by simpa [u] using hq t x
  refine ⟨⟨carryOne X u, nudge X f⟩, ?_, fun t _ y => ?_⟩
  swap
  · obtain ⟨x, rfl⟩ := (g.model.moves.bijective t).2 y
    change ‖carryOne X u t (nudge X f t (f.Y₀ t x)) - _‖ ≤ _
    rw [nudge, comp_apply, g.model.moves.inv_apply]
    exact (g.carry_near hu.compact (g.support hm.compact t) x (hd _ _) (hb _ _)).2.trans
      (by unfold voucherError; spend [g.voucher.low])
  refine
    { smooth := fun t _ => (good_carryOne g.mx hu.good).smooth t
      support := fun t _ x hx => by
        by_contra h
        exact hx.not_ge ((mem_closedBall_zero_iff.mp
          (g.carryOne_local hu.compact t h)).trans (by linarith [g.model.pos]))
      price := fun t _ x =>
        (g.mx.carry_norm (g.support hu.compact t) (fun _ => g.inv_norm t)
          (by spend []) (fun y =>
            (norm_le_norm_sub_add _ _).trans (add_le_add (hd t y) (hb t y))) x).2.trans
          (by unfold discount; spend [g.voucher.low])
      peak := fun t ht x =>
        (norm_le_norm_sub_add ..).trans ((add_le_add (hc t ht x)
          (g.wrap_norm hθ.compact (hp t) x)).trans (by spend []))
      error := ?_
      map := fun t _ => (g.mx.good.smooth t).comp (g.model.moves.good_inv.smooth t)
      bij := fun t _ => (g.mx.bijective t).comp (g.model.moves.inv.bijective t)
      nudge := fun t _ => g.nudge_gap t
      deriv := fun t _ => g.nudge_deriv t }
  intro t ht x
  have hak : c.wall.In 1 a := by
    rw [← add_sub_cancel_right a (rot (m + q)), ← e]
    exact hθ.compact.sub hu.compact.rot
  rw [show curl (carryOne X u t) = carryTwo X (rot u) t from g.mx.curl_placed t (hu.good.diff t)]
  change ‖Ω t x - wrap s X (rot u) t x‖ ≤ _
  apply (norm_sub_le_norm_sub_add_norm_sub _ (wrap s X θ t x) _).trans
  have eq : wrap s X θ = wrap s X a + wrap s X (rot u) :=
    e ▸ g.wrap_add hak hu.compact.rot
  apply le_trans (add_le_add (hc t ht x) (show _ ≤ p.a 881 * discount W by
    rw [eq, Pi.add_apply, Pi.add_apply, add_sub_cancel_right]
    exact g.wrap_norm hak (ha t) x))
  unfold discount voucherError; spend [g.voucher.low, g.voucher.high]

end Scene

variable [KernelTheory] [Chamber.VarPairTheory] [Fund p]

/-- Sharp readout: compare even a new scaled tangent preview. -/
lemma Play.unit {n : Movie} (P : Play s c f W l X η θ φ n) (hs : Start.OK s.L c R D)
    (ho : Opens s R X η θ φ) (hi : Start.Of s D n)
    {r : ℝ} (hr : |r| ≤ p.a 856)
    {θ' m} (hf : First s c s.I X η l.A (r • l.A₁) θ') (he : θ' s.a = r • R.first)
    (hx : Expresses c W θ' m) :
    ∃ report, Filed p s W (r • n.w₁) report ∧ Tags s f W m report := by
  have hb : Flight p s.L s.I (r • l.A₁) :=
    ((rider P.model.pos P.eligible.first).const_smul r).weaken (by spend [hr])
  have hb' : Clean s (r • l.A₁) := by
    refine ⟨hb.reg, fun t ht => ?_⟩
    change coordDivergence (r • l.A₁.H t) = _
    rw [coordDivergence_op.const_smul_pi, P.eligible.first.div t ht, smul_zero]
  have hj := launch_scaled hs.first P.scene.mx ho.pos hr he
  rw [← hi.first] at hj
  have hc := tangent₁ P.cfg P.cert.pass hb
    (P.scene.first P.preview.base P.eligible.climate.toClean hb' (Subset.refl _)
      ordConnected_Icc isCompact_Icc hf)
    (Chamber.linearized_smul P.cert.exact.toLinearized r)
    (hj.close.order (by decide))
  exact P.scene.file (show Evolves c _ _ _ from hf).toRole hx (fun t ht x => hc.le t ht x)

end PressureFeedback.ChamberPackets.RN.Audit

end

end OAI.MathematicalPhysics.NavierStokes
