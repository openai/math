module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.HostAdapter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Supplement
public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Future.API
public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.LegFuture
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Host.Adapter
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Hulls
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceMap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart

/-!
# Reference deck for the future stability argument

Use the low-order Adapter on a wrapped configuration from the capped leg.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Future

set_option autoImplicit false

noncomputable section

open SmoothBranching

open SmoothBranching.Attach SmoothBranching.Attach.Host Set Filter Topology

variable {L : Reference} {f : V 4 → ℝ} {d : Data}

theorem wrapped (c : L.Future 3900 d f) {c₀ K₀ h₀}
    (cap : Quiet.Future (3000 : ℕ) L.m L.R d Reference.α 0 c₀ K₀ h₀)
    (align : Quiet.Aligned L.m L.R c₀) :
    Wrapped 3000 L.m L.R sectionRadius d (.refl _) Reference.α where
  mark := ⟨rfl, contDiff_id, contDiff_id, 0, fun _ _ => rfl⟩
  identity _ _ := .of_forall fun _ => rfl
  large := ((by norm_num : (1 : ℝ) < 2).trans c.size)
  pos := c.mass
  radius θ _ := Ioo_subset_Icc_self (sectionRadius_bounds θ)
  sign z := by
    have hz := rad_nonneg z
    change Sign (Reference.α z) _
    rw [lip, sectionRadius, show (1 : ℝ) / (64 * (5 / 32)) = 1 / 10 by norm_num]
    have hp : 0 < rad z + 1 / 10 := by positivity
    rw [Reference.α, sq_sub_sq, Sign, mul_pos_iff_of_pos_left hp]
    refine ⟨.rfl, ?_⟩
    simpa only [mul_zero] using (mul_lt_mul_iff_right₀ hp (b := rad z - 1 / 10) (c := 0))
  trans z hz := by
    have he : rad z ^ 2 = (1 / 10) ^ 2 := sub_eq_zero.mp hz
    change 0 < fderiv ℝ (fun y => rad y ^ 2 - (1 / 10) ^ 2) z z
    rw [fderiv_sub_const, fderiv_sq_rad, ← rad_sq, he]
    positivity
  smooth := contDiff_sq_rad.sub contDiff_const
  sep := by
    refine ⟨1 - (1 / 10) ^ 2, by norm_num, fun z hz => sub_le_sub_right ?_ _⟩
    exact one_le_pow₀ (((by norm_num : (1 : ℝ) < 2).trans c.size).le.trans hz)
  cap := ⟨_, _, _, cap, align⟩
  tail := c.static

/-! ## Identify the strip through label 0 -/

/-- Widened quiet leg, with optics. -/
structure Link (L : Reference) (d : Data) (f : V 4 → ℝ) (P : V 4 ≃ₜ V 4)
    (v : Kite) (s : Optics.Chart) : Prop where
  leg : L.Future 3900 d f
  cut : L.Cut 3899 Reference.exterior d P
  mass : v.m = L.m
  radius : v.R = L.R
  empty : v.L = Layer.empty
  mem (q) : q ∈ L.piece P ↔ q ∈ v.K ∧ v.a / 2 ≤ v.h q
  agrees {q} : q ∈ L.piece P →
    v.c.g q = (L.cap P).g q ∧ v.c.Ω q = (L.cap P).Ω q ∧
    (f (P.symm q) = 0 ↔ v.h q = v.a / 2)
  ok : v.Ok 1650
  optics : s.Ok v 1620

namespace Link

variable {P : V 4 ≃ₜ V 4} {v : Kite} {s : Optics.Chart} {q p : V 4}
  (h : Link L d f P v s)
include h

lemma half_pos : 0 < v.a / 2 := _root_.half_pos h.ok.width.1

lemma mem_wedge (ht : q 0 ≤ 0) (hr : L.R ≤ rad (sp q)) :
    q ∈ wedge v.m v.R ↔ P.symm q ∈ L.K := by
  rw [h.mass, h.radius, wedge, mem_ofPred, and_iff_right hr, and_iff_right ht, h.cut.fixed ht,
    h.leg.outer (h.leg.half hr), Reference.b, ite_eq_left hr,
    Reference.bent, Static.bend_zero, sub_nonneg]

lemma seats (hq : P.symm q ∈ L.K) :
    q ∈ v.W ∧
    (v.c.g q = (L.cap P).g q ∧ v.c.Ω q = (L.cap P).Ω q) ∧
    (q ∈ s.collar v →
      Far.t (s.Δ q) ≤ 0 ∧ (f (P.symm q) = 0 ↔ Far.t (s.Δ q) = 0)) := by
  rcases le_or_gt 0 (q 0) with ht | ht
  · have hp : q ∈ L.piece P := ⟨ht, hq⟩
    obtain ⟨hk, lo⟩ := (h.mem q).mp hp
    obtain ⟨g, o, side⟩ := h.agrees hp
    refine ⟨.inl (.inl hk), ⟨g, o⟩, fun hc => ?_⟩
    rw [side]
    rcases le_or_gt (v.h q) v.a with a | a
    · rw [(h.optics.label hc hk a).self_of_nhds, sub_eq_zero, eq_comm]
      exact ⟨sub_nonpos.mpr lo, Iff.rfl⟩
    · have t := (h.optics.low hc hk a).self_of_nhds.trans (neg_neg_of_pos h.half_pos)
      exact ⟨t.le, iff_of_false ((half_lt_self h.ok.width.1).trans a).ne' t.ne⟩
  · have hl : q ∈ L.K := h.cut.fixed ht.le ▸ hq
    have hr := h.leg.lower hl ht
    have hw := (h.mem_wedge ht.le hr).mpr hq
    obtain ⟨g, o⟩ := (h.ok.shelf.edge hw).self_of_nhds
    rw [h.mass, h.radius] at g o
    obtain ⟨ge, oe⟩ := h.cut.seam hl ht.le hr
    refine ⟨.inr hw, ⟨g.trans ge.eq_of_nhds.symm, o.trans oe.eq_of_nhds.symm⟩, fun hc => ?_⟩
    have t := (h.optics.static hc hw).self_of_nhds.2.trans (neg_neg_of_pos h.half_pos)
    exact ⟨t.le, iff_of_false (h.leg.far_off hq (by rwa [h.cut.fixed ht.le])).ne' t.ne⟩

lemma seats_inv (hq : q ∈ s.collar v) (ht : Far.t (s.Δ q) ≤ 0) :
    P.symm q ∈ L.K := by
  rcases hq.1 with (hk | hu) | hw
  · have hlo : v.a / 2 ≤ v.h q := le_of_not_gt fun hi =>
      (sub_pos.mpr hi).not_ge ((h.optics.label hq hk
        (hi.trans (half_lt_self h.ok.width.1)).le).self_of_nhds.symm.trans_le ht)
    exact ((h.mem q).mpr ⟨hk, hlo⟩).2
  · rw [h.empty, Layer.empty_U] at hu
    exact hu.elim
  · exact (h.mem_wedge hw.2.1 (h.radius ▸ hw.1)).mp hw

lemma referenceStrip :
    ReferenceStrip L f s.href s.G₀ (v.a / 2) := by
  refine ⟨h.optics.small, h.half_pos, Adapter.ref_down h.optics.ref_far (by decide),
    h.mass ▸ h.optics.tail, ?_⟩
  let U := {p | p ∈ L.K ∧ P p ∈ s.collar v}
  have w {p} (hp : p ∈ L.K) :
      P p ∈ v.W ∧
      (v.c.g (P p) = (L.cap P).g (P p) ∧ v.c.Ω (P p) = L.c.Ω p) ∧
      (P p ∈ s.collar v → Far.t (s.Δ (P p)) ≤ 0 ∧
        (f p = 0 ↔ Far.t (s.Δ (P p)) = 0)) := by
    simpa [Reference.cap] using h.seats (q := P p) (by simpa)
  have target : halfStrip s.G₀ ⊆ s.strip v :=
    fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.trans h.half_pos.le⟩
  have pc := h.cut.cd.of_le (m := 500) (by decide)
  have sc : (500 : WithTop ℕ∞) ≤ (1620 : ℕ) := by decide
  refine ⟨P.transOpenPartialHomeomorph s.Δ, U, s.w ∘ P,
    { sub := fun _ hp => hp.1
      collar := ?_
      source := ?_
      target := ?_
      maps := ?_
      inv := ?_
      cd := fun hp => ((h.optics.cd hp.2).of_le sc).comp _ pc.contDiffAt
      cd_inv := ?_
      side := fun hp => ((w hp.1).2.2 hp.2).2
      weight := fun hp => ⟨((h.optics.cd_w hp.2).of_le sc).comp _ pc.contDiffAt,
        (h.optics.relates hp.2).self_of_nhds.1⟩
      metric := ?_
      conformal := fun hp => (w hp.1).2.1.2.symm.trans
        (h.optics.relates hp.2).self_of_nhds.2.2 }⟩
  · intro p hp
    obtain ⟨hw, _, _⟩ := w hp.1
    have z := (h.optics.sign hw).zero.mpr ((w hp.1).2.1.2.trans hp.2)
    apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    refine ⟨{q | s.Y (P q) < s.G₀},
      P.continuous.continuousAt.eventually ((h.optics.cd_Y hw).continuousAt.eventually
        (gt_mem_nhds (z.trans_lt h.optics.small.1))),
      fun q hq => ⟨hq.2, (w hq.2).1, (show s.Y (P q) < _ from hq.1).le⟩⟩
  · rw [Homeomorph.transOpenPartialHomeomorph_source]
    exact fun _ hp => h.optics.source hp.2
  · rw [Homeomorph.transOpenPartialHomeomorph_target]
    exact target.trans h.optics.target
  · intro p hp
    have hi := h.optics.maps hp.2
    exact ⟨hi.1, hi.2.1, ((w hp.1).2.2 hp.2).1⟩
  · intro x hx
    have hi := h.optics.maps_symm (target hx)
    change P.symm (s.Δ.symm x) ∈ L.K ∧ P (P.symm _) ∈ _
    rw [P.apply_symm_apply]
    refine ⟨h.seats_inv hi ?_, hi⟩
    rw [s.Δ.right_inv (h.optics.target (target hx))]
    exact hx.2.2
  · intro x hx
    exact (h.cut.cd_inv.of_le (by decide)).contDiffAt.comp x
      ((h.optics.cd_symm (target hx)).of_le sc)
  · intro p hp
    change _ = _ • Coord.pullback (s.Δ ∘ P) _ p
    have g : L.c.g p = Coord.pullback P (L.cap P).g p := by
      change _ = Coord.pullback P (Coord.pullback P.symm _) p
      rw [← Coord.pullback_comp (h.cut.diff_inv _) (h.cut.diff _),
          show P.symm ∘ P = id from funext P.symm_apply_apply, Coord.pullback_id]
    rw [g, Coord.pullback_comp ((h.optics.cd hp.2).differentiableAt (by decide)) (h.cut.diff _),
      Coord.pullback, ← (w hp.1).2.1.1, (h.optics.relates hp.2).self_of_nhds.2.1,
      pull, Matrix.mul_smul, Matrix.smul_mul]
    rfl

end Link

public theorem deckAPI [Static.API] [CurvatureAPI] [SecondAPI] [Upgrade.API]
    [Quiet.EdgeAPI] [CapAPI] [Quiet.Widen] [Adapter.CutAPI] [Strip.API] :
    DeckAPI where
  refDeck {L d f} c margin {r} hr := by
    have he : 0 < (1 / 10) ^ 2 - r ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ hr.2 hr.1 (by decide))
    obtain ⟨P, cut, c₀, g, cg, align, agree⟩ := c.capped margin
    have w := wrapped c cg align
    obtain ⟨a, cap, K, h, ha, kite, graft, center, joints⟩ :=
      Hull.widen_centered (n := 1600 + 50) w cg align (by decide) (by decide) he
    obtain ⟨Δ, o, reports⟩ := Adapter.CutAPI.run (k := 1600) (by decide) kite graft he
    have accepts := Strip.API.small o.small.1 (Adapter.ref_down o.ref_far (by decide))
    let v := wrapKite L.m L.R d (.refl _) Reference.α a cap K h
    have link : Link L d f P v Δ := by
      refine ⟨c, cut, rfl, rfl, rfl, center.mem, ?_, kite, o⟩
      intro q hq
      obtain ⟨g₁, o₁, s⟩ := agree q hq
      obtain ⟨g₂, o₂⟩ := (joints q ((center.mem q).mp hq).1).self_of_nhds
      exact ⟨g₂.trans g₁, o₂.trans o₁, s.trans (center.label hq)⟩
    refine ⟨_, _, _, link.referenceStrip, ?_⟩
    filter_upwards [reports, accepts] with G report acc
    obtain ⟨l, b, report⟩ := report
    obtain ⟨opt, domain⟩ := w.aperture ha report
    refine ⟨report.small, b.B, report.boot.gate,
      ⟨report.boot.ok, report.boot.static, ?_, ?_, opt,
        acc _ report.boot.gate report.boot.far report.room⟩, report.boot.far, report.room⟩
    · rw [← Data.pullback_id d]
      exact report.data
    · intro z hz
      have h' : -((1 / 10) ^ 2 - r ^ 2) < rad z ^ 2 - (1 / 10) ^ 2 := domain z hz
      rw [neg_sub, sub_lt_sub_iff_right] at h'
      exact lt_of_pow_lt_pow_left₀ _ (rad_nonneg _) h'

scoped[OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Assembly] attribute [instance] NullInfinity.Future.deckAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Future
