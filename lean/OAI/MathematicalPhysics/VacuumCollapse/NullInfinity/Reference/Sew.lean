module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Leg
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.API
public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Reference.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Upgrade.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceMap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManHessian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.GeometryUnbend
import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Reference.Cut

/-!
# The bent past cap and its sewing

As for the future, cut and upgrade. The vertex
cannot be cut off — below the shelf we're at an ordinary initial
point or in the static wedge, so there is no cone vertex.

Then apply the unbending lemma (also
for finite regularity). Indeed our coordinates even below the shelf are
already exactly as required to sew on the static part. In particular
we get the face match to use with II.C.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Reference

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

open SmoothBranching
open SmoothBranching.Coord SmoothBranching.NP
variable {L : Reference} {k : ℕ∞ω} {d : Data} {P : V 4 ≃ₜ V 4} {v q : V 4}

/-! ## The vertex -/

namespace Cut

variable (h : L.Cut k univ d.flipK P)
include h

lemma branch_test (hq : P.symm q ∈ L.K) :
    ∀ᶠ z in 𝓝 q, grad (fun y => P y 0) (P.symm z) ⬝ᵥ L.N (P.symm z) =
      gradUp (L.cap P).g (L.cap P).Ω z 0 := by
  filter_upwards [P.symm.continuous.continuousAt.eventually (h.fields hq)] with z hz
  rw [N, ← h.grad_eq (hz.omega.differentiableAt (by simp)), Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, h.time]
  simp
  rfl

variable [CurvatureAPI] [Static.API] [Quiet.EdgeAPI]

lemma past_shape (g : L.Past (k + 1) d v) :
    Quiet.PastShape (L.cap P) (L.piece P) (P v) := by
  obtain ⟨q, rfl⟩ := P.symm.surjective v
  rw [P.apply_symm_apply]
  have hq := g.vertex.1
  have hu : (L.cap P).Ω q = 0 := g.vertex.2
  have hc : fderiv ℝ (L.cap P).Ω q = 0 := by
    change fderiv ℝ (L.c.Ω ∘ P.symm) q = 0
    rw [fderiv_comp q (h.diff_Ω hq) (h.diff_inv q), g.crit]
    ext; rfl
  obtain ⟨b, hb, he⟩ := g.hess
  have hh : ∃ b : ℝ, b < 0 ∧ hessian (L.cap P).g (L.cap P).Ω q = b • (L.cap P).g q := by
    refine ⟨b, hb, ?_⟩
    have h1 : 1 ≤ k + 1 := le_trans (by decide) h.hk3
    have h2 : 2 ≤ k + 1 := le_trans (by decide) h.hk3
    exact (((h.metric hq).of_le h1).hessian_pullback (h.cd_inv.contDiffAt.of_le h2)
      (h.det_inv q) ((h.reg hq).omega.of_le h2)).trans (by rw [he, smul_pull]; rfl)
  have ht : 0 < q 0 := lt_of_not_ge fun t =>
    (h.low hq (by rwa [h.fixed t])).2 g.vertex.2 g.crit
  refine {
    compact := h.compact_piece
    local_iff := ?_
    scri := fun hz hn ho => h.outflow hz.2 (h.diff_Ω hz.2)
      (g.outflow ⟨hz.2, ho⟩ (P.symm.injective.ne hn))
    vertex := ⟨ht.le, hq⟩
    time_pos := ht
    Ω_zero := hu
    crit := hc
    hess := hh
    cone_iff := ?_
  }
  · intro z hz hn
    filter_upwards [P.symm.continuous.continuousAt.eventually
      (g.shape hz.2 (P.symm.injective.ne hn))] with y hy
    exact and_congr_right fun t => hy.trans (and_iff_right (h.over_base t))
  · have b := g.branch (grad (fun y => P y 0))
      (Common.continuous_grad (contDiff_pi.mp h.cd 0)).continuousAt
      (h.temp hq).self_of_nhds.2
    filter_upwards [(continuous_apply _).continuousAt.eventually (lt_mem_nhds ht),
      P.symm.continuous.continuousAt.eventually b, h.branch_test hq] with z hz hi test
    rw [test] at hi
    exact (and_iff_right hz.le).trans hi

end Cut

/-! ## Identify the sewing

Fields agree on K even through jets, by taking limits.
-/

namespace Cut

variable (h : L.Cut k univ d.flipK P)
variable {c : Cartan.Cap} {l : Leg} {n : ℕ∞ω}
    (s : l.Sewing c (L.piece P) n) (hm : l.m = L.m) (hr : l.R = L.R)
include h s hm hr

lemma sewn_mem : q ∈ l.K ↔ P.symm q ∈ L.K := by
  have hd : 0 ≤ l.depth q ↔ L.b (sp q) ≤ q 0 := by rw [Leg.depth, s.b_eq, hm, hr, sub_nonneg]; rfl
  have e : l.bend q = L.bent q := by rw [Leg.bend, hm, hr]
  rw [s.mem]
  constructor
  · rintro (hq | hq)
    · exact hq.2
    rw [h.fixed hq.time, h.outer (h.half (hr ▸ hq.rad)), ← e]
    exact ⟨hd.mp hq.depth, hq.y⟩
  · intro hq
    rcases le_or_gt 0 (q 0) with t | t
    · exact .inl ⟨t, hq⟩
    rw [h.fixed t.le] at hq
    have hx := h.lower hq t
    rw [h.outer (h.half hx), ← e] at hq
    exact .inr ⟨hr.symm ▸ hx, t.le, hd.mpr hq.1, hq.2⟩

lemma sewn_jet
    (trace : ∀ q ∈ L.piece P,
      c.Ω q = (L.cap P).Ω q ∧ ∃ᶠ z in 𝓝 q, Upgrade.Agree (L.cap P) c z)
    (hq : q ∈ l.K) :
    l.Ω q = (L.cap P).Ω q ∧
    ∃ᶠ z in 𝓝 q, l.g =ᶠ[𝓝 z] (L.cap P).g ∧ l.Ω =ᶠ[𝓝 z] (L.cap P).Ω := by
  have hp := (h.sewn_mem s hm hr).mp hq
  obtain hq | hq := s.mem.mp hq
  · have m := s.seam hq
    obtain ⟨e, t⟩ := trace q hq
    refine ⟨m.Ω.eq_of_nhds.trans e, ?_⟩
    exact (t.and_eventually (m.g.eventuallyEq_nhds.and m.Ω.eventuallyEq_nhds)).mono
      fun _ a => ⟨a.2.1.trans a.1.1, a.2.2.trans a.1.2⟩
  have he := s.seam_edge (.inl ⟨hq.rad, hq.time⟩)
  rw [hm, hr] at he
  rw [h.fixed hq.time] at hp
  obtain ⟨g, u⟩ := h.seam hp hq.time (hr ▸ hq.rad)
  have t := he.Ω.trans u.symm
  exact ⟨t.eq_of_nhds, fun h => h.self_of_nhds ⟨he.g.trans g.symm, t⟩⟩

end Cut

open Function in
/-- Convert a II past leg to a leg of the dispersive/news arguments.
Including matching the whole face — we use this on news in II.C. -/
public theorem sew [Static.API] [Quiet.EdgeAPI] [CurvatureAPI] [BianchiAPI]
    [SecondAPI] [Upgrade.API]
    {L : Reference} {k n : ℕ∞ω} (hk : 10 ≤ k) (hf : k ≤ ∞)
    (hn : n + 2 ≤ k) {d v} (g : L.Past (k + 14 + 1) d v) :
    ∃ l : NP.Leg, l.Good n ∧ l.d = d ∧ l.m = L.m ∧
      ∃ P : V 4 ≃ₜ V 4, ContDiff ℝ (k + 14 + 1) P ∧ ContDiff ℝ (k + 14 + 1) P.symm ∧
        l.v = P v ∧
        (∀ q, q ∈ l.face ↔ P.symm q ∈ L.face) ∧
        ∀ q ∈ l.face, ∃ᶠ z in 𝓝 q,
          l.g =ᶠ[𝓝 z] Coord.pullback P.symm L.c.g ∧ l.Ω =ᶠ[𝓝 z] (L.c.Ω ∘ P.symm) := by
  have hk₆ : 6 ≤ k := le_trans (by decide) hk
  have hk₂ : 2 ≤ k := le_trans (by decide) hk
  have hk' : 2 ≤ k + 14 := hk₂.trans le_self_add
  have hf' : k + 14 + 1 ≤ ∞ := add_le_add_left (add_le_add_left hf 14) 1
  obtain ⟨P, h⟩ := g.clock hk' hf'
  have i := h.input (hk₆.trans le_self_add) (fun _ _ => .of_forall fun _ => h.constraints trivial)
  obtain ⟨c, u, sh⟩ := Upgrade.API.past hk₆ hf i (h.past_shape g)
  have p : Quiet.Past k L.m L.R d.flipK c (L.piece P) (P v) :=
    ⟨h.leg u, sh, fun {x} => by simpa using h.bottom_piece x⟩

  have hk₀ := ((by decide : (0 : ℕ∞ω) < 2).trans_le hk₂).ne'
  obtain ⟨l, s, hd, hm, hr, hv, -⟩ := Leg.sewing (d := d) hk₀ p (h.aligned u) h.static
    bijective_id contDiff_id
    (by rw [show invFun (id : V 3 → V 3) = id from
      funext (leftInverse_invFun injective_id)]; exact contDiff_id)
    ⟨0, fun _ _ => rfl⟩ (Data.pullback_id d.flipK).symm

  have j (q) (hq : q ∈ l.K) := h.sewn_jet s hm hr (fun _ hz =>
    ⟨(u.trace hk₂ i.toFields hz).scale, u.jets hz⟩) hq
  refine ⟨l, s.good_of_le (le_trans (by decide) hk) hf hn, hd, hm,
    P, h.cd, h.cd_inv, hv, fun q => ?_, fun q hq => (j q hq.1).2⟩
  change _ ∧ l.Ω q = 0 ↔ _ ∧ (L.cap P).Ω q = 0
  rw [← h.sewn_mem s hm hr]
  exact and_congr_right fun hq => by rw [(j q hq).1]

end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Reference
