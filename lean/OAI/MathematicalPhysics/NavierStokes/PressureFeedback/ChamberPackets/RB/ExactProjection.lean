module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.RB.FlatCoordinatePacketProblem
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Moves
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Panel

/-!
# Returning to exact projection

Geometry identities through cabins, and matching the approximate
velocity equation (`Fits`) to exact Leray projection at true geometry,
section by section.

In particular we can use `d.kick Z` in place of the actual feedback
from Leray with error controlled in the full working Hölder norm.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set Function
open scoped ContDiff Topology
open scoped Analysis.NormEstimates.FastNormed FastVector PressureFeedback.ChamberPackets.FastPacket

namespace PressureFeedback.ChamberPackets.RB

open Cargo

variable {p : CostBounds}

namespace Desk

variable (d : Desk p)

/-! ## Projection algebra -/

/-- Section input in the zone license for projection. -/
structure Seed (m : R3 → R3) : Prop where
  smooth : ContDiff ℝ ∞ m
  supp : support m ⊆ d.c.C 500

variable {d}
variable {m n : R3 → R3}

theorem Tight.seed {K} (h : d.Tight K) (g : Good K) (t i) :
    d.Seed (slice (K t) i) :=
  ⟨(g.slice i).smooth t, (h.core t).support i⟩

theorem Seed.push (h : d.Seed m) : ContDiff ℝ ∞ (d.c.push m) :=
  d.ok.smooth_push h.smooth

theorem Seed.compact (h : d.Seed m) : HasCompactSupport (d.c.push m) :=
  .of_support_subset_isCompact (d.ok.compact.image d.ok.e.continuous)
    ((d.ok.push_support m).trans (image_mono (h.supp.trans (d.ok.C.mono (by norm_num)))))

theorem Seed.sub (h : d.Seed m) (g : d.Seed n) : d.Seed (m - n) :=
  ⟨h.smooth.sub g.smooth,
    (support_sub m n).trans (union_subset h.supp g.supp)⟩

section
variable [KernelTheory]

theorem P_add (h : d.Seed m) (g : d.Seed n) (t i) :
    d.P t i (m + n) = d.P t i m + d.P t i n := by
  have he : d.c.push (m + n) = d.c.push m + d.c.push n := Camera.push_add ..
  have ha := (d.h.woven.muted.moves i).project_add t h.push g.push h.compact g.compact
  funext x
  simp only [P, Camera.vent, he, ha, Pi.add_apply, smul_add]

theorem P_sub (h : d.Seed m) (g : d.Seed n) (t i) :
    d.P t i (m - n) = d.P t i m - d.P t i n :=
  eq_sub_of_add_eq (by rw [← P_add (h.sub g) g, sub_add_cancel])

end

theorem P_smul (d : Desk p) (t i) (r : ℝ) (m) :
    d.P t i (r • m) = r • d.P t i m := by
  have he : d.c.push (r • m) = r • d.c.push m :=
    funext fun x => smul_comm _ r (m _)
  funext x
  simp only [P, Camera.vent, he, project_smul, Pi.smul_apply]
  exact smul_comm _ _ _

theorem Fits.scale {K Z ε} (h : d.Fits K Z ε) (r : ℝ) :
    d.Fits (r • K) (r • Z) (|r| * ε) := by
  intro t i
  rw [d.U_smul, d.N_smul]
  change d.E (r • slice (d.U Z t) i - d.P t i (r • slice (d.N K Z t) i)) _
  rw [d.P_smul, ← smul_sub]
  exact (h t i).const_smul r

/-! ## Change of geometry -/

variable (d)

theorem O_eq (t) {z} (hz : z.1 ∈ cabins d.c 200) :
    d.r.O t z = (d.f.o.F t z).inverse :=
  left_inv_eq_right_inv (d.hr.inverse _ _ hz) (mat_mul_inverse
    (d.h.woven.muted.det_ne _ _ (d.ok.cabins_inside (by norm_num) (by norm_num) hz)))

private theorem A_core : d.c.A 0 ⊆ d.c.C 1000 :=
  subset_union_left.trans (d.ok.cabins_inside (by norm_num) (by norm_num))

/-- The change matrix is globally exact after push to the wall. -/
theorem wall_F (t i x) :
    (d.c.push (slice (d.B t) i - 1) x + 1) * fderiv ℝ (slice (d.f.o.Y t) i) x =
      fderiv ℝ (slice (d.f.Y t) i) x := by
  by_cases hx : x ∈ d.c.e '' d.c.A 0
  · obtain ⟨y, hy, rfl⟩ := hx
    have hc := d.A_core hy
    have ht : d.B t (y, i) * d.f.o.F t (y, i) = d.f.F t (y, i) :=
      d.hr.tilt _ _ (d.ok.A.mono (by norm_num) hy)
    rw [d.h.woven.muted.F_eq d.ok.toChartOk _ _ hc, ← mul_assoc,
        d.h.woven.panel.F_eq d.ok.toChartOk _ _ hc] at ht
    rw [d.ok.push_e _ hc, Pi.sub_apply, Pi.one_apply, sub_add_cancel]
    have he := congrArg (· * fderiv ℝ d.c.h (d.c.e y)) ht
    simpa only [mul_assoc, d.h.woven.chart.de_dh hc, mul_one] using! he
  · have hc : IsClosed (d.c.e '' d.c.A 0) :=
      ((d.ok.compact.of_isClosed_subset (d.ok.A.closed _) d.A_core).image
        d.ok.e.continuous).isClosed
    have he : slice (d.f.Y t) i =ᶠ[𝓝 x] slice (d.f.o.Y t) i :=
      (hc.isOpen_compl.eventually_mem hx).mono (fun _ hy => d.h.woven.same t i hy)
    have hs : support (slice (d.B t) i - 1) ⊆ d.c.A 0 := by
      intro y hy
      by_contra h
      exact hy (sub_eq_zero.mpr (d.B_out t h))
    rw [he.fderiv_eq, d.ok.push_vanish hs hx, zero_add, one_mul]

theorem flat_F (t) {z} (hz : z.1 ∈ d.c.C 1000) :
    d.f.F t z = d.B t z * d.f.o.F t z := by
  obtain ⟨x, i⟩ := z
  rw [d.h.woven.panel.F_eq d.ok.toChartOk _ _ hz,
      d.h.woven.muted.F_eq d.ok.toChartOk _ _ hz,
      ← d.wall_F, d.ok.push_e _ hz, Pi.sub_apply, Pi.one_apply, sub_add_cancel, mul_assoc]
  rfl

theorem inverse_B (t) {z} (hz : z.1 ∈ cabins d.c 200) :
    (d.f.F t z).inverse * d.B t z = d.r.O t z := by
  have hc := d.ok.cabins_inside (j := 1000) (by norm_num) (by norm_num) hz
  rw [d.O_eq t hz]
  refine left_inv_eq_right_inv ?_ (mat_mul_inverse (d.h.woven.muted.det_ne t z hc))
  rw [mul_assoc, ← d.flat_F t hc]
  exact mat_inverse_mul (d.h.woven.panel.det_ne t z hc)

/-- On cabins, actual physical velocity is recovered from a Piola
velocity by multiplying by `B`. In the projection equation, `V`
denotes the *exact* Piola velocity on this section. -/
def Exact (K : Field) (t : ℝ) (i : Ang) (V : R3 → R3) : Prop :=
  ∀ x ∈ d.c.C 800, velocity d.c d.f.toStaffView K t (x, i) = d.B t (x, i) (V x)

variable {d} {K Z : Field} {t : ℝ} {i : Ang} {V : R3 → R3}

theorem Exact.kick (he : d.Exact K t i V) (x) :
    Cargo.kick d.c d.f.toStaffView K t (x, i) =
      cross (d.r.O t (x, i) (V x)) (d.f.η (x, i)) := by
  rw [Cargo.kick]
  by_cases hx : x ∈ cabins d.c 0
  · rw [he _ (d.ok.cabins_inside (by norm_num) (by norm_num) hx), ← mul_apply_eq_comp,
        d.inverse_B t (d.ok.cabins_mono (by norm_num) hx)]
  · rw [d.hr.eta_lives x hx, cross_zero_right, cross_zero_right]

/-! ## Velocity in probe-free geometry -/

theorem Tight.mom_eq (h : d.Tight K) (t z) :
    d.mom K t z = transp (d.f.o.F t z).inverse (K t z) := by
  obtain ⟨x, i⟩ := z
  rw [Desk.mom]
  by_cases hx : x ∈ cabins d.c d.l
  · rw [d.O_eq t (d.outer_cabins hx)]
  · rw [h.lives t x hx, map_zero, map_zero]

theorem Tight.velocity_muted (h : d.Tight K) (t i) {x} (hx : x ∈ d.c.C 800) :
    velocity d.c d.f.o K t (x, i) = d.P t i (slice (d.mom K t) i) x := by
  have hm : d.mom K t = _ := funext (h.mom_eq t)
  rw [hm, P, Camera.vent, (d.ok.C.one (by constructor <;> norm_num) hx).self_of_nhds, one_smul]
  rfl

theorem Tight.kick_muted (h : d.Tight K) (t i) {x} (hx : x ∈ cabins d.c 200) :
    Cargo.kick d.c d.f.o K t (x, i) =
      cross (d.r.O t (x, i) (d.P t i (slice (d.mom K t) i) x)) (d.f.o.η (x, i)) := by
  rw [Cargo.kick, d.O_eq t hx, h.velocity_muted t i
    (d.ok.cabins_inside (by norm_num) (by norm_num) hx)]

/-! ## Exact Piola velocity -/

private theorem place_true (h : d.Tight K) (t z) :
    transp (d.B t z).inverse (d.mom K t z) =
      transp (d.f.F t z).inverse (K t z) := by
  obtain ⟨x, i⟩ := z
  rw [h.mom_eq]
  by_cases hx : x ∈ cabins d.c d.l
  · rw [d.flat_F t (d.ok.C.mono (by norm_num) (d.core hx)),
        mat_inverse_mul_rev, transp_mul, mul_apply_eq_comp]
  · simp only [h.lives t x hx, map_zero]

variable [p.Ready] [KernelLaw p]

private theorem exact_change (h : d.Tight K) (g : Good K) (t i) :
    ∃ V : R3 → R3, ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧ d.Exact K t i V ∧
      ∀ x, d.J t (x, i) (V x) =
        d.P t i (fun y => d.mom K t (y, i) - d.D t (y, i) (V y)) x := by
  have hs := h.mom.seed (d.good_mom g) t i
  have hb (x) (hx : x ∉ d.c.C 500) : slice (d.B t) i x = 1 :=
    d.B_out _ (fun hx' => hx (d.core (.inl (d.inner hx'))))
  have hw (x) : d.c.push (slice (d.B t) i - 1) x + 1 =
      fderiv ℝ (slice (d.f.Y t) i) x * (fderiv ℝ (slice (d.f.o.Y t) i) x).inverse := by
    rw [← d.wall_F, mul_assoc,
      mat_mul_inverse ((d.h.woven.muted.moves i).det_pos t x).ne', mul_one]
  obtain ⟨V, hv, hc, htrue, hpiola⟩ := KernelLaw.vent_change d.ok
    (d.h.woven.muted.moves i) (d.h.woven.panel.moves i)
    ((d.B_pack.good.slice i).smooth t) hb hw hs.smooth hs.supp
  refine ⟨V, hv, hc, ?_, hpiola⟩
  intro x hx
  refine Eq.symm ((htrue x).trans ?_)
  rw [Camera.vent, (d.ok.C.one (by constructor <;> norm_num) hx).self_of_nhds, one_smul]
  simp only [slice, place_true h]
  rfl

variable [KernelTheory]
variable {g : Field} {m : ℕ} {b q ε : ℝ}

/-- Compare an approximate solve to a suitable exact velocity
on each section. One just subtracts the effective projection
equations and absorbs two small terms. -/
theorem Reply.exact_velocity (h : d.Reply g K Z m b q ε) (t i) :
    ∃ V, d.Exact K t i V ∧ d.E (slice (Z t) i - V) (2 * ε) := by
  obtain ⟨V, hv, hc, he, hp⟩ := exact_change h.tight h.momentum.good t i
  refine ⟨V, he, ?_⟩
  let R := slice (Z t) i - V
  let drag := fun x => d.D t (x, i) (R x)
  have hn := (h.tight.N Z).seed (d.good_N h.momentum.good h.velocity.good) t i
  have hd : d.Seed drag := by
    constructor
    · exact ((d.D_pack.good.slice i).smooth t).clm_apply
        (((h.velocity.good.slice i).smooth t).sub hv)
    · intro x hx
      refine d.core (.inl (d.inner ?_))
      by_contra hn
      exact hx (by dsimp only [drag]; rw [d.D_out _ hn]; rfl)
  have eq :
      (fun y => d.mom K t (y, i) - d.D t (y, i) (V y)) =
        slice (d.N K Z t) i + drag := by
    funext y
    simp only [slice, N, Pi.add_apply, Pi.sub_apply, drag, R, map_sub]
    abel
  rw [eq, P_add hn hd] at hp
  -- Start from some finite cost.
  obtain ⟨b₀, h₀⟩ := (Good.of_contDiff hv).strong hc
    (fun _ => subset_closure) p d.k
  have start : d.E R (2 * q + b₀) :=
    ((h.velocity.ultra t).sharp p.V_pos i).sub (h₀.sharp t)
  refine HolderJetOn.priceTest.absorb_half ⟨_, start⟩ fun r _ hR => ?_
  have project := (d.P_sharp hd.smooth hd.supp ((d.D_E t i).clm_apply hR) t i).2
  have slip := (d.J_E t i).clm_apply hR
  refine via ((h.fits t i).add (slip.sub project))
    (add_le_add le_rfl (by spend [nn hR])) ?_
  intro x
  dsimp only [slice, U, R, Pi.sub_apply]
  rw [sub_apply, one_apply_eq_self, map_sub, hp]
  simp only [Pi.add_apply]
  abel

/-- Exact momentum feedback is approximated to the original E tolerance,
up to a moderate factor. -/
theorem Reply.kick_error (h : d.Reply g K Z m b q ε) (t i) :
    d.E (slice (d.kick Z t) i - slice (Cargo.kick d.c d.f.toStaffView K t) i)
      (p.a 887 * ε) := by
  obtain ⟨V, he, hV⟩ := h.exact_velocity t i
  refine via (cross_E ((d.O_E t i).clm_apply hV) (d.η_E i))
    (by spend [nn (h.fits t i)]) ?_
  intro x
  simp only [Pi.sub_apply, slice, he.kick, kick, map_sub, cross_sub_left]

/-! ## Regeneration

First application of the projected equation: regeneration, as
used in the derivation of coercivity. We use only its static case,
solving a projection on true (probe-varying) geometry; and the
probe-free projection on its own.
-/

omit [p.Ready] [KernelLaw p] [KernelTheory] in
theorem Dynamic.static (h : d.Dynamic g K Z) (ha : d.a = d.f.b) :
    K = g := by
  have hc (t) : clip d.a d.f.b t = d.a := by rw [ha]; simp [clip]
  rw [h]
  funext t z
  simp [prim, hc]

private def Regrown (d : Desk p) (w : Weight) (v : StaffView) (K : Field) : Prop :=
  ∃ u, Packet d.c d.k w (10 * p.M) u (p.a 930) (p.x 40) ∧
    (∀ t, Zoned (u t) (d.c.A 200)) ∧
    ∀ t ∈ d.f.period, ∀ x ∈ d.c.C 800, ∀ i,
      ‖u t (x, i) - velocity d.c v K t (x, i)‖ ≤ (p.x 1)⁻¹

private theorem regrow (solve : d.Returns) (ha : d.a = d.f.b)
    (hk : d.Pack (4 * p.M) K (p.a 921) (p.x 27)) (ht : d.Tight K) :
    d.Regrown d.w d.f.toStaffView K := by
  obtain ⟨K', Z, h⟩ := solve ⟨le_rfl, hk, ht, by spend [], by spend []⟩ (.inl ha)
  have := h.dynamic.static ha
  subst K'
  refine ⟨fun t z => d.B t z (Z t z), ?_, ?_, ?_⟩
  · have := toe_le p
    exact Pack.grow (d.B_pack.clm h.velocity d.law (by omega) (by omega))
      (by omega) (by spend []) (by spend [])
  · intro t x hx i j
    have hx' : x ∉ d.c.A 0 := fun he => hx (d.ok.A.mono (by norm_num) he)
    dsimp only
    rw [d.B_out t hx', d.B_out t hx',
        (h.wide.outer t).mono (d.ok.A.mono (by norm_num)) x hx i j]
  · intro t _ x hx i
    obtain ⟨V, he, hV⟩ := h.exact_velocity t i
    have := toe_le p
    have hb := d.B_pack.section_cost (by omega) t i
    rw [he _ hx, ← map_sub]
    exact (value (hb.clm_apply hV) x).trans (by spend [])

omit [KernelTheory] in
private theorem regrow_muted
    (hk : Packet d.c d.k 1 (4 * p.M) K (p.a 921) (p.x 27)) (ht : d.Tight K) :
    d.Regrown 1 d.f.o K := by
  have hs : Subrate 1 := subrate_one
  have hp : Packet d.c d.k 1 (4 * p.M) (d.mom K) (p.a 922) (p.x 28) := by
    have hO := d.O_pack.transpose.lower_rate hs d.law.one_le
    have h := hO.clm hk hs (by omega) (by omega)
    exact (h.raise (by omega)).weaken hs (by spend []) (by spend [])
  obtain ⟨v, hv⟩ := d.vent.mimic d.bound (by omega) d.level (.inl rfl)
    hp ht.mom.core ht.mom.zoned
  refine ⟨v, (hv.packet.raise (by omega)).weaken hs (by spend []) (by spend []), ?_, ?_⟩
  · exact fun t => (hv.zoned t).mono (d.outer.trans (d.ok.A.mono (by norm_num)))
  · intro t _ x hx i
    rw [ht.velocity_muted t i hx]
    exact (value (hv.error t i) x).trans (by spend [])

end Desk

theorem regenerates [p.Ready] [KernelLaw p] [KernelTheory]
    (solve : ∀ d : Desk p, d.Returns)
    {c : Camera p} {f : Staff} (h : f.Propels c) : Regenerates c f := by
  intro q _ K hk
  obtain ⟨r, hr⟩ := h.axes
  let d : Desk p := {
    c, f, h, r, hr
    n := 1
    hk := ⟨le_rfl, by decide⟩
    tier := q.tier
    a := f.b
    ha := ⟨h.woven.duration.le, le_rfl⟩
    l := 110
    hl := ⟨by norm_num, le_rfl⟩
  }
  have ht : d.Tight K := ⟨hk.lives, hk.zoned⟩
  have hp := hk.toPacket
  change d.Regrown (q.weight c) (q.view f) K
  by_cases hq : q.n = 0
  · simp only [Ticket.weight, Ticket.view, hq, ite_true] at hp ⊢
    exact Desk.regrow (solve d) rfl hp ht
  · simp only [Ticket.weight, Ticket.view, hq, ite_false] at hp ⊢
    exact Desk.regrow_muted hp ht

end PressureFeedback.ChamberPackets.RB

end

end OAI.MathematicalPhysics.NavierStokes
