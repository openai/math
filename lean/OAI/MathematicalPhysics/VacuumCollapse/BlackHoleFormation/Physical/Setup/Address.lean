module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Setup.Tiles
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Hearth
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.CutBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Threshold

/-!
# Addressed travel on the regular Cauchy horizon

The rulings run from E (negative chamber times) to the edge in
the Kerr deck. The angle at the deck labels the entire trip: use
the address at the AP seam, then the fold address, to recover
the other legs.

We get causal travel on each of the three legs and glue them.
We also locate the seam crossings (for use in the JT argument).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Setup

set_option autoImplicit false
noncomputable section

open SmoothBranching
open Filter Set SmoothBranching.World SmoothBranching.World.Panel Pulse Pulse.Old
open scoped Topology ContDiff Matrix
attribute [local irreducible] CdWithinAt Slab.line

variable {a : Hearth} {beacon : Law.Beacon} {b : Ferry}

section
variable (u : Setup a beacon b)

-- Label points of each leg by the angle at the deck and local trip time.

def nodeE (n : V 3) (t : ℝ) := u.rear (a.c.h.cyl (t, a.foldAddr (b.addr n)))
def nodeF (n : V 3) (t : ℝ) := u.seat.future (a.b.line a.f.G (b.addr n) t)
def nodeP (n : V 3) (t : ℝ) := u.foot.pp (b.ray n t)
def destination (n : V 3) := u.foot.ff (Optics.edgePt b.f n)

end

namespace Input
open SmoothBranching.Glue

variable {u : Setup a beacon b} {f : News} {m : V 4 → Mat 4 4}
variable (h : u.Input f m) {n : V 3} {s t : ℝ}

lemma zero01 : (0:ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
lemma one01 : (1:ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one

include h

lemma horizon : a.c.h.Basic 2 (Iic 0) := by
  obtain ⟨k, hk, c⟩ := h.cert
  exact c.horizon.of_le (by exact_mod_cast show 2 ≤ k + 1 by omega)

lemma pp_portal : u.X.h.Portal b.hP u.foot.pp b.earlyP :=
  ⟨h.pp_src, h.foot.chartP.of_le (by decide),
    fun _ hp => ⟨1, one_pos, by rw [Cone.scale_one]; exact h.foot.metricP (h.pp_src hp)⟩⟩

lemma ap_unit (hn : rad n = 1) : rad (b.addr n) = 1 := h.foot.shape.addr_bij.mapsTo hn

section
variable [AddressAPI]

lemma addr_iso : SphereIso a.foldAddr :=
  let ⟨_, _, c⟩ := h.cert
  h.hearth.addr_iso c.toClean

lemma lines : a.b.Lines a.f.G a.c.sec :=
  let ⟨_, _, c⟩ := h.cert
  h.hearth.lines c.toClean

lemma fold_unit (hn : rad n = 1) : rad (a.foldAddr (b.addr n)) = 1 :=
  h.addr_iso.bij.mapsTo (h.ap_unit hn)

lemma onto_labels : SurjOn (a.foldAddr ∘ b.addr) Ferry.nr Ferry.nr :=
  h.addr_iso.bij.surjOn.comp h.foot.shape.addr_bij.surjOn

end

/-! ## Joining steps at the seams -/

lemma markP (hn : rad n = 1) (ht : t ∈ Icc 0 1) : b.ray n t ∈ b.ch :=
  h.foot.shape.ray_bij.mapsTo (mk_mem_prod hn ht)

lemma edge_x (hn : rad n = 1) : Kerr.x (Optics.edgePt b.f n) ∈ Ioo 0 wallX := by
  have v := h.foot.shape.edge_val hn
  rwa [Optics.edgePt, Kerr.x_polar _ (v.2.trans wallX_lt_two) hn]

lemma edge_in_deck (hn : rad n = 1) : Optics.edgePt b.f n ∈ Ferry.deck :=
  ⟨le_rfl, Ioo_subset_Icc_self (h.edge_x hn)⟩

lemma p_deck (hn : rad n = 1) : u.nodeP n 1 = u.destination n :=
  let c := h.markP hn one01
  (h.foot.overlap (h.pp_src c.1) (h.foot.srcF (.inr (h.edge_in_deck hn)))).mpr
    ⟨h.foot.shape.ch_strip c, h.foot.shape.ray_one hn⟩

/-- Where the ruling crosses the AP seam. -/
structure Crossing (a : Hearth) (p : V 4) (n : V 3) : Prop where
  gate : a.b.late.χ p = a.b.line a.f.G n 1
  dir : N p = n
  hi : p ∈ a.b.hi
  out : p ∉ a.b.lo
  strip : p ∈ Ferry.strip

lemma crossing [AddressAPI] (hn : rad n = 1) :
    Crossing a (b.ray n 0) (b.addr n) := by
  have cuts := h.hearth.shape.cut
  have d := h.ap_unit hn
  obtain ⟨_, lt, w⟩ := cuts.bounds d
  have e : b.ray n 0 = ap a.b.v (a.b.edge (b.addr n)) (b.addr n) := by
    rw [h.foot.shape.ray_zero hn, Ferry.joint, h.height _ d, h.seam]
    rfl
  refine ⟨?_, ?_, ?_, ?_, h.foot.shape.ch_strip (h.markP hn zero01)⟩
  · rw [e, h.lines.one d]
  · rw [e, N_ap _ w d]
  · rw [e]
    exact cuts.ap_hi d ⟨lt.le, le_rfl⟩
  · rintro ⟨_, lo⟩
    rw [e, W_ap _ w d, N_ap _ w d] at lo
    exact lt.not_ge lo

lemma f_p [AddressAPI] (hn : rad n = 1) : u.nodeF n 1 = u.nodeP n 0 :=
  let c := h.crossing hn
  (congrArg u.seat.future c.gate.symm).trans (h.cut_hi c.hi)

section

-- A simple part of the fold.

omit h
def Belt (w : V 3) := radClock w ∈ Ioo (-75) (-(1/20))

lemma Belt.disk {w} (s : Belt w) : w ∈ baseDisk := s.2.le.trans (by norm_num)
lemma Belt.near {w} (s : Belt w) : ∀ᶠ y in 𝓝 w, Belt y :=
  continuous_radClock.continuousAt.eventually (isOpen_Ioo.mem_nhds s)

-- Label the left point by the spatial coordinate on the right.

def folded (w : V 3) : V 4 := tx 0 (invert w)

include h

lemma surface {w} (s : Belt w) (k : w ∈ a.fold) :
    ∀ᶠ y in 𝓝 w, u.rearChart (folded y) = u.seat.future (tx 0 y) := by
  filter_upwards [s.near, h.seat.seam_fold w k] with y b e
  rw [h.attached.mark_disk b.disk, Panel.mark_top b.1.le b.2.le] at e
  exact e

lemma mirror (hn : rad n = 1) :
    let y := a.c.sec n • n
    Belt y ∧ folded y = a.c.h.cyl (0, n) := by
  obtain ⟨_, _, cert⟩ := h.cert
  have b := cert.horizon
  have ht : (0 : ℝ) ∈ Iic 0 := mem_Iic.mpr le_rfl
  let x := a.c.h.cyl (0, n)
  let w := sp x
  have r : rad w = a.c.h.r (0, n) := by
    unfold w x Graph.Horizon.cyl
    rw [b.zero hn]
    exact b.reg.rad_pt ht hn
  have dir : SmoothBranching.angle w = n := (b.angle_cyl ht hn).trans (b.zero hn)
  have k : radClock w ∈ Ioo (-75) 75 :=
    radClock_annulus (b.cyl_mem ht hn).2
  have k' := Ioo_subset_Icc_self k
  have gt : 1 < radClock w := by
    rw [← not_le, radClock_le_iff (by norm_num), r]
    exact (h.hearth.fuel.payload.trim.bound le_rfl hn).1.not_ge
  have eq : a.c.sec n • n = invert w := by
    conv => rhs; rw [← rad_smul_angle (invert w)]
    rw [Attach.angle_invert, dir, Attach.rad_invert k.1.le, r,
      ADS.Star.Core.sec, angle_eq hn]
  dsimp only
  rw [eq]
  constructor
  · rw [Belt, radClock_invert k']
    exact ⟨neg_lt_neg k.2, (neg_lt_neg gt).trans (by norm_num)⟩
  · rw [folded, invert_invert k']
    exact tx_sp x

variable [AddressAPI]

lemma meeting (hn : rad n = 1) :
    ∃ y, Belt y ∧ y ∈ a.fold ∧
      a.c.h.cyl (0, a.b.addr a.f.G n) = folded y ∧
      a.b.line a.f.G n 0 = tx 0 y := by
  obtain ⟨s, e⟩ := h.mirror (h.addr_iso.bij.mapsTo hn)
  have r : a.b.line a.f.G n 0 ∈ a.b.ch :=
    h.lines.bij.mapsTo (mk_mem_prod hn zero01)
  have eq := h.lines.zero hn
  rw [eq] at r
  exact ⟨_, s, r.1, e.symm, eq⟩

lemma e_f (hn : rad n = 1) : u.nodeE n 0 = u.nodeF n 0 := by
  obtain ⟨_, s, k, e, r⟩ := h.meeting (h.ap_unit hn)
  have c := (h.surface s k).self_of_nhds
  rw [← e, ← r] at c
  exact c

end

/-! ## Travel on the horizon -/

lemma bijE :
    BijOn (fun p : V 3 × ℝ => a.c.h.cyl (p.2, p.1)) (Ferry.nr ×ˢ Iic 0) (horizonE a) :=
  ⟨fun _ w => ⟨h.horizon.cyl_mem w.2 w.1, h.horizon.gap_cyl w.2 w.1⟩,
   fun _ w _ v e => Prod.ext ((h.horizon.mark_cyl w.2 w.1).symm.trans
     ((congrArg a.c.h.mark e).trans (h.horizon.mark_cyl v.2 v.1))) (congrFun e 0),
   fun p k => ⟨(a.c.h.mark p, p 0), ⟨h.horizon.rad_mark k.1.1, k.1.1⟩,
     h.horizon.cyl_mark k.1.1 k.2⟩⟩

variable [Lor.PathTheory]

lemma pathE (hn : rad n = 1) :
    (Lor.ofSlice a.c.ge).CausalOn (fun t => a.c.h.cyl (t, n)) (Iic 0) :=
  let ⟨_, _, c⟩ := h.cert
  .of_deriv (fun _ ht => h.horizon.diff_cyl (by decide) ht hn)
    (fun _ ht => c.null_ge.causal ht hn)

lemma travelE (hn : rad n = 1) (ht : t ≤ 0) (st : s ≤ t) :
    (Lor.ofSlice a.c.ge).Causal (horizonE a) (a.c.h.cyl (s, n)) (a.c.h.cyl (t, n)) :=
  (h.pathE hn).causal_of_le (fun _ v => h.bijE.mapsTo (mk_mem_prod hn v)) st
    (fun _ v => v.2.trans ht)

private lemma legP (hn : rad n = 1) (hs : 0 ≤ s) (ht : t ≤ 1) (st : s ≤ t) :
    u.X.h.Causal u.edge (u.nodeP n s) (u.nodeP n t) :=
  let g := h.pp_portal.mono (show b.ch ⊆ b.earlyP from fun _ k => k.1)
  (g.causal_fwd ((h.foot.shape.ray_path hn).causal_of_le (fun _ => h.markP hn)
    st (Icc_subset_Icc hs ht))).mono subset_union_right

lemma reachP (hn : rad n = 1) (ht : t ∈ Icc 0 1) :
    u.X.h.Causal u.edge (u.nodeP n t) (u.destination n) :=
  h.p_deck hn ▸ h.legP hn ht.1 le_rfl ht.2

variable [AddressAPI]

private lemma legF (hn : rad n = 1) (hs : 0 ≤ s) (ht : t ≤ 1) (st : s ≤ t) :
    u.X.h.Causal u.edge (u.nodeF n s) (u.nodeF n t) :=
  let g := h.stairs_portal.mono (show horizonF a ⊆ _ from fun _ k => k.1)
  let d := h.ap_unit hn
  (g.causal_fwd ((h.lines.causal d).causal_of_le
    (fun _ v => h.lines.bij.mapsTo (mk_mem_prod d v))
    st (Icc_subset_Icc hs ht))).mono fun _ k => .inl (.inr k)

lemma reachF (hn : rad n = 1) (ht : t ∈ Icc 0 1) :
    u.X.h.Causal u.edge (u.nodeF n t) (u.destination n) :=
  (h.legF hn ht.1 le_rfl ht.2).trans ((h.f_p hn).symm ▸ h.reachP hn zero01)

/-- The deck angle `n` addresses a ruling all the way back to
the horizon on each chamber slice. -/
lemma reachE (hn : rad n = 1) (ht : t ≤ 0) :
    u.X.h.Causal u.edge (u.rear (a.c.h.cyl (t, a.b.addr a.f.G (b.addr n))))
      (u.foot.ff (Optics.edgePt b.f n)) := by
  have c : u.X.h.Causal u.edge (u.nodeE n t) (u.nodeE n 0) :=
    ((h.e_portal.mono horizonE_sub).causal_fwd (h.travelE (h.fold_unit hn) le_rfl ht)).mono
      fun _ k => .inl (.inl k)
  rw [h.e_f hn] at c
  exact c.trans (h.reachF hn zero01)

/-- Each point `x` of the regular horizon is covered along such a
trip. When on the deck, it's reached already from time 0 in E. -/
lemma itinerary {x} (hx : x ∈ u.edge) :
    ∃ n, rad n = 1 ∧ ∃ t ≤ 0, (x ∈ u.scene.G → t = 0) ∧
      u.X.h.Causal u.edge (u.nodeE n t) x ∧
      u.X.h.Causal u.edge x (u.destination n) := by
  have toF {n t} (hn : rad n = 1) (ht : t ∈ Icc 0 1) :
      u.X.h.Causal u.edge (u.nodeE n 0) (u.nodeF n t) := by
    rw [h.e_f hn]
    exact h.legF hn le_rfl ht.2 ht.1
  rcases hx with (k | k) | k
  · have o := u.chamber_sub (u.second_sub (u.edgeE_sub k))
    obtain ⟨p, hp, rfl⟩ := k
    obtain ⟨⟨_, t⟩, ⟨unit, ht⟩, rfl⟩ := h.bijE.surjOn hp
    obtain ⟨_, hn, rfl⟩ := h.onto_labels unit
    have c := h.reachE hn ht
    exact ⟨_, hn, _, ht, fun g => (disjoint_left.mp h.old_disjoint_D o g.2.2).elim,
      .refl c.left_mem, c⟩
  · obtain ⟨p, hp, rfl⟩ := k
    obtain ⟨⟨_, t⟩, ⟨unit, ht⟩, rfl⟩ := h.lines.bij.surjOn hp
    obtain ⟨_, hn, rfl⟩ := h.foot.shape.addr_bij.surjOn unit
    exact ⟨_, hn, _, le_rfl, fun _ => rfl, toF hn ht, h.reachF hn ht⟩
  · obtain ⟨p, hp, rfl⟩ := k
    obtain ⟨⟨_, t⟩, ⟨hn, ht⟩, rfl⟩ := h.foot.shape.ray_bij.surjOn hp
    have c := toF hn one01
    rw [h.f_p hn] at c
    exact ⟨_, hn, _, le_rfl, fun _ => rfl, c.trans (h.legP hn le_rfl ht.2 ht.1), h.reachP hn ht⟩

end Input

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Setup
