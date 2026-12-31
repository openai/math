module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Team
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorNormalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoPath
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Setup.Address

/-!
# The E-to-G marking

Pass from the two address readouts (through pulse and back
through old slab) to the intrinsic generator marking. We have:

* precise incidence CH ∩ G = edge;
* causal paths along CH, from each chamber label to the
  corresponding edge point;
* a causal segment on CH ending at any proposed starting point
  (the earlier part of the same chamber horizon ruling).

Since CH is achronal the segments combined have no timelike
shortcut; by no corner, the proposed starting point cannot reach
two different edge points.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section

namespace Physical.Location
open SmoothBranching

open Set SmoothBranching.Lor

/-- If two points can be reached causally via the same nontrivial first
leg, with no shortcut, then one can reach the other. -/
private lemma comparable [GeoAPI] [NormalAPI] [PathCalc] [PushAPI]
    {M : Mfd 4} {g : Lor M} {U : Set M} (h : g.Regular 2 U)
    {p x y z : M} (hpx : g.Causal U p x) (hne : p ≠ x)
    (hxy : g.Causal U x y) (hxz : g.Causal U x z)
    (hny : ¬ g.Chron U p y) (hnz : ¬ g.Chron U p z) :
    g.Causal U y z ∨ g.Causal U z y := by
  have up : g.PushUp U := (h.of_le (by decide)).pushUp
  have hnpx : ¬ g.Chron U p x := fun a => hny (up.left a hxy)
  obtain ⟨v, nv, cv, -, lv, ev⟩ := h.exists_null hpx hnpx hne
  let q := g.flow U ⟨p, v⟩ 1
  have cq : g.IsCausal q := lv.isCausal h cv
  have after {r : M} (hr : g.Causal U x r) (hnr : ¬ g.Chron U p r) :
      ∃ s, g.Lives U q s ∧ g.pos U q s = r := by
    by_cases hx : x = r
    · exact ⟨0, h.lives_zero lv.pos_mem, (g.pos_zero ..).trans (ev.trans hx)⟩
    obtain ⟨w, nw, cw, -, lw, ew⟩ := h.exists_null hr (fun a => hnr (up.right hpx a)) hx
    have no : ¬ g.Chron U p (g.exp U ⟨x, w⟩) := ew.symm ▸ hnr
    have same := h.no_corner (p := ⟨p, v⟩) (q := ⟨x, w⟩) one_pos one_pos cv cw lv lw ev no
    obtain ⟨a, -, ea⟩ := same.symm.exists_pos_right nw (lv.flow_vec_ne_zero h nv)
    have eq : (⟨x, w⟩ : Tangent M) = a • q := Tangent.ext ev.symm ea
    rw [eq] at lw ew
    have la := h.lives_smul.mp lw
    exact ⟨_, la, (congrArg Tangent.base (la.flow_smul h).symm).trans ew⟩
  obtain ⟨s, ls, rfl⟩ := after hxy hny
  obtain ⟨t, lt, rfl⟩ := after hxz hnz
  exact (le_total s t).imp (h.causal_pos cq ls lt) (h.causal_pos cq lt ls)

open Topology Kerr Optics

variable {S : Scene} {D : Deck S}

private lemma achronal [PathTheory] [PushAPI] (h : S.Shape)
    {x y} (hx : x ∈ S.CH) (hy : y ∈ S.CH) :
    ¬ S.h.Chron S.A x y := by
  intro hc
  obtain ⟨_, hm, ha⟩ := ((mem_closure_iff_frequently.mp hy.1.1).and_eventually
    (eventually_nhdsWithin_iff.mp (h.outflow.eventually_right hc))).exists
  exact hx.2 (h.pastE0A ((ha (h.E0A hm)).causal h.goodOn) hm)

/-- An addressed starting point cannot also reach a different edge point. -/
private lemma unique [GeoAPI] [NormalAPI] [PathTheory] [PushAPI]
    (h : D.Ok) (m : S.CH ⊆ S.W)
    {p x} (past : S.h.Causal S.CH p x) (hne : p ≠ x)
    {a b} (ha : rad a = 1) (hb : rad b = 1)
    (ta : S.h.Causal S.CH x (D.edgeAt a))
    (tb : S.h.Causal S.CH x (D.edgeAt b)) : a = b := by
  have sub : S.CH ⊆ S.A ∩ S.W := fun _ hp => ⟨.inl hp.1.2, m hp⟩
  have no {y} (hy : y ∈ S.CH) : ¬ S.h.Chron (S.A ∩ S.W) p y :=
    fun c => achronal h.toShape past.left_mem hy (c.mono inter_subset_left)
  have cmp := comparable h.regular_h (past.mono sub) hne (ta.mono sub) (tb.mono sub)
    (no ta.right_mem) (no tb.right_mem)
  have ga := (h.edge_cap ha).1
  have gb := (h.edge_cap hb).1
  have eq := cmp.elim (fun c => h.acausalG.eq ga gb (c.mono inter_subset_left))
    (fun c => (h.acausalG.eq gb ga (c.mono inter_subset_left)).symm)
  have ang_at {n} (hn : rad n = 1) : ang (D.c (D.edgeAt n)) = n := by
    rw [h.edge_chart hn]
    exact ang_polar 0 ((h.edge.val _ hn).2.trans wallX_lt_two) hn
  rw [← ang_at ha, eq, ang_at hb]

private lemma edge {a : Hearth} {b : Pulse.Ferry} {beacon : Law.Beacon}
    {u : Setup a beacon b} {f m} (h : u.Ready f m) :
    u.scene.CH ∩ u.scene.G = (u.deck m).edgeAt '' {n | rad n = 1} := by
  rw [h.incidence.eq_front]
  change u.foot.ff '' _ = (u.foot.ff ∘ edgePt b.f) '' _
  rw [image_comp]
  congr 1
  apply Set.Subset.antisymm
  · rintro z ⟨hz, ht, hx⟩
    refine ⟨ang z, rad_ang (hz.2.2.trans_lt wallX_lt_two), ?_⟩
    rw [edgePt, ← hx]
    simpa only [ht] using polar_repr z
  · rintro _ ⟨n, hn, rfl⟩
    have hb : b.f n < 2 := (h.edge.val _ hn).2.trans wallX_lt_two
    refine ⟨(h.deck.edge_half hn).1, rfl, ?_⟩
    rw [edgePt, x_polar _ hb hn, ang_polar _ hb hn]

private lemma beforeE [PathTheory]
    {a : Hearth} {b : Pulse.Ferry} {beacon : Law.Beacon}
    {u : Setup a beacon b} {f m} (h : u.Ready f m)
    {t n} (ht : t ≤ 0) (hn : rad n = 1) :
    let x := u.rear (a.c.h.cyl (t, n))
    x ∉ u.scene.L ∧ ∃ p ≠ x, u.scene.h.Causal u.scene.CH p x := by
  obtain ⟨s, hs⟩ := exists_lt t
  have c := h.travelE hn ht hs.le
  constructor
  · exact fun l => (disjoint_left.mp h.old_disjoint_D
      (u.chamber_sub (u.second_sub (u.edgeE_sub ⟨_, c.right_mem, rfl⟩))) l.2)
  refine ⟨_, ?_, ((h.e_portal.mono Setup.horizonE_sub).causal_fwd c).mono ?_⟩
  · intro e
    exact hs.ne (congrFun (h.inj_e (Setup.horizonE_sub c.left_mem)
      (Setup.horizonE_sub c.right_mem) e) 0)
  · exact fun _ k => h.incidence.eq_edge.ge (.inl (.inl k))

public theorem located [PathTheory] [PushAPI] [GeoAPI] [NormalAPI]
    [Pulse.Old.AddressAPI] : Team.LocatedAPI where
  located t h y hy := by
    have seg := h.scenario.segment y hy
    let z := (t.plan.C y, y)
    let c := t.get z
    let A₀ := fun n => t.run.A (z, n)
    let A := t.a.foldAddr ∘ A₀

    have hc := And.intro (seg.left.trans seg.between) seg.right
    have hz : z ∈ t.dom := ⟨hc, hy⟩
    have ready := (h.each z hz).ready
    have hg : Regime c.d c.deck.f z.1 (t.plan.B y) z.1 (t.plan.contact y) := by
      have hd : c.d = t.plan.d z := congrFun h.backs z
      have hf : c.deck.f = t.run.edge z := h.route.edge z hz
      rw [hd, hf]
      exact seg.phase _ hc
    refine ⟨A, ?_, _, seg.contact, rfl, hg.touch rfl,
      fun n hn hne => hg.strict le_rfl n hn (.inr hne)⟩

    have e (n) (hn : rad n = 1) : c.b.addr n = A₀ n := h.route.addr z hz n hn
    have bij := ready.foot.shape.addr_bij.congr (fun {n} => e n)
    obtain ⟨_, _, cert⟩ := h.cert
    have iso := h.hearth.addr_iso cert.toClean
    have bij' : BijOn A {n | rad n = 1} {n | rad n = 1} := iso.bij.comp bij
    let site (q) := c.s.rear (t.a.c.h.cyl q)
    have trace {s n} (hs : s ≤ 0) (hn : rad n = 1) :
        c.scene.h.Causal c.scene.CH (site (s, A n)) (c.deck.edgeAt n) := by
      change c.scene.h.Causal c.s.scene.CH (site (s, t.a.foldAddr (A₀ n))) _
      rw [ready.incidence.eq_edge, ← e n hn]
      exact ready.reachE hn hs
    refine {
      edge := edge ready
      physical := ready.morning.physical
      achronal := fun _ hx _ => achronal ready.deck.toShape hx
      early := fun hs hm => (beforeE ready hs hm).1
      bij := bij'
      cd := ?_
      bound := ?_
      trace := ?_ }
    · intro n hn
      have hl : n ∈ layer := by
        constructor <;> rw [hn] <;> norm_num
      have cd : ContDiffAt ℝ 1 A₀ n :=
        (h.shape.A_cd (z, n) ⟨h.box hz, hl⟩).comp n (contDiffAt_const.prodMk contDiffAt_id)
      exact (h.hearth.addr_cd cert.toClean (bij.mapsTo hn)).comp _ cd
    · obtain ⟨C, hC, hb⟩ := iso.bounds
      refine ⟨2 * C, by positivity, fun n n' hn hn' => ?_⟩
      have bd : dist n n' ≤ 2 * dist (A₀ n) (A₀ n') := seg.addr_inv _ hc n hn n' hn'
      rw [mul_assoc]
      exact bd.trans (mul_le_mul_of_nonneg_left
        (hb (bij.1 hn) (bij.1 hn')).2 (by norm_num))
    · intro s m n hs hm hn
      refine ⟨?_, fun reach => ?_⟩
      · rintro rfl
        exact trace hs hn
      obtain ⟨p, hp, hp'⟩ := (beforeE ready hs hm).2
      obtain ⟨n', hn', rfl⟩ := bij'.surjOn hm
      exact congrArg A
        (unique ready.deck ready.morning.physical hp' hp hn' hn (trace hs hn') reach)

end Physical.Location
end

public section
namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Physical.Location.located
end Assembly.Main
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
