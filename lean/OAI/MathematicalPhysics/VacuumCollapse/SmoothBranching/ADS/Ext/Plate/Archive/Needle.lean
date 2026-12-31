module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive.Ledger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive.Cone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain.Torque
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Prism
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Simple
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Completing the first integral

We have the plate. Its reference energy consists of a background,
with an overlay of patches. On low tests we seek a first integral
for its target graph. We use angular momentum plus patch correction
on the reference graph, showing that this combination is conserved:
the correction and background do not interact, patches have their
own integrals, and where needed the background has zero torque.
We then transport by the mixed canonical transformation, using
precise scales and geometry of the test component (`Pool`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

variable [Zoom]
open Filter

attribute [local irreducible] Hol High

section

variable {z : Pt K} {F G : Fn K} [ArcTheory]

omit [ArcTheory] in
lemma phi_hol {D} : Hol pPhi D :=
  have hi : Hol (fun z : Pt K => z) D := Hol.id
  ((hi.fst.apply 1).mul (hi.snd.apply 1)).sub
    ((hi.fst.apply 2).mul (hi.snd.apply 0))

lemma either_zero (hf : HolAt F z) (hg : HolAt G z)
    (e : ∀ᶠ y in nhdsZ z, F y = 0 ∨ G y = 0) :
    F =ᶠ[nhdsZ z] 0 ∨ G =ᶠ[nhdsZ z] 0 := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  obtain ⟨c, hc⟩ := e
  let w := max (max a b) c
  by_cases d : ∀ y ∈ disc w z, F y = 0
  · exact .inl ⟨w, d⟩
  push Not at d
  obtain ⟨x, hx, h⟩ := d
  have sub : disc w x ⊆ disc w z := (disc_eq hx).subset
  have hf : HolAt F x := ⟨w, ha.mono (sub.trans
    (disc_anti ((le_max_left _ _).trans (le_max_left _ _))))⟩
  have hgerm : G =ᶠ[nhdsZ x] (fun _ => 0) := by
    obtain ⟨p, hp⟩ := exists_exact h
    filter_upwards [disc_mem_nhdsZ w, hf.contAtZ.tendsto (disc_mem_nhdsZ p)] with y hy hfy
    have hne : F y ≠ 0 := by simpa using (hp.add (mem_disc.mp hfy)).ne_zero
    exact (hc (disc_anti (le_max_right _ _) (sub hy))).resolve_left hne
  have hg := hb.mono (sub.trans (disc_anti ((le_max_right _ _).trans (le_max_left _ _))))
  refine .inr ⟨w, ?_⟩
  rw [← disc_eq hx]
  exact fun _ hy => hg.eqOn_disc_of_eventuallyEq (Hol.const 0) hgerm hy

lemma charVec_add (hf : HolAt F z) (hg : HolAt G z) :
    charVec (F+G) z = charVec F z + charVec G z - charVec 0 z := by
  have ex : dx (F+G) z = dx F z + dx G z := funext fun _ => hf.difZ_add hg _
  have ep : dp (F+G) z = dp F z + dp G z := funext fun _ => hf.difZ_add hg _
  have ex0 : dx 0 z = 0 := funext fun _ => difZ_const ..
  have ep0 : dp 0 z = 0 := funext fun _ => difZ_const ..
  simp only [charVec, ex, ep, ex0, ep0]
  apply Prod.ext
  · ext i
    cases i using Fin.cases <;> simp
  · simp [add_comm]

lemma torque_add (hf : HolAt F z) (hg : HolAt G z) :
    drift (F+G) pPhi z = drift F pPhi z + drift G pPhi z := by
  have hp : HolAt pPhi z := ⟨0, phi_hol⟩
  rw [drift, charVec_add hf hg, hp.difZ_dir_sub, hp.difZ_dir_add,
    (show difZ pPhi z (charVec 0 z) = 0 from Simple.drift_blank z), sub_zero]
  rfl

lemma overlay_drift [AxK.Theory] {Y}
    (hf : HolAt F z) (hg : HolAt G z) (hy : HolAt Y z)
    (e : ∀ᶠ y in nhdsZ z, G y = 0 ∨ Y y = 0)
    (ax : AxialAt G z) :
    drift (F+G) (pPhi+Y) z = drift F (pPhi+Y) z := by
  rcases either_zero hg hy e with h|h
  · exact Simple.drift_congr (by simpa using (EventuallyEq.refl _ F).add h) .rfl
  · have hp : pPhi+Y =ᶠ[nhdsZ z] pPhi := by simpa using (EventuallyEq.refl _ pPhi).add h
    rw [Simple.drift_congr .rfl hp, torque_add hf hg,
      Silo.Rain.drift_pPhi hg ax, add_zero, Simple.drift_congr .rfl hp]

end

/-! ## The transported integral -/

variable [Request] [Design] [Forecast] [Block] {a : Hall K} {y : Slip}
  {p : Plate K} {g : Graft K}

structure Needle (a : Hall K) (y : Slip) (p : Plate K) (g : Graft K) : Prop where
  tune : Tune a
  mosaic : Mosaic a y g
  reading : Reading (W y) p
  neat : Neat belt (tight a) p.S
  drift : ∀ z, a.Cone (a.aperture/2) z.1 z.2 → a.R z.1 ≤ 103/1000 →
    Plate.drift p.H (pPhi+g.Y) z = 0

namespace Needle

variable [GenericAPI.SizeTheory] {z : Pt K}
variable (n : Needle a y p g)
include n

lemma test (hz : Pool a z) : Tune.Pass a z (p.back z) :=
  n.tune.test hz (n.reading.back_move (n.tune.shell hz).slit_mem n.neat)

lemma phi_price (hz : z ∈ band) (hr : Hall.radius z.1 ≤ 8) :
    Price 0 (pPhi (p.back z)) := by
  have s := (n.reading.back_move (band_subset_slit hz) n.neat).move
  have x (i : Fin 3) : Price 0 ((p.back z).1 i.succ) := by
    have pos : Price 0 (z.1 i.succ) := (Price.ofNat 8).of_abs_le
      ((Cone.component (Hall.spatialPart z.1) i).trans (hr.trans (le_abs_self _)))
    have d : Price 0 ((p.back z).1 i.succ - z.1 i.succ) :=
      Price.one.of_abs_le ((Cone.component_size _ i.succ).trans (s.trans
        (by linarith only [n.tune.tight_bound, le_abs_self (1:K)])))
    simpa using d.add pos
  have ξ := (mem_band.mp (n.reading.back_map.band_mem hz)).price
  rw [← zero_add (0:ℝ)]
  exact ((x 0).mul (ξ 1)).sub ((x 1).mul (ξ 0))

omit [GenericAPI.SizeTheory] in
lemma no_patch (hz : z ∈ slit) (r : ¬ Zone a y.X z.1) :
    (pPhi+g.Y) z = pPhi z := by
  have e : g.Y z = 0 := congrArg (fun t => t.2.2) (n.mosaic.support z hz r)
  rw [Pi.add_apply, e, add_zero]

theorem works [ArcTheory] [ElemTheory] :
    Compass a y p ((pPhi+g.Y) ∘ p.back) where
  conic := by
    intro x hx r hr
    rw [Function.comp_apply, n.reading.back_map.zoom_eq hx hr, Function.comp_apply,
      Pi.add_apply, Pi.add_apply, n.mosaic.correction.conic (n.reading.back_map.slit_mem hx) hr]
    simp only [pPhi, Hall.pPhi, zoom, Pi.smul_apply, smul_eq_mul]; ring
  hol z hz := by
    refine ((phi_hol.add (n.mosaic.correction.hol _ (n.reading.back_map.band_mem hz))).comp
      ((n.reading.back_map.hol hz).mono (disc_anti (by unfold W width; price [y.pos]))) ?_)
    intro x hx
    exact n.reading.back_map.preserves hz (gauge_nn _)
      (disc_anti (by unfold gauge width; price [y.pos]) hx)
  lifts := by
    have i : LiftsOn (fun z => z) band := LiftsOn.id
    have l : LiftsOn pPhi band :=
      ((i.fst.apply 1).mul (i.snd.apply 1)).sub ((i.fst.apply 2).mul (i.snd.apply 0))
    exact (l.add n.mosaic.correction.lifts).comp n.reading.back_map.lifts
      (fun _ => n.reading.back_map.band_mem)
  paid _ hz hr :=
    ((n.phi_price hz hr).mono (by price [y.pos])).add
      ((n.mosaic.correction.paid _ (n.reading.back_map.band_mem hz)).mono (by
        unfold gauge width; price [y.pos]))
  invariant _ hz :=
    (n.reading.drift (n.tune.shell hz).slit_mem
      ((show HolAt pPhi _ from ⟨0, phi_hol⟩).add
        (n.mosaic.correction.holAt_slit (n.test hz).cone.1))).trans
    (n.drift _ (n.test hz).cone (n.test hz).low)
  low _ hz := (n.test hz).distance.trans (n.mosaic.low _ (n.test hz).cone)
  edges z hz e := by
    rw [Function.comp_apply, n.no_patch (n.test hz).cone.1 (fun u => (n.test hz).edges e u.1)]
    exact (n.test hz).phi
  quiet z hz r i := by
    have h := (n.tune.shell hz).slit_mem
    rw [Function.comp_apply, (n.reading.still h i).1]
    exact n.no_patch h r

end Needle

theorem Credit.needle [Rules] [Theory] [AxK.Theory] [ArcTheory] [ElemTheory]
    {d : Date} {k : Hy Cache} {u : Grounds K}
    (c : Credit d a y k u g) (t : Tune a) (pos : 0 < y.X) :
    Needle a y (plate a y.X u g) g where
  tune := t
  mosaic := c.mosaic
  reading := (c.account.ready.works.valid 0).read
  neat := c.account.ready.neat 0
  drift := by
    intro z cone low
    let G := (1-g.cover) * base a y.X u
    have hz : z ∈ slit := cone.1
    have hf := c.mosaic.graph.holAt_slit hz
    have hg : HolAt G z := by
      have he : G = (plate a y.X u g).H - g.H := (add_sub_cancel_left _ _).symm
      rw [he]
      exact ((c.account.ready.works.valid 0).graph.holAt_slit hz).sub hf
    refine (overlay_drift hf hg (c.mosaic.correction.holAt_slit hz) ?_ ?_).trans
      (c.mosaic.integral z cone)
    · filter_upwards [eventually_slit hz] with y hy
      by_cases b : g.cover y = 1
      · left; simp [G, b]
      · exact .inr (c.mosaic.full y hy b)
    · have ax := c.palette.base_axial pos hz (low.trans
        (le_add_of_nonneg_right (inv_pos.mpr pos).le))
      intro θ
      simp only [G, Pi.mul_apply, Pi.sub_apply, Pi.one_apply,
        c.mosaic.axial z hz θ, ax θ]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive
