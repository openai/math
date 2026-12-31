module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.RSea
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRContinuation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGlueLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Opt.QOpticsFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.RAttachInstall -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.RBand -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRBridgeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Far.OK

-- internal

/-!
# Extending through the far horizon

Apply the single-attachment theorem of `Attach.Install` to an entire
far strip (not just a.e. crossing). Its pre part is identified by `water`
with a portion of the bridge right up to and including a patch of its
edge. Past the edge we use the continuation of the far metric.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Bridge.Sea

set_option autoImplicit false
noncomputable section

open Set
open Cyl (rad)

variable {S : ST} {B : Bridge S} {base : Set S} {J : ℕ} {P : CollapsePatch S}
  {ev : S → ℝ → Prop} {F : Far} {d : ℝ} {water : X 4 → B.world}

-- begin internal

section

variable {x : X 4} (sea : B.Sea base P J ev F d water)

private abbrev port (_ : B.Sea base P J ev F d water) : Attachment B :=
  ⟨F.strip d, fun x => ret x + 1, water⟩

private theorem zero : sea.port.d x = 0 ↔ rad x = 1 := by
  change -rad x + 1 = 0 ↔ _
  rw [neg_add_eq_zero]

private theorem le : sea.port.d x ≤ 0 ↔ 1 ≤ rad x := by
  change -rad x + 1 ≤ 0 ↔ _
  rw [add_comm, ← sub_eq_add_neg, sub_nonpos]

private theorem incl_sub (F : Far) : F.incl ⊆ F.region preBand :=
  fun _ h => ⟨⟨h.1.1.le, h.1.2⟩, h.2⟩

private theorem domain_sub (hx : x ∈ F.strip d) : x ∈ F.domain d :=
  (niceBand_wide d).far_domain ⟨⟨hx.1.1.le, hx.1.2⟩, hx.2⟩

private theorem incl_subW : F.incl ⊆ sea.port.W :=
  fun _ h => ⟨h.1, (sub_lt_self _ sea.far.d_pos).trans_le h.2⟩

private theorem pre : sea.port.pre = F.incl :=
  Set.Subset.antisymm
    (fun _ h => ⟨h.1.1, sea.le.mp h.2⟩)
    (fun _ h => ⟨sea.incl_subW h, sea.le.mpr h.2⟩)

private theorem neg : sea.port.neg = F.strip 0 := by
  ext x
  change (_ ∧ -rad x + 1 < 0) ↔ _ ∧ 1 - 0 < rad x
  rw [add_comm, ← sub_eq_add_neg, sub_neg, sub_zero]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨sea.incl_subW ⟨h.1, h.2.le⟩, h.2⟩⟩

include sea

private theorem optical (hx : x ∈ F.strip d) : Opt.Form x (F.g x) :=
  sea.far.optical_g (domain_sub hx) hx.1.2

private theorem portRegion : sea.port.Region F.g where
  openW := (isOpen_Ioo.preimage (continuous_apply 0)).inter
    ((isOpen_wideBand d).preimage (X.tailL 3).continuous)
  reg _ hx := (sea.far.metric (domain_sub hx) hx.1.2).reg.of_le (by decide)
  temporal _ hx := sea.far.temporal (domain_sub hx) hx.1.2
  depth _ hx := (Opt.contDiffAt_ret (sea.optical hx).ret_neg).add contDiffAt_const
  null x hx := by
    have o := sea.optical hx.1
    have e : (fun i => pd i sea.port.d x) = Opt.du x := by
      ext i
      change fderiv ℝ (fun y => ret y + 1) x _ = fderiv ℝ ret x _
      rw [fderiv_add_const]
    rw [e, o.raise_du, neg_smul, neg_neg]
    refine Lightlike.smul ⟨o.L_L, ?_⟩ (inv_pos.mpr o.f_pos)
    simpa [dtCov, Opt.L] using neg_pos.mpr o.ret_neg

private theorem sound : sea.port.Sound F.g 0 J where
  toRegion := sea.portRegion
  vacuum _ hx := by rw [zero_smul]; exact sea.far.vac_g (domain_sub hx) hx.1.2
  level := sea.level_far
  piece := by
    have n := niceBand_pre sea.far.d_pos
    have pc : (ST.coord sea.port.pre F.g).Piece (F.world preBand) 40 id :=
      ST.pieceCoordIncl sea.portRegion.thick (n.far_thick F)
        (sea.pre.subset.trans (incl_sub F))
    exact ⟨sea.closedPiece.toPiece.comp pc sea.portRegion.preReg (sea.far.regular n)
      sea.reg (by decide), sea.pre.symm ▸ sea.open_far⟩
  edge _ hx := by
    rw [sea.pre] at hx
    exact (sea.edge_far _ (incl_sub F hx)).trans sea.zero.symm

private theorem trimmed : sea.port.Trimmed where
  meets := by
    obtain ⟨t, ht⟩ := Set.nonempty_Ioo.mpr (neg_lt_zero.mpr sea.far.gate_pos)
    let x : X 4 := X.cons t (Pi.single 0 1)
    have r : rad x = 1 := by simp [rad, x, len_single]
    exact ⟨x, sea.incl_subW ⟨ht, r.ge⟩, sea.zero.mpr r⟩
  connects x h := by
    -- Connect outward radially.
    let r (u : ℝ) := X.cons (x 0) (u • X.tail x)
    have cr : Continuous r := (X.consEquiv 3).continuous.comp
      (continuous_const.prodMk (continuous_id.smul continuous_const))
    have lr u (hu : 1 ≤ u) : rad (r u) = u * rad x := by
      simp [r, rad, len_smul, abs_of_pos (zero_lt_one.trans_le hu)]
    have pos := (sub_pos.mpr sea.far.d_lt).trans h.2
    refine ⟨r '' Ici 1, ?_, ⟨1, self_mem_Ici, by simp [r]⟩,
      isPreconnected_Ici.image _ cr.continuousOn, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨h.1, by rw [lr u hu]; exact h.2.trans_le (le_mul_of_one_le_left pos.le hu)⟩
    · obtain ⟨u, hmax⟩ := exists_gt (max 1 (1 / rad x))
      obtain ⟨hu, hu'⟩ := max_lt_iff.mp hmax
      rw [sea.neg]
      exact ⟨_, ⟨u, hu.le, rfl⟩, h.1, by rw [sub_zero, lr u hu.le]; exact (div_lt_iff₀ pos).mp hu'⟩
  convex := by
    -- Closed-pre strip goes forward into itself; off-edge goes backward into itself.
    rintro _ y _ ⟨x, hx, rfl⟩ ⟨z, hz, rfl⟩ hxy hyz
    have px := sea.port.neg_pre hx
    rw [sea.pre] at px
    obtain ⟨w, pw, rfl, le⟩ := sea.future (incl_sub F px) hxy
    have wi : w ∈ F.incl := ⟨⟨px.1.1.trans_le le, pw.1.2⟩, pw.2⟩
    rw [← sea.pre] at wi
    have inside := sea.inside hyz (sea.sound.inside hz)
    exact ⟨w, ⟨wi.1, wi.2.lt_of_ne (mt (sea.sound.edge _ wi).mpr inside.2)⟩, rfl⟩

end

-- end internal

/-- Extend along the whole far strip. -/
public theorem attach (sea : B.Sea base P J ev F d water)
    (hJ : 200 ≤ J) (h : S.Stage base 0 J) :
    ∃ (e : Continuation S) (place : X 4 → e.T),
      e.Good base 0 J ∧
      (ST.coord (F.strip d) F.g).OpenPiece e.T 40 place ∧
      EqOn place (e.incl ∘ B.into ∘ water) (F.strip 0) ∧
      (∀ x ∈ F.strip d, place x ∈ e.old ↔ x ∈ F.strip 0) ∧
      e.old ∪ place '' F.strip d = e.T.pts ∧
      ∀ x ∈ F.strip d, rad x = 1 →
        place x ∈ e.horizon base ∧
        ∀ p τ, ev p τ → e.T.Lt (e.incl p) (place x) := /-impl-/ by
  obtain ⟨e, f, g, r, c, t⟩ := attachOne hJ h sea.toPortal sea.sound sea.trimmed
  rw [← sea.neg]
  refine ⟨e, f, g, r.piece, r.agree, fun x hx => (r.old x hx).trans
    ⟨fun m => ⟨hx, m⟩, fun m => m.2⟩, c, ?_⟩
  intro x hx hr
  have hf : x ∈ sea.port.front := ⟨hx, sea.zero.mpr hr⟩
  refine ⟨(r.horizon x hx).mpr hf.2, fun p τ hp => ?_⟩
  obtain ⟨q, -, rfl, hlt⟩ := sea.send p τ hp
  exact t x hf q (hlt _ (sea.sound.at_edge hf))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Bridge.Sea
