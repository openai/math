module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPush
import all OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsGlobalCap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RRays

/-!
# A visible slice

In any retarded spacetime, a past set with compact complement on all smooth Cauchy
hypersurfaces contains one such hypersurface. We work in the past collar and use arbitrarily
thin barrier sections of News.Global.Cap (also a few internal lemmas on these sections).

Along one such section, points with sufficiently high collar time are visible by compactness.
We can signal to them from a neighborhood of each past-scri point: follow the scri generator
to high times, peel off to the interior, then hit the section. Make a thinner section in this
visible neighborhood.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area

set_option autoImplicit false

noncomputable section

open SmoothBranching
open Set Filter SmoothBranching.News SmoothBranching.NP
open scoped Topology ContDiff Matrix

variable {M : Mfd 4} {g : Lor M} {U A : Set M} {n : News} {X : News.Collar}
  {L : V 4 → ℝ} {e : V 4 → M}

namespace Early

variable {x y : V 4}

section
variable [Lor.PathTheory] [Lor.LimitAPI] (h : Thin g U X L e n)
include h

private lemma slice : Slice g U (e '' sectionSet L) := by
  refine ⟨h.cauchy, ?_⟩
  let t := fun z : V 4 => z 0
  let F := fun z => L z + t z - topTime
  have cd z (hz : z ∈ collar L) : CdAt (flat 4) line ∞ F z :=
    (cdAt_iff_contDiffAt (flat 4) line).mpr (((h.barrier.cd _ hz.1.2).add
      (contDiff_apply ℝ ℝ 0).contDiffAt).sub contDiffAt_const)
  have temp z (hz : z ∈ collar L) : X.lor.TemporalAt F z := by
    have a := h.temporalL z hz
    have b := h.temporalT z hz
    refine ⟨(cd z hz).of_le (by simp), fun v hv hn => ?_⟩
    have jac' : jac (flat 4) line F z = _ :=
      (((a.cdAt.hasJacAt le_rfl).add (b.cdAt.hasJacAt le_rfl)).sub hasJacAt_const).jac
    rw [jac', sub_zero, Matrix.add_mulVec]
    exact add_pos (a.pos v hv hn) (b.pos v hv hn)
  let i := Function.invFunOn e (collar L)
  have hi := h.iso.invFunOn
  have ei := h.iso.injOn.leftInvOn_invFunOn
  intro a ha
  have hz : a ∈ e '' collar L := image_mono (fun _ hx => hx.1) ha
  refine ⟨F ∘ i, (cd _ (hi.mapsTo hz)).comp a ?_,
    hi.pull_temporalAt hz (temp _ (hi.mapsTo hz)), ?_⟩
  · simpa using hi.cdAt hz
  · filter_upwards [hi.isOpen.mem_nhds hz]
    intro b hb
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Function.comp_apply, show i (e x) = x from ei hx.1]
      exact sub_eq_zero.mpr hx.2
    · obtain ⟨x, hx, rfl⟩ := hb
      rw [Function.comp_apply, show i (e x) = x from ei hx]
      exact fun hy => ⟨x, ⟨hx, sub_eq_zero.mp hy⟩, rfl⟩

/-- Points below section with sufficiently high t are visible. -/
private lemma high (past : g.PastSet U A) (comp : IsCompact (e '' sectionSet L \ A)) :
    ∃ T < topTime, ∀ z ∈ collar L, T < z 0 → L z + z 0 < topTime → e z ∈ A := by
  let K := e '' sectionSet L \ A
  let i := Function.invFunOn e (collar L)
  let τ := fun a => i a 0
  have hi := h.iso.invFunOn
  have sub : K ⊆ e '' collar L := sdiff_subset.trans (image_mono (fun _ hx => hx.1))
  have ct : ContinuousOn τ K :=
    (continuous_apply 0).comp_continuousOn (hi.continuousOn.mono sub)
  obtain ⟨T, lt, bound⟩ : ∃ T < topTime, ∀ a ∈ K, τ a ≤ T := by
    rcases K.eq_empty_or_nonempty with ha | ha
    · rw [ha]
      obtain ⟨t, ht⟩ := exists_lt topTime
      exact ⟨t, ht, fun _ hb => hb.elim⟩
    · obtain ⟨a, ha, hb⟩ := comp.exists_isMaxOn ha ct
      exact ⟨τ a, (hi.mapsTo (sub ha)).1.2, fun _ hh => hb hh⟩
  refine ⟨T, lt, fun z hz ht hs => ?_⟩
  obtain ⟨p, hp, rfl⟩ := h.good.exists_line h.barrier.collar_open hz
  obtain ⟨s, hs'⟩ := h.meets_from hp hs.le
  have pos : 0 < s := by
    by_contra! sn
    have c := hp.causal sn
    exact hs.not_ge (hs'.2.ge.trans (add_le_add (c.temporal_le h.temporalL)
      (c.temporal_le h.temporalT)))
  apply past (h.iso.map_causal (hp.causal pos.le))
  by_contra hn
  have b := bound _ ⟨mem_image_of_mem e hs', hn⟩
  dsimp [τ, i] at b
  rw [h.iso.injOn.leftInvOn_invFunOn hs'.1] at b
  exact ht.not_ge (((hp.causal pos.le).temporal_le h.temporalT).trans b)

end

/-! ## Signal along scri -/

private def unphys (X : News.Collar) : Lor (flat 4) := ⟨fun z => Cone.ofSlice (X.g z)⟩

variable [Lor.PathTheory]

private lemma forward {D : Set (V 4)} (h : Thin g U X L e n)
    (hd : ∀ z ∈ D, z 0 < topTime ∧ L z < 1)
    (c : (unphys X).Causal D x y) (xc : x ∈ NP.collar L) :
    X.lor.Causal (NP.collar L) x y := by
  have transfer {a b} (ab : (unphys X).Causal (NP.collar L) a b) :
      X.lor.Causal (NP.collar L) a b := by
    refine ab.map (F := id) (mapsTo_id _) (fun _ _ => ?_) ?_
    · exact (cdAt_iff_contDiffAt (flat 4) (flat 4)).mpr contDiffAt_id
    · intro z hz v hv
      rw [jac_id, Matrix.one_mulVec]
      exact (h.valid.causal_iff (News.subset_body h.barrier hz) v).mpr hv
  refine transfer (c.restrict fun z xz _ => ?_)
  obtain ⟨b, b0, bx⟩ := exists_between (h.barrier.pos x xc.1)
  let W := {z ∈ NP.collar L | b < L z}
  have cl {v} (vd : v ∈ D) (vw : v ∈ closure W) : v ∈ NP.collar L := by
    have ht := (hd v vd).1
    have hr : rad (sp v) ≤ v 0 := closure_minimal (fun _ hx => hx.1.1.1.le)
      (isClosed_le (continuous_rad.comp continuous_sp) (continuous_apply 0)) vw
    refine ⟨⟨lt_of_le_of_ne hr ?_, ht⟩, (hd v vd).2⟩
    intro eq
    have vb : L v < b := (h.barrier.zero v ⟨eq, ht⟩).trans_lt b0
    exact mem_closure_iff_frequently.mp vw
      (((h.barrier.cd v ht).continuousAt.eventually (gt_mem_nhds vb)).mono
        fun _ he hw => he.asymm hw.2)
  have op : IsOpen W := isOpen_iff_mem_nhds.mpr fun v hv =>
    inter_mem (h.barrier.collar_open.mem_nhds hv.1)
      ((h.barrier.cd v hv.1.1.2).continuousAt (lt_mem_nhds hv.2))
  by_contra zn
  obtain ⟨a, af, xa, _⟩ := xz.exit op ⟨xc, bx⟩ (fun zw => zn zw.1)
  have xa' := transfer (xa.mono (fun _ hv => cl hv.1 hv.2))
  exact af.2 (op.interior_eq.ge ⟨xa'.right_mem,
    bx.trans_le (xa'.temporal_le h.temporalL)⟩)

private lemma signal {T : ℝ} (lt : T < topTime) (vld : X.Valid n) (hx : x ∈ scri) :
    ∃ y ∈ scri, T < y 0 ∧ (unphys X).Causal scri x y := by
  obtain ⟨s, hs, st⟩ := exists_between (max_lt lt hx.2)
  obtain ⟨ts, xs⟩ := max_lt_iff.mp hs
  have x0 : 0 ≤ x 0 := (rad_nonneg _).trans hx.1.le
  obtain ⟨v, v0, vr, vx⟩ : ∃ v : V 4, v 0 = 1 ∧ rad (sp v) = 1 ∧ x 0 • v = x := by
    by_cases hn : x = 0
    · subst x
      exact ⟨tx 1 (Pi.single 0 1), tx_zero _ _, by rw [sp_tx]; simp [rad], zero_smul ℝ _⟩
    · have xp := Face.pos hx hn
      exact ⟨(x 0)⁻¹ • x, inv_mul_cancel₀ xp.ne', by
        rw [sp_smul, rad_smul, abs_of_pos (inv_pos.mpr xp), hx.1, inv_mul_cancel₀ xp.ne'],
        smul_inv_smul₀ xp.ne' x⟩
  let p (t : ℝ) := t • v
  have p0 t : p t 0 = t := by change t * v 0 = t; rw [v0, mul_one]
  have dp t : HasDerivAt p v t := by simpa using (hasDerivAt_id' t).smul_const v
  have pm : MapsTo p (Icc (x 0) s) scri := by
    intro t ht
    refine ⟨?_, (p0 t).trans_lt (ht.2.trans_lt st)⟩
    rw [p0]; unfold p
    rw [sp_smul, rad_smul, abs_of_nonneg (x0.trans ht.1), vr, mul_one]
  have pc : (unphys X).CausalOn p (Ioo (x 0) s) := by
    refine .of_deriv (fun t _ => (dp t).differentiableAt) (fun t ht => ?_)
    have tp := x0.trans_lt ht.1
    have tm := pm (Ioo_subset_Icc_self ht)
    rw [(dp t).deriv]
    refine (vld.sliced _ (vld.sub tm)).causal_iff.mpr ⟨?_, zero_le_one.trans v0.ge⟩
    have tn : p t ≠ 0 := fun e => tp.ne (by simpa only [e, Pi.zero_apply] using (p0 t))
    obtain ⟨a, ha, za⟩ := vld.parametrizes.bij.2.2 (show p t ∈ scri \ {0} from ⟨tm, tn⟩)
    have eq : v = t⁻¹ • X.z a := by rw [za]; exact (inv_smul_smul₀ tp.ne' v).symm
    have eq' := eq.trans (congrArg (t⁻¹ • ·) (Face.radial_pd0 vld.parametrizes ha))
    rw [← za, eq', smul_smul, bil_smul_left, bil_smul_right, (vld.generator ha).1,
      mul_zero, mul_zero]
  have cl := (pc.of_Ioo fun t _ => (dp t).continuousAt.continuousWithinAt).causal xs.le pm
  rw [show p (x 0) = x from vx] at cl
  exact ⟨_, cl.right_mem, (p0 s).symm ▸ ts, cl⟩

variable [Lor.LimitAPI] [Lor.PushAPI]

private lemma near (h : Thin g U X L e n) (past : g.PastSet U A)
    (comp : ∀ S, Slice g U S → IsCompact (S \ A))
    (hx : x ∈ scri) : ∀ᶠ z in 𝓝 x, z ∈ inside → e z ∈ A := by
  obtain ⟨T, lt, vis⟩ := high h past (comp _ (slice h))
  obtain ⟨y, hy, ty, xy⟩ := signal lt h.valid hx
  let D := {z ∈ X.U | z 0 < topTime ∧ L z < 1 ∧ L z + z 0 < topTime}
  have op : IsOpen D := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro z ⟨zu, zt, zl, zs⟩
    have a := (h.barrier.cd z zt).continuousAt
    have b : ContinuousAt (fun z : V 4 => z 0) z := (continuous_apply _).continuousAt
    exact inter_mem (h.valid.isOpen.mem_nhds zu) (inter_mem (b (gt_mem_nhds zt))
      (inter_mem (a (gt_mem_nhds zl)) ((a.add b) (gt_mem_nhds zs))))
  have reg : (unphys X).Regular 1 D :=
    ((Lor.regular_ofSlice h.valid.sliced h.valid.isOpen h.valid.cdG).of_le (by simp)).mono
      op fun _ hz => hz.1
  have good := reg.toGoodOn
  have sub : scri ⊆ D := by
    intro z hz
    refine ⟨h.valid.sub hz, hz.2, ?_⟩
    rw [h.barrier.zero z hz, zero_add]
    exact ⟨zero_lt_one, hz.2⟩
  obtain ⟨w, yw, tw⟩ := ((good.frequent_chron (op.mem_nhds (sub hy))).1.and_eventually
    ((continuous_apply 0).continuousAt.eventually (lt_mem_nhds ty))).exists
  have xw := reg.pushUp.right (xy.mono sub) yw
  filter_upwards [xw.eventually_left good op] with z zw zi
  have cl := forward h (fun _ hz => ⟨hz.2.1, hz.2.2.1⟩) (zw.causal good)
    ⟨zi, zw.left_mem.2.2.1⟩
  exact past (h.iso.map_causal cl) (vis w cl.right_mem tw zw.right_mem.2.2.2)

end Early

public lemma visible [Lor.PathTheory] [Lor.LimitAPI] [Lor.PushAPI]
    (ret : g.Retarded U n) (past : g.PastSet U A)
    (comp : ∀ S, Slice g U S → IsCompact (S \ A)) :
    ∃ S, Slice g U S ∧ S ⊆ A := by
  obtain ⟨X, e, ⟨h, _⟩, _⟩ := ret
  have v := h.collar
  obtain ⟨L, b⟩ := (v.barrier_geometry v.isOpen v.sub Subset.rfl).exists_barrier
  let D := X.U ∩ interior {z | z ∈ inside → e z ∈ A}
  have sub : scri ⊆ D := fun _ hx =>
    ⟨v.sub hx, mem_interior_iff_mem_nhds.mpr (Early.near (h.thin b) past comp hx)⟩
  obtain ⟨P, t⟩ := (v.barrier_geometry (v.isOpen.inter isOpen_interior) sub
    inter_subset_left).exists_barrier
  have t' : IsBarrier X.g X.U P := { t with mem := fun z hz hl => (t.mem z hz hl).1 }
  refine ⟨_, Early.slice (h.thin t'), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have : z ∈ {z | z ∈ inside → e z ∈ A} :=
    interior_subset (t.collar_subset hz.1).2
  exact this hz.1.1

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area
