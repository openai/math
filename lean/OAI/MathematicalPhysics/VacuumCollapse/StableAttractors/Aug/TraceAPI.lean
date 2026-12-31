module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Branch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugInputAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds

/-!
# Monitoring paths and local branches

Packing CK records and estimating their norms by derivatives.
Grid knob input bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
public section
noncomputable section

open Set Filter
open scoped Topology
open Source (Config)

variable {c : Config} {s : Stage} {I : Set ℝ} {k : ℕ} {p q : Play c}

section
open Extensions

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : Set E} {f g : E → F}

/-- A CK record with the right values and jets on D. -/
structure Depicts (u : CKSpace k D F) (f : E → F) : Prop where
  jet (w : List ι) (hw : w.length ≤ k) : EqOn (u.jet w) (pds w f) D

namespace Depicts

variable {u v : CKSpace k D F} (hu : Depicts u f)

theorem of_val [Finite ι] (hc : closure (interior D) = D)
    (hf : COn k f D) (he : EqOn u.val f D) : Depicts u f := by
  constructor
  intro w hw
  have hi : EqOn (u.jet w) (pds w f) (interior D) := fun _ hx =>
    (u.jet_eq_pds w hw hx).trans (pds_congr w (he.eventuallyEq_of_mem
      (mem_interior_iff_mem_nhds.mp hx)))
  have hf' := hf.pds (l := 0) w (by rw [zero_add]; exact_mod_cast hw)
  have h := hi.of_subset_closure (u.good.continuousOn w)
    (hf'.continuousOn.mono hc.subset) subset_closure Subset.rfl
  rwa [hc] at h

include hu

theorem val : EqOn u.val f D := hu.jet [] (Nat.zero_le _)

theorem norm_le {r} (hr : 0 ≤ r) :
    ‖u‖ ≤ r ↔ ∀ w : List ι, w.length ≤ k → ∀ x ∈ D, ‖pds w f x‖ ≤ r :=
  ⟨fun h w hw x hx => hu.jet w hw hx ▸ (u.bound w x).trans h,
    fun h => u.norm_le_of_interior hr fun w hw x hx =>
      (hu.jet w hw (interior_subset hx)).symm ▸ h w hw x (interior_subset hx)⟩

theorem dist_le (hv : Depicts v g) {r} (hr : 0 ≤ r) :
    dist u v ≤ r ↔ ∀ w : List ι, w.length ≤ k → ∀ x ∈ D, dist (pds w f x) (pds w g x) ≤ r := by
  constructor
  · intro h w hw x hx
    rw [← hu.jet w hw hx, ← hv.jet w hw hx]
    exact (u.dist_jet_le ..).trans h
  intro h
  rw [dist_eq_norm]
  refine CKSpace.norm_le_of_interior _ hr fun w hw x hx => ?_
  rw [CKSpace.jet_sub, Pi.sub_apply, Pi.sub_apply, ← dist_eq_norm,
    hu.jet w hw (interior_subset hx), hv.jet w hw (interior_subset hx)]
  exact h w hw x (interior_subset hx)

end Depicts

/-- Compact trapping modulo one period gives bounded jets. -/
theorem ckOn_periodic [Finite ι] (hc : IsClosed D)
    (hf : COn k f D) {e} (h : Function.Periodic f e)
    {K} (hK : IsCompact K) (hs : K ⊆ D)
    (ht : ∀ x ∈ D, ∃ m : ℤ, x + m • e ∈ K) :
    CKOn k f D := by
  have hb : ∀ᶠ r : ℝ in atTop, ∀ w : List ι, w.length ≤ k →
      ∀ x ∈ D, ‖pds w f x‖ ≤ r := by
    apply (CKSpace.finite_words ι k).eventually_all.mpr
    intro w hw
    have hw' : 0 + (w.length : ℕ∞) ≤ k := by
      rw [zero_add]
      exact_mod_cast (show w.length ≤ k from hw)
    obtain ⟨c, hc⟩ := hK.exists_bound_of_continuousOn ((hf.pds w hw').continuousOn.mono hs)
    refine (eventually_ge_atTop c).mono fun _ hr x hx => ?_
    obtain ⟨m, hm⟩ := ht x hx
    rw [← (h.pds w).zsmul m x]
    exact (hc _ hm).trans hr
  obtain ⟨r, hb, hr⟩ := (hb.and (eventually_ge_atTop 0)).exists
  exact ⟨_, CKBd.of_cOn hr (fun x hx => hf x (closure_minimal interior_subset hc hx))
    (fun w hw x hx => hb w hw x (interior_subset hx))⟩

end

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Reports (a : Record c E s I k) (g : Tensor E) (z : ℝ → Desk c E) : Prop where
  field : Depicts a.1 g
  slots : Depicts a.2 z

theorem Stage.Valid.roll_time (hs : s.Valid) (t : ℝ) : ∃ m : ℤ, t + m • s.L ∈ s.block := by
  obtain ⟨m, h⟩ := (existsUnique_add_zsmul_mem_Ico hs.pos t 0).exists
  rw [zero_add] at h
  exact ⟨m, Ico_subset_Icc_self h⟩

theorem Stage.Valid.roll_event (hs : s.Valid) {x : X 4} (hx : x ∈ s.D) :
    ∃ m : ℤ, x + m • X.cons s.L 0 ∈ s.slab s.block :=
  let ⟨m, hm⟩ := hs.roll_time (x 0)
  ⟨m, (Function.Periodic.zsmul hs.periodic_D m x).mpr hx, hm⟩

namespace Record

variable {g : Tensor E} {z : ℝ → Desk c E}

theorem reports (hc₁ : closure (interior (s.slab I)) = s.slab I)
    (hc₂ : closure (interior I) = I)
    (hg : COn k g (s.slab I)) (hz : COn k z I)
    (hb : CKOn k g (s.slab I)) (hb' : CKOn k z I) :
    Reports (pack s I k g z) g z := by
  have hu : EqOn (pack s I k g z).1.val g (s.slab I) ∧ EqOn (pack s I k g z).2.val z I := by
    apply Classical.epsilon_spec (p := fun a : Record c E s I k =>
      EqOn a.1.val g (s.slab I) ∧ EqOn a.2.val z I)
    exact ⟨(_, _), hb.rep.mono hc₁.symm.subset, hb'.rep.mono hc₂.symm.subset⟩
  exact ⟨Depicts.of_val hc₁ hg hu.1, Depicts.of_val hc₂ hz hu.2⟩

theorem reports_icc (hs : s.Valid) {a b} (hab : a < b)
    (hg : COn k g (s.slab (Icc a b))) (hz : COn k z (Icc a b)) :
    Reports (pack s (Icc a b) k g z) g z := by
  have hc := hs.compact_slab (isCompact_Icc (a := a) (b := b))
  have h₁ := (hs.lip_Icc hab).closure_interior.trans hc.isClosed.closure_eq
  have h₂ : closure (interior (Icc a b)) = Icc a b := by
    rw [interior_Icc, closure_Ioo hab.ne]
  exact reports h₁ h₂ hg hz
    (CKOn.of_cOn (by rwa [h₁]) (by rwa [h₁]))
    (CKOn.of_cOn (by rw [h₂]; exact isCompact_Icc) (by rwa [h₂]))

theorem reports_periodic (hs : s.Valid)
    (hg : COn k g s.D) (hz : COn k z univ)
    (hp : Cyl.Periodic g s.L) (hp' : Function.Periodic z s.L) :
    Reports (pack s univ k g z) g z := by
  have e : s.slab univ = s.D := Set.ext fun _ => ⟨And.left, fun h => ⟨h, trivial⟩⟩
  refine reports ?_ (by rw [interior_univ, closure_univ]) (by rwa [e]) hz ?_
    (ckOn_periodic isClosed_univ hz hp' (K := s.block) isCompact_Icc
      (subset_univ _) (fun _ _ => hs.roll_time _))
  · rw [e]
    exact hs.lip.closure_interior.trans hs.closed.closure_eq
  rw [e]
  exact ckOn_periodic hs.closed hg hp (hs.compact_slab isCompact_Icc)
    (fun _ hx => hx.1) (fun _ => hs.roll_event)

end Record

theorem watch_le_mid : watch c ≤ mid c := by unfold watch mid; omega

namespace Play.Solves

variable (h : p.Solves)
include h

theorem G_reg : COn (mid c) p.G p.D := fun x hx =>
  (h.reg.g _ ⟨x, ⟨hx, trivial⟩, rfl⟩).comp x (h.charts.phi_reg _)

theorem G_periodic : Cyl.Periodic p.G p.L := by
  intro x
  rw [G, Function.comp_apply, h.charts.phi_shift_one]
  exact h.periodic.g _

variable (hs : p.Valid)
include hs

theorem trace (hk : k ≤ mid c) : Reports (p.trace p.toStage univ k) p.G p.slots :=
  have hk' : (k : ℕ∞) ≤ ↑(mid c) := by exact_mod_cast hk
  Record.reports_periodic hs (h.G_reg.lower hk') (h.reg.slots.lower hk')
    h.G_periodic h.periodic.slots

theorem monitor : Reports (p.monitor p.toStage) p.G p.slots :=
  h.trace hs watch_le_mid

theorem monitor_le_iff {r : ℝ} (hr : 0 ≤ r) :
    ‖p.monitor p.toStage‖ ≤ r ↔
      (∀ w : List (Fin 4), w.length ≤ watch c → ∀ x ∈ p.D, ‖pds w p.G x‖ ≤ r) ∧
      (∀ w : List Unit, w.length ≤ watch c → ∀ t, ‖pds w p.slots t‖ ≤ r) := by
  have a := h.monitor hs
  rw [Prod.norm_def, max_le_iff, a.field.norm_le hr, a.slots.norm_le hr]
  simp only [Stage.slab, mem_univ, and_true, mem_ofPred_eq, forall_true_left]

theorem delta_le_iff (hq : q.Solves) (he : q.toStage = p.toStage) {r : ℝ} (hr : 0 ≤ r) :
    p.delta q ≤ r ↔
      (∀ w : List (Fin 4), w.length ≤ watch c → ∀ x ∈ p.D, dist (pds w p.G x) (pds w q.G x) ≤ r) ∧
      (∀ w : List Unit, w.length ≤ watch c → ∀ t, dist (pds w p.slots t) (pds w q.slots t) ≤ r) := by
  have a := h.monitor hs
  have b := hq.monitor (by rwa [he])
  rw [he] at b
  rw [delta, Prod.dist_eq, max_le_iff, a.field.dist_le b.field hr, a.slots.dist_le b.slots hr]
  simp only [Stage.slab, mem_univ, and_true, mem_ofPred_eq, forall_true_left]

end Play.Solves

namespace Play.Twin

theorem slots (h : p.Twin q) : p.slots = q.slots :=
  funext (fun t => h.same.slots (mem_univ t))

theorem phi (h : p.Twin q) : p.phi = q.phi := by
  unfold Play.phi Play.pose
  rw [h.slots]

theorem iff : p.Twin q ↔ p.toStage = q.toStage ∧ p.feed = q.feed ∧
    p.slots = q.slots ∧ EqOn p.G q.G p.D := by
  constructor
  · intro h
    refine ⟨h.stage, h.feed, h.slots, fun x hx => ?_⟩
    rw [Play.G, Play.G, ← h.phi]
    exact h.same.g ⟨x, ⟨hx, trivial⟩, rfl⟩
  rintro ⟨hs, hf, hz, hg⟩
  refine ⟨hs, hf, fun t _ => congrFun hz t, ?_⟩
  rintro _ ⟨x, ⟨hx, _⟩, rfl⟩
  have e : p.phi = q.phi := by unfold Play.phi Play.pose; rw [hz]
  exact (hg hx).trans (congrArg _ (congrFun e.symm x))

theorem refl (p : Play c) : p.Twin p :=
  iff.mpr ⟨rfl, rfl, rfl, eqOn_refl ..⟩

theorem symm (h : p.Twin q) : q.Twin p :=
  iff.mpr ⟨h.stage.symm, h.feed.symm, h.slots.symm,
    by rw [← h.stage]; exact (iff.mp h).2.2.2.symm⟩

theorem trans {r : Play c} (h : p.Twin q) (j : q.Twin r) : p.Twin r :=
  iff.mpr ⟨h.stage.trans j.stage, h.feed.trans j.feed, h.slots.trans j.slots,
    ((iff.mp h).2.2.2).trans (by rw [h.stage]; exact (iff.mp j).2.2.2)⟩

end Play.Twin

theorem Play.Solves.twin_iff (h : p.Solves) (hs : p.Valid) (hq : q.Solves)
    (he : q.toStage = p.toStage) (hf : q.feed = p.feed) :
    p.Twin q ↔ p.delta q = 0 := by
  have a := h.monitor hs
  have b := hq.monitor (by rwa [he])
  rw [he] at b
  rw [Twin.iff, delta, dist_eq_zero]
  constructor
  · rintro ⟨_, _, hz, hg⟩
    exact Prod.ext
      (CKSpace.ext ((a.field.val.trans ((hg.mono (fun _ hx => hx.1)).trans
        b.field.val.symm)).mono interior_subset))
      (CKSpace.ext (((a.slots.val.trans (fun _ _ => congrFun hz _)).trans
        b.slots.val.symm).mono interior_subset))
  intro h
  rw [h] at a
  exact ⟨he.symm, hf.symm, funext (fun t => (a.slots.val.symm.trans b.slots.val) (mem_univ t)),
    fun _ hx => (a.field.val.symm.trans b.field.val) ⟨hx, trivial⟩⟩

namespace Grid.Works

variable {n : ℕ} {g : Grid c n} (hg : g.Works p)

private theorem expansion (g : Grid c n) (z : X n) :
    g.knob z = fun x => ∑ i, z i • g.knob (axis _ i) x := by
  conv_lhs => rw [← Axes.expansion z, map_sum]
  simp_rw [map_smul]
  funext x
  exact Finset.sum_apply ..

include hg

/-- Uniform support away from the axis. -/
theorem off_box :
    ∃ B, IsCompact B ∧ (∀ x ∈ B, X.tail x ≠ 0) ∧ ∀ z, tsupport (g.knob z) ⊆ B := by
  have hc := isCompact_iUnion (fun i => (hg.valid (axis _ i)).compact)
  refine ⟨_, hc, fun x hx => ?_, fun z => closure_minimal (fun x hx => ?_) hc.isClosed⟩
  · obtain ⟨i, h⟩ := mem_iUnion.mp hx
    exact (hg.valid _).offAxis x h
  · by_contra h
    apply hx
    rw [expansion g z]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have he : g.knob (axis _ i) x = 0 :=
      not_ne_iff.mp fun he => h (mem_iUnion.mpr ⟨i, subset_closure he⟩)
    rw [he, smul_zero]

theorem box : ∃ B, Box B ∧ ∀ z, tsupport (g.knob z) ⊆ B := by
  obtain ⟨B, hc, ho, hs⟩ := hg.off_box
  exact ⟨B, Box.of_axis hc ho, hs⟩

theorem knob_profile_bd (k : ℕ) : ∃ C : ℝ, ∀ z, CBd k (g.knob z) (C * ‖z‖) := by
  choose c hc using fun i => (hg.valid (axis _ i)).cBd k
  refine ⟨∑ i, c i, fun z => ?_⟩
  rw [expansion, mul_comm, Finset.mul_sum]
  exact CBd.sum _ (f := fun i x => z i • g.knob (axis _ i) x) fun i _ =>
    ((hc i).const_smul (z i)).mono
      (mul_le_mul_of_nonneg_right (norm_le_pi_norm z i) (hc i).nonneg)

theorem knob_bd {B} (hs : ∀ z, tsupport (g.knob z) ⊆ B) (h : ℕ) :
    ∃ M : ℝ, ∀ z, Feed.Bound c B h (M * ‖z‖) (g.control z) := by
  obtain ⟨M, hM⟩ := hg.knob_profile_bd (profileReg c)
  exact ⟨M, fun z => ⟨norm_zero.le.trans (hM z).nonneg, hs z, hM z,
    CBd.zero.mono (hM z).nonneg⟩⟩

end Grid.Works

theorem Play.Host.candidate (h : p.Host) : p.Candidate := ⟨h.solves, h.data⟩

theorem Near.refl (hp : p.Host) : Near p p :=
  ⟨Ev.all rfl, Ev.all hp.candidate,
    by unfold Play.delta; simp only [dist_self]; exact tendsto_const_nhds,
    Or.inr (Ev.all rfl), Ev.all hp.feed.profile, ∅, 0,
    Box.empty, tendsto_const_nhds, Ev.all (by rw [sub_self]; exact Feed.Bound.zero)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
