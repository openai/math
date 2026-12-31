module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.CausalVariationFiniteAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Barrier.SeedAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalSignal

/-!
# Extracting a seed

Proof of the starting lemmas in `SeedAPI`.

* A dark point in the early retained region can reach the seam: otherwise
  a timelike path out must either reach Scri, or reach the Cauchy horizon
  (whence we can reach the seam), or run out through the tip (again
  allowing a signal to the seam).
* A trap in the retained region must be dark by backward propagation on
  retained Scri; we would otherwise be able to send a signal from the trap
  to arbitrarily early times on Scri.
* It must also meet the early region, by the same reasoning applied on
  the full late region.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Barrier

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Matrix ContDiff

section
open SmoothBranching

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

open SmoothBranching.Lor

variable {S : Scene} {K : Set S.N}

lemma seam [PathTheory] [PushAPI] [LimitAPI] (h : S.Retain) (hm : S.Morning) (hr : CHReach S)
    (x) (hx : x ∈ S.R ∩ S.E) (dark : ∀ y ∈ S.D ∩ S.scri, ¬ S.h.Chron S.A x y) :
    ∃ y ∈ S.R ∩ S.G, S.h.Causal S.R x y := by
  by_contra! no
  -- Could not get to CH with a strict head start.
  have noCH (y) (hy : y ∈ S.CH) (c : S.h.Chron S.A x y) : False := by
    obtain ⟨z, hz, cy⟩ := hr.reaches _ hy
    have cz := h.outflow.pushUp.left c cy
    obtain ⟨p, ⟨hpG, hpR⟩, cp⟩ := ((mem_closure_iff_frequently.mp hz.1).and_eventually
      (eventually_nhdsWithin_iff.mp (h.outflow.eventually_right cz))).exists
    exact no p ⟨hpR, hpG⟩ (h.pastR.causal ((cp (h.RA hpR)).causal h.goodOn) hpR)
  -- Follow a path with strict head start.
  have hg := h.goodOn.mono h.RA
  obtain ⟨y, cy⟩ := (hg.frequent_chron (h.openR.mem_nhds hx.1)).1.exists
  obtain ⟨p, hp, rfl⟩ := hg.exists_ray h.openR cy.right_mem
  have ca := cy.mono h.RA
  have cp {t} (ht : 0 ≤ t) : S.h.Chron S.A x (p t) :=
    h.outflow.pushUp.left ca ((hp.causal le_rfl ht).mono h.RA)
  -- Always early; no limit point can be endpoint.
  have mp : MapsTo p (Ici 0) S.E0 := by
    intro t ht
    have hpt := hp.mapsTo ht
    have c := (cp ht).causal h.goodOn
    rcases c.right_mem with he | hl
    · exact (S.D_early he).mp hpt.1
    obtain ⟨z, hz, c₁, c₂⟩ := h.causal_split c hx.2 hl
    have hzR := h.pastR (c₂.mono S.LA) hpt
    exact (no z ⟨hzR, hz⟩ (h.pastR.causal (c₁.mono S.EA) hzR)).elim
  have nl (q) (hq : q ∈ S.E) (l : Tendsto p atTop (𝓝 q)) : False := by
    have cq := LimitAPI.causal_upper hp.causalOn (ordConnected_Ici)
      (mp.mono_right h.E0A) self_mem_Ici (by rw [upperEnd_Ici]; exact l) (S.EA hq)
    have cxq := h.outflow.pushUp.left ca cq
    have hcl := mem_closure_of_tendsto l ((eventually_ge_atTop 0).mono fun _ h => mp h)
    by_cases he : q ∈ S.E0
    · exact dark q ⟨S.E0D he, S.EA hq, fun hw => hp.future _ ⟨S.E0D he, hw⟩ l⟩ cxq
    · exact noCH q ⟨⟨hcl, hq⟩, he⟩ cxq
  -- Tip would give access too.
  have ht : S.IsTip p :=
    ⟨⟨hp.causalOn, mp, fun _ hy => nl _ (h.subE0 hy)⟩, nl⟩
  obtain ⟨t, ht, _, ct⟩ := ((eventually_ge_atTop 0).and (hm.tip_reaches _ ht)).exists
  obtain ⟨z, hz⟩ := hr.nonempty
  exact noCH z hz.1 ((cp ht).trans (ct z hz))

variable {d : Deck S} {θ : sph 2} {t a : ℝ}

lemma dom (d : Deck S) (p) : p ∈ d.bondi.dom := WithTop.coe_lt_top _

lemma on_scri (h : d.Ok) (p) : d.e p ∈ S.scri :=
  let ⟨hy, hy'⟩ := h.frame.mem (dom d p)
  ⟨hy, fun hw => hy' ⟨hy, hw⟩⟩

lemma label (h : d.Ok) {y} (hy : y ∈ S.scri) : ∃ t θ, d.e (t, θ) = y := by
  obtain ⟨⟨t, θ⟩, _, e⟩ := h.frame.image.symm.subset
    (show y ∈ S.full.D \ S.full.P from ⟨hy.1, fun hx => hy.2 hx.2⟩)
  exact ⟨t, θ, e⟩

lemma face_curve (h : d.Ok) (θ : sph 2) (t : ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ HasVelAt S.N (fun s => d.e (s, θ))
      (r • grad S.h S.Ω (d.e (t, θ))) t := by
  have hp := dom d (t, θ)
  have hv := h.frame.velocity hp
  have hs := h.frame.scale_pos _ hp
  refine ⟨_, (inv_pos.2 hs).le, ?_⟩
  change HasVelAt _ _ (_ • S.full.normal (d.bondi.e (t, θ))) _
  rw [← h.frame.normalization _ hp, inv_smul_smul₀ hs.ne']
  exact hv

lemma generator [PathTheory] (h : d.Ok) (le : a ≤ t) :
    S.h.Causal S.A (d.e (a, θ)) (d.e (t, θ)) := by
  refine CausalOn.causal (p := fun s => d.e (s, θ)) (.of_hasVelWithinAt ?_) le
    (fun _ _ => (on_scri h _).1)
  intro s _
  obtain ⟨r, hr, hv⟩ := face_curve h θ s
  exact ⟨_, hv.hasVelWithinAt, (h.light _ (on_scri h _)).1.smul hr⟩

lemma face (h : d.Ok) {P : Set S.N} (sub : P ⊆ S.A)
    (op : ∀ y ∈ P, P ∈ 𝓝[S.A] y)
    (closed : (P ∩ S.W) ∩ closure (S.h.future (P ∩ S.W) K) ⊆ S.h.future (P ∩ S.W) K)
    {y} (hy : y ∈ P) (hs : y ∈ S.scri) :
    FaceAt S.g S.h (P ∩ S.W) K S.Ω y where
  zero := le_antisymm (not_lt.mp hs.2) (h.outflow.nonneg hs.1)
  side := by
    filter_upwards [(h.outflow.restrict sub op).half _ hy] with z hz
    exact ⟨fun h => h.2, fun h => ⟨hz.mpr h.le, h⟩⟩
  conformal := .of_forall fun _ hz => h.conformal _ ⟨sub hz.1, hz.2⟩
  reg := let ⟨_, hs', hr⟩ := h.nbd; ⟨_, hs' hs.1, hr⟩
  cd := h.cd _ hs.1
  null := (h.side _ hs.1).mono fun _ hz he =>
    (h.light _ ⟨hz.mpr he.ge, not_lt.mpr he.le⟩).2
  closed := by
    rw [← h.same.future]
    exact .of_forall fun _ hy' hc => closed ⟨hy', hc⟩

variable [PathTheory] [PushAPI] [BarrierAPI]

lemma blocked (h : d.Ok) {P : Set S.N} (sub : P ⊆ S.A)
    (op : ∀ y ∈ P, P ∈ 𝓝[S.A] y)
    (vac : S.g.RicciFlat 8 (P ∩ S.W))
    (trap : S.g.TrapSet (P ∩ S.W) K)
    (closed : P ∩ closure (S.h.future (P ∩ S.W) K) ⊆ S.h.future S.A K)
    (restrict : (P ∩ S.W) ∩ S.h.future S.A K ⊆ S.h.future (P ∩ S.W) K)
    (stop : ∃ b, ∀ r ≤ t, d.e (r, θ) ∈ closure (S.h.future (P ∩ S.W) K) →
      d.e (r, θ) ∈ P ∧ b ≤ r)
    (hy : d.e (t, θ) ∈ P) {x} (hx : x ∈ K) (c : S.h.Chron S.A x (d.e (t, θ))) : False := by
  let F := closure (S.h.future (P ∩ S.W) K)
  -- Starting signal gives a point of F.
  have hyF : d.e (t, θ) ∈ F := by
    apply mem_closure_iff_frequently.mpr
    refine ((h.outflow.frequent (sub hy)).and_eventually
      (eventually_nhdsWithin_iff.mp
        ((h.outflow.eventually_right c).and (op _ hy)))).mono ?_
    rintro z ⟨cz, hz⟩
    obtain ⟨cxz, hzp⟩ := hz cz.left_mem
    exact restrict ⟨⟨hzp, h.outflow.pos cz⟩, _, hx, cxz.causal h.goodOn⟩
  -- An earliest point of F is impossible.
  let γ := fun s => d.e (s, θ)
  have hγ : Continuous γ := continuous_iff_continuousAt.mpr fun s =>
    (face_curve h θ s).choose_spec.2.continuousAt
  let T := Iic t ∩ γ ⁻¹' F
  obtain ⟨b, hb⟩ := stop
  have bo : BddBelow T := ⟨b, fun _ hr => (hb _ hr.1 hr.2).2⟩
  have hc : IsClosed T := isClosed_Iic.inter (isClosed_closure.preimage hγ)
  have hs := hc.csInf_mem ⟨t, self_mem_Iic, hyF⟩ bo
  have near : γ ⁻¹' P ∈ 𝓝 (sInf T) := by
    filter_upwards [(hγ.tendsto _).eventually
      (eventually_nhdsWithin_iff.mp (op _ (hb _ hs.1 hs.2).1))]
      with r hr using hr (on_scri h _).1
  obtain ⟨l, u, hlu, inc⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
  obtain ⟨a, al, ha⟩ := exists_between hlu.1
  have ha' : Icc a (sInf T) ⊆ γ ⁻¹' P :=
    fun _ hr => inc ⟨al.trans_le hr.1, hr.2.trans_lt hlu.2⟩
  refine ha.not_ge (csInf_le bo (show a ∈ T from ⟨ha.le.trans hs.1, ?_⟩))
  have hcl : (P ∩ S.W) ∩ F ⊆ S.h.future (P ∩ S.W) K :=
    fun _ h => restrict ⟨h.1, closed ⟨h.1.1, h.2⟩⟩
  change γ a ∈ closure (S.h.future _ _)
  rw [h.same.future]
  refine BarrierAPI.propagate vac trap ha.le
    (fun r hr => face h sub op hcl (ha' hr) (on_scri h _)) ?_ ?_
  · intro r _
    obtain ⟨_, hr, hv⟩ := face_curve h θ r
    exact ⟨_, hr, hv.hasVelWithinAt⟩
  · rw [← h.same.future]; exact hs.2

omit [PathTheory] [PushAPI] [BarrierAPI] in
lemma future_extend {P Q : Set S.N} (sub : P ⊆ Q) :
    S.h.future P K ⊆ S.h.future Q K := by
  rintro _ ⟨x, hx, c⟩
  exact ⟨x, hx, c.mono sub⟩

variable {f : News} {p : Place S.N}

lemma dark (r : S.Restored p f) (h : d.Ok)
    (trap : S.g.TrapSet S.R K) {x} (hx : x ∈ K)
    {y} (hy : y ∈ S.D ∩ S.scri) : ¬ S.h.Chron S.A x y := by
  obtain ⟨t, θ, rfl⟩ := label h hy.2
  have hk := trap.subset.trans S.RD
  have cl : S.D ∩ closure (S.h.future S.R K) ⊆ S.h.future S.D K :=
    (inter_subset_inter_right S.D (closure_mono (future_extend S.RD))).trans
      (r.ghD.relClosed_future trap.compact hk)
  refine blocked h r.DA r.nhdsD (r.vacuum.of_le (by decide)) trap
    (cl.trans (future_extend r.DA)) ?_ ?_ hy.1 hx
  · rintro _ ⟨hz, w, hw, c⟩
    exact ⟨w, hw, r.pastR.causal c hz⟩
  · let B := S.h.future S.D K ∩ S.h.past S.D {d.e (t, θ)}
    have hb : IsCompact B := r.ghD.diamond trap.compact hk
      isCompact_singleton (singleton_subset_iff.mpr hy.1)
    have sub : B ⊆ S.full.D := inter_subset_left.trans (future_subset.trans r.DA)
    have hk' : IsCompact ((d.bondi.dom.domRestrict d.bondi.e) ⁻¹' B) := by
      rw [h.frame.emb.isCompact_iff, image_preimage_eq_inter_range, range_domRestrict,
        h.frame.image, ← inter_sdiff_assoc, inter_eq_left.mpr sub]
      exact hb.inter_right h.regular.isOpen.isClosed_compl
    obtain ⟨b, hb'⟩ := (hk'.image continuous_subtype_val.fst).bddBelow
    refine ⟨b, fun u le hcl => ?_⟩
    have c := r.pastD.causal (generator h le) hy.1
    exact ⟨c.left_mem, hb' ⟨⟨(u, θ), dom d _⟩, ⟨cl ⟨c.left_mem, hcl⟩, _, rfl, c⟩, rfl⟩⟩

lemma meets (h : d.Ok) (late : Late S) (trap : S.g.TrapSet S.R K) :
    ∃ x ∈ K, x ∈ S.E := by
  by_contra! no
  let P := S.A \ S.E
  have sub : P ⊆ S.A := sdiff_subset
  have op : ∀ y ∈ P, P ∈ 𝓝[S.A] y := fun _ hy =>
    inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (h.nhds_notE hy.1 hy.2))
  have pl : P ⊆ S.L := fun _ hy => hy.1.resolve_left hy.2
  have opU : IsOpen (P ∩ S.W) := by
    rw [show P ∩ S.W = interior P from Set.ext fun _ =>
      (h.outflow.restrict sub op).interior_iff.symm]
    exact isOpen_interior
  have vac : S.g.RicciFlat 8 (P ∩ S.W) :=
    ⟨(h.regular.mono opU (inter_subset_inter_left _ sub)).of_le (by decide),
      fun _ hy => late.ricci _ ⟨⟨pl hy.1, hy.1.2⟩, hy.2⟩⟩
  have after {x y} (hx : x ∈ K) (c : S.h.Causal S.A x y) : y ∈ P :=
    ⟨c.right_mem, fun he => no _ hx (h.pastE c he)⟩
  have trap' : S.g.TrapSet (P ∩ S.W) K :=
    { trap with subset := fun _ hx =>
        ⟨⟨h.RA (trap.subset hx), no _ hx⟩, (trap.subset hx).2⟩ }
  have ul := (show P ∩ S.W ⊆ S.L from inter_subset_left.trans pl)
  have cl {y} (hy : y ∈ S.A) (hc : y ∈ closure (S.h.future (P ∩ S.W) K)) :
      y ∈ S.h.future S.A K := by
    have hyL := h.closedL ⟨closure_mono (future_subset.trans ul) hc, hy⟩
    exact future_extend S.LA (late.closed K (trap'.subset.trans ul) trap.compact
      ⟨closure_mono (future_extend ul) hc, hyL⟩)
  obtain ⟨x, hx⟩ := trap.nonempty
  obtain ⟨y, hy, c⟩ := late.escapes _ (trap.subset hx) (no _ hx)
  obtain ⟨t, θ, rfl⟩ := label h hy
  refine blocked h sub op vac trap' (fun _ hy => cl (sub hy.1) hy.2) ?_ ?_
    (after hx (c.causal h.goodOn)) hx c
  · rintro _ ⟨hy, z, hz, cz⟩
    exact ⟨z, hz, cz.restrict (fun _ c₁ c₂ => ⟨after hz c₁, h.pastW c₂ hy.2⟩)⟩
  · refine ⟨0, fun u _ hc => ?_⟩
    obtain ⟨z, hz, cz⟩ := cl (on_scri h _).1 hc
    exact ⟨after hz cz, (h.late_iff _).mp (pl (after hz cz))⟩

variable [Cau.VarFiniteAPI]

omit [PathTheory] [PushAPI] in
lemma pullWeak (r : S.Restored p f) {P : Mfd 2} {i : P → p.M}
    (wt : p.g.WeakTrap univ P i) (ret : range i ⊆ p.e '' S.R) :
    S.g.TrapSet S.R (S.R ∩ p.e ⁻¹' range i) :=
  BarrierAPI.pull (r.regularR.of_le (by decide)) (r.iso.of_le (by decide)) ret
    (Cau.VarFiniteAPI.surface_traps (r.regularM.of_le (by decide)) wt)

omit [PathTheory] [PushAPI] in
lemma pull (r : S.Restored p f) (onto : p.e '' S.R = univ)
    (fail : ¬ p.g.NoWeakTrap univ) : ∃ K, S.g.TrapSet S.R K := by
  obtain ⟨_, _, wt⟩ := not_not.mp fail
  exact ⟨_, pullWeak r wt (onto.symm ▸ subset_univ _)⟩

public theorem seedAPI [LimitAPI] [LocalAPI] : SeedAPI where
  dark r h wt ret _ hx hx' _ hy := dark r h (pullWeak r wt ret) ⟨hx, hx'⟩ hy
  early r h onto visible := by
    by_contra fail
    obtain ⟨_, trap⟩ := pull r onto fail
    obtain ⟨x, hx⟩ := trap.nonempty
    obtain ⟨_, hy, c⟩ := visible x (trap.subset hx)
    exact dark r h trap hx hy c
  seed {S} {_} {_} {_} r h onto hr late fail := by
    obtain ⟨K, trap⟩ := pull r onto fail
    obtain ⟨x, hx, he⟩ := meets h late trap
    obtain ⟨y, hy, c⟩ := seam r.toRetain r.toMorning hr x ⟨trap.subset hx, he⟩
      fun _ => dark r h trap hx
    obtain ⟨γ, path, m, rfl, rfl⟩ := c
    let T := K ∪ γ '' Icc 0 1
    have sub : T ⊆ S.R := union_subset trap.subset m.image_subset
    have inc : MapsTo γ (Icc 0 1) T := fun _ ht => .inr (mem_image_of_mem _ ht)
    have starts : ∀ x ∈ T, ∃ w ∈ K, S.h.Causal T w x := by
      rintro _ (hw | ⟨t, ht, rfl⟩)
      · exact ⟨_, hw, .refl (.inl hw)⟩
      · exact ⟨_, hx, path.causal_of_le inc ht.1 (Icc_subset_Icc_right ht.2)⟩
    refine ⟨T, sub, ⟨_, inc (right_mem_Icc.mpr zero_le_one), hy.2⟩,
      trap.compact.union (isCompact_Icc.image_of_continuousOn path.continuousOn),
      LocalAPI.enlarge (of_trap trap) subset_union_left ?_, ?_⟩
    · rw [← h.same.causal_rel]; exact starts
    · intro z hz _ hs c
      obtain ⟨w, hw, cw⟩ := starts z hz
      exact dark r h trap hw hs (h.outflow.pushUp.right (cw.mono (sub.trans h.RA)) c)

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Main] attribute [instance] BlackHoleFormation.Physical.Barrier.seedAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Barrier
