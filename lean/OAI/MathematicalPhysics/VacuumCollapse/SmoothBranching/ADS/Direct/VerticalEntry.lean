module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct.VerticalPlan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct.Lower
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryBuilderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryCausalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundarySection
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallDirectRayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tangent.Stability
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI

/-!
# Consuming regular trials

ADj2, ADl, the lower construction. At the center disk we use labels
on the unit disk. Join here:
* All regular trials give pieces, in one of the two time orientations,
  based at the same center (same data and rim marking).
* One of them, an evolution to the past, reaches the required remote
  initial slice.

Consequently, with a change of marking, we have a universe based at
this remote slice, in which we read out the regular trials. We do not
need to directly identify different trial solutions on overlaps: we
develop them into this one spacetime.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set Filter ADS.Tangent
open scoped ContDiff Topology Matrix.Norms.Elementwise

lemma jet_close {ι : Type*} {A B : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {l : Filter ι} {f : ι → A → B} {f₀ : A → B} {K : Set A} {n : ℕ∞ω} {k : ℕ}
    (h : TendsCOn n l f f₀ K) (hc : IsCompact K) (hk : k ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ x ∈ K, JetClose k ε (f i) f₀ x := by
  have h' : ∀ᶠ i in l, ∀ j : Fin (k+1), ∀ x ∈ K,
      dist (iteratedFDeriv ℝ j f₀ x) (iteratedFDeriv ℝ j (f i) x) < ε := by
    refine eventually_all.mpr fun j => ?_
    have hj : (j.val : ℕ∞ω) ≤ n := le_trans (by exact_mod_cast Nat.le_of_lt_succ j.isLt) hk
    exact Metric.tendstoUniformlyOn_iff.mp (h.tendstoUniformlyOn_jet hc hj) ε hε
  filter_upwards [h'] with i hi x hx j hj
  rw [← dist_eq_norm, dist_comm]
  exact hi ⟨j, Nat.lt_succ_of_le hj⟩ x hx

/-! ## Reparametrizing sections -/

lemma data_reparam [Piece.BasicAPI]
    {M : Mfd 4} {W : Wall M} {k B σ} {φ : V 3 → V 3} {x : V 3}
    (s : W.Section k B σ) (hx : φ x ∈ B) (hp : 0 < W.Ω (σ (φ x)))
    (hφ : ContDiff ℝ ∞ φ) (hd : (jac (flat 3) (flat 3) φ x).det ≠ 0) :
    W.g.data (σ ∘ φ) x = (W.g.data σ).pullback φ x := by
  have h₁ := s.first_reparam hx (hφ.contDiffAt.of_le (by decide))
  have h₂ := s.dataK_reparam hx hp (hφ.contDiffAt.of_le (by decide)) hd
  rw [jac_flat] at h₁ h₂
  exact congrArg₂ Prod.mk h₁ h₂

lemma wall_data_eq {M N : Mfd 4} {W : Wall M} {X : Wall N} {σ τ} :
    W.data σ = X.data τ ↔ EqOn (W.g.data σ) (X.g.data τ) (interior disk) := by
  rw [Wall.data_eq_iff]
  unfold EqOn Lor.data
  simp only [Prod.mk.injEq]

private lemma data_reverse [SurfaceAPI] {M : Mfd 4} {W : Wall M} {k σ}
    (s : W.Section k disk σ) :
    EqOn (W.reverse.g.data σ) (W.g.data σ).flipK (interior disk) := by
  intro x hx
  have hh := congrArg (fun a : IData => a.h x) s.reverse_data
  have hk := congrArg (fun a : IData => a.k x) s.reverse_data
  dsimp only at hh hk
  rw [Wall.data_h hx, Wall.data_h hx] at hh
  rw [Wall.data_k hx, Wall.data_k hx] at hk
  exact congrArg₂ Prod.mk hh hk

section RealLevel

variable [Request] [Design] [Moment]

lemma one_lt_wr : 1 < wr := by
  have h := m_lt_M.trans (M_lt_h.trans (h_lt_d.trans d_lt_one))
  rw [wr, lt_div_iff₀ m_pos, one_mul]
  exact h.trans_le (by linarith only [Real.two_le_pi])

lemma canStretch : CanStretch (1/5) 1 wr :=
  ⟨by norm_num, by norm_num, lt_trans (by norm_num) one_lt_wr⟩

/-- From unit labels to horizontal core coordinates. -/
def widen : V 3 ≃ₜ V 3 where
  toFun := stretch (1/5) 1 wr
  invFun := stretch (1/5) wr 1
  left_inv := canStretch.left_inv
  right_inv := canStretch.right_inv
  continuous_toFun := canStretch.smooth.continuous
  continuous_invFun := canStretch.symm.smooth.continuous

lemma widen_smooth : ContDiff ℝ ∞ widen := canStretch.smooth
lemma widen_symm_smooth : ContDiff ℝ ∞ widen.symm := canStretch.symm.smooth

lemma widen_small {x : V 3} (hx : rad x ≤ 1/5) : widen x = x := canStretch.small hx

lemma widen_rim (θ : sph 2) : widen θ.1 = wr • θ.1 := by
  have h := canStretch.large (rad_eq_one.mpr θ.2).ge
  rwa [div_one] at h

lemma widen_disk {x : V 3} : widen x ∈ entryDisk ↔ x ∈ disk :=
  (canStretch.rad_le x).trans mem_disk.symm

lemma widen_inside {x : V 3} : rad (widen x) < wr ↔ x ∈ interior disk :=
  (canStretch.rad_lt x).trans mem_interior_disk.symm

/-- Entry data in the unit labeling. -/
def diskData (c : Data) : Data := (c.scale m).pullback widen

lemma diskData_small (c : Data) {x} (hx : rad x < 1/5) : diskData c x = c.scale m x := by
  have he : (widen : V 3 → V 3) =ᶠ[𝓝 x] id := by
    filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    exact widen_small hy.le
  rw [diskData, Data.pullback_congr_right _ he, Data.pullback_id]

private lemma diskData_pullback (c : Data) : (diskData c).pullback widen.symm = c.scale m := by
  funext x
  rw [diskData, ← Data.pullback_comp _
      (widen_smooth.differentiable (by simp) _) (widen_symm_smooth.differentiable (by simp) _),
    Homeomorph.self_comp_symm, Data.pullback_id]

private lemma diskData_reverse (c : Data) : (diskData c).flipK = diskData c.flipK := by
  have h : (c.scale m).flipK = c.flipK.scale m := by
    funext x
    exact Prod.ext rfl (smul_neg m (c.k x)).symm
  rw [diskData, Data.flipK_pullback, h, diskData]

/-! ## Unit labeling of entry -/

namespace Entry

def floor (e : Entry) := widen ⁻¹' e.B

def label (e : Entry) : V 3 → e.p.M := e.e ∘ widen

lemma floor_full {e : Entry} (h : e.B = entryDisk) : e.floor = disk := by
  rw [floor, h]
  exact Set.ext fun _ => widen_disk

namespace Ok

variable {e : Entry} {k c} (he : e.Ok k c)

include he

lemma floor_subset : e.floor ⊆ disk :=
  fun _ hx => widen_disk.mp (he.subset hx)

lemma floor_rim (θ : sph 2) : θ.1 ∈ e.floor := by
  change widen θ.1 ∈ e.B
  rw [widen_rim]
  exact he.rim θ

lemma label_face {z} (hz : z ∈ e.floor) :
    e.p.W.Ω (e.label z) = 0 ↔ rad z = 1 :=
  (he.face _ hz).trans (canStretch.rad_eq z)

lemma label_toFace : e.p.W.ToFace e.label :=
  fun θ => (he.label_face (he.floor_rim θ)).mpr (rad_eq_one.mpr θ.2)

lemma label_rim (θ : sph 2) : e.p.W.rim e.label θ = (0, θ) := by
  change e.p.W.mark (e.e (widen θ.1)) = _
  rw [widen_rim, he.mark]

lemma label_data [Piece.BasicAPI] {z} (hz : z ∈ e.floor) (hi : z ∈ interior disk) :
    e.p.W.g.data e.label z = diskData c z := by
  have s := he.foot.toSection
  have hx := widen_inside.mpr hi
  have hp : 0 < e.p.W.Ω (e.label z) :=
    lt_of_le_of_ne' (s.around.nonneg (mem_image_of_mem _ hz))
      (fun h => hx.ne ((he.face _ hz).mp h))
  rw [label, data_reparam s hz hp widen_smooth (canStretch.det_ne z)]
  exact Data.pullback_congr (he.data _ hz hx)

lemma label_foot [Piece.BasicAPI] (hk : k ≤ ∞) :
    e.p.Foot k e.floor e.label :=
  he.foot.reparam (widen_smooth.of_le hk) (widen_symm_smooth.of_le hk)

end Ok

end Entry

/-! ## The disk as a center -/

structure Place {M : Mfd 4} (W : Wall M) (μ : V 3 → M) (c : Data) : Prop where
  span : W.Span μ
  rim (θ : sph 2) : W.rim μ θ = (0, θ)
  data : EqOn (W.g.data μ) (diskData c) (interior disk)

namespace Place

variable {M : Mfd 4} {W : Wall M} {μ : V 3 → M} {c : Data}

private theorem of_same (h : Place W μ c)
    {N : Mfd 4} {X : Wall N} {τ : V 3 → N} (s : X.Span τ)
    (hd : X.data τ = W.data μ) (hr : X.rim τ = W.rim μ) :
    Place X τ c :=
  ⟨s, hr.symm ▸ h.rim, (wall_data_eq.mp hd).trans h.data⟩

private theorem reverse [SurfaceAPI] (h : Place W μ c) : Place W.reverse μ c.flipK := by
  refine ⟨h.span.reverse, fun θ => ?_, ?_⟩
  · change cylRev (W.rim μ θ) = _
    rw [h.rim]
    exact Prod.ext (neg_zero) rfl
  · rw [← diskData_reverse]
    exact fun _ hz => (data_reverse h.span.toSection hz).trans (Data.flipK_congr (h.data hz))

private theorem entry [Piece.BasicAPI] {e : Entry}
    (h : e.Ok ∞ c) (hd : e.B = entryDisk) :
    e.p.Foot ∞ disk e.label ∧ Place e.p.W e.label c := by
  have hf := h.label_foot le_rfl
  have he := Entry.floor_full hd
  rw [he] at hf
  exact ⟨hf, ⟨hf.toSection, h.label_toFace⟩, h.label_rim,
    fun _ hz => h.label_data (he.symm ▸ interior_subset hz) hz⟩

private theorem consume [Piece.BasicAPI] [Piece.ConsumeAPI] (h : Place W μ c)
    {U : Set M} (hf : W.Full U) (hw : W.Whole U μ)
    {e : Entry} (he : e.Ok ∞ c) (hd : e.B = entryDisk) :
    ∃ f : e.p.M → M,
      e.p.W.Copy W ∞ e.p.K f ∧ MapsTo f e.p.K U ∧
      EqOn (f ∘ e.label) μ disk ∧ MapsTo f (e.p.K \ e.p.E) (U \ μ '' disk) := by
  obtain ⟨foot, s⟩ := entry he hd
  obtain ⟨f, hf, hm, eq⟩ := hf.consume hw he.ok foot s.span.toFace
    (wall_data_eq.mpr (s.data.trans h.data.symm))
    (funext fun θ => (s.rim θ).trans (h.rim θ).symm)
  refine ⟨f, hf, hm, eq, fun y hy => ⟨hm hy.1, ?_⟩⟩
  rintro ⟨z, hz, ez⟩
  have hE := foot.entry ▸ mem_image_of_mem e.label hz
  have hzy := hf.injOn (he.ok.entry hE) hy.1 ((eq hz).trans ez)
  exact hy.2 (hzy ▸ hE)

end Place

/-! ## The universe for a lower scene -/

/-- We work with two wall markings: before (W), final (`globe`). -/
structure Token where
  M : Mfd 4
  W : Wall M
  U : Set M
  σ : V 3 → M
  μ : V 3 → M

namespace Token

def globe (t : Token) (D : Desk) : Universe :=
  ⟨t.M, t.W.remark D.β, t.U, t.σ⟩

structure Valid (t : Token) (R : Scale) (D : Desk) (c : Data) : Prop where
  reg : Reg t.M ∞
  full : t.W.Full t.U
  whole : t.W.Whole t.U t.μ
  place : Place t.W t.μ c
  warp : ∃ z, IsWarp D.β z
  mg : (t.globe D).MG
  fixed : R.Exact (t.globe D).data
  zone : R.Zone Request.k (t.globe D).data
  after : MapsTo t.μ disk ((t.globe D).h.chronFuture t.U (t.globe D).initial)

namespace Valid

variable {t : Token} {R : Scale} {D : Desk} {c : Data}

lemma span (h : t.Valid R D c) : (t.globe D).W.Span t.μ := by
  obtain ⟨_, hw⟩ := h.warp
  exact h.place.span.remark hw

lemma rim (h : t.Valid R D c) (θ : sph 2) :
    (t.globe D).W.rim t.μ θ = D.β (0, θ) :=
  congrArg D.β (h.place.rim θ)

lemma data (h : t.Valid R D c) :
    EqOn ((t.globe D).g.data t.μ) (diskData c) (interior disk) :=
  h.place.data

lemma center_data [Piece.BasicAPI]
    (h : t.Valid R D c) {x} (hx : rad x < wr) :
    (relabel (t.globe D) t.μ wr).data m x = c x := by
  have hz : widen.symm x ∈ interior disk := by
    rwa [← widen_inside, Homeomorph.apply_symm_apply]
  have hz' := interior_subset hz
  have s := h.place.span.toSection
  have sp := s.reparam widen_symm_smooth widen_smooth
  have e : t.W.g.data (t.μ ∘ widen.symm) x = c.scale m x := by
    rw [data_reparam s hz' (s.pos hz) widen_symm_smooth (canStretch.symm.det_ne x),
      ← diskData_pullback]
    exact Data.pullback_congr (h.place.data hz)
  have hi := h.whole.interior_iff.mpr ⟨h.whole.maps hz', s.pos hz⟩
  change (t.W.g.scale ((m ^ 2)⁻¹)).data (t.μ ∘ widen.symm) x = _
  rw [← inv_pow]
  refine (Lor.scale_data (σ := t.μ ∘ widen.symm) (h.whole.phys.good _ hi)
    (sp.phys hz') (inv_pos.mpr m_pos)).trans ?_
  rw [Data.scale_congr e, Data.scale_scale_inv c m_pos.ne']

end Valid

private lemma of_terminal [Wall.FullAPI] [Wall.CausalAPI]
    {R : Scale} {D : Desk} {c : Data} {z} (hw : IsWarp D.β z)
    (ht : ∀ θ, 0 < (D.β (0, θ)).1)
    {M : Mfd 4} {W : Wall M} {μ : V 3 → M} {U} (hreg : Reg M ∞)
    (hf : W.Full U) (hh : W.Whole U μ) (hp : Place W μ c)
    {a : IData} (ha : Terminal (W.remark D.β) (U \ μ '' disk) a)
    (he : R.Exact a) (hz : R.Zone Request.k a) :
    ∃ t : Token, t.Valid R D c := by
  obtain ⟨σ, s, hs, hr, rfl⟩ := ha
  have hm := hs.mono_right sdiff_subset
  have w := (hf.remark hw).whole s hm
  refine ⟨⟨M, W, U, σ, μ⟩, hreg, hf, hh, hp, ⟨_, hw⟩,
    (hf.remark hw).mg (s.slice hm hr), he, hz, ?_⟩
  -- The initial and center slices are disjoint and the center rim is later.
  exact mapsTo_iff_image_subset.mpr
    (w.span_after (hp.span.remark hw) hh.maps
      (disjoint_left.mpr fun _ hx => (hs.image_subset hx).2)
      (θ := Classical.ofNonempty) (by
        unfold Wall.cut
        have hr' (θ) : (W.remark D.β).rim μ θ = D.β (0, θ) :=
          congrArg D.β (hp.rim θ)
        have hr'' (θ) : (W.remark D.β).rim σ θ = (0, θ) := hr θ
        rw [hr', hr'']
        exact ht _))

theorem of_return [Wall.FullAPI] [Wall.CausalAPI] [SurfaceAPI] [Piece.BasicAPI]
    [Piece.ConsumeAPI] [TerminalAPI]
    {R : Scale} {D : Desk} {c : Data} {z} (hw : IsWarp D.β z)
    (ht : ∀ θ, 0 < (D.β (0, θ)).1)
    (h : CanReturn R D c) : ∃ t : Token, t.Valid R D c := by
  obtain ⟨e, he, hd, a, hterm, hfix, hz⟩ := h
  -- Greatest development, oriented to the past.
  obtain ⟨_, s⟩ := Place.entry he hd
  obtain ⟨M, W, U, μ, hreg, hf, hh, hdata, hrim⟩ := s.span.exists_full
  have hp := s.of_same hh.span hdata hrim
  obtain ⟨f, hc, _, _, hm⟩ := hp.consume hf hh he hd
  -- Return to the future orientation.
  have hp' := hp.reverse
  rw [Data.flipK_flipK] at hp'
  exact of_terminal hw ht hreg hf.reverse (hf.reverse.whole hp'.span hh.maps) hp'
    (TerminalAPI.copy hterm ((hc.reverse.remark hw).mono sdiff_subset) hm) hfix hz

end Token

/-! ## Readings -/

lemma PulseChart.copy [CopyStressAPI]
    {T : Trial} {k j} {D : Desk} {e : Entry} (hp : PulseChart T k j D e)
    (hc : Continuous (D.o T.mode.pol))
    {l : ℕ∞ω} (hlo : 16 ≤ l) (hl : l ≤ T.mode.order k)
    {M : Mfd 4} {X : Wall M} {V g} (h : X.Good l V)
    (hg : (finish e.p.W T.mode.pol D.β).Copy X l e.p.K g)
    (hm : MapsTo g e.p.K V) (q) (hq : q ∈ T.target) :
    Pulse (X.dom V) (X.stress V) m T.mode.pol (D.o T.mode.pol)
      (radiation T.b.news) k (tol j) q := by
  obtain ⟨W, U, K, f, hw, hs, _, hf, hm', p⟩ := hp
  have h2 : 2 ≤ l := le_trans (by decide) hlo
  have hcopy := hg.comp (hf.of_le h2 hl) hm'
  have maps := hm.comp hm'
  refine (p q hq).congr hc ?_ ?_
  · exact Wall.dom_mono maps.image_subset (hcopy.dom_image.symm ▸ (p q hq).1)
  · exact (CopyStressAPI.stress_germ hcopy (hw.of_le h2 hl) h hs maps hlo (p q hq).1).symm

namespace Token.Valid

variable [Wall.FullAPI] [Piece.BasicAPI] [Piece.ConsumeAPI] [SurfaceAPI]
  {t : Token} {R : Scale} {D : Desk} {c : Data} {e : Entry}

private lemma consume_past (h : t.Valid R D c)
    (he : e.Ok ∞ c.flipK) (hd : e.B = entryDisk) :
    ∃ f, e.p.W.Copy t.W.reverse ∞ e.p.K f ∧ MapsTo f e.p.K t.U ∧
      EqOn (f ∘ e.label) t.μ disk := by
  have s := h.place.reverse
  have f := h.full.reverse
  obtain ⟨g, hg, hm, heq, _⟩ := s.consume f (f.whole s.span h.whole.maps) he hd
  exact ⟨g, hg, hm, heq⟩

private lemma consume_final (h : t.Valid R D c)
    {p : Pol} (he : e.Ok ∞ (toward p c)) (hd : e.B = entryDisk) :
    ∃ f, (finish e.p.W p D.β).Copy (t.globe D).W ∞ e.p.K f ∧ MapsTo f e.p.K t.U := by
  obtain ⟨_, hw⟩ := h.warp
  cases p with
  | past =>
    obtain ⟨f, hf, hm, _⟩ := h.consume_past he hd
    have h' := hf.reverse
    rw [Wall.reverse_reverse] at h'
    exact ⟨f, h'.remark hw, hm⟩
  | future =>
    obtain ⟨f, hf, hm, _⟩ := h.place.consume h.full h.whole he hd
    exact ⟨f, hf.remark hw, hm⟩

lemma pulse [CopyStressAPI] (h : t.Valid R D c)
    {T : Trial} (ht : T.mode ≠ .fold)
    (he : e.Ok ∞ (toward T.mode.pol c)) (hd : e.B = entryDisk)
    {k j} (hp : PulseChart T k j D e) (hc : Continuous (D.o T.mode.pol))
    (q) (hq : q ∈ T.target) :
    Pulse (t.globe D).dom (t.globe D).stress m T.mode.pol (D.o T.mode.pol)
      (radiation T.b.news) k (tol j) q := by
  obtain ⟨f, hf, hm⟩ := h.consume_final he hd
  exact hp.copy hc (by decide) (order_smooth ht k).ge h.mg.full.toGood hf hm q hq

lemma lit [Ray.API] (h : t.Valid R D c)
    (he : e.Ok ∞ c.flipK) (hd : e.B = entryDisk) {b : ℝ}
    (hl : Ray.Lit e.p.W e.p.K e.e {x | rad x ≤ 1/5}
      (Ray.strip (D.β ∘ cylRev) (D.o .past) m b)) :
    ∃ K, IsCompact K ∧ K ⊆ t.U ∧ Ray.Lit (t.globe D).W.reverse K t.μ World.disk
      (Ray.strip cylRev (D.o .past) m b) := by
  obtain ⟨f, hf, hm, heq⟩ := h.consume_past he hd
  refine ⟨_, he.ok.compact.image_of_continuousOn hf.cdNear.continuousOn, hm.image_subset, ?_⟩
  have l := hl.copy hf (mapsTo_image f _)
  have hw : (t.globe D).W.reverse = t.W.reverse.remark (cylRev ∘ D.β ∘ cylRev) := by
    refine Wall.ext rfl rfl (funext fun x => ?_)
    change cylRev (D.β (t.W.mark x)) = cylRev (D.β (cylRev (cylRev (t.W.mark x))))
    rw [cylRev_rev]
  rw [hw]
  refine (l.of_image_subset ?_).remark ?_
  · rintro _ ⟨x, hx, rfl⟩
    have hx' : rad x ≤ 1/5 := le_trans (show rad x ≤ World.rim from hx)
      (by norm_num [World.rim])
    exact ⟨x, hx', by
      have e' := heq (mem_disk.mpr (hx'.trans (by norm_num)))
      change f (e.e (widen x)) = _ at e'
      rwa [widen_small hx'] at e'⟩
  · intro q hq
    simpa only [Ray.strip, mem_ofPred, Function.comp_apply, cylRev_rev] using hq

end Token.Valid

end RealLevel

/-! ## Restricting the light experiment to late events -/

private lemma trim_lit [Wall.CausalAPI] [Ray.API] [Lor.PathCalc]
    {X : Universe} (h : X.MG) {μ} (hs : X.W.Span μ)
    (hm : MapsTo μ disk (X.h.chronFuture X.U X.initial))
    {K} (hc : IsCompact K) (hu : K ⊆ X.U)
    {S} (hl : Ray.Lit X.W.reverse K μ World.disk S)
    (ht : ∀ q, cylRev q ∈ S → 1 ≤ q.1) :
    ∃ L, IsCompact L ∧ L ⊆ X.h.chronFuture X.U X.initial ∧
      Ray.Lit X.W.reverse L μ World.disk S := by
  -- Use endpoint times: keep points that can be reached from late
  -- enough wall times in K. Also keep the center disk.
  have hK : X.W.Around ∞ K := ⟨_, h.toLocal, hu⟩
  let A := {x ∈ X.W.face K | 1 ≤ (X.mark x).1}
  have ha : IsCompact A := by
    have hf := hK.compact_face hc
    exact hf.of_isClosed_subset (hf.isClosed.isClosed_le continuousOn_const
      ((h.cd_mark.continuousOn.mono (Wall.face_mono hu)).fst)) (fun _ hx => hx.1)
  have hA : A ⊆ X.U := fun _ hx => hu hx.1.1
  have ht₀ {x} (hx : x ∈ A) : x ∈ X.h.chronFuture X.U X.initial := by
    refine (h.whole.stamp (Wall.face_mono hu hx.1)).chronFuture.mpr ?_
    rw [Wall.cut, Wall.rim, h.slice.mark]
    exact zero_lt_one.trans_le hx.2
  refine ⟨μ '' disk ∪ (X.h.future X.U A ∩ K),
    (isCompact_disk.image_of_continuousOn hs.cd.continuousOn).union
      (h.whole.gh.isCompact_future_inter ha hA hc hu),
    union_subset hm.image_subset ?_, ?_, ?_⟩
  · rintro x ⟨⟨y, hy, hyx⟩, _⟩
    obtain ⟨z, hz, hzy⟩ := ht₀ hy
    exact ⟨z, hz, (h.pushUp (by decide)).left hzy hyx⟩
  · intro x hx
    have hx' : rad x ≤ World.rim := hx
    exact Or.inl (mem_image_of_mem μ (mem_disk.mpr (hx'.trans (by norm_num [World.rim]))))
  · intro p hp hn
    obtain ⟨q, l, hit⟩ := hl.2 p hp hn
    have hq : q.base ∈ A := ⟨⟨l.end_mem, hit.1⟩, ht _ hit.2.2⟩
    exact ⟨q, l.restrict hK.reverse (fun _ hx hxy =>
      Or.inr ⟨⟨_, hq, (Lor.Causal.of_reverse hxy).mono hu⟩, hx⟩), hit⟩

/-! ## Stamps are late enough -/

private lemma offset_lower {r : Scale} (ht : 20 ≤ r.T) {O o} (hf : Fits r O o 0)
    (p) (θ) : 10 ≤ o p θ := by
  have h := (hf.timing p).dist_lt θ
  rw [Real.dist_eq, abs_lt, show tol 0 = 1 by norm_num [tol]] at h
  cases p
  · rw [Pol.sign_past] at h
    linarith only [h.1, Real.pi_le_four, ht]
  · rw [Pol.sign_future] at h
    linarith only [h.1, Real.pi_pos, ht]

open Ultra SetDesk ScaleClock SweepTime
variable [Request] [Design] [Scene]

private lemma m_small (b : ℝ) : Ev (m * b < 1) :=
  (small_m.mul_const b).eventually (gt_mem_nhds (by rw [zero_mul]; norm_num))

variable [SetDesk] [SendBill] [ScaleClock] [SweepTime] [Send]

private lemma stamp_late (ht : Ev (20 ≤ R.T)) {D : Hy Desk} (hd : ready D)
    {K : Set cyl} (hK : IsCompact K) (p : Pol) :
    Ev (∀ q ∈ K, 0 < (stamp m p (D.o p) q).1) := by
  obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn continuous_fst.continuousOn
  filter_upwards [Send.fits hd 0, ht, m_small b] with i hf hi hm q hq
  have he : |p.sign * m * q.1| < 1 := by
    rw [abs_mul, abs_mul, abs_of_pos m_pos, show |p.sign| = 1 by cases p <;> simp, one_mul]
    exact (mul_le_mul_of_nonneg_left (hb q hq) m_pos.le).trans_lt hm
  change 0 < D.o p q.2 + p.sign * m * q.1
  linarith only [(abs_lt.mp he).1, offset_lower hi hf p q.2]

private lemma strip_late (ht : Ev (20 ≤ R.T)) {D : Hy Desk} (hd : ready D)
    (b : ℝ) :
    Ev (∀ q, cylRev q ∈ Ray.strip cylRev (D.o .past) m b → 1 ≤ q.1) := by
  filter_upwards [Send.fits hd 0, ht, m_small b] with i hf hi hm q hq
  rw [Ray.strip, mem_ofPred, cylRev_rev] at hq
  linarith only [(abs_lt.mp (hq.trans_lt hm)).1, offset_lower hi hf .past q.2]

private lemma center_late (ht : Ev (20 ≤ R.T)) {D : Hy Desk} (hd : ready D) :
    Ev (∀ θ, 0 < (D.β (0, θ)).1) := by
  filter_upwards [Send.center hd 0, ht] with i hc hi θ
  linarith only [hi, (abs_lt.mp (hc θ)).1, show tol 0 = 1 by norm_num [tol]]

/-! ## Lower scenes -/

namespace Plan

variable {s : AFSeed} {D : Hy Desk} {c : Hy Data}
variable [Wall.FullAPI] [Piece.BasicAPI] [Piece.ConsumeAPI] [SurfaceAPI]

private lemma reads [CopyStressAPI]
    (h : Plan s D c) (ht : Ev (20 ≤ R.T))
    (a : s.experiment.Test) (k : ℕ) :
    Ev (∀ t : Token, t.Valid R D c →
      a.Pass (wallTimes (t.globe D)) (t.globe D).stress m D.o k) := by
  obtain ⟨T, hT, hw, hc⟩ := trial_for h.seed a
  filter_upwards [h.receive hT (k := k+30) (by omega) k, Send.fits h.ready 0,
      stamp_late ht h.ready a.compact T.mode.pol] with i hr hf hl t htok q hq
  obtain ⟨e, he, hd, hp, _⟩ := hr
  have p := htok.pulse hT.mode he hd hp (hf.smooth _).continuous q (hc.symm ▸ hq)
  rw [hw]
  exact ⟨⟨p.1, hl q hq⟩, p.2.mono (by omega) le_rfl⟩

private lemma reads_list [CopyStressAPI]
    (h : Plan s D c) (ht : Ev (20 ≤ R.T))
    (ts : List s.experiment.Test) (k : ℕ) :
    Ev (∀ t : Token, t.Valid R D c → ∀ a ∈ ts,
      a.Pass (wallTimes (t.globe D)) (t.globe D).stress m D.o k) := by
  induction ts with
  | nil => exact Ev.of_forall (by simp)
  | cons a ts ih =>
    filter_upwards [h.reads ht a k, ih] with i ha hs t ht' x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha t ht'
    · exact hs t ht' x hx

private lemma lit [Wall.CausalAPI] [Lor.PathCalc] [Ray.API]
    (h : Plan s D c) (ht : Ev (20 ≤ R.T))
    {b : Box} (hb : s.Quiet b) :
    Ev (∀ t : Token, t.Valid R D c →
      ∃ K, IsCompact K ∧ K ⊆ (t.globe D).h.chronFuture t.U (t.globe D).initial ∧
        Ray.Lit (t.globe D).W.reverse K t.μ World.disk
          (Ray.strip cylRev (D.o .past) m (b.catchBound + 2))) := by
  filter_upwards [h.receive (quiet_trial h.seed hb) le_rfl 0,
    strip_late ht h.ready (b.catchBound + 2)] with i hr hl t ht'
  obtain ⟨e, he, hd, _, hL⟩ := hr
  obtain ⟨_, hc, hu, hK⟩ := ht'.lit he hd (hL rfl)
  exact trim_lit ht'.mg ht'.span ht'.after hc hu hK hl

/-- At a planned center, a finite list of tests suffices to get an actual
lower scene. It still has exactly the planned data on the disk. -/
theorem scene [CopyStressAPI] [Wall.CausalAPI] [TerminalAPI] [Lor.PathCalc] [Ray.API]
    (h : Plan s D c) (hr : Ev (CanReturn R D c))
    (hm : Ev (R.m = m)) (ht : Ev (20 ≤ R.T))
    {b : Box} (hb : s.Quiet b)
    (ts : List s.experiment.Test) :
    Ev (∃ (X : Universe) (μ : V 3 → X.M),
      LowerScene s.experiment ts R O D.o Request.k (b.catchBound + 3) X μ wr ∧
      (∀ θ, X.W.rim μ θ = D.β (0, θ)) ∧
      EqOn (X.g.data μ) (diskData c) (interior disk)) := by
  let k := Request.k
  have hc : TendsCOn ∞ uf (@c) s.d {x | rad x ≤ k} :=
    fun x _ => (h.tracks x).tends
  have hclose :=
    jet_close hc (isCompact_rad_le _) (k := k) (WithTop.coe_le_coe.mpr le_top) (tol_pos (k+1))
  filter_upwards [hm, Send.warp h.ready, center_late ht h.ready, hr,
      Send.fits h.ready k, Send.center h.ready k, ev_lt_wr (k + 1 : ℝ), hclose,
      h.reads_list ht ts (k+1), h.lit ht hb] with i he hw ht' hi hf hβ hwr hj hp hl
  obtain ⟨_, w⟩ := hw
  obtain ⟨t, v⟩ := Token.of_return w ht' hi
  refine ⟨t.globe D, t.μ, ?_, v.rim, v.data⟩
  refine
    { pos := he.symm ▸ m_pos
      width := by linarith only [Box.catchBound_pos b]
      fits := hf
      reg := v.reg
      mg := v.mg
      fixed := v.fixed
      zone := v.zone
      span := v.span
      maps := v.after
      time := fun θ => by rw [v.rim]; exact ht' θ
      timing := fun θ => by rw [v.rim]; exact hβ θ
      large := hwr
      close := ?_
      passes := by rw [he]; exact hp t v
      lit := by rw [he, show b.catchBound + 3 - 1 = b.catchBound + 2 by ring]; exact hl t v }
  intro x hx
  rw [he]
  refine (hj x hx).congr ?_ .rfl
  have hlt : rad x < wr := hx.trans_lt ((lt_add_one _).trans hwr)
  exact (continuous_rad.continuousAt.eventually (gt_mem_nhds hlt)).mono fun _ hy =>
    v.center_data hy

end Plan

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct
