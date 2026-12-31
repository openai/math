module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.VIPhysicalExit
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalScri
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphere

/-!
# Signals in attached spacetimes

Elementary causal theory of a detached collar (possibly covering only
a past set of the spacetime). Then first arrival theory under global
hyperbolicity on the collar with face. As in §JG3 we suppose that the
closure of visibility stays in this past set. Local theory of light
reaching the face is factored out as a `Reception` assumption, discharged
separately under conormal hypotheses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
public section

open SmoothBranching
open Set Filter Topology SmoothBranching.Cau.Plus SmoothBranching.Lor
open scoped Matrix

variable {M N : Mfd 4} {g : Lor M} {R : Set M}

/-- A causal arrival which does not admit a timelike shortcut is
by light and doesn't travel a segment within the boundary. -/
structure Reception (c : Collar N) : Prop where
  push {p q q'} : p ∈ c.P → q ∈ c.D \ c.P → q ≠ q' →
    c.h.Causal c.D p q → c.h.Causal c.D q q' → c.h.Chron c.D p q'
  light {p q} : p ∈ c.P → q ∈ c.D \ c.P → c.h.Causal c.D p q → ¬ c.h.Chron c.D p q →
    ∃ z : Tangent N, z.base = p ∧ Light c.g z ∧
      Ici 0 ⊆ c.g.life c.P z ∧ Tendsto (c.g.pos c.P z) atTop (𝓝 q)

/-- Inputs for first arrival theory. -/
structure Attachment.Signal (a : Attachment M N) (g : Lor M) (R : Set M) : Prop
    extends bridge : a.toBridge.Good g R where
  frame : a.toBondi.Frame a.toCollar
  spacetime : g.Regular 2 R
  gh : a.h.GH a.D
  reception : Reception a.toCollar
  closure_visible : closure a.visible ∩ R ⊆ a.map '' a.P

namespace Bridge

/-- Visible region in collar, and its horizon. -/
@[expose] def seen (a : Bridge M N) : Set N :=
  {x ∈ a.P | a.h.Visible a.P a.D x}

@[expose] def hor (a : Bridge M N) : Set N := frontier a.seen ∩ a.P

variable {a : Bridge M N}

lemma seen_subset : a.seen ⊆ a.P := fun _ h => h.1
lemma hor_subset : a.hor ⊆ a.P := inter_subset_right
lemma image_seen : a.map '' a.seen = a.visible := rfl

namespace Good

variable {x y : N} (h : a.Good g R)
include h

lemma side (hx : x ∈ a.D) :
    ∀ᶠ y in 𝓝 x, (y ∈ a.D ↔ 0 ≤ a.Ω y) ∧ (y ∈ a.P ↔ 0 < a.Ω y) := by
  by_cases hp : x ∈ a.P
  · filter_upwards [h.regular.isOpen.eventually_mem hp] with _ hy
    exact ⟨iff_of_true (h.subset hy) (h.pos _ hy).le, iff_of_true hy (h.pos _ hy)⟩
  obtain ⟨e, he⟩ := h.chart x ⟨hx, hp⟩
  obtain ⟨_, hf, hc, hr⟩ := he.ratio
  filter_upwards [he.side, hc.continuousAt.eventually (lt_mem_nhds hf), hr] with _ hs hy hΩ
  rwa [hΩ, mul_nonneg_iff_of_pos_right hy, mul_pos_iff_of_pos_right hy]

lemma outflow : a.h.Outflow a.D a.Ω where
  half _ hx := (h.side hx).mono fun _ => And.left
  cd _ hx := (h.cd _ hx).of_le (by decide)
  reg := h.reg
  exit x hx hz v hv := by
    have hf := h.future x ⟨hx, fun hp => (h.pos x hp).ne' hz⟩
    have hg := h.continuous.good x hx
    have hb : bil (a.h.mat x) (a.normal x) v = (jac N line a.Ω x *ᵥ v) 0 :=
      bil_raise_left hg.isSymm hg.det_ne ..
    rw [← hb]
    exact hg.bil_causal_time hf.1 hv hf.2.2

lemma visible_subset : a.visible ⊆ R :=
  image_seen (a := a) ▸ (h.iso.mapsTo.mono_left seen_subset).image_subset

lemma map_visible (hx : x ∈ a.P) : a.map x ∈ a.visible ↔ x ∈ a.seen :=
  ⟨fun ⟨_, hy, e⟩ => h.iso.injOn hy.1 hx e ▸ hy, fun h => ⟨_, h, rfl⟩⟩

lemma map_closure_visible (hx : x ∈ a.P) :
    a.map x ∈ closure a.visible ↔ x ∈ closure a.seen := by
  rw [mem_closure_iff_frequently, ← h.iso.map_nhds hx, frequently_map, mem_closure_iff_frequently]
  exact frequently_congr <| (h.regular.isOpen.eventually_mem hx).mono fun _ => h.map_visible

variable [PathTheory]

lemma interior : interior a.D = a.P := Set.ext fun _ =>
  h.outflow.interior_iff.trans
    ⟨fun hx => (h.side hx.1).self_of_nhds.2.mpr hx.2, fun hx => ⟨h.subset hx, h.pos _ hx⟩⟩

lemma phys_of_chron (hxy : a.h.Chron a.D x y) : x ∈ a.P :=
  h.interior ▸ h.outflow.mem_interior hxy.left_mem (h.outflow.pos hxy)

lemma seen_of_chron (hxy : a.h.Chron a.D x y) (hy : y ∈ a.scri) : x ∈ a.seen :=
  ⟨h.phys_of_chron hxy, y, hy, hxy⟩

variable [PushAPI]

lemma past_phys : a.h.PastSet a.D a.P :=
  h.interior ▸ h.outflow.past

lemma map_causal (hx : x ∈ a.P) (hy : y ∈ a.P) :
    g.Causal R (a.map x) (a.map y) ↔ a.h.Causal a.D x y := by
  constructor
  · intro hxy
    let : Nonempty N := ⟨x⟩
    have k := h.iso.invFunOn.map_causal (h.past.causal hxy (mem_image_of_mem _ hy))
    rw [h.iso.injOn.leftInvOn_invFunOn hx, h.iso.injOn.leftInvOn_invFunOn hy,
      h.same.causal_rel] at k
    exact k.mono h.subset
  · intro hxy
    apply h.iso.map_causal
    rw [h.same.causal_rel]
    exact h.past_phys.causal hxy hy

lemma map_chron (hg : g.GoodOn R) (hx : x ∈ a.P) (hy : y ∈ a.P) :
    g.Chron R (a.map x) (a.map y) ↔ a.h.Chron a.D x y := by
  constructor
  · intro hxy
    let : Nonempty N := ⟨x⟩
    have k := h.iso.invFunOn.map_chron (h.past.chron hg hxy (mem_image_of_mem _ hy))
    rw [h.iso.injOn.leftInvOn_invFunOn hx, h.iso.injOn.leftInvOn_invFunOn hy,
      h.same.chron] at k
    exact k.mono h.subset
  · intro hxy
    apply h.iso.map_chron
    rw [h.same.chron]
    exact h.past_phys.chron h.continuous hxy hy

lemma open_seen : IsOpen a.seen := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨_, _, hy, hxy⟩
  exact (h.outflow.eventually_left hxy).mono fun _ hz => h.seen_of_chron hz hy

lemma past_seen : a.h.PastSet a.D a.seen := by
  rintro _ _ hxy ⟨_, _, hz, hyz⟩
  exact h.seen_of_chron (h.outflow.pushUp.right hxy hyz) hz

lemma open_visible : IsOpen a.visible :=
  (h.iso.restrict h.open_seen seen_subset).isOpen_image

lemma past_visible : g.PastSet R a.visible := by
  rintro p _ hpq ⟨y, hy, rfl⟩
  obtain ⟨x, hx, rfl⟩ := h.past hpq (mem_image_of_mem _ hy.1)
  exact ⟨x, h.past_seen ((h.map_causal hx hy.1).mp hpq) hy, rfl⟩

lemma not_seen (hx : x ∈ a.hor) : x ∉ a.seen := (h.open_seen.frontier_eq ▸ hx.1).2

lemma map_horizon (hx : x ∈ a.P) :
    a.map x ∈ a.horizon R ↔ x ∈ a.hor := by
  rw [horizon, hor, h.open_visible.frontier_eq, h.open_seen.frontier_eq, mem_inter_iff, mem_inter_iff,
    Set.mem_sdiff, Set.mem_sdiff, h.map_closure_visible hx, h.map_visible hx]
  exact and_congr Iff.rfl (iff_of_true (h.iso.mapsTo hx) hx)

lemma eventually_seen (hx : x ∈ a.scri) : ∀ᶠ z in 𝓝[a.P] x, z ∈ a.seen := by
  obtain ⟨U, hu, hr, hp⟩ := h.outflow.new_open
  obtain ⟨S, T, hs, ht, he⟩ := h.outflow.locallyClosed
  have hd := Set.ext_iff.mp he
  have hj := hr.mono (hr.isOpen.inter hs) inter_subset_left
  obtain ⟨y, hy⟩ := (hj.toGoodOn.frequent_chron
    (hj.isOpen.mem_nhds ⟨hu hx.1, ((hd x).mp hx.1).1⟩)).1.exists
  have hy' : y ∉ a.P := fun k => hx.2 (h.phys_of_chron
    (hp.chron hr.toGoodOn (hy.mono inter_subset_left) (h.subset k)))
  refine eventually_nhdsWithin_iff.mpr <|
    (hy.eventually_left hj.toGoodOn hj.isOpen).mono ?_
  rintro _ ⟨p, k, m, rfl, rfl⟩ hz
  obtain ⟨t, ht', hf, _⟩ := Lor.firstExit k.continuousOn zero_le_one h.regular.isOpen hz hy'
  rw [h.regular.isOpen.frontier_eq] at hf
  have hpt : p t ∈ a.scri :=
    ⟨(hd _).mpr ⟨(m ⟨ht'.1.le, ht'.2⟩).2,
      closure_minimal (fun _ hq => ((hd _).mp (h.subset hq)).2) ht hf.1⟩, hf.2⟩
  exact h.seen_of_chron (hp.chron hr.toGoodOn
    (k.chron_of_lt (m.mono_right inter_subset_left) ht'.1
      (Icc_subset_Icc le_rfl ht'.2)) hpt.1) hpt

end Good
end Bridge

namespace Bondi

variable {b : Bondi N} {c : Collar N}
variable {p : ℝ × sph 2} {u v : ℝ} {θ : sph 2}

lemma lower (le : u ≤ v) (hv : (v, θ) ∈ b.dom) : (u, θ) ∈ b.dom :=
  lt_of_le_of_lt (WithTop.coe_le_coe.mpr le) hv

lemma higher (hu : (u, θ) ∈ b.dom) : ∃ v, u < v ∧ (v, θ) ∈ b.dom := by
  obtain ⟨(v : WithTop ℝ), huv, hv⟩ := exists_between (show ↑u < b.last θ from hu)
  obtain ⟨v, rfl⟩ := WithTop.ne_top_iff_exists.mp hv.ne_top
  exact ⟨v, WithTop.coe_lt_coe.mp huv, hv⟩

namespace Frame

variable (k : b.Frame c)
include k

lemma mem (hp : p ∈ b.dom) : b.e p ∈ c.D \ c.P :=
  k.image ▸ mem_image_of_mem _ hp

lemma continuousAt (hp : p ∈ b.dom) : ContinuousAt b.e p :=
  (k.cd.cdAt (k.isOpen.mem_nhds hp)).continuousAt

lemma injOn : InjOn b.e b.dom := injOn_iff_injective.mpr k.emb.injective

lemma velocity (hp : (u, θ) ∈ b.dom) :
    HasVelAt N (fun t => b.e (t, θ))
      ((jac (line ×ᵐ sph 2) N b.e (u, θ)).col 0) u := by
  have s : HasVelAt (line ×ᵐ sph 2) (fun t : ℝ => (t, θ)) (Pi.single 0 1) u := by
    have e : vprod 1 2 ((fun _ => 1), 0) = Pi.single 0 1 := by
      rw [vprod_eq_append]
      funext i
      fin_cases i <;> rfl
    rw [← e]
    exact (hasVelAt_line_iff.mpr (hasDerivAt_id u)).prodMk hasVelAt_const
  rw [← Matrix.mulVec_single_one]
  exact ((k.cd.cdAt (k.isOpen.mem_nhds hp)).hasJacAt le_rfl).comp_hasVelAt u s

lemma causal [PathTheory] (h : c.Good) (le : u ≤ v) (hv : (v, θ) ∈ b.dom) :
    c.h.Causal c.D (b.e (u, θ)) (b.e (v, θ)) := by
  refine CausalOn.causal (p := fun t => b.e (t, θ)) (.of_hasVelWithinAt ?_) le
    (fun _ ht => (k.mem (lower ht.2 hv)).1)
  intro t ht
  have hp := lower ht.2 hv
  refine ⟨_, (k.velocity hp).hasVelWithinAt, ?_⟩
  apply (Cone.causal_smul_iff _ (k.scale_pos _ hp)).mp
  rw [k.normalization _ hp]
  exact (h.future _ (k.mem hp)).1

lemma low : ∃ u, ∀ θ, (u, θ) ∈ b.dom := by
  let U (u : ℝ) := Prod.mk u ⁻¹' b.dom
  have cover : univ ⊆ ⋃ u, U u := by
    intro θ _
    obtain ⟨z, hz⟩ := exists_lt (b.last θ)
    obtain ⟨u, rfl⟩ := WithTop.ne_top_iff_exists.mp hz.ne_top
    exact mem_iUnion.mpr ⟨u, hz⟩
  obtain ⟨u, hu⟩ := isCompact_univ.elim_directed_cover U
    (fun _ => k.isOpen.preimage (continuous_const.prodMk continuous_id)) cover
    fun u v => ⟨min u v, fun _ => lower (min_le_left _ _), fun _ => lower (min_le_right _ _)⟩
  exact ⟨u, fun _ => hu trivial⟩

lemma connected : IsConnected (c.D \ c.P) := by
  have hd : IsConnected b.dom := by
    obtain ⟨u, hu⟩ := k.low
    obtain ⟨θ₀⟩ := (inferInstance : Nonempty (sph 2))
    refine ⟨⟨_, hu θ₀⟩, isPreconnected_of_forall (u, θ₀) ?_⟩
    rintro ⟨t, θ⟩ hp
    refine ⟨({u} ×ˢ univ) ∪ (Iic (max u t) ×ˢ {θ}), union_subset ?_ ?_,
      Or.inl ⟨rfl, trivial⟩, Or.inr ⟨le_max_right u t, rfl⟩,
      .union (u, θ) ⟨rfl, trivial⟩ ⟨le_max_left u t, rfl⟩
        (isPreconnected_singleton.prod isPreconnected_univ)
        (isPreconnected_Iic.prod isPreconnected_singleton)⟩
    · rintro ⟨v, _⟩ ⟨(rfl : v = u), _⟩; exact hu _
    · rintro ⟨v, θ'⟩ ⟨hv, (rfl : θ' = θ)⟩
      exact (le_max_iff.mp hv).elim (fun l => lower l (hu _)) (fun l => lower l hp)
  rw [← k.image]
  exact hd.image _ (fun _ hp => (k.continuousAt hp).continuousWithinAt)

/-- Properness of the labeling into the boundary and hence into D. -/
lemma compact (h : c.Good) {K : Set N} (hk : IsCompact K) (hd : K ⊆ c.D) :
    IsCompact (b.dom ∩ b.e ⁻¹' K) := by
  have h' : IsCompact ((b.dom.domRestrict b.e) ⁻¹' K) := by
    rw [k.emb.isCompact_iff, image_preimage_eq_inter_range, range_domRestrict, k.image,
      ← inter_sdiff_assoc, inter_eq_left.mpr hd]
    exact hk.inter_right h.regular.isOpen.isClosed_compl
  have k' := h'.image continuous_subtype_val
  change IsCompact (_ '' (Subtype.val ⁻¹' (b.e ⁻¹' K))) at k'
  rwa [image_preimage_eq_inter_range, Subtype.range_val, inter_comm] at k'

end Frame
end Bondi

namespace Attachment.Signal

variable {a : Attachment M N} (s : a.Signal g R)
variable {x y : N} {m n : M} {p : ℝ × sph 2} {u v : ℝ} {θ : sph 2}
include s

lemma closed : a.Closed :=
  isOpen_compl_iff.mp <| isOpen_iff_mem_nhds.mpr fun _ hn =>
    ((continuous_subtype_val.prodMap continuous_subtype_val).tendsto _).eventually <|
      s.gh.eventually_not_causal (Subtype.coe_prop _) (Subtype.coe_prop _) hn

lemma map_sends (hx : x ∈ a.P) (hp : p ∈ a.dom) :
    a.sends (a.map x) p ↔ a.h.Causal a.D x (a.e p) :=
  ⟨fun ⟨_, _, hy, e, h⟩ => s.iso.injOn hy hx e ▸ h, fun h => ⟨hp, x, hx, rfl, h⟩⟩

lemma map_sendsChron (hx : x ∈ a.P) (hp : p ∈ a.dom) :
    a.sendsChron (a.map x) p ↔ a.h.Chron a.D x (a.e p) :=
  ⟨fun ⟨_, _, hy, e, h⟩ => s.iso.injOn hy hx e ▸ h, fun h => ⟨hp, x, hx, rfl, h⟩⟩

/-- The preimage, in the closed visible region, of a compact set is compact. -/
lemma compact_visible {K : Set M} (hk : IsCompact K) (hr : K ⊆ R) :
    ∃ L, IsCompact L ∧ L ⊆ a.P ∧ a.map '' L = K ∩ closure a.visible := by
  have : Nonempty N := s.frame.connected.nonempty.to_subtype.map Subtype.val
  have hsub : K ∩ closure a.visible ⊆ a.map '' a.P := fun _ hv => s.closure_visible ⟨hv.2, hr hv.1⟩
  let f := s.iso.toOpenPartialHomeomorph
  exact ⟨_, (hk.inter_right isClosed_closure).image_of_continuousOn (f.symm.continuousOn.mono hsub),
    (f.symm.mapsTo.mono_left hsub).image_subset, (f.rightInvOn.mono hsub).image_image⟩

variable [PathTheory]

lemma later (h : a.sends m (u, θ)) (lt : u < v) (hv : (v, θ) ∈ a.dom) :
    a.sendsChron m (v, θ) := by
  obtain ⟨hu, x, hx, rfl, h⟩ := h
  exact ⟨hv, x, hx, rfl, s.reception.push hx (s.frame.mem hu)
    (fun he => lt.ne (congrArg Prod.fst (s.frame.injOn hu hv he)))
    h (s.frame.causal s.collar lt.le hv)⟩

lemma sends (h : a.sendsChron m p) : a.sends m p :=
  let ⟨hp, x, hx, e, h⟩ := h; ⟨hp, x, hx, e, h.causal s.continuous⟩

lemma visible_iff : m ∈ a.visible ↔ ∃ p, a.sends m p := by
  constructor
  · rintro ⟨x, ⟨hx, y, hy, h⟩, rfl⟩
    rw [← s.frame.image] at hy
    obtain ⟨p, hp, rfl⟩ := hy
    exact ⟨p, hp, x, hx, rfl, h.causal s.continuous⟩
  · rintro ⟨⟨u, θ⟩, h⟩
    obtain ⟨_, lt, hv⟩ := Bondi.higher h.1
    obtain ⟨_, x, hx, rfl, hh⟩ := s.later h lt hv
    exact ⟨x, ⟨hx, _, s.frame.mem hv, hh⟩, rfl⟩

lemma seen_of_causal (hx : x ∈ a.P) (hy : y ∈ a.scri) (hxy : a.h.Causal a.D x y) :
    x ∈ a.seen := by
  obtain ⟨p, hp, rfl⟩ := show y ∈ a.e '' a.dom from s.frame.image.symm ▸ hy
  exact (s.map_visible hx).mp (s.visible_iff.mpr ⟨p, hp, x, hx, rfl, hxy⟩)

omit [PathTheory] in
lemma light_of_not_chron (h : a.sends m p) (hn : ¬ a.sendsChron m p) : a.light m p := by
  obtain ⟨hp, x, hx, rfl, h⟩ := h
  obtain ⟨z, rfl, hz⟩ := s.reception.light hx (s.frame.mem hp) h (mt (s.map_sendsChron hx hp).mpr hn)
  exact ⟨hp, z, rfl, hz⟩

/-- Uniform lower bound on causal arrival times. -/
lemma lower {K : Set N} (hk : IsCompact K) (hd : K ⊆ a.D) :
    ∃ w : ℝ, (∀ θ, (w, θ) ∈ a.dom) ∧ ∀ x ∈ K, ∀ p ∈ a.dom,
      a.h.Causal a.D x (a.e p) → w < p.1 := by
  obtain ⟨v, hv⟩ := s.frame.low
  let L := range (fun θ => a.e (v, θ))
  have hl : IsCompact L := isCompact_range <|
    continuous_iff_continuousAt.mpr fun θ =>
      (s.frame.continuousAt (hv θ)).comp (continuousAt_const.prodMk continuousAt_id)
  have hld : L ⊆ a.D := range_subset_iff.mpr fun θ => (s.frame.mem (hv θ)).1
  obtain ⟨z, hz⟩ := ((s.frame.compact s.collar (s.gh.diamond hk hd hl hld)
    (inter_subset_left.trans future_subset)).image continuous_fst).bddBelow
  obtain ⟨w, hw⟩ := exists_lt (min z v)
  obtain ⟨hwz, hwv⟩ := lt_min_iff.mp hw
  refine ⟨w, fun θ => Bondi.lower hwv.le (hv θ), ?_⟩
  rintro x hx ⟨u, θ⟩ hp h
  rcases le_total v u with hu|hu
  · exact hwv.trans_le hu
  · exact hwz.trans_le (hz ⟨_, ⟨hp, ⟨x, hx, h⟩,
      _, mem_range_self θ, s.frame.causal s.collar hu (hv θ)⟩, rfl⟩)

lemma lower_visible {K : Set M} (hk : IsCompact K) (hr : K ⊆ R) :
    ∃ w : ℝ, (∀ θ, (w, θ) ∈ a.dom) ∧ ∀ m ∈ K, ∀ p, a.sends m p → w < p.1 := by
  obtain ⟨_, hl, hd, he⟩ := s.compact_visible hk hr
  obtain ⟨w, hw, hw'⟩ := s.lower hl (hd.trans s.subset)
  refine ⟨w, hw, fun m hm p h => ?_⟩
  obtain ⟨x, hx, rfl⟩ := he.symm.subset ⟨hm, subset_closure (s.visible_iff.mpr ⟨p, h⟩)⟩
  exact hw' _ hx _ h.1 ((s.map_sends (hd hx) h.1).mp h)

lemma represents : a.Represents R := by
  intro _ hr hk
  obtain ⟨w, hw, hw'⟩ := s.lower_visible hk hr
  obtain ⟨θ⟩ := (inferInstance : Nonempty (sph 2))
  exact ⟨_, s.frame.mem (hw θ), fun x hx hm h =>
    lt_irrefl w (hw' _ hm (w, θ) ⟨hw θ, x, hx, rfl, h⟩)⟩

lemma good (sep : a.Separated R) : a.Good g R where
  bridge := s.bridge
  separated := sep
  connected := s.frame.connected
  represents := s.represents
  frame := s.frame
  closed := s.closed
  closure_visible := s.closure_visible

lemma eventually_not_sends (hm : m ∈ R) (hp : p ∈ a.dom) (hn : ¬ a.sends m p) :
    ∀ᶠ z in 𝓝 (m, p), ¬ a.sends z.1 z.2 := by
  by_cases hv : m ∈ closure a.visible
  · obtain ⟨x, hx, rfl⟩ := s.closure_visible ⟨hv, hm⟩
    rw [nhds_prod_eq, ← s.iso.map_nhds hx, prod_map_left, eventually_map]
    have k := (tendsto_fst.prodMk_nhds ((s.frame.continuousAt hp).tendsto.comp tendsto_snd)).eventually
      (s.gh.eventually_not_causal (s.subset hx) (s.frame.mem hp).1
        (mt (s.map_sends hx hp).mpr hn))
    filter_upwards [k, tendsto_fst.eventually (s.regular.isOpen.eventually_mem hx)] with _ hz hz'
    exact fun h => hz ((s.map_sends hz' h.1).mp h)
  · have ht : ∀ᶠ z in 𝓝 (m, p), z.1 ∉ closure a.visible :=
      (continuous_fst.tendsto (m,p)).eventually <|
        (isClosed_closure (s := a.visible)).isOpen_compl.eventually_mem hv
    exact ht.mono
      fun _ hz h => hz (subset_closure (s.visible_iff.mpr ⟨_, h⟩))

lemma sends_mem (h : a.sends m p) : m ∈ R :=
  s.visible_subset (s.visible_iff.mpr ⟨p, h⟩)

lemma exists_first (h : a.sends m (u, θ)) :
    ∃ t, a.first m θ t := by
  have hm := s.sends_mem h
  let A := {t | a.sends m (t, θ)}
  have hb : BddBelow A :=
    let ⟨w, _, hw⟩ := s.lower_visible isCompact_singleton (singleton_subset_iff.mpr hm)
    ⟨w, fun _ ht => (hw _ rfl _ ht).le⟩
  refine ⟨sInf A, ?_, (isGLB_csInf ⟨u, h⟩ hb).1⟩
  by_contra hn
  have hd := Bondi.lower (csInf_le hb (show u ∈ A from h)) h.1
  have ht : sInf A ∈ closure A := csInf_mem_closure ⟨u, h⟩ hb
  exact mem_closure_iff_frequently.mp ht <|
    (tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually
      (s.eventually_not_sends hm hd hn)

variable [PushAPI]

lemma open_sendsChron (h : a.sendsChron m p) :
    ∀ᶠ z in 𝓝 (m, p), a.sendsChron z.1 z.2 := by
  obtain ⟨hp, x, hx, rfl, h⟩ := h
  obtain ⟨y, hxy, hyp⟩ := h.split
  rw [nhds_prod_eq, ← s.iso.map_nhds hx, prod_map_left, eventually_map]
  filter_upwards [tendsto_fst.eventually (s.outflow.eventually_left hxy),
    tendsto_snd.eventually (s.frame.isOpen.eventually_mem hp),
    ((s.frame.continuousAt hp).tendsto.comp tendsto_snd).eventually
      (eventually_nhdsWithin_iff.mp (s.outflow.eventually_right hyp))] with z hx hp hy
  exact (s.map_sendsChron (s.phys_of_chron hx) hp).mpr (hx.trans (hy (s.frame.mem hp).1))

lemma first_iff : a.first m θ u ↔ a.sends m (u, θ) ∧ ¬ a.sendsChron m (u, θ) := by
  constructor
  · refine fun h => ⟨h.1, fun hc => ?_⟩
    have k : ∀ᶠ t in 𝓝 u, a.sendsChron m (t, θ) :=
      (tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually
        (s.open_sendsChron hc)
    obtain ⟨t, ht, hc'⟩ := ((eventually_mem_nhdsWithin (s := Iio u)).and
      (k.filter_mono nhdsWithin_le_nhds)).exists
    exact (show t < u from ht).not_ge (h.2 (s.sends hc'))
  · exact fun h => ⟨h.1, fun _ ht => le_of_not_gt (fun lt => h.2 (s.later ht lt h.1.1))⟩

lemma light (h : a.first m θ u) : a.light m (u, θ) :=
  s.light_of_not_chron h.1 (s.first_iff.mp h).2

lemma prior (hmn : g.Causal R m n) (h : a.sends n p) : a.sends m p := by
  obtain ⟨hp, y, hy, rfl, h⟩ := h
  obtain ⟨x, hx, rfl⟩ := s.past hmn (mem_image_of_mem _ hy)
  exact (s.map_sends hx hp).mpr (((s.map_causal hx hy).mp hmn).trans h)

lemma prior_left (hmn : g.Chron R m n) (h : a.sends n p) : a.sendsChron m p := by
  obtain ⟨hp, y, hy, rfl, h⟩ := h
  have hg := s.spacetime.toGoodOn
  obtain ⟨x, hx, rfl⟩ := s.past (hmn.causal hg) (mem_image_of_mem _ hy)
  exact (s.map_sendsChron hx hp).mpr (s.outflow.pushUp.left ((s.map_chron hg hx hy).mp hmn) h)

lemma prior_right (hmn : g.Causal R m n) (h : a.sendsChron n p) : a.sendsChron m p := by
  obtain ⟨hp, y, hy, rfl, h⟩ := h
  obtain ⟨x, hx, rfl⟩ := s.past hmn (mem_image_of_mem _ hy)
  exact (s.map_sendsChron hx hp).mpr (s.outflow.pushUp.right ((s.map_causal hx hy).mp hmn) h)

lemma image_hor : a.map '' a.hor = a.horizon R := by
  ext m
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (s.map_horizon hx.2).mpr hx
  · intro hm
    obtain ⟨x, hx, rfl⟩ := s.closure_visible ⟨frontier_subset_closure hm.1, hm.2⟩
    exact ⟨x, (s.map_horizon hx).mp hm, rfl⟩

end Attachment.Signal

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
