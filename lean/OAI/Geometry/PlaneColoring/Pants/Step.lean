module

public import OAI.Geometry.PlaneColoring.Pants.Sides

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Pants

open Set Filter _root_.Topology Metric
open scoped ComplexConjugate

/-!
### One step of the pants iteration

Iterate around one hole. There is a *fixed*
shield around the other hole: its boundary misses the starting side T
(and therefore belongs to the opposite side). Zones on either side cannot
hit that boundary, because they would have to contain the whole boundary
and that is obstructed by winding. Work outside the shield's interior.

See `Planar` for our replacement of Jordan polygons by less regular
enclosures.
-/

variable {P : Post}

def InfluenceLaw (C : Carrier P) : Prop :=
  ∀ ⦃U X Γ h g η δ τ⦄, C.LiftReq U X Γ h g η δ → 0 < τ → τ ≤ δ →
    C.Influence U X Γ h g η τ

def Margin (H : Hole) (δ : ℝ) : Prop :=
  ∀ x ∈ H.Dᶜ, ∀ y ∈ H.Dᶜ, dist x y ≤ 1+3*δ → dist (H.g x) (H.g y) ≤ 1/2-δ

structure Setup (C : Carrier P) where
  H : Hole
  L : Hole
  T : Finset Color
  B : Set ℂ
  δ : ℝ
  far : 100 < dist H.p L.p
  triple : T.card = 3
  shield : Around L B
  shield_small : B ⊆ closedBall L.p 20
  shield_disjoint : Disjoint (frontier B) (side C T)
  pos : 0 < δ
  small : δ ≤ 1/1000000
  marginH : Margin H δ
  marginL : Margin L δ
  third : (∃ t, P.Center t) → H.Third ∧ L.Third
  disk : ball H.p (4*δ) ⊆ H.D
  safe : ∀ x ∈ closure H.D, ¬ P.Dangerous T (C.proj x)
  close : C.Close δ
  light : LightBound C
  rich : P.RichPockets
  influence : InfluenceLaw C

namespace Setup

variable {C : Carrier P} (S : Setup C)

include S in
lemma closeOne : C.Close 1 :=
  fun x => (S.close x).trans_le (S.small.trans (by norm_num))

def U : Bool → Finset Color
  | false => S.T
  | true => S.Tᶜ

lemma card (b) : (S.U b).card = 3 := by
  cases b with
  | false => exact S.triple
  | true =>
    have hc : Fintype.card Color = 6 := by decide
    rw [U, Finset.card_compl, S.triple,hc]

lemma complU (b) : S.U (!b) = (S.U b)ᶜ := by cases b <;> simp [U]

def X : Set ℂ := S.H.Dᶜ ∩ (interior S.B)ᶜ

lemma closedX : IsClosed S.X :=
  S.H.op.isClosed_compl.inter isOpen_interior.isClosed_compl

lemma outH : S.X ⊆ S.H.Dᶜ := inter_subset_left
lemma outL : S.X ⊆ S.L.Dᶜ := fun _ hx h => hx.2 (S.shield.home h)
lemma notLp : S.L.p ∉ S.X := fun h => (S.outL h) S.L.home

lemma contH : ContinuousOn S.H.g S.X := S.H.cont.mono S.outH
lemma contL : ContinuousOn S.L.g S.X := S.L.cont.mono S.outL

lemma shield_far : Disjoint S.B (closedBall S.H.p 20) := by
  apply disjoint_left.mpr
  intro x hx hy
  have tri := dist_triangle S.H.p x S.L.p
  rw [dist_comm _ x] at tri
  linarith [mem_closedBall.mp (S.shield_small hx), mem_closedBall.mp hy, S.far]

lemma shieldX : frontier S.B ⊆ S.X := by
  intro x hx
  refine ⟨fun h => ?_,hx.2⟩
  exact disjoint_left.mp S.shield_far
    (S.shield.compact.isClosed.frontier_subset hx)
    (closedBall_subset_closedBall (by norm_num : (4:ℝ) ≤ 20) (S.H.small h))

lemma shieldSide : frontier S.B ⊆ side C (S.U true) := fun _ hx =>
  (sides C S.T).resolve_left (disjoint_left.mp S.shield_disjoint hx)

lemma lift20 : RealLift (polar S.L.p) (closedBall S.H.p 20) :=
  realLift_polar_disk ((by norm_num : (20:ℝ) ≤ 100).trans_lt S.far)

lemma lift_iff {A} (hx : A ⊆ S.X) :
    RealLift (polar S.L.p) A ↔ RealLift S.L.g A :=
  (S.L.diff.mono (hx.trans S.outL)).diff_iff

lemma comparison (C : Carrier P) {τ} (pos : 0 < τ) : Nonempty (P.Comparison τ) := by
  obtain ⟨b,-⟩ := C.compare pos isOpen_univ (subset_univ _)
  exact ⟨b⟩

structure Observer where
  b : Bool
  K : Set ℂ
  around : Around S.H K
  side : frontier K ⊆ Pants.side C (S.U b)
  ext : frontier K ⊆ S.X
  dust : Disjoint (frontier K) C.dust
  lift : RealLift (polar S.L.p) (frontier K)

lemma start : Nonempty S.Observer := by
  obtain ⟨K,hk,hkb,hks,hkd⟩ := initial S.H S.light S.closeOne S.safe
  have small : frontier K ⊆ closedBall S.H.p 20 :=
    hk.compact.isClosed.frontier_subset.trans hkb
  exact ⟨⟨true, K, hk,
    fun _ hx => (sides C S.T).resolve_left (disjoint_left.mp hks hx),
    fun _ hx => ⟨hk.out hx, fun h =>
      disjoint_left.mp S.shield_far (interior_subset h) (small hx)⟩,
    hkd, S.lift20.mono small⟩⟩

variable {S}

namespace Observer

variable (o : S.Observer)

abbrev Γ := frontier o.K

def Active : Prop := o.Γ ⊆ C.active (S.U o.b)

lemma inactive (ha : ¬o.Active) : o.Γ ⊆ Pants.inactive C (S.U o.b) :=
  (active_or_inactive _ _ o.around.conn.isPreconnected o.side).resolve_left ha

lemma misses : S.L.p ∉ interior o.K :=
  fun h => o.lift.no_half (o.around.half h)

lemma diam : S.δ ≤ Metric.diam (C.proj '' o.Γ) := by
  by_contra! hn
  obtain ⟨x,hx⟩ := o.around.conn.nonempty
  have hf : o.Γ ⊆ closedBall x (3*S.δ) := by
    intro y hy
    rw [mem_closedBall]
    have d := dist_le_diam_of_mem
      (o.around.compact_frontier.image C.proper.continuous).isBounded
      (mem_image_of_mem _ hy) (mem_image_of_mem _ hx)
    have tri := dist_triangle4 y (C.proj y) (C.proj x) x
    rw [dist_comm (C.proj x) x] at tri
    change _ ≤ Metric.diam (C.proj '' o.Γ) at d
    linarith [S.close x, S.close y]
  have hp := disk_of_frontier o.around.compact hf o.around.mem_p
  rw [mem_closedBall, dist_comm] at hp
  exact o.around.out hx (S.disk (mem_ball.mpr (by linarith [S.pos])))

/-- Compact clopen influence zone of an observer. In the inactive
case it contains all inactive observers on its side. -/
structure Zone (τ : ℝ) where
  cmp : P.Comparison τ
  Ω : Set ℂ
  piece : Piece (Pants.side C (S.U o.b) ∩ S.X) Ω
  compact : IsCompact Ω
  sub : o.Γ ⊆ Ω
  lift : RealLift (polar S.L.p) Ω
  trace : ∀ x ∈ o.Γ, ∀ y ∈ S.X \ Ω,
    dist (S.H.g x) (S.H.g y) < S.δ → dist (S.L.g x) (S.L.g y) < S.δ →
      C.Trace (S.U o.b) cmp o.Γ x y
  inactive : ¬o.Active → ∀ r : S.Observer, r.b = o.b → ¬r.Active → r.Γ ⊆ Ω

variable {τ : ℝ}

private lemma zone_inactive (ha : ¬o.Active) (pos : 0 < τ) : Nonempty (o.Zone τ) := by
  obtain ⟨cmp⟩ := comparison C pos
  obtain ⟨A,hp,hc,hs,hb⟩ := S.light.inactive_patch (S.U o.b) S.H.p
  have hi (r : S.Observer) (he : r.b = o.b) (hr : ¬r.Active) : r.Γ ⊆ A ∩ S.X := by
    have hi := r.inactive hr
    rw [he] at hi
    exact subset_inter ((subset_inter hi (r.around.inactive_near S.light hi)).trans hs)
      r.ext
  refine ⟨⟨cmp, _, ((inactive_piece _ _).trans hp).inter S.closedX,
    hc.inter_right S.closedX, hi o rfl ha,
    S.lift20.mono (inter_subset_left.trans (hb.trans ball_subset_closedBall)),
    ?_, fun _ => hi⟩⟩
  intro x hx y hy _ _ t t' ht
  exact (disjoint_left.mp (active_disjoint _ _) ⟨_,ht⟩ (o.inactive ha hx)).elim

private def Poor : Prop :=
  ∀ x ∈ o.Γ, ∀ t, C.ActEntry (S.U o.b) x t → P.Center t →
    ∀ u v, P.Edge t u → P.Edge t v → P.color u ∈ S.U o.b → P.color v ∈ S.U o.b →
      P.color u = P.color v

private lemma zone_rich (ha : o.Active) (hn : ¬o.Poor) (pos : 0 < τ) :
    Nonempty (o.Zone τ) := by
  obtain ⟨cmp⟩ := comparison C pos
  unfold Poor at hn
  push Not at hn
  obtain ⟨x,hx,t,ht,hc,u,v,hu,hv,hu',hv',hne⟩ := hn
  obtain ⟨A,hp,htA,rich⟩ := S.rich (S.card _) hc ht.2.1 hu hv hu' hv' hne
  have hs : o.Γ ⊆ pocketSites C (S.U o.b) A :=
    (pocket_piece hp).captures o.around.conn.isPreconnected o.side
      ⟨_,hx,_,ht,htA⟩
  have hb := (o.around.pocket_near hp S.closeOne hs).trans
    (closedBall_subset_closedBall (by norm_num : (12:ℝ) ≤ 20))
  have cp := (isCompact_closedBall ..).of_isClosed_subset (pocket_piece hp).closed hb
  refine ⟨⟨cmp, _, (pocket_piece hp).inter S.closedX, cp.inter_right S.closedX,
    subset_inter hs o.ext, S.lift20.mono (inter_subset_left.trans hb),
    ?_, fun h => (h ha).elim⟩⟩
  intro z hz y hy _ _ s s' hs₁ hs₂ he hf
  have hA := rich (pocket_all hp (hs hz) hs₁) he hf
  exact (hy.2 ⟨⟨_,hs₂,hA⟩,hy.1⟩).elim

private lemma liftReq (ha : o.Active) (hp : o.Poor) :
    C.LiftReq (S.U o.b) S.X o.Γ S.H.g S.L.g S.δ S.δ where
  card := S.card _
  closed := S.closedX
  compact := o.around.compact_frontier
  subset := subset_inter ha o.ext
  disjoint := o.dust
  home := o.around.connected_half
  other := (S.lift_iff o.ext).mp o.lift
  continuous_h := S.contH
  continuous_g := S.contL
  eta_pos := S.pos
  close := S.close
  sep x hx y hy hd :=
    ⟨S.marginH _ (S.outH hx) _ (S.outH hy) hd,
     S.marginL _ (S.outL hx) _ (S.outL hy) hd⟩
  center_sep hc x hx y hy hd := by
    have d : dist x y ≤ 1.03 := by linarith [S.small]
    exact ⟨(S.third hc).1 _ (S.outH hx) _ (S.outH hy) d,
           (S.third hc).2 _ (S.outL hx) _ (S.outL hy) d⟩
  poor := hp

lemma zone (pos : 0 < τ) (le : τ ≤ S.δ) : Nonempty (o.Zone τ) := by
  by_cases ha : o.Active
  · by_cases hp : o.Poor
    · obtain ⟨cmp,Ω,hs,hc,hΩ,hd,hl,tr⟩ := S.influence (o.liftReq ha hp) pos le
      exact ⟨⟨cmp, Ω, ((active_piece _ _).inter S.closedX).trans ⟨hΩ,hc.isClosed,hd⟩,
        hc, hs, (S.lift_iff (hΩ.trans inter_subset_right)).mpr hl,
        fun x hx => tr x (hs hx), fun h => (h ha).elim⟩⟩
    · exact o.zone_rich ha hp pos
  · exact o.zone_inactive ha pos

variable {o}

lemma Zone.disjoint (z : o.Zone τ) : Disjoint z.Ω S.B := by
  apply disjoint_left.mpr
  intro x hx hxB
  have h := z.piece.sub hx
  have hf : x ∈ frontier S.B := ⟨subset_closure hxB,h.2.2⟩
  cases he : o.b
  · rw [he] at h
    exact disjoint_left.mp S.shield_disjoint hf h.1
  · have hs : frontier S.B ⊆ z.Ω :=
      z.piece.captures S.shield.conn.isPreconnected
        (subset_inter (by rw [he]; exact S.shieldSide) S.shieldX)
        ⟨x,hf,hx⟩
    exact (z.lift.mono hs).no_half (S.shield.half S.shield.interior_p)

/-- `p` expands `o` past its zone. -/
structure Step (z : o.Zone τ) (p : S.Observer) : Prop where
  flip : p.b = !o.b
  grow : o.K ⊆ interior p.K
  avoid : ∀ r : S.Observer, r.b = o.b → p.K ⊆ r.K → Disjoint r.Γ z.Ω

lemma Zone.expand (z : o.Zone τ) : ∃ p, Step z p := by
  -- A neighborhood off the fixed shield, small enough to retain the lift.
  obtain ⟨U,hu,hΩ,hl⟩ := z.lift.polar_nhds z.compact.isClosed
    (fun h => S.notLp (z.piece.sub h).2)
  obtain ⟨N,hn,hΩN,hnu,hns,hnd⟩ := contour C z.piece z.compact subset_rfl inter_subset_right
    (hu.inter S.shield.compact.isClosed.isOpen_compl)
    (subset_inter hΩ z.disjoint.subset_compl_right)
  obtain ⟨K,hk,hf,outer⟩ := Enclosure.exists_outer hn S.H.p
  have absorbs (r : S.Observer) (hr : r.Γ ⊆ z.Ω) : r.K ⊆ interior K :=
    outer _ r.around.compact r.around.pre r.around.mem_p (hr.trans hΩN)
  have grow := absorbs o z.sub
  have ha : Around S.H K :=
    ⟨hk, o.around.home.trans (interior_subset.trans grow)⟩
  have sub := hf.trans (hn.isClosed.frontier_subset.trans hnu)
  have hx : frontier K ⊆ S.X := fun _ hx =>
    ⟨ha.out hx, fun h => (sub hx).2 (interior_subset h)⟩
  have hs : frontier K ⊆ Pants.side C (S.U (!o.b)) := by
    rw [S.complU]
    intro x hxk
    exact (sides _ _).resolve_left fun h =>
      disjoint_left.mp hns (hf hxk) ⟨h,hx hxk⟩
  refine ⟨⟨_, K, ha, hs, hx, hnd.mono_left hf,
    hl.mono (sub.trans inter_subset_left)⟩, rfl, grow, ?_⟩
  -- All observers in the zone are enclosed by the new observer.
  intro r he hkr
  apply disjoint_left.mpr
  intro x hx hxΩ
  have hr := r.side
  rw [he] at hr
  have hri := absorbs r (z.piece.captures r.around.conn.isPreconnected
    (subset_inter hr r.ext) ⟨x,hx,hxΩ⟩)
  exact hx.2 (interior_mono hkr (hri (r.around.compact.isClosed.frontier_subset hx)))

end Observer
end Setup
end OAI.Geometry.PlaneColoring.Pants
