module

public import OAI.Geometry.PlaneColoring.PipesToken
public import OAI.Geometry.PlaneColoring.Cover.PipesDiagonals
public import OAI.Geometry.PlaneColoring.Fan.RailClusters

/-!
# Transverse rails
-/

open OAI.Tactic

public section

namespace OAI.Geometry.PlaneColoring.Regal

open Fan Fan.Schema FiniteModel Filter _root_.Topology
open scoped InnerProductSpace

open Set

variable {H : Cover} {x y z : ℂ} {a b c : Color} {p : Palette} {θ φ : ℝ}

/-- If both rails toward the crossing have every cluster meeting p, then
the colors in p cover an open arc through it. -/
lemma rail_cover (h : ∀ t q, Cluster H z φ t q → ¬ Disjoint p q) :
    ∀ᶠ u in 𝓝 φ, ¬ Disjoint p (H.M (z + ray u)) := by
  have he : ∀ᶠ u in 𝓝 φ, ∀ q, H.Reading z u q → ¬ Disjoint p q := by
    rw [eventually_all]
    intro q
    by_cases hq : ∃ᶠ u in 𝓝 φ, H.Reading z u q
    · exact Eventually.of_forall fun _ _ => (cluster_or hq).elim (h _ _) (h _ _)
    · exact (not_frequently.mp hq).mono fun _ n r => (n r).elim
  filter_upwards [eventually_eventually_nhds.mpr he] with u hu d
  have t : Tendsto (fun v => z + ray v) (𝓝 u) (𝓝 (z + ray u)) :=
    (continuous_const.add continuous_ray).continuousAt
  obtain ⟨v,r,n,sub⟩ := ((H.frequently_regular z u).and_eventually
    (hu.and (t.eventually (H.eventually_M_subset _)))).exists
  exact n _ r.reading (d.mono_right sub)

/-- The ray from z to x and from x to y are nonparallel. -/
@[expose] def Cross (x y z : ℂ) (φ : ℝ) : Prop :=
  z + ray φ = x ∧ dist x y = 1 ∧ y ≠ z ∧ y ≠ z + (2:ℝ) • ray φ

lemma Cross.no_single (hc : Cross x y z φ) (ha : a ∈ H.M y) :
    ¬ Rail.Core H z φ false a ∨ ¬ Rail.Core H z φ true a := by
  rw [← not_and_or]
  rintro ⟨l,r⟩
  obtain ⟨rfl,hd,n,n'⟩ := hc
  have cover : ∀ᶠ u in 𝓝 φ, a ∈ H.M (z + ray u) := by
    have all (t) : Rail.Core H z φ t a := by cases t; exact l; exact r
    simpa using (rail_cover (p := {a}) fun t q c => by simp [all t q c])
  exact (H.arc_radial cover ha hd).elim n n'

private lemma Cross.ends (hc : Cross x y z φ) :
    (∃ᶠ u in 𝓝 φ, dist (z + ray u) y < 1) ∧
    (∃ᶠ u in 𝓝 φ, 1 < dist (z + ray u) y) := by
  obtain ⟨rfl,hd,n,n'⟩ := hc
  simpa using (@LocalGeometry.arc_straddles z y 1 φ one_ne_zero (by simpa) (by simpa)
    (by rwa [one_add_one_eq_two]))

private lemma split_interface {U V : Set ℂ} (hu : U ∈ 𝓝 x) (hv : V ∈ 𝓝 y)
    (cross : Cross x y z φ) (cover : ∀ᶠ u in 𝓝 φ, ¬ Disjoint {a,b} (H.M (z + ray u)))
    (edge : H.Edge y a b) :
    ∃ w ∈ U, ∃ K ⊆ V, IsPreconnected K ∧ K.Nontrivial ∧ K ⊆ H a ∩ H b ∧
      K ⊆ Metric.sphere w 1 := by
  let f (u) := z + ray u
  have cf : Continuous f := continuous_const.add continuous_ray
  have t : Tendsto f (𝓝 φ) (𝓝 x) := cross.1 ▸ cf.continuousAt
  obtain ⟨l,r,hm,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (cover.and (t.eventually hu))
  let I := Ioo l r
  have hi : ∀ᶠ u in 𝓝 φ, u ∈ I := Ioo_mem_nhds hm.1 hm.2
  obtain ⟨s,hs,is⟩ := (cross.ends.1.and_eventually hi).exists
  obtain ⟨q,hq,iq⟩ := (cross.ends.2.and_eventually hi).exists
  have h : ∀ᶠ v in 𝓝 y, v ∈ V ∧ dist (f s) v < 1 ∧ 1 < dist (f q) v :=
    Eventually.and hv (Eventually.and
      ((isOpen_lt (continuous_const.dist continuous_id) continuous_const).eventually_mem hs)
      ((isOpen_lt continuous_const (continuous_const.dist continuous_id)).eventually_mem hq))
  obtain ⟨K,-,kc,kn,kh,kab⟩ := edge.exists_continuum h
  let A := {u | ∀ v ∈ K, dist (f u) v ≤ 1}
  let B := {u | ∀ v ∈ K, 1 ≤ dist (f u) v}
  have acl : IsClosed A := by
    unfold A; simp only [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (cf.dist continuous_const) continuous_const
  have bcl : IsClosed B := by
    unfold B; simp only [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (cf.dist continuous_const)
  have ab : I ⊆ A ∪ B := by
    intro u hI
    by_contra bad
    obtain ⟨na,nb⟩ := not_or.mp bad
    change ¬ ∀ v ∈ K, dist (f u) v ≤ 1 at na
    change ¬ ∀ v ∈ K, 1 ≤ dist (f u) v at nb
    push Not at na nb
    have na' := H.straddle kc (kab.trans inter_subset_left) nb na
    have nb' := H.straddle kc (kab.trans inter_subset_right) nb na
    apply (sub hI).1
    change Disjoint _ (H.M (f u))
    simp [H.mem_M,na',nb']
  obtain ⟨u,Iu,au,bu⟩ := isPreconnected_closed_iff.mp isPreconnected_Ioo A B acl bcl ab
    ⟨s,is,fun _ k => (kh k).2.1.le⟩ ⟨q,iq,fun _ k => (kh k).2.2.le⟩
  refine ⟨f u,(sub Iu).2,K,fun _ k => (kh k).1,kc,kn,kab,fun v k => ?_⟩
  rw [Metric.mem_sphere,dist_comm]
  exact (au v k).antisymm (bu v k)

private lemma ray_patch (eq : x + ray θ = y) {J : Set ℝ} (hj : J ∈ 𝓝 θ) :
    ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y, ∀ w ∈ U, V ∩ Metric.sphere w 1 ⊆ (fun u => w + ray u) '' J := by
  subst y
  have h := image_mem_map (m := ray) hj
  rw [map_ray_nhds, mem_nhdsWithin_iff_eventually] at h
  have t : Tendsto (fun p : ℂ × ℂ => p.2 - p.1) (𝓝 (x,x + ray θ)) (𝓝 (ray θ)) := by
    have c : Continuous (fun p : ℂ × ℂ => p.2 - p.1) := by fun_prop
    simpa using c.tendsto (x,x + ray θ)
  have ht := t.eventually h
  rw [nhds_prod_eq] at ht
  obtain ⟨U,hu,V,hv,s⟩ := mem_prod_iff.mp ht
  refine ⟨U,hu,V,hv,?_⟩
  rintro w hw v ⟨hv,hd⟩
  obtain ⟨u,hu,e⟩ := s (show (w,v) ∈ U ×ˢ V from ⟨hw,hv⟩)
    (show ‖v-w‖ = 1 by rw [← dist_eq_norm]; exact hd)
  exact ⟨u,hu,by dsimp; rw [e]; simp⟩

variable [H.Good] [H.HasParity]

private lemma four_of_block {q : Palette} (h : H.Blocker x q) : 4 ≤ (H.M x).card := by
  simpa [h.card] using h.two_more

/-- Blockers sufficiently close are blockers here too. -/
lemma stable_block (x : ℂ) :
    ∀ᶠ w in 𝓝 x, ∀ p, H.Blocker w p → H.Blocker x p ∧ (H.Crown x → w = x) := by
  by_cases hc : H.Crown x
  · filter_upwards [eventually_nhdsWithin_iff.mp hc.punctured] with w h p hp
    by_cases e : w = x
    · subst w; exact ⟨hp,fun _ => rfl⟩
    · exact (Nat.not_succ_le_self _ ((four_of_block hp).trans (h e))).elim
  have no : ∀ᶠ w in 𝓝 x, ¬ H.Crown w := by
    have fin := Cover.Crown.finite H (isCompact_closedBall x 1)
    filter_upwards [fin.isClosed.isOpen_compl.eventually_mem (show x ∈ _ from fun h => hc h.1),
      Metric.closedBall_mem_nhds x zero_lt_one] with w nw bw h
    exact nw ⟨h,bw⟩
  have persists : ∀ᶠ w in 𝓝 x, ∀ p, H.Blocker x p → ¬ H.Live w p := by
    rw [eventually_all]
    intro p
    by_cases hp : H.Blocker x p
    · filter_upwards [(H.isClosed_live p).isOpen_compl.eventually_mem hp.not_live]
        with _ nw _ using nw
    · exact .of_forall fun _ h => (hp h).elim
  filter_upwards [no,persists,H.eventually_M_subset x] with w nw per sub p hp
  have lo := four_of_block hp
  have le := Finset.card_le_card sub
  have four : (H.M x).card = 4 := by
    have := Cover.HasParity.card_le H x
    have : (H.M x).card ≠ 5 := fun h => hc (.inr h)
    omega
  obtain ⟨q,hq⟩ := Cover.HasParity.four_exists H x four
  have eq := Finset.eq_of_subset_of_card_le sub (by omega)
  have hqw : H.Blocker w q := by
    obtain ⟨c,d,_,rfl⟩ := Finset.card_eq_two.mp hq.card
    by_contra n
    exact per _ hq ((H.live_pair_iff (by rw [eq]; exact hq.subset (by simp))
      (by rw [eq]; exact hq.subset (by simp))).mpr n)
  have qp : q = p := by
    by_contra ne
    exact nw (.inl ⟨by omega,_,_,ne,hqw,hp⟩)
  exact ⟨qp ▸ hq, fun c => (hc c).elim⟩

/-- Transverse force: an interface at a neighbor generates a blocker
if both branch colors together cover the crossing rail. -/
lemma Cross.force (cross : Cross x y z φ) (edge : PairHas p (H.Edge y))
    (hit : ∀ t q, Cluster H z φ t q → ¬ Disjoint p q) (eq : x + ray θ = y) :
    H.Blocker x p ∧ (H.Crown x → H.Pay x θ p) := by
  have card := edge.card
  have often : ∃ᶠ u in 𝓝 θ, H.Blocker x p ∧ (H.Crown x → H.Reading x u p) := by
    obtain ⟨a,b,ne,rfl,e⟩ := edge
    intro n
    obtain ⟨J,sub,o,hj⟩ := mem_nhds_iff.mp n
    obtain ⟨U,hu,V,hv,patch⟩ := ray_patch eq (o.mem_nhds hj)
    obtain ⟨w,⟨hw,stable⟩,K,kv,kc,kn,kab,ks⟩ :=
      split_interface (inter_mem hu (stable_block (H := H) x)) hv cross (rail_cover hit) e
    obtain ⟨u,ju,r⟩ := Cover.small_arc_pair_reading o ne kc kn kab
      ((subset_inter kv ks).trans (patch w hw))
    obtain ⟨h,m⟩ := stable _ (r.blocker card.ge)
    exact sub ju ⟨h,fun c => (m c) ▸ r⟩
  exact ⟨often.exists.choose_spec.1,fun c =>
    Cover.pay_iff.mpr ⟨card,often.mono fun _ h => h.2 c⟩⟩

omit [H.HasParity] in
lemma third_contact (hm : (H.M x).card ≤ 3) (hd : dist x y = 1)
    (ha : a ∈ H.M x) (hb : b ∈ H.M x) (ab : a ≠ b) (he : ¬ H.Edge x a b)
    (hy : a ∈ H.M y) (hc : c ∈ H.M x) (ca : c ≠ a) (cb : c ≠ b) :
    c ∈ H.M y := by
  obtain ⟨d,h,da,db,h'⟩ := H.missing_edge_contact hm ha hb ab he hd hy
  have eq : H.M x = {c,a,b} := Eq.symm (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hc (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)))
    (by simpa [ca,cb,ab]))
  simp [eq,da,db] at h
  exact h ▸ h'

end OAI.Geometry.PlaneColoring.Regal
