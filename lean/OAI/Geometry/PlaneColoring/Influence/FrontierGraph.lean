module

public import OAI.Geometry.PlaneColoring.Influence.FrontierCover

/-!
# Graph over lifted active sites

We define the vertices, edges (switches and rides), comparison relation,
protected part and marked centers. Key facts:

* rides connect a neighborhood of each vertex;
* the graph on protected vertices is connected;
* near pairs at marked centers are transitive.
-/

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Influence

open Set Filter _root_.Topology Pants Relation

structure Game where
  P : Post
  C : Carrier P
  U : Finset Color
  X : Set ℂ
  Γ : Set ℂ
  h : ℂ → UnitAddCircle
  g : ℂ → UnitAddCircle
  η : ℝ
  δ : ℝ
  req : C.LiftReq U X Γ h g η δ
  lift : ℂ → ℝ
  cont : ContinuousOn lift Γ
  lift_eq : ∀ x ∈ Γ, (lift x : UnitAddCircle) = g x
  τ : ℝ
  le : τ ≤ δ
  B : P.Comparison τ
  controls : P.Controls B C.pal Γᶜ

namespace Game
variable (G : Game)

def base : Set ℂ := G.C.active G.U ∩ G.X
def pair (z : ℂ) : Angles := (G.h z, G.g z)
def lifted : Set (ℂ × Sheet) := bundle G.pair G.base
def observer : Set (ℂ × Sheet) :=
  (fun p => (p.1, p.2, G.lift p.1)) '' halfCover G.h G.Γ

theorem obs_mem (p : ℂ × Sheet) : p ∈ G.observer ↔
    p.1 ∈ G.Γ ∧ p ∈ G.lifted ∧ p.2.2 = G.lift p.1 := by
  constructor
  · rintro ⟨q,⟨hq,e⟩,rfl⟩
    exact ⟨hq, ⟨G.req.subset hq, Prod.ext e (G.lift_eq _ hq)⟩, rfl⟩
  · rintro ⟨hp,⟨-,h⟩,e⟩
    exact ⟨(p.1,p.2.1), ⟨hp, congrArg Prod.fst h⟩, Prod.ext rfl (Prod.ext rfl e.symm)⟩

theorem obs_sub : G.observer ⊆ G.lifted := fun p hp => ((G.obs_mem p).1 hp).2.1

theorem obs_lift {z : ℂ} (hz : z ∈ G.Γ) : ∃ a, (z,a) ∈ G.observer := by
  obtain ⟨b,hb,-⟩ := lift_close 0 (G.pair z)
  exact ⟨_,(z,b.1),⟨hz,congrArg Prod.fst hb⟩,rfl⟩

theorem continuous_pair : ContinuousOn G.pair G.base :=
  (G.req.continuous_h.prodMk G.req.continuous_g).mono inter_subset_right

theorem closed_base : IsClosed G.base := (G.C.closed_active G.U).inter G.req.closed

theorem closed_lifted : IsClosed G.lifted := closed_bundle G.closed_base G.continuous_pair

theorem observer_properties : IsConnected G.observer ∧ IsCompact G.observer := by
  have hc : ContinuousOn (fun p => (p.1, p.2, G.lift p.1)) (halfCover G.h G.Γ) :=
    continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.prodMk <|
      G.cont.comp continuous_fst.continuousOn fun _ h => h.1)
  refine ⟨G.req.home.image _ hc, IsCompact.image_of_continuousOn ?_ hc⟩
  have h : IsClosed (halfCover G.h G.Γ) :=
    (G.req.compact.isClosed.preimage continuous_fst).isClosed_eq
      (continuous_snd.add continuous_snd).continuousOn
      (G.req.continuous_h.comp continuous_fst.continuousOn fun _ hp => (G.req.subset hp).2)
  exact (G.req.compact.prod isCompact_univ).of_isClosed_subset h fun _ hp => ⟨hp.1,trivial⟩

def vertices : Set ((ℂ × Sheet) × G.P.Token) :=
  {p | p.1 ∈ G.lifted ∧ G.C.ActEntry G.U p.1.1 p.2}

theorem closed_vertices : IsClosed G.vertices :=
  (G.closed_lifted.preimage continuous_fst).inter
    ((G.C.closed_actEntry G.U).preimage (continuous_fst.fst.prodMk continuous_snd))

abbrev V := ↥G.vertices

namespace V
variable {G}
def site (x : G.V) : ℂ × Sheet := x.val.1
def pt (x : G.V) : ℂ := x.site.1
def a (x : G.V) : Sheet := x.site.2
def t (x : G.V) : G.P.Token := x.val.2
def i (x : G.V) : Color := G.P.color x.t
theorem lifted (x : G.V) : x.site ∈ G.lifted := x.property.1
theorem act (x : G.V) : G.C.ActEntry G.U x.pt x.t := x.property.2
theorem mem (x : G.V) : x.i ∈ G.U := x.act.2.1
theorem pos (x : G.V) : G.P.Pos x.t (G.C.proj x.pt) := G.C.position x.act.1
theorem pt_mem (x : G.V) : x.pt ∈ G.X := x.lifted.1.2
theorem angles_eq (x : G.V) : angles x.a = G.pair x.pt := x.lifted.2
end V

variable {G} {x y z u v : G.V}

theorem continuous_site : Continuous (V.site (G := G)) := continuous_subtype_val.fst

theorem site_surj {p} (hp : p ∈ G.lifted) : ∃ x : G.V, x.site = p := by
  obtain ⟨t,ht⟩ := hp.1.1
  exact ⟨⟨(p,t),hp,ht⟩,rfl⟩

theorem closed_site : IsClosedMap (V.site (G := G)) := by
  intro S hS
  have h := G.closed_vertices.isClosedEmbedding_subtypeVal.isClosedMap _ hS
  have hc : IsClosed {p | ∃ t, (p,t) ∈ Subtype.val '' S} :=
    G.P.isClosed_exists (G.C.proper.continuous.comp continuous_fst) h (by
      rintro p t ⟨x,_,e⟩
      have : (p,t) ∈ G.vertices := e ▸ x.property
      exact G.C.position this.2.1)
  refine Eq.mp (congrArg IsClosed ?_) hc
  ext p
  exact ⟨fun ⟨_,x,hx,e⟩ => ⟨x,hx,congrArg Prod.fst e⟩,
    by rintro ⟨x,hx,rfl⟩; exact ⟨x.t,x,hx,rfl⟩⟩

/-- Vertices over the lifted observer. -/
def Prot (x : G.V) := x.site ∈ G.observer

theorem Prot.mem (hx : Prot x) : x.pt ∈ G.Γ := ((G.obs_mem _).1 hx).1

def deck (x : G.V) : G.V :=
  ⟨((x.pt,mate x.a),x.t), ⟨x.lifted.1, (angles_mate _).trans x.angles_eq⟩, x.act⟩

theorem deck_deck (x : G.V) : deck (deck x) = x :=
  Subtype.ext (Prod.ext (Prod.ext rfl (mate_mate x.a)) rfl)

theorem Prot.deck (hx : Prot x) : Prot (deck x) :=
  (G.obs_mem _).2 ⟨hx.mem, (Game.deck x).lifted, ((G.obs_mem _).1 hx).2.2⟩

def Near (x y : G.V) := G.B.b x.t y.t = true ∧ gap x.a y.a < 1/2

namespace Near

theorem refl (x : G.V) : Near x x := ⟨G.B.diag _, by rw [gap_self]; norm_num⟩

theorem symm (h : Near x y) : Near y x :=
  ⟨(G.B.symm ..).trans h.1, (gap_symm ..).trans_lt h.2⟩

theorem color (h : Near x y) : x.i = y.i := G.B.color h.1

theorem deck_iff : Near (deck x) (deck y) ↔ Near x y :=
  and_congr_right fun _ => by change gap (mate _) (mate _) < _ ↔ _; rw [gap_mate]

theorem far_deck (x : G.V) : ¬Near (deck x) x :=
  fun h => absurd ((mate_distance x.a).symm.trans_lt h.2) (by norm_num)

end Near

theorem b_dist (h : G.B.b x.t y.t = true) : dist x.pt y.pt ≤ 1 + 3*G.δ := by
  apply (dist_triangle4 x.pt (G.C.proj x.pt) (G.C.proj y.pt) y.pt).trans
  rw [dist_comm _ y.pt]
  linarith only [G.req.close x.pt, G.req.close y.pt, G.B.pos_bound h x.pos y.pos, G.le]

theorem Near.tight (h : Near x y) : gap x.a y.a ≤ 1/2-G.η := by
  have d : dist (angles x.a) (angles y.a) ≤ 1/2-G.η := by
    rw [x.angles_eq, y.angles_eq, Prod.dist_eq]
    exact max_le_iff.mpr (G.req.sep _ x.pt_mem _ y.pt_mem (b_dist h.1))
  rw [gap_eq (by linarith only [d, G.req.eta_pos, h.2])]
  exact d

private theorem near_transfer (g : gap x.a y.a < G.η)
    (b : G.B.b z.t x.t = G.B.b z.t y.t) (h : Near z x) : Near z y :=
  ⟨b.symm.trans h.1, (gap_triangle z.a x.a y.a).trans_lt (by linarith only [g,h.tight])⟩

theorem near_congr (g : gap x.a y.a < G.η) (b : G.B.b z.t x.t = G.B.b z.t y.t) :
    Near z x ↔ Near z y :=
  ⟨near_transfer g b, near_transfer ((gap_symm ..).trans_lt g) b.symm⟩

/-- A ride is any pair of vertices with the same comparison row. -/
def Ride (x y : G.V) := ∀ z, Near z x ↔ Near z y

theorem Ride.near (h : Ride x y) : Near x y := (h x).mp (.refl x)

theorem eventually_ride (x : G.V) : ∀ᶠ y in 𝓝 x, Ride x y := by
  have ht : Continuous (V.t (G := G)) := continuous_subtype_val.snd
  have ha : Continuous (V.a (G := G)) := continuous_site.snd
  filter_upwards [(ht.tendsto x).eventually (G.B.lc.eventually_eq _),
    (ha.tendsto x).eventually (small_gap _ G.req.eta_pos)] with y hy g
  intro z
  exact near_congr g ((G.B.symm ..).trans <| (congrFun hy.symm _).trans (G.B.symm ..))

/-- A switch changes token at one lifted site. -/
def Switch (x y : G.V) := x.site = y.site ∧ x.t ≠ y.t

namespace Switch

theorem symm (e : Switch x y) : Switch y x := ⟨e.1.symm, e.2.symm⟩

theorem pt (e : Switch x y) : x.pt = y.pt := congrArg Prod.fst e.1

theorem a (e : Switch x y) : x.a = y.a := congrArg Prod.snd e.1

theorem act (e : Switch x y) : G.C.ActEntry G.U x.pt y.t := by rw [e.pt]; exact y.act

theorem edge (e : Switch x y) : G.P.Edge x.t y.t := G.C.edge x.act.1 e.act.1 e.2

end Switch

def Edge (x y : G.V) := Ride x y ∨ Switch x y

theorem Edge.symm : Edge x y → Edge y x :=
  Or.imp (fun h z => (h z).symm) Switch.symm

theorem Edge.deck : Edge x y → Edge (deck x) (deck y) := by
  rintro (h|h)
  · left; intro z
    simpa only [← Near.deck_iff (x := Game.deck z), deck_deck] using h (Game.deck z)
  · exact .inr ⟨Prod.ext h.pt (congrArg mate h.a), h.2⟩

theorem edge_of_site (e : x.site = y.site) : Edge x y := by
  by_cases h : x.t = y.t
  · obtain rfl : x = y := Subtype.ext (Prod.ext e h)
    exact .inl fun _ => .rfl
  · exact .inr ⟨e,h⟩

theorem closed_invariant {S : G.V → Prop} (hc : IsClosed {x | S x}) (A : G.V → Prop)
    (h : ∀ {x y}, S x → S y → Edge x y → A x → A y) :
    IsClosed {x | S x ∧ A x} := by
  refine isClosed_iff_frequently.mpr fun x hx => ?_
  have hs := isClosed_iff_frequently.mp hc _ (hx.mono fun _ h => h.1)
  obtain ⟨y,⟨hy,ha⟩,ride⟩ := (hx.and_eventually (eventually_ride x)).exists
  exact ⟨hs,h hy hs (Edge.symm (.inl ride)) ha⟩

/-- Protected graph connectivity, descending the decomposition into graph components. -/
theorem connected (hx : Prot x) (hy : Prot y) :
    ReflTransGen (fun u v => Edge u v ∧ Prot u ∧ Prot v) x y := by
  by_contra hn
  let A := ReflTransGen (fun u v => Edge u v ∧ Prot u ∧ Prot v) x
  have hc : IsClosed {u : G.V | Prot u} :=
    G.observer_properties.2.isClosed.preimage continuous_site
  have ca := closed_invariant hc A fun p q e h => h.tail ⟨e,p,q⟩
  have cb := closed_invariant hc (fun u => ¬A u) fun p q e h k => h (k.tail ⟨e.symm,q,p⟩)
  obtain ⟨_,_,⟨u,⟨hu,ha⟩,rfl⟩,v,⟨hv,hb⟩,eq⟩ :=
    isPreconnected_closed_iff.mp G.observer_properties.1.isPreconnected _ _
      (closed_site _ ca) (closed_site _ cb) (by
        intro p hp
        obtain ⟨u,rfl⟩ := site_surj (G.obs_sub hp)
        by_cases h : A u
        · exact .inl ⟨u,⟨hp,h⟩,rfl⟩
        · exact .inr ⟨u,⟨hp,h⟩,rfl⟩)
      ⟨_,hx,x,⟨hx,.refl⟩,rfl⟩ ⟨_,hy,y,⟨hy,hn⟩,rfl⟩
  exact hb (ha.tail ⟨edge_of_site eq.symm, hu, hv⟩)

/-! ### Marked centers -/

private lemma center_dist (hx : G.P.Center x.t) (b : G.B.b x.t y.t = true) :
    dist (angles x.a) (angles y.a) < 1/3 := by
  rw [x.angles_eq, y.angles_eq, Prod.dist_eq]
  exact max_lt_iff.mpr (G.req.center_sep ⟨_,hx⟩ _ x.pt_mem _ y.pt_mem (b_dist b))

lemma center_trans (hx : G.P.Center x.t) (h : Near x y) (k : Near x z) : Near y z := by
  have hy := (G.B.center_near hx).1 h.1
  have b : G.B.b y.t z.t = true := by rw [hy]; exact k.1
  have tight {u} (p : Near x u) : gap x.a u.a < 1/3 := by
    have d := center_dist hx p.1
    rw [gap_eq (by linarith only [d, p.2])]
    exact d
  have d := center_dist (by rw [hy]; exact hx) b
  refine ⟨b, ?_⟩
  have hg := gap_triangle y.a x.a z.a
  rw [gap_symm y.a x.a] at hg
  rw [gap_eq (by linarith only [d, hg, tight h, tight k])]
  exact d.trans (by norm_num)

def Mark (x : G.V) := G.P.Center x.t ∧ ∃ y, Prot y ∧ Near x y

theorem Prot.mark (hx : Prot x) (hc : G.P.Center x.t) : Mark x :=
  ⟨hc,x,hx,.refl x⟩

namespace Mark

theorem token (hx : Mark x) (h : Near x y) : x.t = y.t :=
  ((G.B.center_near hx.1).mp h.1).symm

theorem near (hx : Mark x) (h : Near x y) : Mark y := by
  obtain ⟨z,hz,k⟩ := hx.2
  exact ⟨hx.token h ▸ hx.1, z,hz,center_trans hx.1 h k⟩

theorem row (hx : Mark x) (h : Near x y) : Near x = Near y := by
  funext z
  exact propext ⟨center_trans hx.1 h, center_trans (hx.near h).1 h.symm⟩

theorem central_edge (hx : Mark x) (hy : Mark y) (e : Edge x y) : Near x y := by
  rcases e with e|e
  · exact e.near
  · exact (G.P.spoke_noncenter hx.1 e.edge hy.1).elim

theorem deck (hx : Mark x) : Mark (deck x) := by
  obtain ⟨hc,y,hy,h⟩ := hx
  exact ⟨hc,_,hy.deck,Near.deck_iff.mpr h⟩

theorem switch (hx : Mark x) (e : Edge x y) (hy : ¬ Mark y) : Switch x y :=
  e.resolve_left fun h => hy (hx.near h.near)

theorem poor (hx : Mark x) : ∀ u v, G.P.Edge x.t u → G.P.Edge x.t v →
    G.P.color u ∈ G.U → G.P.color v ∈ G.U → G.P.color u = G.P.color v := by
  obtain ⟨y,hy,h⟩ := hx.2
  rw [hx.token h]
  exact G.req.poor _ hy.mem _ y.act (hx.near h).1

theorem two_spokes {c d e : G.V} (hc : Mark c) (p : Near c d) (q : Near c e)
    (cx : Edge c x) (nx : ¬ Mark x) (dy : Edge d y) (ny : ¬ Mark y) (ez : Edge e z)
    (nz : ¬ Mark z) (hy : ¬Near x y) (hz : ¬Near x z) : Near y z := by
  replace cx := hc.switch cx nx
  replace dy := (hc.near p).switch dy ny
  replace ez := (hc.near q).switch ez nz
  have opp {u v} (h : Near c u) (s : Switch u v) (n : ¬Near x v) :
      G.P.Edge c.t v.t ∧ v.i = x.i ∧ G.P.nu x.t v.t = false := by
    have edge : G.P.Edge c.t v.t := by rw [hc.token h]; exact s.edge
    refine ⟨edge, hc.poor _ _ edge cx.edge v.mem x.mem, ?_⟩
    rw [← G.B.firm (G.P.spoke_firm hc.1 cx.edge)]
    apply Bool.eq_false_iff.mpr
    intro b
    apply n
    exact ⟨b, by rw [← cx.a, ← s.a]; exact h.2⟩
  have eq := (G.P.spoke_opposite hc.1 cx.edge).unique (opp p dy hy) (opp q ez hz)
  constructor
  · rw [eq]; exact G.B.diag _
  · rw [← dy.a, ← ez.a]; exact (center_trans hc.1 p q).2

end Mark
end Game
end OAI.Geometry.PlaneColoring.Influence
