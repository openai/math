module

public import OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.CircleSides
public import OAI.Geometry.PlaneColoring.Cover.Knot.Hairpins
public import OAI.Geometry.PlaneColoring.LocalCoverGeometry
public import OAI.Geometry.PlaneColoring.Cover.AdjacentReadings
public import OAI.Geometry.PlaneColoring.Cover.SeamPinning

/-!
# Cell lemmas

The vertices are exactly the crowns on the boundary. Spindle estimates,
diameter, and confinement by the side constraints.
-/

@[expose] public section
noncomputable section

open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover

open ShapeGeometry

variable {H : Cover}

namespace Cell

variable (S : Cell H) {x y z : ℂ} {v s : Knot H}

lemma sh_center_front : frontier S.K ⊆ H S.center := by
  intro x hx
  obtain ⟨s,hs,hx⟩ := S.front_iff.mp hx
  exact H.mem_M.mp (s.covers hx (S.center_side hs))

lemma sh_diam_front {x y : ℂ} (hx : x ∈ frontier S.K) (hy : y ∈ frontier S.K) :
    dist x y ≤ 1 :=
  H.dist_le_one S.connected_frontier.2 S.sh_center_front hx hy

lemma sh_diam (hx : x ∈ S.K) (hy : y ∈ S.K) : dist x y ≤ 1 := by
  refine le_of_front S.compact (fun z hz => ?_) y hy
  rw [dist_comm]
  exact le_of_front S.compact (fun _ hw => S.sh_diam_front hz hw) x hx

lemma sh_side_int (hs : s ∈ S.sides) : interior S.K ⊆ side s.x (S.inside s) :=
  interior_side ▸ interior_mono (S.side_constraint hs)

variable [H.Knots]

lemma sh_vnbr (hv : v ∈ S.verts) (b) : v.nbr b ∈ S.sides :=
  (S.incident (v.adj_nbr b)).mp hv

lemma sh_snbr (hs : s ∈ S.sides) (b) : s.nbr b ∈ S.verts :=
  (S.incident (s.adj_nbr b).symm).mpr hs

lemma sh_vertex_front (hv : v ∈ S.verts) : v.x ∈ frontier S.K :=
  S.side_front (S.sh_vnbr hv true) (v.adj_nbr true).symm.mem

lemma sh_vertex (hv : v ∈ S.verts) : v.x ∈ S.K :=
  S.closed.frontier_subset (S.sh_vertex_front hv)

lemma sh_crown_vertex (c : H.Crown x) (hx : x ∈ frontier S.K) : ∃ v ∈ S.verts, v.x = x := by
  obtain ⟨s,hs,hx⟩ := S.front_iff.mp hx
  rcases s.arc.body_or_tip hx with g|⟨b,rfl⟩
  · exact (s.body_not_crown g c).elim
  · exact ⟨_, S.sh_snbr hs b, s.nbr_x b⟩

lemma sh_incident (hv : v ∈ S.verts) (hs : s ∈ S.sides)
    (h : v.x ∈ s.trace) : v.Adj s := by
  rcases s.arc.body_or_tip h with g|⟨b,e⟩
  · exact (s.body_not_crown g v.crown).elim
  obtain rfl := S.inj_verts hv (S.sh_snbr hs b) (e.trans (s.nbr_x b).symm)
  exact (s.adj_nbr b).symm

lemma sh_spindle_near (h : ∀ v ∈ S.verts, dist z v.x ≤ 1) :
    ∀ x ∈ S.K, dist z x ≤ 1 := by
  refine le_of_front S.compact ?_
  intro y hy
  obtain ⟨s,hs,hy⟩ := S.front_iff.mp hy
  by_cases e : s.x = z
  · exact e ▸ (s.arc.dist_mem hy).le
  rw [dist_comm]
  have b (b : Bool) : dist (s.tip b) z ≤ 1 := by
    rw [dist_comm, ← s.nbr_x]; exact h _ (S.sh_snbr hs b)
  rcases s.arc.body_or_tip hy with g | ⟨c,rfl⟩
  · exact ((arc_middle s.arc g).disk e (b false) (b true)).le
  · exact b c

lemma sh_spindle_far (hz : z ∉ interior S.K) {r : ℝ} (hr : 1/2 ≤ r)
    (h : ∀ v ∈ S.verts, r ≤ dist z v.x) :
    ∀ x ∈ S.K, Real.sqrt (r^2-1/4) + Real.sqrt 3/2 - 1 ≤ dist z x := by
  refine ge_of_front S.compact hz ?_
  intro y hy
  obtain ⟨s,hs,hy⟩ := S.front_iff.mp hy
  rw [dist_comm]
  refine sagitta s.arc ((by norm_num : (0:ℝ) ≤ 1/2).trans hr) ?_ hy
  intro b
  change r ≤ dist (s.tip b) z
  rw [dist_comm, ← s.nbr_x]
  exact h _ (S.sh_snbr hs b)

lemma sh_spindle_one (hz : z ∉ interior S.K)
    (h : ∀ v ∈ S.verts, 1 ≤ dist z v.x) :
    ∀ x ∈ S.K, Real.sqrt 3 - 1 ≤ dist z x := by
  have e : Real.sqrt (1^2-1/4) = Real.sqrt 3 / 2 := by
    rw [show (1:ℝ)^2-1/4 = 3/4 by norm_num, Real.sqrt_div (by norm_num)]
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  simpa only [e, add_halves] using S.sh_spindle_far hz (by norm_num) h

end Cell

variable [H.Knots]

lemma Knot.Adj.sh_other {k l : Knot H} (h : k.Adj l) :
    ∃ l', k.Adj l' ∧ l'.x ≠ l.x ∧ dist l'.x l.x < 1 := by
  obtain ⟨b,rfl⟩ := h.exists_nbr
  refine ⟨_, k.adj_nbr (!b), ?_, k.arc.dist_lt (k.adj_nbr (!b)).mem h.mem⟩
  rw [k.nbr_x, k.nbr_x]
  exact (k.arc.tip_injective _).ne (by cases b <;> decide)

namespace Cell

variable (S : Cell H) {s t : Knot H} {x : ℂ}

omit [H.Knots] in
lemma sh_body_side (hs : s ∈ S.sides) (ht : t ∈ S.sides)
    (hne : s.x ≠ t.x) (hd : dist s.x t.x ≤ 1) (hx : x ∈ s.body) :
    x ∈ side t.x (S.inside t) :=
  body_side hne hd (fun b => S.side_constraint ht (S.side_K hs (s.arc.tip_mem _ b))) hx

lemma sh_exists_strict (hs : s ∈ S.sides) :
    ∃ y ∈ frontier S.K, y ∈ side s.x (S.inside s) := by
  obtain ⟨t,hadj,hne,hd⟩ := (s.adj_nbr false).symm.sh_other
  have ht := (S.incident hadj).mp (S.sh_snbr hs false)
  obtain ⟨y,hy⟩ := (t.arc.isConnected_body t.x).nonempty
  exact ⟨y,S.side_front ht (t.arc.body_subset _ hy),S.sh_body_side ht hs hne hd.le hy⟩

variable [H.Good] [H.HasParity]

lemma sh_sign (hs : s ∈ S.sides) (hx : x ∈ s.trace) :
    (S.inside s = true ∧ H.Near s.x x S.center) ∨
    (S.inside s = false ∧ H.Far s.x x S.center) := by
  have contact : H.Contact s.x x S.center :=
    ⟨s.arc.dist_mem hx, s.crown.narrow_subset (S.center_side hs),
      s.covers hx (S.center_side hs)⟩
  obtain ⟨y,hy,strict⟩ := S.sh_exists_strict hs
  have comp := S.connected_frontier.2.subset_connectedComponentIn (S.side_front hs hx)
    S.sh_center_front hy
  cases e : S.inside s
  · have hyf : H.Far x s.x S.center :=
      ⟨contact.symm, y, comp, by rw [e] at strict; exact strict⟩
    exact .inr ⟨rfl, (s.crown.signed contact).resolve_left (fun n => n.not_far_symm hyf)⟩
  · have hyn : H.Near x s.x S.center :=
      ⟨contact.symm, y, comp, by rw [e] at strict; exact strict⟩
    exact .inl ⟨rfl, (s.crown.signed contact).resolve_right hyn.not_far_symm⟩

lemma sh_confined (hx : x ∈ S.K) : ∀ᶠ y in 𝓝 x, y ∈ H S.center → y ∈ S.K := by
  have h : ∀ᶠ y in 𝓝 x, ∀ s ∈ S.sides, y ∈ H S.center → y ∈ closedSide s.x (S.inside s) := by
    refine S.finite_sides.eventually_all.mpr ?_
    intro s hs
    by_cases e : dist x s.x = 1
    · rcases S.sh_sign hs (S.tight hs hx e) with ⟨i,n⟩|⟨i,f⟩
      · rw [i]
        exact n.eventually.mono fun y hy h =>
          (dist_comm _ _).trans_le (hy (H.mem_M.mpr h))
      · rw [i]
        exact f.eventually.mono fun y hy h =>
          (hy (H.mem_M.mpr h)).trans_eq (dist_comm ..)
    · have m := side_eventually (side_iff.mpr ⟨S.side_constraint hs hx,e⟩)
      exact m.mono fun _ hy _ => hy
  filter_upwards [h, S.local_constraints hx] with y hy suff mem
  exact suff (fun s hs => hy s hs mem)

end Cell

lemma Shape.sh_side_open (S : Shape H) {s : Knot H} (hs : s ∈ S.sides) (x) (hx : x ∈ s.body) :
    (∀ t ∈ S.sides, x ∈ t.trace → t = s) ∧
      S.K =ᶠ[𝓝 x] closedSide s.x (S.inside s) := by
  have strict (t) (ht : t ∈ S.sides) (ne : t ≠ s) : x ∈ side t.x (S.inside t) := by
    obtain ⟨T, e⟩ : ∃ T : Cell H, S.sides = T.verts := by
      cases S with
      | wheel W => exact ⟨_,W.sides_eq⟩
      | pod P => exact ⟨_,P.partner_verts.symm⟩
    have vs : s ∈ T.verts := e ▸ hs
    have vt : t ∈ T.verts := e ▸ ht
    exact S.sh_body_side hs ht (fun g => ne (T.inj_verts vt vs g.symm))
      (T.sh_diam (T.sh_vertex vs) (T.sh_vertex vt)) hx
  constructor
  · intro t ht xt
    by_contra ne
    exact side_ne (strict t ht ne) ((dist_comm _ _).trans (t.arc.dist_mem xt))
  · have h : ∀ᶠ y in 𝓝 x, ∀ t ∈ S.sides, y ∈ closedSide s.x (S.inside s) →
        y ∈ closedSide t.x (S.inside t) := by
      refine S.finite_sides.eventually_all.mpr ?_
      intro t ht
      by_cases e : t = s
      · subst t; exact Eventually.of_forall fun _ h => h
      · exact (side_eventually (strict t ht e)).mono fun _ h _ => h
    have hxK := S.side_K hs (s.arc.body_subset _ hx)
    filter_upwards [h,S.local_constraints hxK] with y hy m
    exact propext ⟨fun g => S.side_constraint hs g, fun g => m (fun t ht => hy t ht g)⟩

end OAI.Geometry.PlaneColoring.Cover
