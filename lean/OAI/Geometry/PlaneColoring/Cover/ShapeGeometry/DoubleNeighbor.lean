module

public import OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.Noncrossing
public import OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.DoubleWheelExclusion

/-!
# Part I of the wheel neighbor test: forcing a double

At a point y with an exposed legal complementary triple and close to a
wheel, pinch two pairs of crossings (one pair per adjacent vertex). Each
crossing not in the wheel lies on a knot centered at y. If an entire pair
is not in the wheel, the two crossings cannot belong to the same knot by
noncrossing, so y is a double. If both pairs touch the wheel then the other
crossings in both pairs don't touch, and are too far apart to belong to the
same knot — again y is a double.
-/

@[expose] public section
noncomputable section

open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover.ShapeGeometry

variable {H : Cover}

structure Challenge (W : Wheel H) (y : ℂ) (p : Palette) : Prop where
  card : p.card = 3
  center : W.center ∈ p
  legal : H.Legal y pᶜ
  exposed : H.Exposed y pᶜ
  not_interior : y ∉ interior W.K
  close : ∃ z ∈ W.K, dist y z < 1

namespace Challenge

variable {W : Wheel H} {y : ℂ} {p : Palette} (h : Challenge W y p)

local notation "v" => W.vert

def Hit (W : Wheel H) (y : ℂ) (i : ℤ) : Prop :=
  ∃ u ∈ (W.vert i).trace, dist u y = 1

include h

lemma lt (i) : dist (v i).x y < 2 := by
  obtain ⟨z,m,d⟩ := h.close
  calc
    _ ≤ dist (v i).x z + dist z y := dist_triangle ..
    _ < 2 := by
      rw [dist_comm z]
      simpa [one_add_one_eq_two] using add_lt_add_of_le_of_lt
        (W.sh_diam (W.sh_vertex_mem i) m) d

variable [H.Knots]

lemma ne (i) : (v i).x ≠ y := by
  rintro rfl
  have card : pᶜ.card = 3 := by rw [Finset.card_compl,h.card]; decide
  exact Finset.mem_compl.mp ((v i).crown.narrow_subset_legal h.legal card (W.sh_center i))
    h.center

lemma outside (c : H.Crown y) : y ∉ W.K := by
  intro m
  obtain ⟨u,hu,e⟩ := W.sh_crown_vertex c ⟨subset_closure m,h.not_interior⟩
  obtain ⟨i,rfl⟩ := W.verts_eq ▸ hu
  exact h.ne i e

lemma absent (c : H.Crown y) : W.center ∉ H.M y := by
  intro m
  obtain ⟨z,k,d⟩ := h.close
  exact d.not_ge ((W.sh_isolation (H.mem_M.mp m) (h.outside c) k).trans_eq (dist_comm ..))

private lemma cut (c : H.Crown y) : ∃ u ∈ interior W.K, dist y u = 1 := by
  obtain ⟨z,m,d⟩ := h.close
  obtain ⟨i,far⟩ := not_forall.mp (mt W.disk_test.mpr (h.outside c))
  have freq {x} (m : x ∈ W.K) : ∃ᶠ u in 𝓝 x, u ∈ interior W.K :=
    mem_closure_iff_frequently.mp (by rw [W.regular]; exact m)
  have co : Continuous (dist y) := continuous_const.dist continuous_id
  obtain ⟨a,am,an⟩ := ((freq m).and_eventually
    ((isOpen_lt co continuous_const).eventually_mem d)).exists
  obtain ⟨b,bm,bf⟩ := ((freq (W.sh_vertex_mem i)).and_eventually
    ((isOpen_lt continuous_const co).eventually_mem (not_le.mp far))).exists
  exact W.connected_interior.2.intermediate_value am bm co.continuousOn ⟨le_of_lt an,le_of_lt bf⟩

variable [H.Good] [H.HasParity] [Tiled H] {i j : ℤ}

private lemma pin (legal : H.Legal (v i).x p) {u}
    (g : Hits (v i).x y u) (miss : u ∉ (v i).trace) :
    ∃ l : Knot H, l.x = y ∧ u ∈ l.trace :=
  ((v i).sh_pin legal h.legal h.card (h.ne _) (h.lt _) g
    (fun l _ => h.exposed l) miss).resolve_left
    (fun b => wheel_single W (W.vert_mem _) b.1)

/-- A vertex whose arc misses both crossings sees a double at y less than a unit away. -/
lemma miss (legal : H.Legal (v i).x p) (no : ¬Hit W y i) :
    H.Double y ∧ dist y (v i).x < 1 := by
  obtain ⟨u,w,c⟩ := crossing (h.ne i) (h.lt i)
  have m : u ∉ (v i).trace := fun t => no ⟨_,t,(dist_comm _ _).trans c.left.2⟩
  obtain ⟨k,rfl,t⟩ := h.pin legal c.left m
  obtain ⟨l,e,t'⟩ := h.pin legal c.right
    (fun t => no ⟨_,t,(dist_comm _ _).trans c.right.2⟩)
  have ne : k ≠ l := by
    rintro rfl
    obtain ⟨z,hz,d⟩ := h.cut k.crown
    have tz : z ∈ k.trace :=
      (c.left.cap (h.ne i)).arc (c.right.cap (h.ne i)) c.ne t t'
        (W.disk_test.mp (interior_subset hz) i) ((dist_comm _ _).trans d)
    obtain ⟨S,s,_⟩ := Tiled.side k
    have f := S.side_front s tz
    have sw : S ≠ .wheel W := by rintro rfl; exact f.2 hz
    have inside := Nest.of_front sw ⟨_,f,hz⟩
    exact m (W.tight (W.vert_side _) (interior_subset (inside.subset (S.side_K s t)))
      ((dist_comm _ _).trans c.left.1))
  have anti : w ∈ k.arc.antipode.trace k.x := by
    rw [← l.arc_eq_antipode e ne.symm,← e]; exact t'
  refine ⟨k.double_of_ne e.symm ne,?_⟩
  rw [dist_comm, ← sq_lt_sq₀ dist_nonneg zero_le_one]
  linarith only [antipode_sq k.arc t anti,c.left.diags c.sum]

omit [H.Good] [H.HasParity] [Tiled H] in
/-- Other crossing must lie off the same arc. -/
private lemma other (adj : (v i).Adj (v j)) (hit : Hit W y j)
    {u w} (t : u ∈ (v i).trace) (c : Cross (v i).x y u w) :
    w ∉ (v i).trace := by
  obtain ⟨z,tz,d⟩ := hit
  intro tw
  have eq := Terminal.two
    (W.sh_terminal h.ne (W.side_front (W.vert_side _) t)
      ((dist_comm _ _).trans c.left.2))
    (W.sh_terminal h.ne (W.side_front (W.vert_side _) tw)
      ((dist_comm _ _).trans c.right.2)) c.ne
    (W.sh_terminal h.ne (W.side_front (W.vert_side _) tz) d)
  have ti : z ∈ (v i).trace := eq.elim (fun e => e.symm ▸ t) (fun e => e.symm ▸ tw)
  exact disjoint_left.mp (W.sh_adj_disjoint adj) ti tz

lemma double (adj : (v i).Adj (v j)) (ilegal : H.Legal (v i).x p) (jlegal : H.Legal (v j).x p) :
    H.Double y := by
  by_cases mi : ¬Hit W y i
  · exact (h.miss ilegal mi).1
  by_cases mj : ¬Hit W y j
  · exact (h.miss jlegal mj).1
  obtain ⟨u,t,d⟩ := not_not.mp mi
  obtain ⟨u',t',d'⟩ := not_not.mp mj
  obtain ⟨w,c⟩ := Hits.other ⟨(v i).sh_dist t,(dist_comm _ _).trans d⟩ (h.lt i)
  obtain ⟨w',c'⟩ := Hits.other ⟨(v j).sh_dist t',(dist_comm _ _).trans d'⟩ (h.lt j)
  obtain ⟨k,kx,tk⟩ := h.pin ilegal c.right (h.other adj ⟨_,t',d'⟩ t c)
  obtain ⟨l,lx,tl⟩ := h.pin jlegal c'.right (h.other adj.symm ⟨_,t,d⟩ t' c')
  have gap := c.gap c' adj.dist_eq
    ((v i).arc.dist_lt adj.mem t)
    ((v j).arc.dist_lt adj.symm.mem t')
  exact ⟨k,l,kx,lx,by rintro rfl; exact gap.not_gt (k.arc.dist_lt tk tl)⟩

end Challenge
end OAI.Geometry.PlaneColoring.Cover.ShapeGeometry
