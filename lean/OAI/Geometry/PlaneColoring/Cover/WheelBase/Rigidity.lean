module

public import OAI.Geometry.PlaneColoring.Cover.AdjacentWheelLabels

/-!
# Wheel rigidity by probing with a legal triple

Near a putative fork of the wheel label graph, place a complementary legal
triple at a free hit. For each of two adjacent wheel vertices (with an edge
label wanted at the fork), consider the two circle crossings at that vertex
and the free hit. Pinwheel and metric inequalities force one crossing onto
the wheel arc. This violates a cap boundary test.
-/

@[expose] public section
noncomputable section

open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover

open ShapeGeometry

namespace WheelBase

variable {H : Cover} (W : WheelBase H) {i j : ℤ} {p : Palette} {y : ℂ}

local notation "v" => W.vert
local notation "L" => W.label
local notation "a" => W.center

structure ShProbe (i : ℤ) (p : Palette) (y : ℂ) : Prop where
  card : p.card = 3
  tie : dist (v i).x y = 1
  legal : H.Legal y pᶜ
  shaft : H.Crown y → H.Shaft y (v i).x
  absent : a ∉ H.M y
  meet (q : Palette) : q.card = 2 → q ⊆ pᶜ → ∃ c ∈ q, c ∈ (v i).M

variable [H.Knots]

private lemma probe_exists (card : p.card = 3) (n : (v i).P ⊆ p) (w : (v i).R ⊆ pᶜ) :
    ∃ y, ShProbe W i p y := by
  have vi := (v i).crown
  have den : pᶜ.card = 3 := by rw [Finset.card_compl,card]; decide
  have size : (v i).R.card = 2 := vi.wide_card
  obtain ⟨f,fp,fw⟩ : ∃ f ∈ pᶜ, f ∉ (v i).R := by
    by_contra! h
    have := Finset.card_le_card (show pᶜ ⊆ (v i).R from h)
    omega
  have e : insert f (v i).R = pᶜ :=
    Finset.eq_of_subset_of_card_le (Finset.insert_subset fp w)
      (by rw [Finset.card_insert_of_notMem fw,den,size])
  have outside : f ∈ (v i).J :=
    mem_outside.mpr fun h => Finset.mem_compl.mp fp (n
      ((vi.mem_iff_pairs.mp h).resolve_right fw))
  obtain ⟨y,h,inter,legal,shaft⟩ := vi.free_hit f outside
  refine ⟨y,card,h,e ▸ legal,shaft,?_,?_⟩
  · intro g
    apply Finset.disjoint_left.mp vi.narrow_disjoint (W.sh_center i)
    rw [← inter]; exact Finset.mem_inter.mpr ⟨vi.narrow_subset (W.sh_center i),g⟩
  · intro q cq ss
    rw [← e] at ss
    by_contra! g
    have sub : q ⊆ {f} := fun c hc => Finset.mem_singleton.mpr
      ((Finset.mem_insert.mp (ss hc)).resolve_right (fun h => g c hc (vi.wide_subset h)))
    simpa [cq] using Finset.card_le_card sub

namespace ShProbe

variable {W} (f : ShProbe W i p y)
include f

private lemma avoids (j) : (v j).x ≠ y :=
  by rintro rfl; exact f.absent ((v j).crown.narrow_subset (W.sh_center j))

/-- Distances from a center being tested. -/
private lemma test (legal : H.Legal (v j).x p)
    (d : dist (v i).x (v j).x < 1) (lt : dist (v j).x y < 2)
    {u} (hit : Hits (v j).x y u) (miss : u ∉ (v j).trace) :
    u ∈ (v j).arc.antipode.trace (v j).x ∨ 3 < dist u (v i).x ^ 2 := by
  have no : ∀ l : Knot H, l.x = u → y ∈ l.body → ¬l.P ⊆ pᶜ := by
    rintro l rfl body ss
    obtain ⟨_,c,b⟩ := f.meet l.P l.crown.narrow_card ss
    rcases l.sh_radial body ((dist_comm _ _).trans f.tie) c b with e|two
    · exact d.ne (by rw [e,dist_comm,hit.1])
    · linarith only [two,d,hit.1,dist_triangle (v i).x (v j).x l.x,
        dist_comm l.x (v i).x]
  rcases (v j).sh_pin legal f.legal f.card (f.avoids _) lt hit no miss with b|⟨l,rfl,t⟩
  · exact .inl b.2
  · right
    have away := (f.shaft l.crown).away (k:=l) rfl
    refine antipode_sq l.arc t ?_
    simpa only [show l.x+(l.x-(l.x+(l.x-(v i).x)))=(v i).x by abel] using l.arc.antipode_mem away

omit [H.Knots] f in
private lemma lower {u} (b : u ∈ (v j).arc.antipode.trace (v j).x) (i) :
    1 ≤ dist u (v i).x ^ 2 := by
  have t := (v j).arc.antipode.antipode_mem b
  rw [ShortArc.antipode_antipode] at t
  have d := (sq_le_sq₀ dist_nonneg zero_le_one).mpr
    (W.disk_test.mp (W.side_K (W.vert_side j) t) i)
  have e := reflected (v j).x u (v i).x
  rw [(v j).arc.antipode.dist_mem b] at e
  linarith only [e,d,sq_nonneg (dist (v j).x (v i).x)]

private lemma must_hit (legal : H.Legal (v j).x p)
    (d : dist (v i).x (v j).x < 1) : ∃ u ∈ (v j).trace, dist u y = 1 := by
  have lt : dist (v j).x y < 2 := by
    calc
      _ ≤ dist (v j).x (v i).x + dist (v i).x y := dist_triangle ..
      _ < 2 := by rw [dist_comm,f.tie]; linarith only [d]
  by_contra! miss
  obtain ⟨u,w,c⟩ := crossing (f.avoids j) lt
  have tot : dist u (v i).x ^ 2 + dist w (v i).x ^ 2 + dist (v j).x y ^ 2 < 4 := by
    rw [sum_sq c.sum,sub_add_cancel,c.left.1,c.left.2,dist_comm y,f.tie,dist_comm]
    linarith only [(sq_lt_sq₀ dist_nonneg zero_le_one).mpr d]
  have t {z} (h : Hits (v j).x y z) : 1 ≤ dist z (v i).x ^ 2 ∧
      (z ∈ (v j).arc.antipode.trace (v j).x ∨ 3 < dist z (v i).x ^ 2) := by
    rcases f.test legal d lt h (fun hz => miss z hz ((dist_comm _ _).trans h.2)) with b|far
    · exact ⟨lower b i,.inl b⟩
    · exact ⟨(by norm_num : (1:ℝ) ≤ 3).trans far.le,.inr far⟩
  have nn := sq_nonneg (dist (v j).x y)
  obtain ⟨l,b⟩ := t c.left
  obtain ⟨l',b'⟩ := t c.right
  have g := (v j).arc.antipode.dist_lt
    (b.resolve_right (by linarith only [tot,nn,l']))
    (b'.resolve_right (by linarith only [tot,nn,l]))
  linarith only [(sq_lt_sq₀ dist_nonneg zero_le_one).mpr g,c.left.diags c.sum,l,l',tot]

private lemma conflict {k} (adj : (v j).Adj (v k))
    (jlegal : H.Legal (v j).x p) (klegal : H.Legal (v k).x p)
    (jd : dist (v i).x (v j).x < 1) (kd : dist (v i).x (v k).x < 1) : False := by
  obtain ⟨u,t,d⟩ := f.must_hit jlegal jd
  obtain ⟨w,t',d'⟩ := f.must_hit klegal kd
  have un : u ≠ w := by
    rintro rfl; exact disjoint_left.mp (W.sh_adj_disjoint adj) t t'
  rcases Terminal.two (W.sh_terminal f.avoids (W.side_front (W.vert_side j) t) d)
    (W.sh_terminal f.avoids (W.side_front (W.vert_side k) t') d') un
    (W.sh_terminal f.avoids (W.sh_front i) f.tie) with rfl|rfl
  · exact jd.ne ((dist_comm _ _).trans ((v j).sh_dist t))
  · exact kd.ne ((dist_comm _ _).trans ((v k).sh_dist t'))

end ShProbe

/-- No third edge at a label that occurs twice. -/
lemma sh_no_fork {k} (e : L i = L j) (adj : (v j).Adj (v k)) :
    L k ∈ (v i).R := by
  by_contra n
  have ss : (v i).P ⊆ {a,L j,L k} := by
    rw [W.sh_P,e]
    exact Finset.insert_subset_insert _ (Finset.singleton_subset_iff.mpr (pair_left ..))
  have ww : (v i).R ⊆ ({a,L j,L k}:Palette)ᶜ := by
    rw [← e]
    intro c hc
    rw [Finset.mem_compl, Finset.mem_insert, pair_mem]
    have d := Finset.disjoint_left.mp (v i).crown.narrow_disjoint.symm hc
    rintro (rfl|rfl|rfl)
    · exact d (W.sh_center i)
    · exact d (W.sh_label i)
    · exact n hc
  obtain ⟨_,f⟩ := probe_exists W (W.sh_step_card adj) ss ww
  exact f.conflict adj (W.sh_step_legal adj)
    (by rw [Finset.pair_comm]; exact W.sh_step_legal adj.symm)
    (W.sh_lt (fun h => W.sh_adj_ne h e))
    (W.sh_lt (fun h => n (W.sh_adj_wide h)))

end WheelBase
end OAI.Geometry.PlaneColoring.Cover
