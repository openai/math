module

public import OAI.Geometry.PlaneColoring.Cover.CrossingVisibility
public import OAI.Geometry.PlaneColoring.TwoCircles.KnotsCircles

/-!
# The shaft points away

The arc at the shaft necessarily contains the direction away from
the crystal. Moreover this arc cannot share a directed endpoint
(as start or as end) with an arc at the other end.
-/

public section
noncomputable section

open Set

namespace OAI.Geometry.PlaneColoring

/-- Two short arcs sharing the start (or the end); if the second misses
a pitch in the first, its other end is inside the first arc. -/
private theorem ShortArc.tip_interior (a d : ShortArc) (x y p : ℂ) (b : Bool)
    (e : ray (a.ends b) = ray (d.ends b))
    (ha : x + p ∈ a.trace x) (hd : y + p ∉ d.trace y) :
    x + ray (d.ends (!b)) ∈ a.body x := by
  have len : d.len < a.len := by
    by_contra! le
    obtain ⟨t,ht,eq⟩ := ha
    apply hd
    refine ⟨d.ends b + (t - a.ends b), ?_, ?_⟩
    · cases b <;> simp [ends,stop] at ht ⊢ <;> constructor <;> linarith
    · simp only [ray_add]
      rw [← e, ← ray_add, add_sub_cancel]
      exact congrArg (y + ·) (add_left_cancel eq)
  exact ⟨a.ends b + (d.ends (!b) - d.ends b),
    by cases b <;> simp [ends,stop] <;> constructor <;> linarith [d.pos],
    by simp only [ray_add]; rw [e, ← ray_add, add_sub_cancel]⟩

namespace Cover.Shaft

variable {H : Cover} [H.SignatureRules] [H.TieRules] [H.ArcRules]
  {x y u v : ℂ} {k l : H.Knot}

theorem off_arc (c : H.Shaft k.x y) : y ∉ k.trace := by
  intro h
  rcases k.arc.body_or_tip h with hb|⟨b,rfl⟩
  · exact k.body_not_crown hb c.rightC
  · exact c.right_not (k.ntie_tip b).right_sub

omit [H.ArcRules] in
theorem nev (c : H.Shaft x y) (n : H.NTie y v) : x ≠ v := by
  rintro rfl
  exact c.right_not n.left_sub

omit [H.ArcRules] in
theorem meet (c : H.Shaft x y) (n : H.NTie y v) :
    (H.narrow x ∩ H.M v).Nonempty := by
  rw [c.match_eq, Finset.inter_comm]
  have h := Finset.card_pos.mp (n.symm.corner.ge.trans' (by decide))
  exact h.mono (Finset.inter_subset_inter n.rightC.narrow_subset (by rfl))

variable [H.Good] [H.HasParity]

theorem away' (c : H.Shaft x y) (e : k.x = x) : x + (x-y) ∈ k.trace := by
  subst x
  obtain ⟨s,m⟩ := k.exists_model k.ntie_tip
  rw [Knot.trace, m.trace, add_sub_cancel_left, ← neg_sub y]
  exact (s.slots c.dist_eq c.left_sub).resolve_left (mt m.trace.mpr c.off_arc)

theorem single (c : H.Shaft x y) : ¬ H.Double x := by
  rintro ⟨k,l,ek,el,ne⟩
  exact ne (k.eq_of_trace (ek.trans el.symm) (c.away' ek) (c.away' el))

omit [H.SignatureRules] [H.TieRules] [H.ArcRules] [H.Good] [H.HasParity] in
theorem dist_away (c : H.Shaft x y) : dist (x+(x-y)) y = 2 := by
  rw [dist_eq_norm, add_sub_right_comm, ← two_smul ℝ, norm_smul, ← dist_eq_norm, c.dist_eq]
  norm_num

theorem farther (c : H.Shaft x y) (n : H.NTie x u) : 1 < dist u y := by
  obtain ⟨k,b,rfl,rfl⟩ := n.exists_tip
  have lt := k.arc.dist_lt (c.away' (k := k) rfl) (k.arc.tip_mem _ b)
  linarith [dist_triangle (k.x+(k.x-y)) (k.tip b) y,c.dist_away]

theorem at_least (c : H.Shaft k.x y) (n : H.NTie y v)
    (hu : u ∈ k.trace) : 1 ≤ dist u v := by
  have gt : 1 < dist v (k.x+(k.x-y)) := by
    by_contra! le
    have e := TwoCircles.tangent c.dist_away.ge ((dist_comm ..).trans_le le) n.dist_eq.le
    apply c.nev n
    linear_combination e/2
  obtain ⟨_,ha⟩ := c.meet n
  rw [Finset.mem_inter] at ha
  rw [dist_comm]
  exact le_of_not_gt fun lt =>
    H.straddle (k.arc.isConnected_trace _).isPreconnected
      (fun _ h => H.mem_M.mp (k.covers h ha.1))
      ⟨_,hu,lt⟩ ⟨_,c.away' (k := k) rfl,gt⟩ (H.mem_M.mp ha.2)

omit [H.Good] [H.HasParity] in
theorem touching (c : H.Shaft k.x y) (n : H.NTie y v)
    (hu : u ∈ k.trace) (d : dist u v = 1) :
    dist k.x v < 2 ∧ u - k.x = v - y ∧ u ∉ k.body := by
  obtain ⟨lt,e⟩ := TwoCircles.parallelogram (c.nev n) (ne_of_mem_of_not_mem hu c.off_arc)
    (k.arc.dist_mem hu) ((dist_comm ..).trans d) c.dist_eq n.symm.dist_eq
  refine ⟨lt, by linear_combination -e, ?_⟩
  obtain ⟨_,ha⟩ := c.meet n
  rw [Finset.mem_inter] at ha
  rintro ⟨t,ht,rfl⟩
  apply arc_uncross (c.nev n) lt d ha.2
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  exact k.covers ⟨s,hs,rfl⟩ ha.1

theorem endpoints (c : H.Shaft k.x l.x) (b : Bool) :
    ray (k.arc.ends b) ≠ ray (l.arc.ends b) := by
  intro e
  have miss : l.x + (k.x-l.x) ∉ l.trace := by
    rw [add_sub_cancel]
    exact fun h => c.right_not (l.covers h)
  have inside := k.arc.tip_interior l.arc _ _ _ b e (c.away' (k := k) rfl) miss
  have d : dist (k.x + ray (l.arc.ends (!b))) (l.tip (!b)) = 1 :=
    (dist_add_right ..).trans c.dist_eq
  exact (c.touching (l.ntie_tip (!b)) (k.arc.body_subset _ inside) d).2.2 inside

end Cover.Shaft
end OAI.Geometry.PlaneColoring
