module

public import OAI.Geometry.PlaneColoring.Cover.SharedLevers

/-!
# Pinwheel

Two circles with complementary legal triples. At their crossing, unless
we hit a narrow arc, each triple contributes two colors by transverse
straddling. Their union is the palette there. We show both pairs are
blockers. For one that isn't an edge back at its center this uses
splittings and the Arc Rule. For one that is an edge we take advantage
of the other pair: if it's an edge we have `Edge.crossing`, and if it's
a blocker we have a splitting.
-/

public section
noncomputable section
open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover} {x y z : ℂ} {p q : Palette}

-- Can use for other lemmas too
theorem arc_uncross {t : ℝ} {a : Color}
    (ne : x ≠ y) (lt : dist x y < 2) (d : dist (x + ray t) y = 1)
    (hy : a ∈ H.M y) (h : ∀ᶠ s in 𝓝 t, a ∈ H.M (x + ray s)) : False := by
  rcases H.arc_radial h hy d with rfl|rfl
  · contradiction
  · exact lt.ne (LocalGeometry.dist_two ..)

@[expose] def OnKnot (H : Cover) (x z : ℂ) : Prop :=
  ∃ k : H.Knot, k.x = x ∧ z ∈ k.trace

variable [H.SignatureRules] [H.ArcRules]

theorem Legal.off_knot (hp : H.Legal x p) {t : ℝ} (hk : ¬H.OnKnot x (x + ray t)) :
    ∀ᶠ s in 𝓝 t, ¬H.M (x + ray s) ⊆ p := by
  rcases hp with l|⟨c,ss,w⟩
  · exact .of_forall (fun _ => l.2 _ (dist_add_ray ..))
  have nh := not_frequently.mp (mt c.read_narrow_iff.mp hk)
  filter_upwards [nh.eventually_nhds] with s hs
  intro h
  have tend : Tendsto (fun u => x + ray u) (𝓝 s) (𝓝 (x + ray s)) :=
    (continuous_const.add continuous_ray).continuousAt
  obtain ⟨u, hr, hn, hs⟩ := ((H.frequently_regular x s).and_eventually
    (hs.and (tend.eventually (H.eventually_M_subset _)))).exists
  have sub := hs.trans h
  rcases hr.letter.singleton_or_blocker with ⟨a,ha,e⟩|b
  · exact ha (ss (sub (by rw [e]; simp)))
  rcases c.blocker_iff_pair.mp b with e|e
  · exact hn (e ▸ hr.reading)
  · exact w (e ▸ sub)

/-- Complementary triples on crossing circles, and no arc at either center
through the crossing. -/
structure Pinwheel (H : Cover) (p : Palette) (x y z : ℂ) : Prop where
  left : H.Legal x p
  right : H.Legal y pᶜ
  card : p.card = 3
  ne : x ≠ y
  lt : dist x y < 2
  dl : dist x z = 1
  dr : dist y z = 1
  nx : ¬H.OnKnot x z
  ny : ¬H.OnKnot y z

namespace Pinwheel

variable (h : H.Pinwheel p x y z)
include h

omit [H.SignatureRules] [H.ArcRules] in
theorem symm : H.Pinwheel pᶜ y x z :=
  ⟨h.right, by simpa using h.left, by rw [Finset.card_compl, h.card]; decide,
    h.ne.symm, (dist_comm ..).trans_lt h.lt, h.dr, h.dl, h.ny, h.nx⟩

theorem lower : 2 ≤ (H.M z ∩ p).card := by
  obtain ⟨t,rfl⟩ := exists_add_ray_eq h.dr
  have tend : Tendsto (fun u => y + ray u) (𝓝 t) (𝓝 (y + ray t)) :=
    (continuous_const.add continuous_ray).continuousAt
  have hcov := h.right.off_knot h.ny
  by_contra! lt
  have eq := Finset.card_le_one.mp (Nat.le_of_lt_succ lt)
  obtain ⟨a,ha,hpa⟩ := Finset.not_subset.mp hcov.self_of_nhds
  rw [Finset.mem_compl, not_not] at hpa
  apply arc_uncross h.symm.ne h.symm.lt ((dist_comm ..).trans h.dl) (h.left.subset hpa)
  filter_upwards [hcov, tend.eventually (H.eventually_M_subset _)] with u hu ss
  obtain ⟨b,hb,hpb⟩ := Finset.not_subset.mp hu
  rw [Finset.mem_compl, not_not] at hpb
  rwa [eq a (Finset.mem_inter.mpr ⟨ha,hpa⟩) b (Finset.mem_inter.mpr ⟨ss hb,hpb⟩)]

omit h [H.SignatureRules] [H.ArcRules] in
private theorem cover : H.M z ∩ p ∪ H.M z ∩ pᶜ = H.M z := by
  rw [← Finset.inter_union_distrib_left]; simp

omit h [H.SignatureRules] [H.ArcRules] in
private theorem disj : Disjoint (H.M z ∩ p) (H.M z ∩ pᶜ) :=
  disjoint_compl_right.mono Finset.inter_subset_right Finset.inter_subset_right

theorem exact_two : (H.M z ∩ p).card = 2 := by
  have j := H.card_le_four z
  rw [← cover (p := p), Finset.card_union_of_disjoint disj] at j
  have := h.lower
  have := h.symm.lower
  omega

theorem split (b : H.Blocker z (H.M z ∩ pᶜ)) : H.Split z (H.M z ∩ p) (H.M z ∩ pᶜ) :=
  ⟨h.exact_two,h.symm.exact_two,cover,disj,b⟩

omit [H.SignatureRules] [H.ArcRules] in
theorem edges [H.Good] (l : H.Ledge x (H.M z ∩ p)) (r : H.Ledge y (H.M z ∩ pᶜ)) :
    H.Blocker z (H.M z ∩ p) := by
  obtain ⟨s,rfl⟩ := exists_add_ray_eq ((dist_comm ..).trans h.dl)
  obtain ⟨t,rfl⟩ := exists_add_ray_eq ((dist_comm ..).trans h.dr)
  have ne : ray s ≠ ray t := fun e => h.ne (by rw [e])
  have neg : ray s ≠ -ray t := by
    intro e
    apply h.lt.ne
    rw [e, dist_comm, dist_add_left, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, norm_ray]
    norm_num
  obtain ⟨a,b,l,el⟩ := l
  obtain ⟨c,d,r,er⟩ := r
  have cov := cover (H := H) (p := p) (z := z)
  rw [el,er] at cov
  rw [Finset.insert_union, Finset.singleton_union] at cov
  rw [el]
  exact (l.crossing r ne neg (by rw [cov])).2.2.1

variable [H.Good] [H.HasParity] [H.ResidualPaletteSeparation] [H.TieRules] {s : Pipes.Score H}
  (v : Tag.Valid s H.wide)
include v

theorem nonedge (l : ¬H.Ledge x (H.M z ∩ p)) : H.Blocker z (H.M z ∩ p) := by
  by_contra nb
  have joint := (live_iff_of_card_two h.exact_two Finset.inter_subset_left).mpr nb
  have sub : H.M z ∩ p ⊆ p := Finset.inter_subset_right
  have subx := sub.trans h.left.subset
  rcases h.left with live|⟨c,-,nw⟩
  · rcases (H.card_le_four x).lt_or_eq with lt|eq
    · have m := missing_edge_small (Nat.le_of_lt_succ lt) ((dist_comm ..).trans h.dl)
        h.exact_two joint.subset subx l
      have ec := h.exact_two
      rw [Finset.inter_eq_right.mpr (h.left.subset.trans m.2), h.card] at ec
      contradiction
    · obtain ⟨_,s⟩ := (live.mono sub).split h.exact_two eq l
      exact s.no_joint (s.live_iff.mp (live.mono sub)) h.dl (H.card_le_four z) joint
  · rcases c.split.of_nonedge h.exact_two subx l with e|e
    · exact h.nx (v.arc_rule c h.dl (.inl (e ▸ joint)))
    · exact nw (e ▸ sub)

theorem blocker : H.Blocker z (H.M z ∩ p) := by
  by_cases l : H.Ledge x (H.M z ∩ p)
  · by_cases r : H.Ledge y (H.M z ∩ pᶜ)
    · exact h.edges l r
    · have s := h.split (h.symm.nonedge v r)
      exact s.crown_iff.mp (s.crown_of_ledge ((dist_comm ..).trans h.dl) l)
  · exact h.nonedge v l

omit [H.ResidualPaletteSeparation] in
theorem knot_of_sub (c : H.Crown z) (ss : H.narrow z ⊆ p) :
    ∃ k : H.Knot, k.x = z ∧ x ∈ k.body ∧ k.P ⊆ p := by
  obtain ⟨k,rfl,hk⟩ := v.arc_rule c ((dist_comm ..).trans h.dl) (h.left.restrict ss)
  rcases k.arc.body_or_tip hk with hb|⟨b,rfl⟩
  · exact ⟨_,rfl,hb,ss⟩
  obtain ⟨l,b',hl,he⟩ := (k.ntie_tip b).symm.exists_tip
  exact (h.nx ⟨l,hl,he ▸ l.arc.tip_mem _ b'⟩).elim

theorem knot :
    ∃ k : H.Knot, k.x = z ∧ ((x ∈ k.body ∧ k.P ⊆ p) ∨ (y ∈ k.body ∧ k.P ⊆ pᶜ)) := by
  have s := h.split (h.symm.blocker v)
  have c := s.crown_iff.mpr (h.blocker v)
  rcases s.blocker_cases c.narrow_blocker with e|e
  · obtain ⟨k,he,hk⟩ := h.knot_of_sub v c (by rw [e]; exact Finset.inter_subset_right)
    exact ⟨k,he,.inl hk⟩
  · obtain ⟨k,he,hk⟩ := h.symm.knot_of_sub v c (by rw [e]; exact Finset.inter_subset_right)
    exact ⟨k,he,.inr hk⟩

end Pinwheel

variable [H.Good] [H.HasParity] [H.ResidualPaletteSeparation] [H.TieRules] {s : Pipes.Score H}

theorem Tag.Valid.pinwheel (v : Tag.Valid s H.wide)
    (l : H.Legal x p) (r : H.Legal y pᶜ) (hc : p.card = 3)
    (ne : x ≠ y) (lt : dist x y < 2) (dl : dist x z = 1) (dr : dist y z = 1) :
    H.OnKnot x z ∨ H.OnKnot y z ∨
    ∃ k : H.Knot, k.x = z ∧ ((x ∈ k.body ∧ k.P ⊆ p) ∨ (y ∈ k.body ∧ k.P ⊆ pᶜ)) := by
  refine or_iff_not_imp_left.mpr (fun nx => or_iff_not_imp_left.mpr (fun ny => ?_))
  exact Pinwheel.knot ⟨l,r,hc,ne,lt,dl,dr,nx,ny⟩ v

end OAI.Geometry.PlaneColoring.Cover
