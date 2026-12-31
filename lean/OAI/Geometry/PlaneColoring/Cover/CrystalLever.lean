module

public import OAI.Geometry.PlaneColoring.ShaftDirection

/-!
# Crystal lever

To see that the separation between N neighbors is strict requires
no finite test. At equality we have the same pitch at two arc tips,
which therefore have opposite orientations by `Shaft.endpoints`.
Synchronized letters on the two sides are disjoint, which forces
the tip palettes. Consequently the tips have to form a quiet tie,
contradicting visibility.
-/

public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Cover
open Pipes

variable {H : Cover} [H.SignatureRules] [H.TieRules]
  {x y u v : ℂ} {k l : H.Knot}

namespace Shaft

theorem quiet (c : H.Shaft x y) (n : H.NTie y v)
    (t : H.CTie v u) (sub : H.M u ⊆ H.M x) : H.QTie v u := by
  -- Both narrow colors at y are outside x. One in each diagonal of v.
  have no (p : Palette) (hc : (H.narrow y ∩ p).card = 1) (ss : p ⊆ H.M u) : False := by
    obtain ⟨_,ha⟩ := Finset.card_pos.mp (hc.ge.trans' (by decide))
    rw [Finset.mem_inter, ← c.crystal.1, mem_outside] at ha
    exact ha.1 (sub (ss ha.2))
  rcases t.cases_table with q|a|w|s|s
  · exact q
  · exact (no _ n.n_meet a.left_sub).elim
  · exact (no _ n.corner w.left_sub).elim
  · exact (no _ n.n_meet s.left_sub).elim
  · exact (no _ n.corner (s.match_eq.ge.trans t.rightC.narrow_subset)).elim

private theorem remainder (c : H.Shaft x y) {p : Palette}
    (dx : Disjoint p (H.narrow x)) (dy : Disjoint p (H.narrow y)) :
    p ⊆ H.wide x := by
  rw [c.match_eq] at dx
  rw [c.crystal.2]
  exact fun _ ha => mem_outside.mpr (fun h =>
    (c.rightC.mem_iff_pairs.mp h).elim
      (Finset.disjoint_left.mp dy ha) (Finset.disjoint_left.mp dx ha))

variable [H.Good] [H.HasParity]

theorem clash (s : Sample H) (c : H.Shaft x y) (m : H.NTie x u) (n : H.NTie y v)
    (lt : dist x v < 2) (a : Ang) (hu : x + dir a = u) (hv : y + dir a = v)
    (b : Bool) (lx : s.letter x a b = H.narrow x) (ly : s.letter y a (!b) = H.narrow y) :
    False := by
  subst u v
  have dd (z : ℂ) (hz : H.Crown (z + dir a)) :
      Disjoint (s.letter z a b) (s.letter z a (!b)) := by
    cases b
    · exact s.disjoint_of_crown hz
    · exact (s.disjoint_of_crown hz).symm
  have rx := c.remainder (lx ▸ (dd x m.rightC).symm) (ly ▸ s.letter_disjoint c.dist_eq a (!b))
  have ry := c.remainder (lx ▸ (s.letter_disjoint c.dist_eq a b).symm) (ly ▸ dd y n.rightC)
  have bx : H.Blocker x (s.letter x a (!b)) := by
    rcases (s.letter_mem x a (!b)).singleton_or_blocker with ⟨_,ha,e⟩|h
    · exact (ha (c.leftC.wide_subset (rx (by rw [e]; simp)))).elim
    · exact h
  have same : H.M x = H.M (x + dir a) := by
    have ex := Finset.eq_of_subset_of_card_le rx (by rw [bx.card, c.leftC.wide_card])
    apply Finset.eq_of_subset_of_card_le _ (by rw [c.leftC.card_four,m.rightC.card_four])
    rw [← c.leftC.narrow_union, ← ex]
    exact Finset.union_subset m.left_sub (s.letter_subset ..)
  have q := c.quiet n ⟨n.rightC,m.rightC,(dist_add_right ..).trans c.toCTie.symm.dist_eq⟩ same.ge
  refine visible (c.nev n) lt m.dist_eq ?_ q
  intro p hp sub
  rcases c.leftC.split.letter_cases hp with ⟨_,ha,rfl⟩|rfl|rfl
  · exact (ha (same.ge (sub (by simp)))).elim
  · exact c.meet n
  · exact (s.letter_mem y a b).nonempty.mono (Finset.subset_inter ry (s.letter_subset ..))

variable [H.ArcRules]

theorem separation (s : Score H) (c : H.Shaft x y) (m : H.NTie x u) (n : H.NTie y v) :
    1 < dist u v := by
  obtain ⟨k,b,rfl,rfl⟩ := m.exists_tip
  obtain ⟨l,d,rfl,rfl⟩ := n.exists_tip
  have mem := k.arc.tip_mem k.x b
  apply lt_of_le_of_ne (c.at_least n mem)
  intro e
  obtain ⟨lt,pitch,-⟩ := c.touching n mem e.symm
  simp only [Knot.tip,ShortArc.tip,add_sub_cancel_left] at pitch
  have ea : (k.arc.ends b : Ang) = l.arc.ends d := dir_injective pitch
  have ne : b ≠ d := by
    rintro rfl
    exact c.endpoints b pitch
  apply clash s.toSample c m n lt (k.arc.ends b) rfl (by rw [ea]; rfl) (!b) (k.sample_tip s b)
  rw [ea, show (!b) = d by cases b <;> cases d <;> first | rfl | contradiction]
  exact l.sample_tip s d

end Shaft

theorem mkCrystalRules [H.Good] [H.HasParity] [H.ArcRules] (s : Score H) :
    H.CrystalRules where
  not_double := Shaft.single
  away c := Shaft.away' c
  far_one c := Shaft.farther c
  far_two c := Shaft.separation s c

end OAI.Geometry.PlaneColoring.Cover
