module

public import OAI.Geometry.PlaneColoring.Tiles.Snapshot.Centers

/-!
# Oriented stars

The successor of a band dart from the hub again has its source at
the hub, and its target is the other spoke from the preceding triangle.
Such turns must keep the same orientation (in the abstract cyclic
ordering of the spokes) by uniqueness of center junctions. This gives
the oriented spoke indexing and the full incidence rules at centers.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Tiles.Snapshot

open Function Grid Relation Set

variable {P : Post} {C : Carrier P} {δ : ℝ} (S : Snapshot C δ)

/-- Successor around the source tile. -/
def rot (d : S.D) := S.back (d.1,d.2+2)

theorem src_rot (d : S.D) : S.src (S.rot d) = S.src d := by
  rw [rot, S.src_back]
  change S.region d.1 (d.2+2+1) = _
  rw [add_assoc, show (2+1:Fin 3) = 0 from rfl, add_zero]

theorem tgt_rot (d : S.D) : S.tgt (S.rot d) = S.region d.1 (d.2+2) :=
  S.tgt_back _

/-- Tokens authenticated around the dart in positive cyclic order. -/
structure Turn (d : S.D) (c s t : P.Token) : Prop where
  src : S.wit d.1 d.2 = c
  tgt : S.wit d.1 (d.2+1) = s
  third : S.wit d.1 (d.2+2) = t

theorem turn (d : S.D) :
    S.Turn d (S.wit d.1 d.2) (S.wit d.1 (d.2+1)) (S.wit d.1 (d.2+2)) :=
  ⟨rfl,rfl,rfl⟩

variable {S} {d e : S.D} {c s t : P.Token} {z : P.Star c} {i : ℤ}

namespace Turn

theorem hub (h : S.Turn d c s t) (hc : P.Center c) : S.src d = S.hub hc :=
  (S.hub_iff hc (S.carries_wit ..)).mpr h.src

theorem carries (h : S.Turn d c s t) : S.Carries (S.tgt d) s := by
  rw [← h.tgt]
  exact S.carries_wit ..

theorem edge (h : S.Turn d c s t) : P.Edge c s := by
  rw [← h.src, ← h.tgt]
  exact S.dart_edge d

theorem edge' (h : S.Turn d c s t) : P.Edge c t := by
  rw [← h.src, ← h.third]
  exact S.wit_edge _ (prev_ne _)

theorem mem₁ (h : S.Turn d c s t) : c ∈ C.pal (S.site d.1.1) := by
  rw [← h.src]
  exact S.wit_mem ..

theorem mem₂ (h : S.Turn d c s t) : s ∈ C.pal (S.site d.1.1) := by
  rw [← h.tgt]
  exact S.wit_mem ..

theorem mem₃ (h : S.Turn d c s t) : t ∈ C.pal (S.site d.1.1) := by
  rw [← h.third]
  exact S.wit_mem ..

theorem ne (h : S.Turn d c s t) : s ≠ t := by
  rw [← h.tgt, ← h.third]
  exact (S.wit_inj _).ne (next_prev_ne _)

theorem neighbor (h : S.Turn d c (z.spoke i) t) (hz : z.Adapted C.pal) :
    t = z.spoke (i+1) ∨ t = z.spoke (i-1) :=
  neighbor_cases hz h.mem₁ h.mem₂ h.mem₃ (P.edge_ne h.edge') h.ne

private theorem unique_aux (h : S.Turn d c s t) (hc : P.Center c)
    (he : S.wit e.1 e.2 = c)
    (hs : s ∈ C.pal (S.site e.1.1)) (ht : t ∈ C.pal (S.site e.1.1)) :
    d = e := by
  have hj := S.center_corner_unique hc h.mem₁ h.mem₂ h.mem₃
    (by rw [← he]; exact S.wit_mem ..) hs ht (P.edge_ne h.edge) (P.edge_ne h.edge') h.ne
  exact Prod.ext hj (S.wit_inj d.1 (by rw [h.src,hj,he]))

theorem unique (h : S.Turn d c s t) (hc : P.Center c) (he : S.Turn e c s t) : d = e :=
  h.unique_aux hc he.src he.mem₂ he.mem₃

theorem asymm (h : S.Turn d c s t) (hc : P.Center c) (he : S.Turn e c t s) : False := by
  have eq := h.unique_aux hc he.src he.mem₃ he.mem₂
  exact h.ne (by rw [← h.tgt,eq,he.tgt])

theorem rot (h : S.Turn d c s t) (hc : P.Center c) :
    ∃ u, S.Turn (S.rot d) c t u := by
  have hc' := (S.hub_iff hc (S.carries_wit ..)).mp
    ((S.src_rot d).trans (h.hub hc))
  refine ⟨_, hc', ?_, rfl⟩
  apply S.spoke_unique hc (by rw [← hc']; exact S.dart_edge _) h.edge'
    (S.carries_wit ..)
  change S.Carries (S.tgt (S.rot d)) _
  rw [S.tgt_rot, ← h.third]
  exact S.carries_wit ..

theorem succ (h : S.Turn d c (z.spoke i) (z.spoke (i+1)))
    (hc : P.Center c) (hz : z.Adapted C.pal) :
    S.Turn (S.rot d) c (z.spoke (i+1)) (z.spoke (i+1+1)) := by
  obtain ⟨t,ht⟩ := h.rot hc
  rcases ht.neighbor hz with rfl|rfl
  · exact ht
  rw [add_sub_cancel_right] at ht
  exact (h.asymm hc ht).elim

end Turn

variable (S)

/-- Oriented, adapted star. -/
structure Wheel (c : P.Token) where
  center : P.Center c
  star : P.Star c
  adapted : star.Adapted C.pal
  turn (i : ℤ) : ∃ d, S.Turn d c (star.spoke i) (star.spoke (i+1))

theorem wheel_of_turn (hc : P.Center c) (hz : z.Adapted C.pal)
    (h : S.Turn d c (z.spoke i) (z.spoke (i+1))) : Nonempty (S.Wheel c) := by
  refine ⟨hc,z,hz,fun j => ?_⟩
  have aux (k : ℕ) : ∃ e, S.Turn e c (z.spoke (i+k)) (z.spoke (i+k+1)) := by
    induction k with
    | zero => rw [Nat.cast_zero, add_zero]; exact ⟨_,h⟩
    | succ k ih =>
      obtain ⟨_,ht⟩ := ih
      rw [Nat.cast_succ, ← add_assoc]
      exact ⟨_,ht.succ hc hz⟩
  have hp : (2*z.n : ℤ) ≠ 0 := by have := z.le_n; omega
  let k := ((j-i) % (2*z.n)).toNat
  have he : i+k ≡ j [ZMOD 2*z.n] := by
    have hm : (k : ℤ) ≡ j-i [ZMOD 2*z.n] := by
      rw [show (k : ℤ) = _ from Int.toNat_of_nonneg (Int.emod_nonneg _ hp)]
      simp [Int.ModEq]
    simpa using hm.add_left i
  rw [← z.spoke_eq.mpr (he.add_right 1), ← z.spoke_eq.mpr he]
  exact aux k

theorem turn_hub (hc : P.Center c) (hd : S.src d = S.hub hc) : ∃ s t, S.Turn d c s t :=
  ⟨_,_,(S.hub_iff hc (S.carries_wit ..)).mp hd, rfl, rfl⟩

theorem wheel (hc : P.Center c) : Nonempty (S.Wheel c) := by
  obtain ⟨d,hd⟩ := S.exists_hub_dart hc
  obtain ⟨s,t,h⟩ := S.turn_hub hc hd
  obtain ⟨i,rfl⟩ := (C.star c hc).full h.edge
  have hz := C.adapted c hc
  rcases h.neighbor hz with rfl|rfl
  · exact S.wheel_of_turn hc hz h
  refine S.wheel_of_turn (i := -i) (d := d) hc hz.reverse ?_
  change S.Turn d c ((C.star c hc).spoke (- -i)) ((C.star c hc).spoke (-(-i+1)))
  rwa [neg_neg, show -(-i+1)=i-1 by omega]

namespace Wheel

variable {S} (w : S.Wheel c)

def arm (i : ℤ) := (w.turn i).choose

def tip (i : ℤ) := S.tgt (w.arm i)

theorem turn_arm (i) : S.Turn (w.arm i) c (w.star.spoke i) (w.star.spoke (i+1)) :=
  (w.turn i).choose_spec

theorem src_arm (i) : S.src (w.arm i) = S.hub w.center := (w.turn_arm i).hub w.center

theorem rot_arm (i) : S.rot (w.arm i) = w.arm (i+1) :=
  ((w.turn_arm i).succ w.center w.adapted).unique w.center (w.turn_arm _)

theorem carries (i) : S.Carries (w.tip i) (w.star.spoke i) :=
  (w.turn_arm i).carries

theorem label_tip (i) : S.label (w.tip i) = P.color (w.star.spoke i) :=
  (w.carries i).color.symm

theorem arm_of_turn (h : S.Turn d c (w.star.spoke i) t) : d = w.arm i := by
  rcases h.neighbor w.adapted with rfl|rfl
  · exact h.unique w.center (w.turn_arm _)
  have h' := w.turn_arm (i-1)
  rw [sub_add_cancel] at h'
  exact (h.asymm w.center h').elim

theorem arm_of_tile (hd : S.src d = S.hub w.center) (ht : S.tgt d = w.tip i) :
    d = w.arm i := by
  obtain ⟨s,t,h⟩ := S.turn_hub w.center hd
  have e := S.spoke_unique w.center h.edge (w.star.edge i) h.carries
    (by rw [ht]; exact w.carries _)
  exact w.arm_of_turn (t := t) (by rwa [← e])

theorem oriented (i) : ∃! d, S.src d = S.hub w.center ∧ S.tgt d = w.tip i :=
  ⟨_, ⟨w.src_arm i,rfl⟩, fun _ h => w.arm_of_tile h.1 h.2⟩

theorem third (hd : S.src d = S.hub w.center) (ht : S.tgt d = w.tip i) :
    S.region d.1 (d.2+2) = w.tip (i+1) := by
  rw [← S.tgt_rot, w.arm_of_tile hd ht, w.rot_arm]
  rfl

theorem link {T} : S.Link (S.hub w.center) T ↔ ∃ i, w.tip i = T := by
  constructor
  · rintro ⟨d,_,hd,rfl⟩
    obtain ⟨s,t,h⟩ := S.turn_hub w.center hd
    obtain ⟨i,rfl⟩ := w.star.full h.edge
    rw [w.arm_of_turn h]
    exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    have hc : S.Center (S.src (w.arm i)) := by rw [w.src_arm]; exact S.center_hub _
    exact ⟨_, S.center_through (d := w.arm i) hc, w.src_arm i, rfl⟩

theorem active (i) : S.Active (w.tip i) := (w.link.mpr ⟨_,rfl⟩).symm.active

theorem tip_eq {i j} : w.tip i = w.tip j ↔ w.star.spoke i = w.star.spoke j := by
  constructor
  · intro e
    exact S.spoke_unique w.center (w.star.edge i) (w.star.edge j) (w.carries i)
      (by rw [e]; exact w.carries j)
  · intro e
    have h := w.turn_arm i
    rw [e] at h
    exact congrArg S.tgt (w.arm_of_turn h)

theorem oppose {i j} (h : S.label (w.tip i) = S.label (w.tip j)) :
    ¬ S.Near (w.tip i) (w.tip j) ↔ w.tip (i+w.star.n) = w.tip j := by
  rw [w.label_tip, w.label_tip] at h
  rw [S.near_active (w.active i) (w.active j) (w.carries i) (w.carries j),
    S.B.firm (P.spoke_firm w.center (w.star.edge i)), Bool.not_eq_true, w.tip_eq]
  refine ⟨fun hn => (w.star.opposite_eq w.center (w.star.edge j) h.symm hn).symm, fun e => ?_⟩
  rw [← e]
  exact w.star.opposite i

theorem shield (hp : w.star.period = 5) (i j : ℤ) (R : S.Sys) (hj : Odd j)
    (h : S.triple R = {S.label (w.tip i), S.label (w.tip (i+1)), S.label (w.tip (i+2))})
    (T) (ht : S.Occurs R T) : ¬ S.Near (w.tip j) T := by
  obtain ⟨k,rfl,a,rfl⟩ := ht
  simp only [w.label_tip,S.triple_sys] at h
  intro hn
  have e := hn (w.carries j) (S.carries_wit k a)
  rw [S.B.firm (P.spoke_firm w.center (w.star.edge j)),
    w.adapted.shield hp (S.wit_mem ..) i j hj (by rw [← h]; exact S.hasColors k)] at e
  contradiction

end Wheel

end OAI.Geometry.PlaneColoring.Tiles.Snapshot
