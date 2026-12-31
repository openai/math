module

public import OAI.Geometry.PlaneColoring.LocalCoverGeometry
public import OAI.Geometry.PlaneColoring.Cover.AdjacentReadings
public import OAI.Geometry.PlaneColoring.Cover.SeamPinning

/-!
# Splittings at multiplicity four

At a four-color point, removing a blocker pair leaves a second pair. This splitting
controls the colors along narrow arcs and at joints.
-/

@[expose] public section
noncomputable section

open Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover

variable (H : Cover) {x y : ℂ} {k p q : Palette} {a b c d : Color}

/-- Interface edge as an unordered pair. -/
def Ledge (x : ℂ) (k : Palette) : Prop := ∃ a b, H.Edge x a b ∧ k = {a,b}

/-- Splitting of a fourfold palette. We require the *second* pair to be a blocker. -/
structure Split (x : ℂ) (k p : Palette) : Prop where
  cardK : k.card = 2
  cardP : p.card = 2
  union : k ∪ p = H.M x
  disjoint : Disjoint k p
  blocker : H.Blocker x p

variable {H}

theorem pal_pair_eq_pair : ({a,b} : Palette) = {c,d} ↔ a = c ∧ b = d ∨ a = d ∧ b = c := by
  rw [← Finset.coe_inj]
  simp [Set.pair_eq_pair_iff]

theorem pal_pair_sub (ha : a ∈ p) (hb : b ∈ p) : ({a,b} : Palette) ⊆ p :=
  Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)

theorem Edge.ledge (h : H.Edge x a b) : H.Ledge x {a,b} := ⟨_,_,h,rfl⟩

theorem Ledge.edge (h : H.Ledge x {a,b}) : H.Edge x a b := by
  obtain ⟨c,d,h,eq⟩ := h
  rcases pal_pair_eq_pair.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  · exact h.symm

theorem Ledge.live (h : H.Ledge x k) : H.Live x k := by
  obtain ⟨_,_,h,rfl⟩ := h
  exact h.live

theorem live_iff_of_card_two (hc : k.card = 2) (hk : k ⊆ H.M x) :
    H.Live x k ↔ ¬ H.Blocker x k := by
  obtain ⟨a,b,-,rfl⟩ := Finset.card_eq_two.mp hc
  exact H.live_pair_iff (hk (by simp)) (hk (by simp))

namespace Split
variable (s : H.Split x k p)
include s

theorem subK : k ⊆ H.M x := by
  rw [← s.union]
  exact Finset.subset_union_left

theorem subP : p ⊆ H.M x := by
  rw [← s.union]
  exact Finset.subset_union_right

theorem four : (H.M x).card = 4 := by
  rw [← s.union, Finset.card_union_of_disjoint s.disjoint, s.cardK, s.cardP]

theorem mem : a ∈ H.M x ↔ a ∈ k ∨ a ∈ p := by rw [← s.union, Finset.mem_union]

theorem eqK : H.M x \ p = k :=
  Finset.Subset.antisymm (fun _ ha =>
    (s.mem.mp (Finset.mem_sdiff.mp ha).1).resolve_right (Finset.mem_sdiff.mp ha).2)
      (Finset.subset_sdiff.mpr ⟨s.subK,s.disjoint⟩)

theorem eqP : H.M x \ k = p := by
  rw [← s.eqK, Finset.sdiff_sdiff_eq_self s.subP]

theorem ne : k ≠ p := by
  obtain ⟨a,ha⟩ : k.Nonempty := Finset.card_pos.mp (by rw [s.cardK]; decide)
  exact fun he => Finset.disjoint_left.mp s.disjoint ha (he ▸ ha)

/-- A live triple has to contain the pair complementary to the blocker. -/
theorem subset_live_three (hq : H.Live x q) (hc : q.card = 3) : k ⊆ q := by
  have nss : ¬ p ⊆ q := fun ss => s.blocker.not_live (hq.mono ss)
  have b := Finset.card_lt_card ⟨(Finset.inter_subset_right : q ∩ p ⊆ p),
    fun h => nss (h.trans Finset.inter_subset_left)⟩
  have ss : q \ p ⊆ k := by
    rw [← s.eqK]
    exact fun _ ha => Finset.mem_sdiff.mpr
      ⟨hq.subset (Finset.mem_sdiff.mp ha).1,(Finset.mem_sdiff.mp ha).2⟩
  have eq : q \ p = k := by
    apply Finset.eq_of_subset_of_card_le ss
    rw [Finset.card_sdiff, hc, s.cardK, Finset.inter_comm]
    rw [s.cardP] at b
    omega
  rw [← eq]
  exact Finset.sdiff_subset

end Split

variable [H.Good] [H.HasParity]

theorem Blocker.split (hp : H.Blocker x p) (h4 : (H.M x).card = 4) :
    H.Split x (H.M x \ p) p where
  cardK := by rw [Finset.card_sdiff, h4, Finset.inter_eq_left.mpr hp.subset, hp.card]
  cardP := hp.card
  union := Finset.sdiff_union_of_subset hp.subset
  disjoint := Finset.disjoint_sdiff.symm
  blocker := hp

theorem exists_split (h4 : (H.M x).card = 4) : ∃ k p, H.Split x k p := by
  obtain ⟨_,hp⟩ := HasParity.four_exists H x h4
  exact ⟨_,_,hp.split h4⟩

namespace Split
variable (s : H.Split x k p)
include s

theorem blocker_cases (hq : H.Blocker x q) : q = k ∨ q = p := by
  by_cases he : q = p
  · exact .inr he
  left
  have sub : q ⊆ k := by
    rw [← s.eqK]
    exact Finset.subset_sdiff.mpr ⟨hq.subset,
      HasParity.four_matching H x s.four _ _ hq s.blocker he⟩
  exact Finset.eq_of_subset_of_card_le sub (by rw [hq.card, s.cardK])

theorem crown_iff : H.Crown x ↔ H.Blocker x k := by
  constructor
  · rintro (⟨-,b,c,ne,hb,hc⟩|h)
    · rcases s.blocker_cases hb with rfl|rfl
      · exact hb
      · rcases s.blocker_cases hc with rfl|rfl
        · exact hc
        · contradiction
    · rw [s.four] at h; contradiction
  · intro hk
    exact .inl ⟨s.four,_,_,s.ne,hk,s.blocker⟩

theorem symm (hx : H.Crown x) : H.Split x p k :=
  ⟨s.cardP,s.cardK,(Finset.union_comm ..).trans s.union,s.disjoint.symm,s.crown_iff.mp hx⟩

theorem live_iff : H.Live x k ↔ ¬H.Crown x := by
  rw [live_iff_of_card_two s.cardK s.subK, s.crown_iff]

theorem letter_cases (hq : H.Letter x q) :
    (∃ a, a ∉ H.M x ∧ q = {a}) ∨ q = k ∨ q = p :=
  hq.singleton_or_blocker.imp_right s.blocker_cases

theorem letter_disjoint (hq : H.Letter x q) (ne : q ≠ k) : Disjoint k q := by
  rcases s.letter_cases hq with ⟨a,ha,rfl⟩|rfl|rfl
  · exact Finset.disjoint_right.mpr (by simpa using (show a ∉ k from fun hk => ha (s.subK hk)))
  · contradiction
  · exact s.disjoint

omit [H.Good] [H.HasParity] in
theorem of_edge (h : H.Edge x a b) (ha : a ∈ p) : b ∈ k := by
  apply (s.mem.mp h.right).resolve_right
  exact fun hb => s.blocker.not_live (Palette.eq_pair s.cardP ha hb h.ne ▸ h.live)

omit [H.HasParity] in
theorem edge (ha : a ∈ k) (hb : b ∈ p) : H.Edge x a b := by
  obtain ⟨c,d,ne,hc,hd⟩ := s.blocker.degree hb
  rw [Palette.eq_pair s.cardK (s.of_edge hc hb) (s.of_edge hd hb) ne] at ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl|rfl
  · exact hc.symm
  · exact hd.symm

theorem edge_iff (hx : H.Crown x) :
    H.Edge x a b ↔ (a ∈ k ∧ b ∈ p) ∨ (b ∈ k ∧ a ∈ p) :=
  ⟨fun h => (s.mem.mp h.left).imp (fun ha => ⟨ha,(s.symm hx).of_edge h ha⟩)
    (fun ha => ⟨s.of_edge h ha,ha⟩),
   fun h => h.elim (fun q => s.edge q.1 q.2) (fun q => (s.edge q.1 q.2).symm)⟩

omit [H.HasParity] in
theorem of_nonedge (hc : q.card = 2) (hq : q ⊆ H.M x) (he : ¬H.Ledge x q) :
    q = k ∨ q = p := by
  obtain ⟨a,b,ne,rfl⟩ := Finset.card_eq_two.mp hc
  rcases s.mem.mp (hq (x := a) (by simp)) with ha|ha <;>
    rcases s.mem.mp (hq (x := b) (by simp)) with hb|hb
  · exact .inl (Palette.eq_pair s.cardK ha hb ne).symm
  · exact (he (s.edge ha hb).ledge).elim
  · exact (he (s.edge hb ha).symm.ledge).elim
  · exact .inr (Palette.eq_pair s.cardP ha hb ne).symm

end Split

theorem Live.split (hk : H.Live x k) (hc : k.card = 2)
    (h4 : (H.M x).card = 4) (he : ¬H.Ledge x k) : ∃ p, H.Split x k p := by
  obtain ⟨_,_,s⟩ := exists_split h4
  rcases s.of_nonedge hc hk.subset he with rfl|rfl
  · exact ⟨_,s⟩
  · exact (s.blocker.not_live hk).elim

omit [H.HasParity] in
/-- Shared missing edge at a point of multiplicity at most three
forces sharing the whole (triple) palette. -/
theorem missing_edge_small (h3 : (H.M y).card ≤ 3)
    (hd : dist x y = 1) (hc : k.card = 2) (hkx : k ⊆ H.M x) (hky : k ⊆ H.M y)
    (he : ¬H.Ledge y k) : (H.M y).card = 3 ∧ H.M y ⊆ H.M x := by
  obtain ⟨a,b,ne,rfl⟩ := Finset.card_eq_two.mp hc
  obtain ⟨c,hy,n₁,n₂,hx⟩ := H.missing_edge_contact h3 (hky (by simp)) (hky (by simp)) ne
    (fun h => he h.ledge) ((dist_comm ..).trans hd) (hkx (by simp))
  have cc : ({c,a,b} : Palette).card = 3 := by simp [n₁,n₂,ne]
  have eq := Finset.eq_of_subset_of_card_le (Finset.insert_subset hy hky)
    (h3.trans cc.ge)
  rw [← eq]
  exact ⟨cc,Finset.insert_subset hx hkx⟩

theorem Letter.eq_of_pair (hq : H.Letter x q) (hc : k.card = 2) (hk : k ⊆ q) : q = k := by
  have two : 2 ≤ q.card := hc.ge.trans (Finset.card_le_card hk)
  exact (Finset.eq_of_subset_of_card_le hk
    (by rw [hc, (show H.Blocker x q from ⟨hq,two⟩).card])).symm

namespace Split
variable (s : H.Split x k p) {t : ℝ}
include s

theorem arcs (he : H.Ledge (x + ray t) k) :
    ∃ᶠ u in 𝓝 t, H.Reading x u k := by
  obtain ⟨a,b,he,rfl⟩ := he
  apply ((s.blocker.opposite (le_of_eq s.eqK)).arcs he).mono
  rintro u ⟨q,hq,ha,hb⟩
  rwa [← hq.letter.eq_of_pair s.cardK (pal_pair_sub ha hb)]

theorem arcs_small (h3 : (H.M (x + ray t)).card ≤ 3)
    (hky : k ⊆ H.M (x + ray t)) :
    ∃ᶠ u in 𝓝 t, H.Reading x u k := by
  by_cases he : H.Ledge (x + ray t) k
  · exact s.arcs he
  obtain ⟨-,ss⟩ := missing_edge_small h3 (dist_add_ray x t) s.cardK s.subK hky he
  have tend : Tendsto (fun u => x + ray u) (𝓝 t) (𝓝 (x + ray t)) :=
    (continuous_const.add continuous_ray).continuousAt
  apply ((H.frequently_regular x t).and_eventually
    (tend.eventually (H.eventually_M_subset _))).mono
  rintro u ⟨hr,hu⟩
  rcases s.letter_cases hr.letter with ⟨a,ha,h⟩|h|h
  · exact (ha (ss (hu (by rw [h]; simp)))).elim
  · rw [← h]; exact hr.reading
  · have hy : H.M x ⊆ H.M (x + ray t) := by
      rw [← s.union, ← h]
      exact Finset.union_subset hky hu
    have le := (Finset.card_le_card hy).trans h3
    rw [s.four] at le; contradiction

theorem crown_of_ledge (hd : dist x y = 1) (he : H.Ledge y k) : H.Crown x := by
  obtain ⟨_,rfl⟩ := exists_add_ray_eq hd
  obtain ⟨_,hr⟩ := (s.arcs he).exists
  exact s.crown_iff.mpr (hr.blocker s.cardK.ge)

variable [H.ResidualPaletteSeparation]

theorem no_joint (hx : ¬H.Crown x) (hd : dist x y = 1)
    (h4 : (H.M y).card ≤ 4) : ¬H.Live y k := by
  intro hy
  rcases lt_or_eq_of_le h4 with lt|eq
  · obtain ⟨_,rfl⟩ := exists_add_ray_eq hd
    obtain ⟨_,hr⟩ := (s.arcs_small (by omega) hy.subset).exists
    exact hx (s.crown_iff.mpr (hr.blocker s.cardK.ge))
  · obtain ⟨_,s'⟩ := hy.split s.cardK eq (fun he => hx (s.crown_of_ledge hd he))
    exact ResidualPaletteSeparation.residual_off_blockers H hd s.four eq hx (s'.live_iff.mp hy) s.blocker s'.blocker
      (s.eqK.trans s'.eqK.symm)

end Split

theorem no_joint_three [H.ResidualPaletteSeparation] (hd : dist x y = 1)
    (hx4 : (H.M x).card ≤ 4) (hy4 : (H.M y).card ≤ 4) (hc : q.card = 3)
    (hx : H.Live x q) (hy : H.Live y q) : False := by
  have lt := Finset.card_lt_card ⟨hx.subset,hy.2 x ((dist_comm ..).trans hd)⟩
  obtain ⟨_,_,s⟩ := exists_split (show (H.M x).card = 4 by omega)
  have sub := s.subset_live_three hx hc
  exact s.no_joint (s.live_iff.mp (hx.mono sub)) hd hy4 (hy.mono sub)

end OAI.Geometry.PlaneColoring.Cover
