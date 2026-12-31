module

public import OAI.Geometry.PlaneColoring.Cover.Ribbon.Skip
public import OAI.Geometry.PlaneColoring.Cover.Ribbon.Schema

/-!
# Color labels for the Ribbon tests

We normalize by choosing names at one edge of the chain.
-/

@[expose] public section

namespace OAI.Geometry.PlaneColoring.Cover.Ribbon.Grid

structure Labels where
  color : C → Color
  onto : ∀ a, ∃ c, c < 6 ∧ color c = a

namespace Labels

variable {H : Cover}

def Normal (f : Labels) (x y : H.Knot) : Prop :=
  f.color 0 ∈ x.P ∧ f.color 1 ∈ x.P ∧ f.color 2 ∈ x.R ∧ f.color 3 ∈ x.R ∧
    f.color 0 ∈ y.P ∧ f.color 2 ∈ y.P ∧ f.color 5 ∈ y.J ∧ f.color 5 ∈ x.J

private theorem extend_pair {p : Palette} {a} (hp : p.card = 2) (ha : a ∈ p) :
    ∃ b, p = {a,b} := by
  obtain ⟨b,c,-,rfl⟩ := Finset.card_eq_two.mp hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl|rfl
  · exact ⟨_,rfl⟩
  · exact ⟨_,Finset.pair_comm _ _⟩

theorem normalize [H.Knots] {x y : H.Knot} (n : H.NTie x.x y.x) :
    ∃ f : Labels, f.Normal x y := by
  obtain ⟨a,ha⟩ := nonempty_of_one n.n_meet
  obtain ⟨c,hc⟩ := nonempty_of_one n.symm.corner
  obtain ⟨e,he⟩ : (x.J ∩ y.J).Nonempty := by
    rw [Knot.J,Knot.J,outside,outside,← Finset.compl_union, ← Finset.card_pos,
      Finset.card_compl, Finset.card_union, x.crown.card_four, y.crown.card_four]
    have := n.three_le
    have : Fintype.card Color = 6 := by decide
    omega
  obtain ⟨ax,ay⟩ := Finset.mem_inter.mp ha
  obtain ⟨cy,cx⟩ := Finset.mem_inter.mp hc
  obtain ⟨ex,ey⟩ := Finset.mem_inter.mp he
  obtain ⟨b,hb⟩ := extend_pair x.crown.narrow_card ax
  obtain ⟨d,hd⟩ := extend_pair x.crown.wide_card cx
  obtain ⟨f,hf⟩ := extend_pair x.crown.outside_card ex
  let g : C → Color := fun i =>
    if i = 0 then a else if i = 1 then b else if i = 2 then c else
      if i = 3 then d else if i = 4 then f else e
  have onto : ∀ z, ∃ i, i < 6 ∧ g i = z := by
    intro z
    have h : z ∈ H.narrow x.x ∪ H.wide x.x ∪ H.outside x.x := by
      rw [x.crown.narrow_union, outside]
      simp
    simp only [hb, hd, hf, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with ((rfl|rfl) | (rfl|rfl)) | (rfl|rfl)
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨1,by decide,rfl⟩
    · exact ⟨2,by decide,rfl⟩
    · exact ⟨3,by decide,rfl⟩
    · exact ⟨5,by decide,rfl⟩
    · exact ⟨4,by decide,rfl⟩
  have bx : b ∈ H.narrow x.x := by simp [hb]
  have dx : d ∈ H.wide x.x := by simp [hd]
  exact ⟨⟨g,onto⟩, ax,bx,cx,dx,ay,cy,ey,ex⟩

variable (f : Labels) {p q : Palette} {c d e : C}

theorem inj (hc : c < 6) (hd : d < 6) (h : f.color c = f.color d) : c = d := by
  let S : Finset C := {0,1,2,3,4,5}
  have mem (i : C) (hi : i < 6) : i ∈ S := by simp [S]; bv_omega
  have eq : S.image f.color = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro a
    obtain ⟨i,hi,rfl⟩ := f.onto a
    exact Finset.mem_image_of_mem _ (mem i hi)
  have card : (S.image f.color).card = S.card := by rw [eq]; unfold S; decide
  exact Finset.card_image_iff.mp card (mem c hc) (mem d hd) h

theorem lower (hp : p.card = 2) :
    ∃ d, d < 6 ∧ d ≠ c ∧ f.color d ∈ p := by
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp (show 1 < p.card by omega)
  obtain ⟨d,hd,rfl⟩ := f.onto a
  obtain ⟨e,he,rfl⟩ := f.onto b
  by_cases h : d = c
  · subst d
    exact ⟨e,he, fun h => ne (by rw [h]),hb⟩
  · exact ⟨d,hd,h,ha⟩

theorem upper (hp : p.card = 2) (hc : c < d) (hd : d < e) (he : e < 6) :
    ¬(f.color c ∈ p ∧ f.color d ∈ p ∧ f.color e ∈ p) := by
  have ne {x y} (h : x < y) (hy : y < 6) : f.color x ≠ f.color y := by
    intro heq
    have := f.inj (by bv_omega) hy heq
    bv_omega
  have ne₁ := ne hc (by bv_omega)
  have ne₂ := ne hd he
  have ne₃ := ne (show c < e by bv_omega) he
  obtain ⟨a,b,-,rfl⟩ := Finset.card_eq_two.mp hp
  simp only [Finset.mem_insert, Finset.mem_singleton]
  grind only

theorem meet :
    (p ∩ q).Nonempty ↔ ∃ c, c < 6 ∧ f.color c ∈ p ∧ f.color c ∈ q := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨c,hc,rfl⟩ := f.onto a
    exact ⟨c,hc,Finset.mem_inter.mp ha⟩
  · rintro ⟨c,-,h⟩
    exact ⟨_, Finset.mem_inter.mpr h⟩

end Labels

end OAI.Geometry.PlaneColoring.Cover.Ribbon.Grid
