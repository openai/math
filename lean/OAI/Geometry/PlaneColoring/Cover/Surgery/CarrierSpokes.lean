module

public import OAI.Geometry.PlaneColoring.Post.Star.CarrierStar
public import OAI.Geometry.PlaneColoring.Cover.SurgeryGeometry

/-!
# Wheel stars and seeds

A knot-order cycle of n vertices gives 2n spokes at a center. Even
indices of the spoke cycle are jumps, odd indices arcs, with both
kinds labeling by index modulo n. We construct this indexing from
the geometric post data, and recover a seed from a period-5 wheel.
-/

@[expose] public section
noncomputable section
open Set
namespace OAI.Geometry.PlaneColoring.Cover.Surgery

variable {H : Cover} {P : Post} (G : H.Surgery P) (W : Wheel H) {i j : ℤ}

def spoke (i : ℤ) := if Even i then G.jump W i else G.arc W i

lemma even_spoke (hi : Even i) : G.spoke W i = G.jump W i := ite_eq_left hi

lemma odd_spoke (hi : Odd i) : G.spoke W i = G.arc W i :=
  ite_eq_right (Int.not_even_iff_odd.mpr hi)

lemma color_spoke (i : ℤ) : P.color (G.spoke W i) = W.label i := by
  unfold spoke
  split <;> [exact G.jump_color ..; exact G.arc_color ..]

lemma spoke_eq : G.spoke W i = G.spoke W j ↔ i ≡ j [ZMOD 2*W.n] := by
  have hm : i ≡ j [ZMOD 2] ↔ (Even i ↔ Even j) := by
    simp only [Int.ModEq, Int.even_iff]; omega
  rw [← Int.modEq_and_modEq_iff_modEq_mul, hm]
  · unfold spoke
    split_ifs with hi hj hj
    · simp only [G.jump_eq,hi,hj,iff_self,true_and]
    · simp [G.jump_ne_arc W i j,hi,hj]
    · simp [(G.jump_ne_arc W j i).symm,hi,hj]
    · simp only [G.arc_eq,hi,hj,iff_self,true_and]
  · simpa using W.n_odd.coprime_two_left

lemma congr_add (i : ℤ) : i+W.n ≡ i [ZMOD W.n] := by simp [Int.ModEq]

lemma odd_int : Odd (W.n : ℤ) := by exact_mod_cast W.n_odd

lemma exists_even (i : ℤ) : ∃ j, Even j ∧ j ≡ i [ZMOD W.n] := by
  by_cases hi : Even i
  · exact ⟨i,hi,.refl _⟩
  · exact ⟨_,(Int.not_even_iff_odd.mp hi).add_odd (odd_int W),congr_add W i⟩

lemma exists_odd (i : ℤ) : ∃ j, Odd j ∧ j ≡ i [ZMOD W.n] := by
  by_cases hi : Even i
  · exact ⟨_,hi.add_odd (odd_int W),congr_add W i⟩
  · exact ⟨i,(Int.not_even_iff_odd.mp hi),.refl _⟩

def star : P.Star (G.boss W) where
  n := W.n
  odd := W.n_odd
  period := W.period
  period_cases := W.period_cases
  period_dvd := W.period_dvd
  spoke := G.spoke W
  edge i := by
    rw [G.edge_boss]
    unfold spoke
    split
    · left; exact mem_range_self _
    · right; exact mem_range_self _
  full h := by
    rcases (G.edge_boss _).mp h with ⟨i,rfl⟩|⟨i,rfl⟩
    · obtain ⟨j,hj,hji⟩ := exists_even W i
      exact ⟨j,(G.even_spoke W hj).trans ((G.jump_eq _).mpr hji)⟩
    · obtain ⟨j,hj,hji⟩ := exists_odd W i
      exact ⟨j,(G.odd_spoke W hj).trans ((G.arc_eq _).mpr hji)⟩
  spoke_eq := G.spoke_eq W
  color_eq {_ _} := by rw [G.color_spoke,G.color_spoke,W.label_eq]
  opposite i := by
    by_cases hi : Even i
    · rw [G.even_spoke W hi, G.odd_spoke W (hi.add_odd (odd_int W)),
        (G.arc_eq W).mpr (congr_add W i)]
      exact G.opposite W i
    · have hi := Int.not_even_iff_odd.mp hi
      rw [G.odd_spoke W hi, G.even_spoke W (hi.add_odd (odd_int W)),
        (G.jump_eq W).mpr (congr_add W i), P.nu_symm]
      exact G.opposite W i

lemma periods {c} (s : P.Star c) : (P.color '' {t | P.Edge c t}).ncard = s.period := by
  let f (i : Fin s.period) := P.color (s.spoke i.val)
  have e : P.color '' {t | P.Edge c t} = range f := by
    apply Subset.antisymm
    · rintro _ ⟨t, he, rfl⟩
      obtain ⟨i,rfl⟩ := s.full he
      have hp : 0 < (s.period : ℤ) := by have := s.period_ge; omega
      let j := i % (s.period : ℤ)
      have hj : j < s.period := Int.emod_lt_of_pos i hp
      have hj0 : 0 ≤ j := Int.emod_nonneg _ hp.ne'
      refine ⟨⟨j.toNat, by omega⟩, s.color_eq.mpr ?_⟩
      change (j.toNat : ℤ) ≡ i [ZMOD s.period]
      rw [Int.toNat_of_nonneg hj0]
      exact Int.mod_modEq ..
    · rintro _ ⟨i,rfl⟩
      exact ⟨_,s.edge i.val,rfl⟩
  have hi : Function.Injective f := by
    intro a b h
    have e := s.color_eq.mp h
    have small (i : Fin s.period) : (i.val : ℤ) % s.period = i.val :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [Int.ModEq,small,small] at e
    ext
    exact_mod_cast e
  rw [e,ncard_range_of_injective hi]
  exact Nat.card_fin _

theorem seed (hp : W.period = 5) : P.Seed (G.boss W) := by
  have count : (P.color '' {t | P.Edge (G.boss W) t}).ncard = 5 :=
    (periods (G.star W)).trans hp
  refine ⟨G.boss_center W, fun s => (periods s).symm.trans count, ?_⟩
  intro d hd
  have e : P.color '' {t | P.Edge (G.boss W) t} = {P.color (G.boss W)}ᶜ := by
    refine eq_of_subset_of_ncard_le ?_ ?_
    · rintro _ ⟨t,he,rfl⟩
      exact (P.spoke_color (G.boss_center W) he).symm
    · rw [count,ncard_compl,ncard_singleton]
      simp [Color]
  obtain ⟨t,he,rfl⟩ := e.symm.subset hd
  obtain ⟨i,rfl⟩ := (G.star W).full he
  have h : P.color ((G.star W).spoke i) = W.label i := G.color_spoke W i
  rw [h,G.boss_color]
  exact G.test W i

end OAI.Geometry.PlaneColoring.Cover.Surgery
