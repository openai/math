module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Order

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII

open BSDSpec.P8.VII Polynomial Classical

section

variable {K L : Type} [CommRing K] [CommRing L]

/-- Flip a multiset of points. -/
def opp (D : Multiset (Cpt K)) := D.map Cpt.flip

/-- The monic x-polynomial, projecting an effective divisor to the affine line. -/
def fiberPoly (D : Multiset (Cpt K)) : K[X] :=
  (D.map fun p => X - C p.x).prod

variable (p : Cpt K) (D E : Multiset (Cpt K))

@[simp] theorem opp_zero : opp (K := K) 0 = 0 := rfl
@[simp] theorem opp_add : opp (D + E) = opp D + opp E := by simp [opp]

@[simp] theorem opp_singleton : opp {p} = {p.flip} := rfl

@[simp] theorem opp_opp : opp (opp D) = D := by simp [opp]

@[simp] theorem opp_card : (opp D).card = D.card := by simp [opp]

@[simp] theorem count_opp : (opp D).count p = D.count p.flip := by
  simpa [opp] using Multiset.count_map_eq_count' Cpt.flip D
    (Function.Involutive.injective Cpt.flip_flip) p.flip

@[simp] theorem mem_opp : p ∈ opp D ↔ p.flip ∈ D := by
  rw [← Multiset.count_pos, count_opp, Multiset.count_pos]

@[simp] theorem opp_x : (opp D).map Cpt.x = D.map Cpt.x := by simp [opp]

@[simp] theorem opp_le : opp D ≤ opp E ↔ D ≤ E :=
  Multiset.map_le_map_iff (Function.Involutive.injective Cpt.flip_flip)

@[simp] theorem fiberPoly_zero : fiberPoly (K := K) 0 = 1 := rfl

@[simp] theorem fiberPoly_singleton : fiberPoly {p} = X - C p.x := by simp [fiberPoly]

@[simp] theorem fiberPoly_add : fiberPoly (D + E) = fiberPoly D * fiberPoly E := by
  simp [fiberPoly]

theorem fiberPoly_map (i : K →+* L) :
    (fiberPoly D).map i = fiberPoly (D.map (Cpt.map i)) := by
  change mapRingHom i _ = _
  unfold fiberPoly
  rw [map_multiset_prod]
  simp

theorem fiberPoly_prod :
    fiberPoly D = ((D.map Cpt.x).map fun x => X - C x).prod := by simp [fiberPoly]

theorem fiberPoly_monic : (fiberPoly D).Monic := by
  rw [fiberPoly_prod]; exact monic_multisetProd_X_sub_C _

@[simp] theorem fiberPoly_ne [Nontrivial K] : fiberPoly D ≠ 0 := (fiberPoly_monic D).ne_zero

end

@[elab_as_elim]
theorem div_induction {α : Type} {P : Multiset α → Prop} (D : Multiset α)
    (zero : P 0) (add : ∀ p D, P D → P ({p} + D)) : P D :=
  Multiset.induction_on D zero fun p D h => Multiset.singleton_add p D ▸ add p D h

attribute [-simp] Multiset.singleton_add

variable {K L : Type} [Field K] [Field L]

section

variable (D : Multiset (Cpt K))

@[simp] theorem fiberPoly_roots : (fiberPoly D).roots = D.map Cpt.x := by
  rw [fiberPoly_prod]; exact roots_multiset_prod_X_sub_C _

@[simp] theorem fiberPoly_natDegree : (fiberPoly D).natDegree = D.card := by
  induction D using div_induction with
  | zero => simp
  | add p D ih => simp [natDegree_mul, X_sub_C_ne_zero, ih]

@[simp] theorem fiberPoly_degree : (fiberPoly D).degree = D.card := by
  rw [degree_eq_natDegree (fiberPoly_ne D), fiberPoly_natDegree]

variable [IsAlgClosed K] {D} {u : K[X]}

theorem fiberPoly_eq (hx : D.map Cpt.x = u.roots) :
    u = C u.leadingCoeff * fiberPoly D := by
  rw [fiberPoly_prod, hx]; exact (IsAlgClosed.splits u).eq_prod_roots

theorem fiberPoly_eq_monic (hx : D.map Cpt.x = u.roots) (hm : u.Monic) :
    u = fiberPoly D := by
  rw [fiberPoly_prod, hx]; exact (IsAlgClosed.splits u).eq_prod_roots_of_monic hm

theorem fiberPoly_dvd (hu : u ≠ 0) :
    fiberPoly D ∣ u ↔ D.map Cpt.x ≤ u.roots := by
  rw [(IsAlgClosed.splits _).dvd_iff_roots_le_roots (fiberPoly_ne _) hu, fiberPoly_roots]

theorem exists_over_x (R : Multiset K) : ∃ D : Multiset (Cpt K), D.map Cpt.x = R := by
  obtain ⟨p, hp⟩ := (Cpt.x_surjective (K := K)).hasRightInverse
  exact ⟨R.map p, by rw [Multiset.map_map, show Cpt.x ∘ p = id from funext hp, Multiset.map_id]⟩

end

namespace Coord

/-- Effective principal divisor on the affine curve.
Used on nonzero functions. -/
def zeros (g : Coord K) : Multiset (Cpt K) :=
  Classical.epsilon fun D => ∀ p, D.count p = ord p g

variable [Healthy K] [IsAlgClosed K]
variable {g h : Coord K} {p : Cpt K} {u : K[X]} {D : Multiset (Cpt K)} {c : K}

theorem count_zeros (hg : g ≠ 0) : ∀ p, g.zeros.count p = ord p g := by
  obtain ⟨D, hx⟩ := exists_over_x g.norm.roots
  have hs (p : Cpt K) (hne : ord p g ≠ 0) : p ∈ (D + opp D).toFinset := by
    have hp := (ord_pos hg).mp (Nat.pos_of_ne_zero hne)
    have hxp : p.x ∈ D.map Cpt.x := by
      rw [hx, mem_roots (norm_ne hg), IsRoot, ← atPt_emb, emb_norm, map_mul, hp, zero_mul]
    obtain ⟨q, hq, he⟩ := Multiset.mem_map.mp hxp
    rcases Cpt.eq_or_flip he with rfl | rfl <;> simp [hq]
  exact Classical.epsilon_spec (show ∃ D : Multiset (Cpt K), ∀ p, D.count p = ord p g from
    ⟨Finsupp.toMultiset (Finsupp.onFinset _ _ hs), fun p => Finsupp.count_toMultiset _ p⟩)

theorem mem_zeros (hg : g ≠ 0) : p ∈ g.zeros ↔ atPt p g = 0 := by
  rw [← Multiset.count_pos, count_zeros hg, ord_pos hg]

theorem le_zeros (hg : g ≠ 0) :
    D ≤ g.zeros ↔ ∀ p, D.count p ≤ ord p g := by
  simp [Multiset.le_iff_count, count_zeros hg]

theorem zeros_mul (hg : g ≠ 0) (hh : h ≠ 0) :
    (g * h).zeros = g.zeros + h.zeros := by
  apply Multiset.ext.mpr
  intro p
  rw [count_zeros (mul_ne_zero hg hh), Multiset.count_add,
    count_zeros hg, count_zeros hh, ord_mul p hg hh]

theorem zeros_star (hg : g ≠ 0) : (star g).zeros = opp g.zeros := by
  apply Multiset.ext.mpr
  intro p
  rw [count_zeros (by simpa), count_opp, count_zeros hg, ord_star p hg]

theorem zeros_const (hc : c ≠ 0) : (emb (C c)).zeros = 0 := by
  apply Multiset.eq_zero_of_forall_notMem
  intro p
  rw [mem_zeros (by simp [hc])]
  simpa

@[simp] theorem zeros_one : (1 : Coord K).zeros = 0 := by
  simpa using zeros_const (K := K) one_ne_zero

theorem zeros_vert (p : Cpt K) : (vert p.x).zeros = {p} + {p.flip} := by
  apply Multiset.ext.mpr
  intro q
  by_cases h : q.x = p.x
  · rw [count_zeros (vert_ne _), ← h, ord_vert, Multiset.count_add,
      Multiset.count_singleton, Multiset.count_singleton]
    by_cases hy : p.y = 0
    · have e : p.flip = p := by ext <;> simp [hy]
      have e' : q = p := by simpa [e] using Cpt.eq_or_flip h
      simp [e', e, hy]
    · rcases Cpt.eq_or_flip h with he | he <;>
        simp [he, hy, flip_ne hy, (flip_ne hy).symm]
  · have h₁ : q ≠ p := fun he => h (he ▸ rfl)
    have h₂ : q ≠ p.flip := fun he => h (by rw [he]; rfl)
    rw [Multiset.count_eq_zero.mpr (by simp [mem_zeros (vert_ne _), sub_ne_zero, h])]
    simp [h₁, h₂]

omit [Healthy K] [IsAlgClosed K] in
theorem emb_fiber_ne (D : Multiset (Cpt K)) :
    emb (fiberPoly D) ≠ 0 := by simp

theorem zeros_fiber (D : Multiset (Cpt K)) :
    (emb (fiberPoly D)).zeros = D + opp D := by
  induction D using div_induction with
  | zero => simp
  | add p D ih =>
    rw [fiberPoly_add, fiberPoly_singleton, map_mul, ← vert,
      zeros_mul (vert_ne _) (emb_fiber_ne _), zeros_vert, ih, opp_add, opp_singleton]
    abel

theorem zeros_emb (hu : u ≠ 0) (hx : D.map Cpt.x = u.roots) :
    (emb u).zeros = D + opp D := by
  have h := leadingCoeff_ne_zero.mpr hu
  rw [fiberPoly_eq hx, map_mul, zeros_mul (by simp [hu]) (emb_fiber_ne _),
    zeros_const h, zero_add, zeros_fiber]

theorem zeros_x (hg : g ≠ 0) : g.zeros.map Cpt.x = g.norm.roots := by
  obtain ⟨D, hx⟩ := exists_over_x g.norm.roots
  have e := congrArg (Multiset.map Cpt.x) (zeros_emb (norm_ne hg) hx)
  rw [emb_norm, zeros_mul hg (by simpa), zeros_star hg,
    Multiset.map_add, Multiset.map_add, opp_x, opp_x, hx] at e
  apply Multiset.ext.mpr
  intro a
  have := congrArg (Multiset.count a) e
  rw [Multiset.count_add, Multiset.count_add] at this
  omega

theorem card_zeros (hg : g ≠ 0) : g.zeros.card = g.pole := by
  rw [← norm_natDegree hg, ← IsAlgClosed.card_roots_eq_natDegree,
    ← zeros_x hg, Multiset.card_map]

omit [Healthy K] [IsAlgClosed K] in
theorem base_ne (i : K →+* L) (hg : g ≠ 0) : base i g ≠ 0 :=
  mt (map_eq_zero_iff _ (base_injective i.injective)).mp hg

theorem zeros_base [Healthy L] [IsAlgClosed L] (i : K →+* L) (hg : g ≠ 0) :
    (base i g).zeros = g.zeros.map (Cpt.map i) := by
  symm
  apply Multiset.eq_of_le_of_card_le
  · rw [le_zeros (base_ne i hg)]
    intro q
    by_cases h : q ∈ g.zeros.map (Cpt.map i)
    · obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp h
      rw [Multiset.count_map_eq_count' _ _ (Cpt.map_injective i.injective),
        ord_base i p hg, count_zeros hg]
    · rw [Multiset.count_eq_zero.mpr h]
      exact Nat.zero_le _
  · rw [card_zeros (base_ne i hg), Multiset.card_map, card_zeros hg, pole_base i.injective]

theorem zeros_cut (v : K[X]) :
    (cut v).zeros = packet (quintic K - v ^ 2) v := by
  apply eq_packet
  · rw [zeros_x (cut_ne v), cut_norm, roots_neg]
  · intro p hp
    rw [mem_zeros (cut_ne v), atPt_cut, sub_eq_zero] at hp
    exact hp.symm

theorem packet_le {v : K[X]} (h : u ∣ quintic K - v ^ 2) :
    packet u v ≤ (cut v).zeros := by
  obtain ⟨w, he⟩ := h
  rw [zeros_cut, he, packet_mul (by rw [← he]; exact quintic_sub_ne v)]
  exact le_self_add

/-! ### Zero containment means divisibility -/

theorem vert_dvd_of_le (hg : g ≠ 0) (h : {p} + {p.flip} ≤ g.zeros) :
    vert p.x ∣ g := by
  rw [← zeros_vert, le_zeros hg] at h
  simp_rw [count_zeros (vert_ne _)] at h
  exact vert_divides hg p (h _) (h _)

theorem fiber_dvd (hg : g ≠ 0) (h : D + opp D ≤ g.zeros) :
    emb (fiberPoly D) ∣ g := by
  induction D using div_induction generalizing g with
  | zero => simp
  | add p D ih =>
    rw [opp_add, opp_singleton, add_add_add_comm] at h
    obtain ⟨f, rfl⟩ := vert_dvd_of_le hg (LE.le.trans le_self_add h)
    have hf := (mul_ne_zero_iff.mp hg).2
    rw [zeros_mul (vert_ne _) hf, zeros_vert] at h
    rw [fiberPoly_add, map_mul, fiberPoly_singleton, ← vert]
    exact mul_dvd_mul_left _ (ih hf (le_of_add_le_add_left h))

theorem dvd_of_le (hg : g ≠ 0) (hh : h ≠ 0) (he : g.zeros ≤ h.zeros) :
    g ∣ h := by
  have hs : star g ≠ 0 := by simpa
  rw [← mul_dvd_mul_iff_right hs, ← emb_norm, fiberPoly_eq (zeros_x hg), map_mul]
  have unit : IsUnit (emb (C g.norm.leadingCoeff)) :=
    ((leadingCoeff_ne_zero.mpr (norm_ne hg)).isUnit.map C).map emb
  rw [← one_mul (h * star g)]
  refine mul_dvd_mul unit.dvd (fiber_dvd (mul_ne_zero hh hs) ?_)
  rw [zeros_mul hh hs, zeros_star hg]
  exact add_le_add_left he _

theorem of_zeros_eq (hg : g ≠ 0) (hh : h ≠ 0) (he : g.zeros = h.zeros) :
    ∃ c : K, c ≠ 0 ∧ h = g * emb (C c) := by
  obtain ⟨f, rfl⟩ := dvd_of_le hg hh he.le
  have hf := (mul_ne_zero_iff.mp hh).2
  have he' : f.zeros = 0 := by
    rw [zeros_mul hg hf] at he
    exact add_left_cancel (he.symm.trans (add_zero _).symm)
  obtain ⟨c, rfl⟩ := of_pole_zero (g := f) (by rw [← card_zeros hf, he']; rfl)
  exact ⟨c, by simpa using hf, rfl⟩

end Coord
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII
