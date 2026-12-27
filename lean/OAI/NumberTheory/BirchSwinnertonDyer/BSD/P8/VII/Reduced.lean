module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Zeros

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII

open BSDSpec.P8.VII Polynomial Coord Classical

variable {K L : Type} [Field K] [Field L]
variable {D E : Multiset (Cpt K)} {p : Cpt K}

-- Keep singletons as singletons.
attribute [-simp] Multiset.singleton_add

/-- Semi-reduced: no vertical pair in the multiset. -/
def Thin (D : Multiset (Cpt K)) : Prop :=
  ∀ p : Cpt K, ¬ {p} + {p.flip} ≤ D

namespace Thin

theorem mono (h : Thin D) (hle : E ≤ D) : Thin E :=
  fun p hp => h p (hp.trans hle)

theorem flip (h : Thin D) : Thin (opp D) := by
  intro p hp
  apply h p
  simpa [add_comm] using (opp_le ..).mpr hp

theorem not_mem (h : Thin ({p} + D)) : p.flip ∉ D := fun hp =>
  h p (add_le_add_right (Multiset.singleton_le.mpr hp) _)

theorem of_card (hD : D.card ≤ 1) : Thin D := by
  intro p hp
  have := (Multiset.card_le_card hp).trans hD
  simp at this

theorem zero : Thin (K := K) 0 := of_card (by simp)

theorem single (p : Cpt K) : Thin {p} := of_card (by simp)

theorem pair {q : Cpt K} (hne : q ≠ p.flip) : Thin ({p} + {q}) := by
  intro r hr
  have e := Multiset.eq_of_le_of_card_le hr (by simp)
  have hp : p ∈ ({r} : Multiset _) + {r.flip} := by rw [e]; simp
  simp at hp
  apply hne
  rcases hp with rfl | rfl
  · simpa using add_left_cancel e.symm
  · rw [add_comm] at e
    simpa using add_left_cancel e.symm

theorem count_flip (h : Thin D) (hp : p ∈ D) :
    D.count p.flip = if p.flip = p then 1 else 0 := by
  obtain ⟨S, rfl⟩ := exists_add_of_le (Multiset.singleton_le.mpr hp)
  rw [Multiset.count_add, Multiset.count_eq_zero.mpr h.not_mem,
    Multiset.count_singleton, add_zero]

theorem inside (h : Thin D) (he : D ≤ E + opp E) :
    D + opp D ≤ E + opp E := by
  simp only [Multiset.le_iff_count, Multiset.count_add, count_opp] at *
  intro q
  have h₁ := he q
  have h₂ := he q.flip
  rw [Cpt.flip_flip] at h₂
  by_cases hq : q ∈ D
  · have := h.count_flip hq
    split at this
    · rename_i hf
      simp only [hf] at h₁ this ⊢
      omega
    · omega
  · have := Multiset.count_eq_zero.mpr hq
    omega

theorem map (h : Thin D) (i : K →+* L) : Thin (D.map (Cpt.map i)) := by
  intro q hq
  obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp
    (Multiset.singleton_le.mp (le_self_add.trans hq))
  apply h p
  rw [← Multiset.map_le_map_iff (Cpt.map_injective i.injective)]
  simpa

end Thin

/-- Reduced representative. -/
structure Canonical (D : Multiset (Cpt K)) : Prop where
  thin : Thin D
  size : D.card ≤ 2

namespace Canonical

theorem flip (h : Canonical D) : Canonical (opp D) :=
  ⟨h.thin.flip, by simpa using h.size⟩

theorem map (h : Canonical D) (i : K →+* L) : Canonical (D.map (Cpt.map i)) :=
  ⟨h.thin.map i, by simpa using h.size⟩

theorem zero : Canonical (K := K) 0 := ⟨.zero, by simp⟩

theorem single (p : Cpt K) : Canonical {p} := ⟨.single p, by simp⟩

theorem pair {q : Cpt K} (hne : q ≠ p.flip) :
    Canonical ({p} + {q}) := ⟨.pair hne, by simp⟩

end Canonical

variable [Healthy K] [IsAlgClosed K]
variable {u v w : K[X]}

theorem Thin.fiber_divides (h : Thin D) (hu : u ≠ 0) (hle : D ≤ (emb u).zeros) :
    fiberPoly D ∣ u := by
  obtain ⟨E, hx⟩ := exists_over_x u.roots
  rw [zeros_emb hu hx] at hle
  have e := h.inside hle
  rw [← zeros_emb hu hx] at e
  exact (emb_dvd.mp (fiber_dvd (by simpa) e)).1

theorem Canonical.of_pair_zero (h : Canonical D) (h' : Canonical E)
    {g : Coord K} (hg : g ≠ 0) (he : D + opp E = g.zeros) : D = E := by
  -- Any principal multiset of size ≤ 4 comes from a scalar polynomial.
  have hd : g.pole < 5 := by
    rw [← card_zeros hg, ← he, Multiset.card_add, opp_card]
    exact Nat.lt_succ_of_le (Nat.add_le_add h.size h'.size)
  have hu : g.re ≠ 0 := fun h0 => hg (by rw [← of_pole_lt hd, h0, map_zero])
  obtain ⟨S, hx⟩ := exists_over_x g.re.roots
  rw [← of_pole_lt hd, zeros_emb hu hx] at he
  have h₁ := h.thin.inside (E := S) (by rw [← he]; exact le_self_add)
  have h₂ := h'.thin.flip.inside (E := S) (by rw [← he]; exact le_add_self)
  rw [← he, add_le_add_iff_left, opp_le] at h₁
  rw [← he, add_comm, opp_opp, add_le_add_iff_right] at h₂
  exact le_antisymm h₁ h₂

theorem thin_cut (v : K[X]) : Thin (cut v).zeros := by
  intro p hp
  have := vert_dvd_of_le (cut_ne v) hp
  simp [Coord.vert_dvd] at this

theorem thin_packet (h : u ∣ quintic K - v ^ 2) : Thin (packet u v) :=
  (thin_cut v).mono (packet_le h)

/-- A low-degree interpolating polynomial, respecting multiplicities. -/
structure Interp (D : Multiset (Cpt K)) (v : K[X]) : Prop where
  le : D ≤ (cut v).zeros
  deg : v.degree < D.card

namespace Interp

theorem ord_le (h : Interp D v) (p : Cpt K) : D.count p ≤ ord p (cut v) :=
  (le_zeros (cut_ne _)).mp h.le p

theorem thin (h : Interp D v) : Thin D := (thin_cut v).mono h.le

theorem unique (h : Interp D v) (h' : Interp D w) : v = w := by
  by_contra hne
  have hn := sub_ne_zero.mpr hne
  have he : emb (v - w) = cut w - cut v := by simp [cut]
  have ne : cut w - cut v ≠ 0 := by rwa [← he, Ne, emb_eq_zero]
  have hz : D ≤ (emb (v - w)).zeros := by
    rw [he, le_zeros ne]
    intro p
    exact ord_sub (cut_ne _) (cut_ne _) ne (h'.ord_le p) (h.ord_le p)
  have hd := degree_le_of_dvd (h.thin.fiber_divides hn hz) hn
  rw [fiberPoly_degree] at hd
  exact not_le.mpr ((degree_sub_le ..).trans_lt (max_lt h.deg h'.deg)) hd

theorem dvd (h : Interp D v) : fiberPoly D ∣ quintic K - v ^ 2 := by
  rw [fiberPoly_dvd (quintic_sub_ne v), ← packet_x (v := v) dvd_rfl, ← zeros_cut]
  exact Multiset.map_le_map h.le

theorem as_packet (h : Interp D v) : D = packet (fiberPoly D) v := by
  apply eq_packet (fiberPoly_roots D).symm
  intro p hp
  have hp' := Multiset.mem_of_le h.le hp
  rw [mem_zeros (cut_ne _), atPt_cut, sub_eq_zero] at hp'
  exact hp'.symm

theorem extend (h : Interp D v) (hp : p.flip ∉ D) :
    ∃ w, Interp ({p} + D) w := by
  let g := emb (fiberPoly D)
  have hg : g ≠ 0 := emb_fiber_ne D
  have o (q : Cpt K) : ord q g = D.count q + D.count q.flip := by
    rw [← count_zeros hg]
    unfold g
    rw [zeros_fiber, Multiset.count_add, count_opp]
  obtain ⟨a, ha⟩ := has_of_le (cut_ne v) (h.ord_le p)
  let b := a / initial p g
  let w := v + C b * fiberPoly D
  have he : cut w = cut v - emb (C b) * g := by simp [cut, w, g, sub_add_eq_sub_sub]
  have hv (q : Cpt K) : Has q (emb (C b)) 0 b := by
    simpa using has_eval q (emb (C b))
  have at_p : Has p (cut w) (D.count p) 0 := by
    have e := (hv p).mul (has_ord p hg)
    rw [zero_add, o, Multiset.count_eq_zero.mpr hp, add_zero,
      show b * initial p g = a from div_mul_cancel₀ a (initial_ne p hg)] at e
    rw [he]
    simpa using ha.sub e
  refine ⟨w, ?_, ?_⟩
  · rw [le_zeros (cut_ne _)]
    intro q
    rw [Multiset.count_add, Multiset.count_singleton]
    split
    · rename_i e
      obtain ⟨_, h'⟩ := at_p.raise
      rw [e, add_comm]
      exact h'.le (cut_ne _)
    · obtain ⟨_, h₁⟩ := has_of_le (cut_ne v) (h.ord_le q)
      obtain ⟨_, h₂⟩ := has_of_le hg (show D.count q ≤ ord q g by rw [o]; exact le_self_add)
      have e := (hv q).mul h₂
      rw [zero_add] at e
      have e' := h₁.sub e
      rw [← he] at e'
      rw [zero_add]
      exact e'.le (cut_ne _)
  · refine (degree_add_le ..).trans_lt (lt_of_le_of_lt (max_le h.deg.le ?_) ?_)
    · refine (degree_mul_le ..).trans ?_
      rw [fiberPoly_degree]
      exact add_le_of_nonpos_left degree_C_le
    · norm_cast
      simp

end Interp

theorem Thin.exists_interp (h : Thin D) : ∃ v, Interp D v := by
  induction D using div_induction with
  | zero => exact ⟨0, by simp, by simp⟩
  | add p D ih =>
    obtain ⟨_, hv⟩ := ih (h.mono le_add_self)
    exact hv.extend h.not_mem

/-- Intersect the interpolating parabola through a triple with the curve:
the residual pair. -/
theorem Thin.residual (h : Thin D) (hd : D.card = 3) :
    ∃ (v : K[X]) (E : Multiset (Cpt K)), E.card = 2 ∧ (cut v).zeros = D + E := by
  obtain ⟨v, hv⟩ := h.exists_interp
  have dv : v.natDegree < 3 := by
    by_cases h : v = 0
    · simp [h]
    rw [← hd, natDegree_lt_iff_degree_lt h]
    exact hv.deg
  obtain ⟨E, hE⟩ := exists_add_of_le hv.le
  refine ⟨v, E, ?_, hE⟩
  have e := card_zeros (cut_ne v)
  rw [hE, Multiset.card_add, cut_pole] at e
  omega

/-! ### Mumford coordinates -/

theorem Canonical.as_mum (h : Canonical D) :
    ∃ d : Mum K, D = packet d.u d.v := by
  obtain ⟨v, hv⟩ := h.thin.exists_interp
  refine ⟨⟨_, v, fiberPoly_monic D, ?_, ?_, hv.dvd⟩, hv.as_packet⟩
  · rw [fiberPoly_natDegree]; exact h.size
  · rw [fiberPoly_degree]; exact hv.deg

theorem packet_canonical (d : Mum K) : Canonical (packet d.u d.v) :=
  ⟨thin_packet d.dvd, by rw [packet_card]; exact d.udeg⟩

omit [Healthy K] in
theorem packet_fiber (d : Mum K) :
    fiberPoly (packet d.u d.v) = d.u :=
  (fiberPoly_eq_monic (packet_x d.dvd) d.monic).symm

theorem packet_interp (d : Mum K) : Interp (packet d.u d.v) d.v :=
  ⟨packet_le d.dvd, by rw [← fiberPoly_degree, packet_fiber]; exact d.vdeg⟩

theorem packet_inj {d d' : Mum K} (h : packet d.u d.v = packet d'.u d'.v) : d = d' := by
  apply Mum.ext
  · rw [← packet_fiber d, ← packet_fiber d', h]
  · exact (packet_interp d).unique (h.symm ▸ packet_interp d')

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII
