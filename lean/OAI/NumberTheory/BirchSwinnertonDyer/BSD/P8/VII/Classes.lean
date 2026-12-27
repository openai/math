module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Reduced

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII

open BSDSpec.P8.VII Polynomial Coord Classical

variable (K : Type) [Field K] [IsAlgClosed K] [Healthy K]

attribute [-simp] Multiset.singleton_add

def principal : AddCon (Multiset (Cpt K)) where
  r D E := ∃ g h : Coord K, g ≠ 0 ∧ h ≠ 0 ∧ D + g.zeros = E + h.zeros
  iseqv := by
    constructor
    · exact fun _ => ⟨1, 1, one_ne_zero, one_ne_zero, rfl⟩
    · rintro _ _ ⟨g, h, hg, hh, e⟩
      exact ⟨h, g, hh, hg, e.symm⟩
    · rintro _ _ _ ⟨g, h, hg, hh, e⟩ ⟨g', h', hg', hh', e'⟩
      refine ⟨_, _, mul_ne_zero hg hg', mul_ne_zero hh' hh, ?_⟩
      rw [zeros_mul hg hg', zeros_mul hh' hh, ← add_assoc, e, add_right_comm, e', add_assoc]
  add' := by
    rintro _ _ _ _ ⟨g, h, hg, hh, e⟩ ⟨g', h', hg', hh', e'⟩
    refine ⟨_, _, mul_ne_zero hg hg', mul_ne_zero hh hh', ?_⟩
    rw [zeros_mul hg hg', zeros_mul hh hh', add_add_add_comm, e, e', add_add_add_comm]

/-- The group of divisor classes, on geometric points. -/
def Classes := (principal K).Quotient

namespace Classes

instance : AddCommMonoid (Classes K) := inferInstanceAs (AddCommMonoid (principal K).Quotient)

variable {K} {D E : Multiset (Cpt K)}

def cl : Multiset (Cpt K) →+ Classes K := (principal K).mk'

theorem cl_surjective : Function.Surjective (cl (K := K)) :=
  Quotient.mk_surjective

theorem cl_eq :
    cl D = cl E ↔ ∃ g h : Coord K, g ≠ 0 ∧ h ≠ 0 ∧ D + g.zeros = E + h.zeros :=
  (principal K).eq

theorem cl_zeros {g : Coord K} (hg : g ≠ 0) : cl g.zeros = 0 := by
  rw [← map_zero cl, cl_eq]
  exact ⟨1, g, one_ne_zero, hg, by simp⟩

theorem of_cl_zero (he : cl D = 0) : ∃ g : Coord K, g ≠ 0 ∧ D = g.zeros := by
  rw [← map_zero cl, cl_eq] at he
  obtain ⟨g, h, hg, hh, e⟩ := he
  rw [zero_add] at e
  obtain ⟨f, rfl⟩ := dvd_of_le hg hh (by rw [← e]; exact le_add_self)
  have hf := (mul_ne_zero_iff.mp hh).2
  rw [zeros_mul hg hf, add_comm] at e
  exact ⟨f, hf, add_left_cancel e⟩

theorem cl_opp_add (D : Multiset (Cpt K)) : cl (opp D) + cl D = 0 := by
  rw [add_comm, ← map_add, ← zeros_fiber]
  exact cl_zeros (emb_fiber_ne _)

instance : Neg (Classes K) := ⟨fun x => cl (opp (cl_surjective x).choose)⟩

instance : AddCommGroup (Classes K) where
  zsmul := zsmulRec
  neg_add_cancel x := by
    have h := cl_opp_add (cl_surjective x).choose
    rw [(cl_surjective x).choose_spec] at h
    exact h

@[simp] theorem cl_opp (D : Multiset (Cpt K)) : cl (opp D) = -cl D :=
  eq_neg_of_add_eq_zero_left (cl_opp_add D)

def pt (p : Cpt K) : Classes K := cl {p}

@[simp] theorem pt_flip (p : Cpt K) : pt p.flip = -pt p :=
  cl_opp {p}

theorem cl_sum (D : Multiset (Cpt K)) : cl D = (D.map pt).sum := by
  induction D using div_induction with
  | zero => simp
  | add p D ih => simp [ih]; rfl

theorem graph (v : K[X]) : cl (packet (quintic K - v ^ 2) v) = 0 := by
  rw [← zeros_cut]; exact cl_zeros (cut_ne _)

section

variable {A : Type} [AddCommMonoid A]
variable (f : Multiset (Cpt K) →+ A) (hf : ∀ g : Coord K, g ≠ 0 → f g.zeros = 0)

def lift : Classes K →+ A :=
  (principal K).lift f (by
    rintro D E ⟨g, h, hg, hh, e⟩
    change f D = f E
    simpa [hf g hg, hf h hh] using congrArg f e)

@[simp] theorem lift_cl (D : Multiset (Cpt K)) : lift f hf (cl D) = f D := rfl

end

/-! ### Normal form -/

theorem cl_inj (h : Canonical D) (h' : Canonical E) (he : cl D = cl E) : D = E := by
  obtain ⟨g, hg, e⟩ := of_cl_zero (D := D + opp E) (by simp [he])
  exact h.of_pair_zero h' hg e

private theorem exists_card {α : Type} {D : Multiset α} {n : ℕ} (h : n ≤ D.card) :
    ∃ E ≤ D, E.card = n := by
  induction n generalizing D with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < D.card)
    obtain ⟨D, rfl⟩ := exists_add_of_le (Multiset.singleton_le.mpr hp)
    rw [Multiset.card_add, Multiset.card_singleton] at h
    obtain ⟨E, hE, rfl⟩ := ih (D := D) (by omega)
    exact ⟨_, add_le_add_right hE _, by simp [Nat.add_comm]⟩

theorem canonical_of_min
    (m : ∀ E, cl E = cl D → D.card ≤ E.card) : Canonical D := by
  have h : Thin D := by
    intro p hp
    obtain ⟨E, rfl⟩ := exists_add_of_le hp
    have := m E (by rw [← opp_singleton]; simp [-opp_singleton])
    simp at this
  refine ⟨h, ?_⟩
  by_contra! hd
  obtain ⟨T, ht, ht3⟩ := exists_card hd
  obtain ⟨v, S, hs, e⟩ := (h.mono ht).residual ht3
  have he : cl T = -cl S := by
    apply eq_neg_of_add_eq_zero_left
    rw [← map_add, ← e]
    exact cl_zeros (cut_ne v)
  obtain ⟨E, rfl⟩ := exists_add_of_le ht
  have := m (opp S + E) (by simp [he])
  simp [ht3, hs] at this

/-- The canonical representative, as a multiset. -/
def rep (x : Classes K) : Multiset (Cpt K) :=
  (measure Multiset.card).wf.min {D | cl D = x} (cl_surjective x)

@[simp] theorem cl_rep (x : Classes K) : cl x.rep = x :=
  (measure Multiset.card).wf.min_mem {D | cl D = x} _

def size (x : Classes K) : ℕ := x.rep.card

theorem size_min (D : Multiset (Cpt K)) : (cl D).size ≤ D.card :=
  le_of_not_gt ((measure Multiset.card).wf.not_lt_min {E | cl E = cl D} (x := D) rfl)

theorem canonical (x : Classes K) : Canonical x.rep := by
  apply canonical_of_min
  intro E h
  rw [cl_rep] at h
  rw [← h]
  exact size_min E

theorem rep_eq (h : Canonical D) : (cl D).rep = D :=
  cl_inj (canonical _) h (cl_rep _)

theorem rep_eq_of_size (h : D.card ≤ (cl D).size) : (cl D).rep = D := by
  apply rep_eq
  apply canonical_of_min
  intro E he
  refine h.trans ?_
  rw [← he]
  exact size_min E

theorem size_eq (h : Canonical D) : (cl D).size = D.card := by
  rw [size, rep_eq h]

theorem size_le (x : Classes K) : x.size ≤ 2 := x.canonical.size

@[simp] theorem rep_zero : (0 : Classes K).rep = 0 := by
  simpa using rep_eq (Canonical.zero (K := K))

@[simp] theorem rep_pt (p : Cpt K) : (pt p).rep = {p} := rep_eq (.single p)

@[simp] theorem size_zero : (0 : Classes K).size = 0 := by simp [size]
@[simp] theorem size_pt (p : Cpt K) : (pt p).size = 1 := by simp [size]

@[simp] theorem rep_neg (x : Classes K) : (-x).rep = opp x.rep := by
  simpa using rep_eq x.canonical.flip

@[simp] theorem size_neg (x : Classes K) : (-x).size = x.size := by simp [size]

theorem size_pair {p q : Cpt K} (h : q ≠ p.flip) : (pt p + pt q).size = 2 := by
  simpa [pt] using size_eq (.pair h)

theorem boundary {x : Classes K} (h : x.size ≠ 2) :
    x = 0 ∨ ∃ p, x = pt p := by
  have hl : x.size < 2 := lt_of_le_of_ne (size_le x) h
  have : x.rep.card = 0 ∨ x.rep.card = 1 := by unfold size at hl; omega
  rw [← cl_rep x]
  rcases this with h | h
  · exact .inl (by rw [Multiset.card_eq_zero.mp h, map_zero])
  · obtain ⟨p, hp⟩ := Multiset.card_eq_one.mp h
    exact .inr ⟨p, by rw [hp]; rfl⟩

theorem mum_bijective : Function.Bijective (fun d : Mum K => cl (packet d.u d.v)) := by
  constructor
  · intro d d' h
    exact packet_inj (cl_inj (packet_canonical d) (packet_canonical d') h)
  · intro x
    obtain ⟨d, hd⟩ := x.canonical.as_mum
    exact ⟨d, by simp [← hd]⟩

section

variable {L : Type} [Field L] [IsAlgClosed L] [Healthy L]
variable (i : K →+* L)

def change : Classes K →+ Classes L :=
  lift {
    toFun D := cl (D.map (Cpt.map i))
    map_zero' := by simp
    map_add' _ _ := by simp
  } (by
    intro g hg
    change cl (g.zeros.map _) = 0
    rw [← zeros_base i hg]
    exact cl_zeros (base_ne i hg))

theorem change_cl (D : Multiset (Cpt K)) :
    change i (cl D) = cl (D.map (Cpt.map i)) := rfl

@[simp] theorem change_pt (p : Cpt K) : change i (pt p) = pt (p.map i) := rfl

theorem rep_change (x : Classes K) :
    (change i x).rep = x.rep.map (Cpt.map i) := by
  have e := rep_eq (x.canonical.map i)
  rw [← change_cl, cl_rep] at e
  exact e

@[simp] theorem size_change (x : Classes K) : (change i x).size = x.size := by
  simp [size, rep_change]

@[simp] theorem change_id (x : Classes K) : change (RingHom.id K) x = x := by
  obtain ⟨D, rfl⟩ := cl_surjective x
  simp [change_cl]

theorem change_comp {M : Type} [Field M] [IsAlgClosed M] [Healthy M]
    (j : L →+* M) (x : Classes K) :
    change j (change i x) = change (j.comp i) x := by
  obtain ⟨D, rfl⟩ := cl_surjective x
  rw [change_cl, change_cl, change_cl, Multiset.map_map]
  rfl

end

/-- Used to cover the Jacobian with translates of the chart of pairs. -/
theorem shift_into_pairs (x : Classes K) :
    ∃ n : ℤ, n ∈ Set.Icc (-1) 2 ∧ (x + n • pt (Cpt.seed K)).size = 2 := by
  let r := Cpt.seed K
  have h : r ≠ r.flip := (flip_ne (p := r) one_ne_zero).symm
  by_cases hx : x.size = 2
  · exact ⟨0, by norm_num, by simpa⟩
  rcases boundary hx with rfl | ⟨p, rfl⟩
  · exact ⟨2, by norm_num, by simpa [two_smul] using size_pair h⟩
  · by_cases hp : r = p.flip
    · have h' : r.flip ≠ p.flip := by rw [← hp]; exact h.symm
      exact ⟨-1, by norm_num, by simpa using size_pair h'⟩
    · exact ⟨1, by norm_num, by simpa using size_pair hp⟩

end Classes
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII
