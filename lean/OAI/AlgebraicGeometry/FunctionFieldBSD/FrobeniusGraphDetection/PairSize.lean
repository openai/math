module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.Pair

/-!
# Pair diagonal codimension

Compute the codimension of `pairR` by simultaneous testing with
coordinate probes. Assemble the coordinate probes into a single
linear map `slices`, with coordinates indexed by words of thin
(weight-zero) spectator letters.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Detection

open Module
open scoped TensorProduct

variable {k C ι : Type} [Field k] [CommRing C] [Algebra k C] {q : ℕ}

open scoped Classical
namespace Stage

variable {s : Stage k C q} (d : Split s ι) (j : NegSlot q)

abbrev Thin := {a : d.Idx // ¬ 1 ≤ d.wt a}
abbrev Slice := SpecSlot j → Thin d

def atSlice (a : Slice d j) : Probe s j ι where
  see i := d.b.coord (a i).val
  thin i _ hx := (d.fil 1).zero hx (a i).property

def slices : U k C q ι →ₗ[k] (Slice d j → ι × ι → C) :=
  LinearMap.pi (fun a => (atSlice d j a).map)

lemma slices_apply (x) (a) : slices d j x a = (atSlice d j a).map x := rfl

variable {j} in
lemma Probe.map_eq (p : Probe s j ι) (x : U k C q ι) :
    p.map x = ∑ a, (∏ i : SpecSlot j, p.see i (d.b (a i).val)) • slices d j x a := by
  induction x using word_induction with
  | add _ _ hx hy => simp [hx, hy, smul_add, Finset.sum_add_distrib]
  | word_case v =>
    have e (i : SpecSlot j) :
        p.see i (v i) = ∑ a : Thin d, p.see i (d.b a.val) * d.b.coord a.val (v i) := by
      nth_rw 1 [← sum_coord d.b (v i)]
      rw [map_sum, ← Fintype.sum_subtype_add_sum_subtype (fun a => 1 ≤ d.wt a),
        Finset.sum_eq_zero, zero_add]
      · exact Finset.sum_congr rfl (fun a _ => by rw [map_smul, smul_eq_mul, mul_comm])
      · intro a _
        rw [map_smul, p.thin i _ ((d.fil 1).basis a.property), smul_zero]
    rw [map_word, coeff, Finset.prod_congr rfl (fun i _ => e i), Fintype.prod_sum,
      Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.prod_mul_distrib, mul_smul, slices_apply, map_word, coeff]
    rfl

lemma ker_slices : LinearMap.ker (slices d j) = s.pairKer j := by
  ext x
  rw [LinearMap.mem_ker, mem_pairKer]
  exact ⟨fun h p => by rw [p.map_eq d]; simp [h],
    fun h => funext fun a => h (atSlice d j a)⟩

lemma slices_word (x y : ι → C) (a : Slice d j) :
    slices d j (word k (SpecSlot.fill j x y (fun i => d.b (a i).val))) =
      Pi.single a (pair x y) := by
  funext b
  rw [slices_apply, Probe.map_word, Probe.coeff]
  simp only [SpecSlot.fill_pos, SpecSlot.fill_neg, SpecSlot.fill_other, atSlice, coord_basis]
  by_cases e : b = a
  · subst b
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp e
    rw [Finset.prod_eq_zero (Finset.mem_univ i), zero_smul, Pi.single_eq_of_ne e]
    exact ite_eq_right (fun he => hi (Subtype.ext he.symm))

lemma slices_active (P Q : Submodule k (ι → C)) :
    (active j P Q).map (slices d j) =
      Submodule.pi Set.univ (fun _ => pairSpan P Q) := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩ a _
    exact (atSlice d j a).map_active hx
  · intro z hz
    apply mem_of_single
    intro a
    let L := ((active j P Q).map (slices d j)).comap (LinearMap.single k _ a)
    suffices pairSpan P Q ≤ L from this (hz a trivial)
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨_, active_mem (by simpa) (by simpa), slices_word d j x y a⟩

private lemma pi_sup_aux {I M : Type} [AddCommGroup M] [Module k M]
    (P Q : I → Submodule k M) :
    Submodule.pi Set.univ (fun i => P i ⊔ Q i) =
      Submodule.pi Set.univ P ⊔ Submodule.pi Set.univ Q := by
  apply le_antisymm
  · intro x hx
    choose a ha b hb he using fun i => Submodule.mem_sup.mp (hx i trivial)
    exact Submodule.mem_sup.mpr ⟨a, fun i _ => ha i, b, fun i _ => hb i, funext he⟩
  · exact sup_le (fun _ h i hi => Submodule.mem_sup_left (h i hi))
      (fun _ h i hi => Submodule.mem_sup_right (h i hi))

lemma pairR_eq (S : Slots k C q ι) :
    s.pairR j S = (Submodule.pi Set.univ (fun _ => pairRel (S 0) (S j))).comap (slices d j) := by
  unfold pairRel
  rw [pi_sup_aux, ← slices_active d j, ← slices_active d j, ← Submodule.map_sup,
    Submodule.comap_map_eq, ker_slices]
  rfl

lemma pairSpan_top [Fintype ι] : pairSpan (k := k) (C := C) (ι := ι) ⊤ ⊤ = ⊤ := by
  apply top_unique
  intro z _
  apply mem_of_single
  rintro ⟨a,b⟩
  have he : Pi.single (a,b) (z (a,b)) =
      pair (Pi.single a (z (a,b))) (Pi.single b 1) := by
    funext ⟨i,j⟩
    by_cases hi : i = a <;> by_cases hj : j = b <;> simp [hi, hj, pair]
  rw [he]
  exact pair_mem trivial trivial

variable [Fintype ι]

lemma slices_surj : Function.Surjective (slices d j) := by
  intro x
  have h : x ∈ (active j ⊤ ⊤).map (slices d j) := by
    rw [slices_active, pairSpan_top]
    exact fun _ _ => trivial
  obtain ⟨y, -, hy⟩ := h
  exact ⟨y, hy⟩

variable (s) in
def thinSize := finrank k (C ⧸ s.J.restrictScalars k)

variable [FiniteDimensional k C]

lemma card_thin : Fintype.card (Thin d) = Fintype.card ι * s.thinSize := by
  calc
    _ = finrank k ((ι → C) ⧸ s.fil 1) := by
      apply Nat.add_right_cancel (m := finrank k (s.fil (ι := ι) 1))
      rw [Submodule.finrank_quotient_add_finrank,
        ← Nat.card_eq_fintype_card]
      exact (d.fil 1).card_outside
    _ = _ := by rw [fil, pow_one, quotient_pi_finrank]; rfl

variable [Nonempty ι]

lemma ratio_slices :
    ratio ι (Fintype.card (SpecSlot j)) (Fintype.card (Slice d j)) =
      (s.thinSize : ℝ)^Fintype.card (SpecSlot j) := by
  unfold Slice
  rw [Fintype.card_fun, card_thin, mul_pow, ratio_mul_card, Nat.cast_pow]

variable (s)

lemma ratio_pairR (S : Slots k C q ι) :
    ratio ι (q+1) (finrank k (s.pairR j S)) +
      (s.thinSize : ℝ)^Fintype.card (SpecSlot j) * pairDefect (S 0) (S j) =
      (finrank k C : ℝ)^(q+1) := by
  obtain ⟨d⟩ := (inferInstance : Nonempty (Split s ι))
  rw [pairR_eq d, ← ratio_U (ι := ι),
    ← finrank_comap _ (slices_surj d j)
      (Submodule.pi Set.univ (fun _ => pairRel (S 0) (S j))),
    map_add, quotient_pi_finrank, ← congrArg (ratio ι) (SpecSlot.card_add j),
    ratio_mul, ratio_slices]
  rfl

end Stage
end OAI.AlgebraicGeometry.FunctionFieldBSD.Detection
