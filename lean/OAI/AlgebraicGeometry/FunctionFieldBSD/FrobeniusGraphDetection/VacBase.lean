module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.VacPropagate

/-!
# Recovery at order zero

For a hidden vector, we are down to the constant term. Extract its
single-outside components (`slice`). They satisfy the graph tests of
`Recovery`; hence they come from symbols. But these symbols are then
visible at the singleton anchors, giving the final contradiction.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Detection

open Module
open scoped TensorProduct

variable {k C ι : Type} [Field k] [CommRing C] [Algebra k C] {q : ℕ}

variable {s : Stage k C q} {S : Slot k C ι} {v : Vacuum s S}


namespace VacBasis

open Function
variable (d : VacBasis v) (w : s.W ι)

def frame (i : Pos q) (u : Off i → v.σ) (a : d.Idx) (l : Pos q) : d.Idx :=
  if h : l = i then a else d.sec (u ⟨l,h⟩)

def slice (i : Pos q) (u : Off i → v.σ) : ι → C :=
  ∑ a, (sign k i * d.coeff (d.frame i u a) (w 0)) • d.b a

lemma coord_slice (i u a) :
    d.b.coord a (d.slice w i u) = sign k i * d.coeff (d.frame i u a) (w 0) := by
  classical
  simp [slice, coord_basis, -Basis.coord_apply]

def parts (i : Pos q) (u : Off i → v.σ) (l : Pos q) : ι → C :=
  if h : l = i then d.slice w i u else v.v (u ⟨l,h⟩)

open scoped Classical in
lemma coord_parts (i u r) :
    sign k i • d.coeff r (word k (d.parts w i u)) =
      if ∀ l : Off i, d.sec (u l) = r l then d.coeff r (w 0) else 0 := by
  rw [coeff, wb, coord_word]
  change sign k i * (∏ l, d.b.coord (r l) (d.parts w i u l)) = _
  split
  · rename_i h
    have e : d.frame i u (r i) = r := by
      funext l
      unfold frame; split; subst l; rfl
      exact h ⟨l,_⟩
    rw [Fintype.prod_eq_single i]
    · rw [parts, dite_eq_left rfl, coord_slice, e, ← mul_assoc]
      unfold sign; split <;> simp [coeff, wb]
    · intro l hl
      rw [parts, dite_eq_right hl, ← d.b_sec, h ⟨l,hl⟩]
      simp
  · rename_i h
    obtain ⟨l,hl⟩ := not_forall.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ l.val), mul_zero]
    rw [parts, dite_eq_right l.property, ← d.b_sec, coord_basis, ite_eq_right hl]

variable {d w}

lemma Hidden.decompose (h : d.Hidden w) :
    w 0 = ∑ i, sign k i • ∑ u, word k (d.parts w i u) := by
  classical
  apply d.wb.ext_elem
  intro r
  change d.coeff r _ = d.coeff r _
  simp only [map_sum, map_smul, Finset.smul_sum, coord_parts]
  by_cases nz : d.coeff r (w 0) = 0
  · simp [nz]
  obtain ⟨i,hi⟩ := (h.lead nz).out
  choose u hu using fun l : Off i => (h.lead nz).rest hi l.property
  rw [Fintype.sum_eq_single i, Fintype.sum_eq_single u, ite_eq_left hu]
  · intro u' ne
    exact ite_eq_right (fun hu' => ne (funext fun l => d.sec_inj ((hu' l).trans (hu l).symm)))
  · intro j ne
    exact Finset.sum_eq_zero (fun u' _ => ite_eq_right (fun hu' =>
      d.not_out_sec (u' ⟨i,ne.symm⟩) (by rwa [hu' ⟨i,ne.symm⟩])))

lemma Hidden.slice_section (h : d.Hidden w) (i u a) :
    d.b.coord (d.sec a) (d.slice w i u) = 0 := by
  rw [coord_slice, h.kept (.inl (.inl _)), mul_zero]
  intro l; rw [frame]; split <;> exact (d.sec_mem _).1

variable (d) (j : NegSlot q) (t : Pos q → v.σ)

def probe : Stage.Probe s j ι where
  see l := d.b.coord (d.sec (t l))
  thin _ _ hx := (d.fil 1).zero hx (by simp [wt_sec])

variable {d}

lemma Hidden.map_spec (h : d.Hidden w) (i : SpecSlot j) (u) :
    (d.probe j t).map (word k (d.parts w i u)) = 0 := by
  rw [Stage.Probe.map_word, Stage.Probe.coeff,
    Finset.prod_eq_zero (Finset.mem_univ i), zero_smul]
  rw [parts, dite_eq_left rfl]
  exact h.slice_section ..


variable (d w)

lemma map_active_sum (i m : Pos q) (ne : m ≠ i)
    (spectators : ∀ l : Pos q, (l ≠ 0 ∧ l ≠ j.1) ↔ (l ≠ i ∧ l ≠ m)) :
    ∑ u, (d.probe j t).map (word k (d.parts w i u)) =
      ∑ a, pair
        (d.parts w i (omitAt i (update t m a)) 0)
        (d.parts w i (omitAt i (update t m a)) j.1) := by
  classical
  simp only [Stage.Probe.map_word]
  symm
  refine Fintype.sum_of_injective (fun a => omitAt i (update t m a)) ?_ _ _ ?_ ?_
  · intro a b e
    simpa [omitAt] using congrFun e ⟨m,ne⟩
  · intro u hu
    rw [show (d.probe j t).coeff (d.parts w i u) = 0 from ?_, zero_smul]
    by_contra nz
    apply hu
    refine ⟨u ⟨m,ne⟩, ?_⟩
    funext ⟨l,hli⟩
    by_cases hlm : l = m
    · subst l; simp [omitAt]
    simp only [omitAt, update_of_ne hlm]
    have see := (d.probe j t).see_ne nz (⟨l,(spectators l).mpr ⟨hli,hlm⟩⟩)
    exact d.sec_inj (by
      symm
      simpa [probe, parts, hli, ← d.b_sec, coord_basis, -Basis.coord_apply] using see)
  · intro a
    rw [Stage.Probe.coeff, Finset.prod_eq_one, one_smul]
    intro l _
    obtain ⟨hli,hlm⟩ := (spectators _).mp l.property
    simp [probe, parts, hli, omitAt, hlm, ← d.b_sec]

variable {d w}

lemma Hidden.map_base (h : d.Hidden w) :
    (d.probe j t).map (w 0) =
      (∑ a, pair (d.slice w 0 (omitAt 0 (update t j.1 a))) (v.v a)) -
      ∑ a, pair (v.v a) (d.slice w j.1 (omitAt j.1 (update t 0 a))) := by
  rw [h.decompose]
  simp only [map_sum, map_smul]
  rw [SpecSlot.sum j]
  simp only [h.map_spec, Finset.sum_const_zero, smul_zero, add_zero]
  rw [d.map_active_sum w j t _ _ j.property (fun _ => Iff.rfl),
    d.map_active_sum w j t _ _ j.property.symm (fun _ => and_comm)]
  simp [parts, j.property, j.property.symm, sign, omitAt, sub_eq_add_neg]

lemma Hidden.recovered (h : d.Hidden w) :
    ∃ c : s.Z → (Pos q → v.σ) → k, ∀ i u,
      d.slice w i (omitAt i u) -
        ∑ z, ∑ a, c z (update u i a) • d.b (d.symb z a) ∈ S.H ⊔ S.V := by
  simp only [b_symb]
  apply v.recover
  · intro i hi u t t'
    let j : NegSlot q := ⟨i,hi⟩
    have rel : scale (s.pairScale j t t') (w 0) ∈ s.pairR j (fun _ => S) :=
      (s.mem_answers _).mp h.answer (.pair j t t')
    have e := (d.probe j u).map_pairR rel
    rw [Stage.Probe.map_pairScale, h.map_base] at e
    exact e
  · intro t
    have e : s.fullProj (scale (s.fullScale t) (w 0)) ∈ s.graphRel (fun _ => S) :=
      (s.mem_answers _).mp h.answer (.full t)
    rw [Stage.fullProj_scale, h.decompose] at e
    simp only [map_sum, map_smul, Stage.fullProj_word] at e
    exact e

lemma coeff_relation {a} (ha : d.Out a) {x : ι → C} (hx : x ∈ S.H ⊔ S.V) :
    d.b.coord a x = 0 :=
  (d.hor.sup d.ver).zero hx (not_or.mpr ⟨ha.1,ha.2⟩)

lemma Hidden.slice_relation (h : d.Hidden w) (i u) :
    d.slice w i (omitAt i u) ∈ S.H ⊔ S.V := by
  classical
  obtain ⟨c,hc⟩ := h.recovered
  have zero (z : s.Z) (f : Pos q → v.σ) : c z f = 0 := by
    have frame_eq : d.frame 0 (omitAt 0 f) (d.symb z (f 0)) = d.mark 0 z f := by
      funext l; by_cases g : l = 0 <;> simp [frame, omitAt, mark, g]
    have iff (y z) (a b) : d.symb y a = d.symb z b ↔ y = z ∧ a = b :=
      ⟨d.symb_inj, by rintro ⟨rfl,rfl⟩; rfl⟩
    have e := coeff_relation (d.out_symb z (f 0)) (hc 0 f)
    rw [map_sub, coord_slice, frame_eq, h.anchor_symbol] at e
    simpa [coord_basis, -Basis.coord_apply, iff, ite_and] using e
  simpa [zero] using hc i u

lemma Hidden.zero [Nonempty v.σ] (h : d.Hidden w) : w = 0 := by
  funext a
  apply d.wb.ext_elem
  intro r
  change d.coeff r _ = d.coeff r 0
  rw [map_zero]
  by_contra nz
  have top : s.Through w a.deg :=
    fun _ gt => h.constant _ (lt_of_le_of_lt (Nat.zero_le _) gt)
  have hl : d.Lead w a r := ⟨h,top,nz⟩
  obtain rfl := hl.index_zero
  obtain ⟨i,hi⟩ := hl.out
  choose! u hu using fun l (ne : l ≠ i) => hl.rest hi ne
  have e := coeff_relation hi (h.slice_relation i u)
  have f : d.frame i (omitAt i u) (r i) = r := by
    funext l; by_cases g : l = i <;> simp [frame, g, omitAt, hu]
  rw [coord_slice, f] at e
  exact mul_ne_zero (by unfold sign; split <;> simp) nz e

end VacBasis
end OAI.AlgebraicGeometry.FunctionFieldBSD.Detection
