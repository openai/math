module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.VacCode

/-!
# Leading terms in vacuum

For a hidden vector, its words at top order have a constrained shape:
one outside letter, all others sections. Looking at the cross constraints
one order lower, now on words with *two* outside letters, will force a
strong propagation of coefficients already at the top order.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Detection

open Module
open scoped TensorProduct

variable {k C ι : Type} [Field k] [CommRing C] [Algebra k C] {q : ℕ}

variable {s : Stage k C q} {S : Slot k C ι} {v : Vacuum s S}


namespace VacBasis

/-- A word present with nonzero coefficient at top order. -/
structure Lead (d : VacBasis v) (w : s.W ι) (a : s.D) (r : d.Word) : Prop where
  hide : d.Hidden w
  top : s.Through w a.deg
  has : d.coeff r (w a) ≠ 0

variable {d : VacBasis v} {w : s.W ι} {a b : s.D} {r t : d.Word} {i j : Pos q}

lemma Hidden.cross (h : d.Hidden w) (ne : i ≠ j)
    (ht : d.weight r < a.room)
    (coeff : d.coeff r (s.undo i w a) ≠ 0) :
    d.b (r i) ∈ S.H ∨ d.b (r j) ∈ S.V :=
  ((((coord_strip d.arr i d.hor).sup (coord_strip d.arr j d.ver)).sup
    (coord_tail d.arr a.room)).supp (Stage.answer_cross h.answer ne a) coeff).resolve_right
      (not_le_of_gt ht)

lemma Lead.fits (h : d.Lead w a r) : d.weight r < a.room :=
  lt_of_not_ge (fun e => h.has (h.hide.kept (.inl (.inr e))))

lemma Lead.cross (h : d.Lead w a r) (ne : i ≠ j) :
    d.b (r i) ∈ S.H ∨ d.b (r j) ∈ S.V :=
  h.hide.cross ne h.fits (by rw [Stage.undo_lead _ _ _ _ h.top]; exact h.has)

lemma Lead.out (h : d.Lead w a r) : ∃ j, d.Out (r j) := by
  have hh : ¬∀ i, d.b (r i) ∈ S.H := fun hall => h.has (h.hide.kept (.inl (.inl hall)))
  have hv : ¬∀ i, d.b (r i) ∈ S.V := fun hall => h.has (h.hide.kept (.inr (.inl hall)))
  obtain ⟨i,hi⟩ := not_forall.mp hh
  obtain ⟨j,hj⟩ := not_forall.mp hv
  obtain rfl : i = j := of_not_not (fun ne => hj ((h.cross ne).resolve_left hi))
  exact ⟨i,hi,hj⟩

lemma Lead.rest (h : d.Lead w a r) (hj : d.Out (r j)) (ne : i ≠ j) :
    r i ∈ Set.range d.sec :=
  d.is_sec ((h.cross ne).resolve_right hj.2) ((h.cross ne.symm).resolve_left hj.1)

lemma Hidden.lower_iff (h : d.Hidden w) (top : s.Through w (a.deg+1))
    (ne : i ≠ j) (hi : d.Out (t i)) (hj : d.Out (t j))
    (fit : d.weight t < a.room) :
    d.coeff t (s.lower i w a) ≠ 0 ↔ d.coeff t (w a) ≠ 0 := by
  have e : d.coeff t (s.undo i w a) = 0 :=
    not_ne_iff.mp (fun he => hj.2 ((h.cross ne fit he).resolve_left hi.1))
  rw [Stage.undo_next _ _ _ _ top, map_add, map_smul, add_eq_zero_iff_eq_neg] at e
  have hs : sign k i ≠ 0 := by unfold sign; split <;> simp
  simp [e, hs]

open Function

lemma Hidden.lower_support (h : d.Hidden w) (top : s.Through w (a.deg+1))
    (ne : i ≠ j) (hj : d.Out (t j)) :
    d.coeff t (s.lower i w a) ≠ 0 ↔
      ∃ (z : s.Z) (x : v.σ) (b : s.D), a.Next z b ∧ t i = d.symb z x ∧
        d.Lead w b (update t i (d.sec x)) := by
  classical
  let term (z : s.Z) (r : d.Word) :=
    d.coeff r (s.atBag (z ::ₘ a.bag) w) *
      ∏ l, d.b.coord (t l) (s.factor i z l • d.b (r l))
  have e : d.coeff t (s.lower i w a) = ∑ p : s.Z × d.Word, term p.1 p.2 := by
    rw [Stage.lower_apply, map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← sum_coord d.wb (s.atBag _ w), map_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul, map_smul]
    simp only [wb, coeff, wordBasis_apply, scale_word, coord_word]
    rfl
  have contrib (z r) (hc : term z r ≠ 0) :
      ∃ (x : v.σ) (b : s.D), a.Next z b ∧ t i = d.symb z x ∧
        r = update t i (d.sec x) ∧ d.Lead w b r := by
    obtain ⟨hr,hit⟩ := mul_ne_zero_iff.mp hc
    rw [Finset.prod_ne_zero_iff] at hit
    rcases Stage.next_or_zero (ι := ι) a z with ⟨b,hb⟩ | hz
    swap; · simp [hz] at hr
    rw [hb.atBag] at hr
    have hl : d.Lead w b r := ⟨h,hb.deg.symm ▸ top,hr⟩
    have off (l) (e : l ≠ i) : r l = t l := by
      simpa [Stage.factor, e, coord_basis, -Basis.coord_apply] using hit l (Finset.mem_univ l)
    obtain ⟨x,hx⟩ := hl.rest (by rwa [off _ ne.symm]) ne
    refine ⟨x,b,hb,?_,?_,hl⟩
    · symm
      simpa [Stage.factor, ← hx, b_sec, ← d.b_symb, coord_basis, -Basis.coord_apply] using hit i (Finset.mem_univ i)
    · funext l; by_cases e : l = i
      · rw [e, update_self, hx]
      rw [off _ e, update_of_ne e]
  rw [e]
  constructor
  · intro h
    obtain ⟨⟨z,r⟩,_,hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨x,b,n,g,rfl,hb⟩ := contrib z r hc
    exact ⟨z,x,b,n,g,hb⟩
  · rintro ⟨z,x,b,n,g,hb⟩
    rw [Fintype.sum_eq_single (z, update t i (d.sec x))]
    · apply mul_ne_zero
      · simpa [n.atBag] using hb.has
      rw [Finset.prod_ne_zero_iff]
      intro l _
      by_cases e : l = i <;> simp [Stage.factor, e, g, b_sec, ← d.b_symb]
    · rintro ⟨y,r⟩ ne
      by_contra hc
      obtain ⟨u,_,_,f,rfl,_⟩ := contrib y r hc
      obtain ⟨rfl,rfl⟩ := d.symb_inj (g.symm.trans f)
      contradiction

/-- Shift out a symbol at slot `i`, then shift back at the outside slot `j`.
This propagates to a new leading word. -/
lemma Lead.move (h : d.Lead w b r) (hj : d.Out (r j))
    {z} (step : a.Next z b) (ne : i ≠ j)
    {x} (hx : r i = d.sec x) :
    ∃ (y : s.Z) (u : v.σ) (c : s.D), a.Next y c ∧ r j = d.symb y u ∧
      d.Lead w c (update (update r i (d.symb z x)) j (d.sec u)) := by
  let t := update r i (d.symb z x)
  have ti : t i = d.symb z x := update_self ..
  have tj : t j = r j := update_of_ne ne.symm ..
  have gi : d.Out (t i) := ti.symm ▸ d.out_symb z x
  have gj : d.Out (t j) := tj.symm ▸ hj
  have top : s.Through w (a.deg+1) := step.deg ▸ h.top
  have fit : d.weight t < a.room := by
    have e (l) : d.wt (t l) = (if l = i then s.wt z else 0) + d.wt (r l) := by
      by_cases el : l = i <;> simp [el, t, wt_symb, hx, wt_sec]
    have wt : d.weight t = s.wt z + d.weight r := by
      simp [weight, total, arr, e, Finset.sum_add_distrib]
    rw [wt, step.room]
    exact Nat.add_lt_add_left h.fits _
  rw [← tj]
  apply (h.hide.lower_support top ne.symm gi).mp
  rw [h.hide.lower_iff top ne.symm gj gi fit,
    ← h.hide.lower_iff top ne gi gj fit, h.hide.lower_support top ne gj]
  exact ⟨z,x,b,step,ti,by simpa [t, ← hx]⟩

end VacBasis
end OAI.AlgebraicGeometry.FunctionFieldBSD.Detection
