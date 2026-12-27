module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Rotation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Switch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Refine

/-!
# Allowances for mixed inertia

We choose pin masses to pay the same charges with the opposite sign
once subtracted. Widths at two endpoints are exempt from the pin
budget; instead we can adjust them arbitrarily in either direction by
a pair of large markers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.StaminaImpl
open P2 Filter SharedCat
open scoped Classical

variable {I : Type}

/-- All axes outside U clear a safety-width test. Axes in s are counted negatively. -/
def Trim (U s : Set I) (b : I → ℝ) (D : OrdTw I) : Prop :=
  ∃ a, D.seam.Fits Set.univ a ∧ ∀ i ∉ U,
    a i + b i ≤ if i ∈ s then -D.width i else D.width i

namespace Trim

variable {U s : Set I} {b : I → ℝ} {D : OrdTw I}

lemma of_wide (h : D.WideWith b) : Trim ∅ ∅ b D :=
  ⟨_,h.big.fits,by simp⟩

lemma of_outside {L : Link I} (h : L.Outside b D) : Trim L.ends ∅ b D := by
  simpa [Trim,Link.Outside] using h

lemma widths (h : Trim U ∅ b D) (hb : 0 ≤ b) {i} (hi : i ∉ U) : 0 ≤ D.width i := by
  obtain ⟨_,ha,h'⟩ := h
  simpa using (add_nonneg (ha.nonneg (Set.mem_univ i)) (hb i)).trans (h' i hi)

lemma upper (h : Trim ∅ s b D) : D.BigOn sᶜ b := by
  obtain ⟨a,ha,h'⟩ := h
  refine (ha.subset (Set.subset_univ _)).mono fun i hi => le_sub_iff_add_le.mpr ?_
  simpa only [_root_.ite_eq_right (show i ∉ s from hi)] using h' i (by simp)

lemma lower (h : Trim ∅ s b D) : (-D).BigOn s b := by
  obtain ⟨a,ha,h'⟩ := h
  rw [Twist.BigOn,Twist.width_neg]
  refine (ha.neg.subset (Set.subset_univ _)).mono fun i hi => le_sub_iff_add_le.mpr ?_
  simpa [hi] using h' i (by simp)

variable [Finite I]

lemma keep (h : Trim U s b D) {E : OrdTw I} {b' : I → ℝ}
    (hs : ∀ i ∉ U, ∀ j, D.seam i j = E.seam i j)
    (hw : ∀ i ∉ U, D.width i = E.width i)
    (hb : ∀ i ∉ U, b i = b' i) : Trim U s b' E := by
  obtain ⟨a,⟨c,hc,hca⟩,hd⟩ := h
  obtain ⟨c',hc'⟩ := E.seam.exists_bill
  let g i j := if D.seam i j = E.seam i j then c i j else c' i j
  have hg : E.seam.Bill Set.univ g := .mk_univ (fun i j => by
    unfold g
    rw [← E.seam.symm i j, ← D.seam.symm i j, rev_inj]
    split
    · rename_i hij
      rw [← hij]
      exact hc.applies i trivial j trivial
    · exact hc'.applies i trivial j trivial)
  refine ⟨_,hg.fits,fun i hi => ?_⟩
  rw [SeamTuple.due_congr (c' := c) (fun j _ => _root_.ite_eq_left (hs i hi j)),← hb i hi,← hw i hi]
  exact (add_le_add (hca i trivial) le_rfl).trans (hd i hi)

variable {L : Link I}

lemma fee (h : Trim L.ends s b D) {w ε} {F : OrdTw I}
    (f : Fee w ε L.x L.y F) {b'} (hb : ∀ i ∉ L.ends, b i = b' i) :
    Trim L.ends s b' (D + F) := by
  refine h.keep (fun i hi j => ?_) (fun i hi => ?_) hb
  · simp [f.seam i hi]
  · simp [f.width i hi]

lemma minus (h : Trim L.ends s b D) : Trim L.ends s b (D - L.cut.val) := by
  refine h.keep (fun i hi j => ?_) (fun i hi => ?_) (fun _ _ => rfl)
  · simp [Link.ends] at hi
    simp [Link.cut,SeamTuple.pair_apply,hi]
  · simp [Link.ends] at hi
    simp [Link.cut,hi]

end Trim

abbrev duo (L : Link I) (q : Cut Pole × Cut Pole) : OrdTw I :=
  Twist.unary L.x q.1.val + Twist.unary L.y q.2.val

variable [Finite I] {s U : Set I} {L : Link I} {D : OrdTw I} {b : I → ℝ}

lemma Trim.moves (h : Trim L.ends s b D) (hd : Disjoint s L.ends) :
    ∀ᶠ q in large ×ˢ large,
      Trim ∅ (s ∪ L.ends) b (D - duo L q) ∧ Trim ∅ s b (D + duo L q) := by
  obtain ⟨a,ha,h'⟩ := h
  have he : ∀ᶠ q in large ×ˢ large, ∀ i ∈ L.ends,
      a i + b i + |D.width i| ≤ (duo L q).width i := by
    have hw i : ∀ᶠ p in large, a i + b i + |D.width i| ≤ mass p.val :=
      (eventually_ge_atTop _).comap _
    filter_upwards [(hw L.x).prod_mk (hw L.y)] with q hq i hi
    simp [Link.ends] at hi
    rcases hi with rfl|rfl
    · simpa [duo,L.ne,L.ne.symm] using hq.1
    · simpa [duo,L.ne,L.ne.symm] using hq.2
  filter_upwards [he] with q hq
  have hv i (hi : i ∉ L.ends) : (duo L q).width i = 0 := by
    simp [Link.ends] at hi
    simp [duo,hi]
  refine ⟨⟨a,by simpa [duo] using ha, fun i _ => ?_⟩,
          ⟨a,by simpa [duo] using ha, fun i _ => ?_⟩⟩
  · rw [Twist.width_sub, Pi.sub_apply]
    by_cases hi : i ∈ L.ends
    · rw [_root_.ite_eq_left (show i ∈ s ∪ L.ends from .inr hi)]
      linarith [hq i hi,le_abs_self (D.width i)]
    · simpa only [Set.mem_union,hi,or_false,hv i hi,sub_zero] using h' i hi
  · rw [Twist.width_add, Pi.add_apply]
    by_cases hi : i ∈ L.ends
    · rw [_root_.ite_eq_right (Set.disjoint_right.mp hd hi)]
      linarith [hq i hi,neg_le_abs (D.width i)]
    · rw [hv i hi,add_zero]
      exact h' i hi

/-- Pins of twice current width (off the exempt set U). -/
def Ballast (U : Set I) (D : OrdTw I) (pins : I → Cut Pole) : Prop :=
  ∀ i ∉ U, mass (pins i).val = 2 * D.width i

abbrev line (pins : I → Cut Pole) (i : I) : Cut (OrdTw I) := unaryCut i (pins i)

omit [Finite I] in
lemma Trim.ballast (h : Trim U ∅ b D) (hb : 0 ≤ b) :
    ∃ pins, Ballast U D pins := by
  have he (i : I) : ∃ p : Cut Pole, i ∉ U → mass p.val = 2 * D.width i := by
    by_cases hi : i ∈ U
    · exact ⟨⟨0,le_rfl⟩,fun h' => (h' hi).elim⟩
    · obtain ⟨_,_,e⟩ := PoleSite.fresh_cut (P := Pole) ⟨0,le_rfl⟩
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (h.widths hb hi))
      exact ⟨_,fun _ => e⟩
  exact Classical.axiomOfChoice he

variable {pins : I → Cut Pole} {vs : List I}

lemma Trim.pin (h : Trim U ∅ b D) (p : Ballast U D pins) (hv : vs.Nodup) :
    Trim U {i | i ∈ vs} b (D - (vs.map fun i => (line pins i).val).sum) := by
  let total (vs : List I) := (vs.map fun i => (line pins i).val).sum
  have flat : (total vs).seam = 0 := by
    clear hv
    induction vs <;> simp_all [total,line]
  change Trim _ _ _ (D - total vs)
  obtain ⟨a,ha,h'⟩ := h
  refine ⟨a,by simpa [flat] using ha,fun i hi => ?_⟩
  have hw : (total vs).width i = if i ∈ vs then 2 * D.width i else 0 := by
    clear flat
    induction vs with
    | nil => simp [total]
    | cons j vs ih =>
      change ((line pins j).val + total vs).width i = _
      rw [Twist.width_add,Pi.add_apply,ih hv.of_cons]
      by_cases he : i = j
      · subst j
        simp [line,hv.notMem,p i hi]
      · simp [line,he]
  have hh : a i + b i ≤ D.width i := by simpa using h' i hi
  simp only [Twist.width_sub,Pi.sub_apply,hw,_root_.Set.mem_ofPred]
  split
  · linarith
  · simpa

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.StaminaImpl
