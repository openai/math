module
public import OAI.NumberTheory.BSD.C05.Energy.EI
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Joint charges

Build joint requests using positivity, support, and the scalar
two-by-two condition on charge weights. Reexpress as a common
finite index list.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.Paints
open HeckeWeil.AR

/-- Test a two-by-two block by scalar probes. -/
lemma sq_le_mul_iff {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    c^2 ≤ a*b ↔ ∀ s : ℝ, 2*s*c ≤ a + s^2*b := by
  constructor
  · intro h s
    rcases hb.eq_or_lt with hb|hb
    · have hc : c = 0 := sq_eq_zero_iff.mp (le_antisymm (by rwa [← hb, mul_zero] at h) (sq_nonneg _))
      simp [hc, ← hb, ha]
    apply le_of_mul_le_mul_left _ hb
    cash only [h, sq_nonneg (c-s*b)]
  · intro h
    rcases hb.eq_or_lt with hb|hb
    · by_cases hc : c = 0
      · simp [hc, ← hb]
      have hs := h ((a+1)/c)
      rw [mul_assoc, div_mul_cancel₀ _ hc, ← hb, mul_zero] at hs
      cash
    have h' := h (c/b)
    have him := mul_le_mul_of_nonneg_right h' hb.le
    rw [add_mul, mul_assoc ((c/b)^2), ← sq, ← mul_pow, mul_right_comm (2*(c/b)),
      mul_assoc 2, div_mul_cancel₀ _ hb.ne'] at him
    cash only [him]

variable {P : Paint} {L : Type*} [RankLat L] {p : ShaFiniteness.F L → Prop}
  {q r h : Request P L} {ι : Type*} [Fintype ι]

namespace Request

/-- Two positive requests with mixed charges, all supported on `p`. -/
structure Joint (p : ShaFiniteness.F L → Prop) (q r h : Request P L) : Prop where
  left : q.On p
  right : r.On p
  cross : q.Cross r h

lemma Joint.mono (j : q.Joint p r h) {p' : ShaFiniteness.F L → Prop} (le : ∀ F, p F → p' F) :
    q.Joint p' r h :=
  ⟨j.left.mono le, j.right.mono le, j.cross⟩

lemma Joint.symm (j : q.Joint p r h) : r.Joint p q h :=
  ⟨j.right, j.left, fun F => (j.cross F).trans_eq (mul_comm ..)⟩

lemma On.joint_bare (hq : q.On p) (hr : r.On p) (Z : P.Swatch) :
    q.Joint p r (bare Z) := by
  refine ⟨hq, hr, fun F => ?_⟩
  rw [bare_snd, Finsupp.coe_zero, Pi.zero_apply, sq, zero_mul]
  exact mul_nonneg (hq.nonneg.2 F) (hr.nonneg.2 F)

lemma On.joint (hq : q.On p) (hr : r.On p) : q.Joint p r 0 :=
  hq.joint_bare hr 0

lemma joint_bare {X Y : P.Swatch} (hX : 0 ≤ X) (hY : 0 ≤ Y) (Z : P.Swatch) :
    Joint p (bare X) (bare Y) (bare Z) :=
  (on_bare hX).joint_bare (on_bare hY) Z

lemma joint_zero : Joint p (0 : Request P L) 0 0 := on_zero.joint on_zero

lemma joint_atom {F} (hF : p F) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c^2 ≤ a*b) :
    Joint p (atom F a : Request P L) (atom F b) (atom F c) := by
  refine ⟨on_atom hF ha, on_atom hF hb, fun G => ?_⟩
  by_cases e : F = G <;> simp [e, hc]

lemma Joint.add {q' r' h' : Request P L} (j : q.Joint p r h) (j' : q'.Joint p r' h') :
    Joint p (q+q') (r+r') (h+h') := by
  have hx := j.left.add j'.left
  have hy := j.right.add j'.right
  refine ⟨hx, hy, fun F => (sq_le_mul_iff (hx.nonneg.2 F) (hy.nonneg.2 F)).mpr fun s => ?_⟩
  have h1 := (sq_le_mul_iff (j.left.nonneg.2 F) (j.right.nonneg.2 F)).mp (j.cross F) s
  have h2 := (sq_le_mul_iff (j'.left.nonneg.2 F) (j'.right.nonneg.2 F)).mp (j'.cross F) s
  simp only [Prod.snd_add, Finsupp.add_apply]
  cash only [h1, h2]

lemma Joint.add_left (j : q.Joint p r h) {q' : Request P L} (hq : q'.On p) :
    Joint p (q+q') r h := by
  simpa only [add_zero] using j.add (hq.joint on_zero)

lemma Joint.add_right (j : q.Joint p r h) {r' : Request P L} (hr : r'.On p) :
    Joint p q (r+r') h :=
  (j.symm.add_left hr).symm

lemma Joint.scale_right (j : q.Joint p r h) {a : ℝ} (ha : 0 ≤ a) :
    Joint p q (a • r) (Real.sqrt a • h) := by
  refine ⟨j.left, j.right.smul ha, fun F => ?_⟩
  change (Real.sqrt a * h.2 F)^2 ≤ _ * (a * r.2 F)
  rw [mul_pow, Real.sq_sqrt ha, mul_left_comm (q.2 F)]
  exact mul_le_mul_of_nonneg_left (j.cross F) ha

lemma Joint.scale_left (j : q.Joint p r h) {a : ℝ} (ha : 0 ≤ a) :
    Joint p (a • q) r (Real.sqrt a • h) :=
  (j.symm.scale_right ha).symm

lemma joint_sum {α : Type*} {s : Finset α} {q r h : α → Request P L}
    (j : ∀ i ∈ s, Joint p (q i) (r i) (h i)) :
    Joint p (∑ i ∈ s, q i) (∑ i ∈ s, r i) (∑ i ∈ s, h i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using (joint_zero (P := P) (p := p))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (j i (by simp)).add (ih fun i hi' => j i (Finset.mem_insert_of_mem hi'))

lemma joint_ask {X Y : P.Swatch} (hX : 0 ≤ X) (hY : 0 ≤ Y) (Z : P.Swatch)
    {U : ι → ShaFiniteness.F L} (hU : ∀ i, p (U i)) {a b c : ι → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : ∀ i, c i ^ 2 ≤ a i * b i) :
    Joint p (ask X U a) (ask Y U b) (ask Z U c) := by
  rw [ask_eq, ask_eq, ask_eq]
  exact (joint_bare hX hY Z).add
    (joint_sum fun i _ => joint_atom (hU i) (ha i) (hb i) (hc i))

lemma Cross.support (j : q.Cross r h) : h.2.support ⊆ q.2.support := by
  intro F hF
  rw [Finsupp.mem_support_iff] at hF ⊢
  intro he
  have k := j F
  rw [he, zero_mul] at k
  exact hF (sq_eq_zero_iff.mp (k.antisymm (sq_nonneg _)))

lemma ask_support {s : Finset (ShaFiniteness.F L)} (hs : q.2.support ⊆ s)
    (e : ι ≃ s) :
    ask q.1 (fun i => (e i).val) (fun i => q.2 (e i)) = q := by
  rw [ask_eq, e.sum_comp (fun F => atom F.val (q.2 F))]
  rw [show (Finset.univ : Finset ↥s) = s.attach from rfl, Finset.sum_attach (f := fun F => atom F (q.2 F))]
  rw [← Finset.sum_subset hs]
  · exact q.repr.symm
  · intro F _ hF
    rw [Finsupp.notMem_support_iff.mp hF, atom_zero]

/-- Common finite ask representation; use with `ι := Fin n`. -/
lemma Joint.repr (j : q.Joint p r h) :
    ∃ (n : ℕ) (U : Fin n → ShaFiniteness.F L) (a b c : Fin n → ℝ),
      (∀ i, p (U i)) ∧ 0 ≤ a ∧ 0 ≤ b ∧ (∀ i, c i ^ 2 ≤ a i * b i) ∧
      ask q.1 U a = q ∧ ask r.1 U b = r ∧ ask h.1 U c = h := by
  classical
  let s := q.2.support ∪ r.2.support
  have hs (F) (hF : F ∈ s) : p F := (Finset.mem_union.mp hF).elim (j.left.good F) (j.right.good F)
  let e := (Fintype.equivFin ↥s).symm
  refine ⟨_, fun i => (e i).1, fun i => q.2 (e i), fun i => r.2 (e i), fun i => h.2 (e i),
    fun i => hs _ (e i).2, fun i => j.left.nonneg.2 (e i), fun i => j.right.nonneg.2 (e i),
    fun i => j.cross (e i), ?_, ?_, ?_⟩
  · exact ask_support Finset.subset_union_left e
  · exact ask_support Finset.subset_union_right e
  · exact ask_support (j.cross.support.trans Finset.subset_union_left) e

lemma On.repr (j : q.On p) :
    ∃ (n : ℕ) (U : Fin n → ShaFiniteness.F L) (a : Fin n → ℝ),
      (∀ i, p (U i)) ∧ 0 ≤ a ∧ ask q.1 U a = q := by
  obtain ⟨n,U,a,_,_,hU,ha,_,_,e,_⟩ := (j.joint on_zero).repr
  exact ⟨n,U,a,hU,ha,e⟩

lemma Joint.map {M : Type*} [RankLat M] {p' : ShaFiniteness.F M → Prop} {f : ShaFiniteness.F L → ShaFiniteness.F M}
    (j : q.Joint p r h) (hf : ∀ F, p F → p' (f F)) :
    Joint p' (Request.map f q) (Request.map f r) (Request.map f h) := by
  obtain ⟨_,_,_,_,_,hU,ha,hb,hc,e1,e2,e3⟩ := j.repr
  rw [← e1, ← e2, ← e3, map_ask, map_ask, map_ask]
  exact joint_ask j.left.nonneg.1 j.right.nonneg.1 _ (fun i => hf _ (hU i)) ha hb hc

lemma Joint.induct (j : q.Joint p r h)
    (R : Request P L → Request P L → Request P L → Prop)
    (basic : ∀ X Y Z : P.Swatch, 0 ≤ X → 0 ≤ Y → R (bare X) (bare Y) (bare Z))
    (single : ∀ F, p F → ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → c^2 ≤ a*b →
      R (atom F a) (atom F b) (atom F c))
    (add : ∀ q r h q' r' h', R q r h → R q' r' h' → R (q+q') (r+r') (h+h')) :
    R q r h := by
  obtain ⟨n,U,a,b,c,hU,ha,hb,hc,e1,e2,e3⟩ := j.repr
  rw [← e1, ← e2, ← e3, ask_eq, ask_eq, ask_eq]
  refine add _ _ _ _ _ _ (basic _ _ _ j.left.nonneg.1 j.right.nonneg.1) ?_
  induction (Finset.univ : Finset (Fin n)) using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, Finset.sum_empty]; exact basic 0 0 0 le_rfl le_rfl
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add _ _ _ _ _ _ (single _ (hU i) _ _ _ (ha i) (hb i) (hc i)) ih

end Request

namespace MatrixDegree

variable (D : MatrixDegree P L)

/-- Flag allowed for charges in the definition of EI (indicator). -/
def Ticket (F : ShaFiniteness.F L) : Prop := ∃ x, D.reg x ∧ ShaFiniteness.indic x = F

lemma ticket_indic {x} (h : D.reg x) : D.Ticket (ShaFiniteness.indic x) := ⟨x,h,rfl⟩

lemma Ticket.simple {D : MatrixDegree P L} {F} (h : D.Ticket F) : D.Simple F := by
  obtain ⟨x,hx,rfl⟩ := h
  exact D.simple_indic hx

variable {U : ι → L} {X Y : P.Swatch} {a b c : ι → ℝ}

lemma on_bid (hU : ∀ i, D.reg (U i)) (hX : 0 ≤ X) (ha : 0 ≤ a) :
    (bid X U a).On D.Ticket :=
  Request.on_ask hX (fun i => D.ticket_indic (hU i)) ha

lemma joint_bid (hU : ∀ i, D.reg (U i)) (hX : 0 ≤ X) (hY : 0 ≤ Y) (Z : P.Swatch)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : ∀ i, c i ^ 2 ≤ a i * b i) :
    (bid X U a).Joint D.Ticket (bid Y U b) (bid Z U c) :=
  Request.joint_ask hX hY Z (fun i => D.ticket_indic (hU i)) ha hb hc

end MatrixDegree

namespace Request

variable {D : MatrixDegree P L}

lemma On.simple (j : q.On D.Ticket) : q.On D.Simple :=
  j.mono fun _ h => h.simple

lemma On.regular (j : q.On D.Simple) : q.On D.Regular :=
  j.mono fun _ h => h.regular

lemma Joint.simple (j : q.Joint D.Ticket r h) : q.Joint D.Simple r h :=
  j.mono fun _ h => h.simple

lemma Joint.regular (j : q.Joint D.Simple r h) : q.Joint D.Regular r h :=
  j.mono fun _ h => h.regular

lemma Joint.repr_bid (j : q.Joint D.Ticket r h) :
    ∃ (n : ℕ) (U : Fin n → L) (a b c : Fin n → ℝ),
      (∀ i, D.reg (U i)) ∧ 0 ≤ a ∧ 0 ≤ b ∧ (∀ i, c i ^ 2 ≤ a i * b i) ∧
      bid q.1 U a = q ∧ bid r.1 U b = r ∧ bid h.1 U c = h := by
  obtain ⟨n,F,a,b,c,hF,ha,hb,hc,e⟩ := j.repr
  choose U hU h using hF
  refine ⟨n,U,a,b,c,hU,ha,hb,hc,?_⟩
  simpa only [bid, funext h] using e

lemma On.repr_bid (j : q.On D.Ticket) :
    ∃ (n : ℕ) (U : Fin n → L) (a : Fin n → ℝ),
      (∀ i, D.reg (U i)) ∧ 0 ≤ a ∧ bid q.1 U a = q := by
  obtain ⟨n,U,a,_,_,hU,ha,_,_,e,_⟩ := (j.joint on_zero).repr_bid
  exact ⟨n,U,a,hU,ha,e⟩

lemma On.change (j : q.On p) {X : P.Swatch} (hX : 0 ≤ X) : On p (X, q.2) :=
  ⟨⟨hX, j.nonneg.2⟩, j.good⟩

lemma Joint.change_left (j : q.Joint p r h) {X : P.Swatch} (hX : 0 ≤ X) :
    Joint p (X, q.2) r h :=
  ⟨j.left.change hX, j.right, j.cross⟩

lemma Joint.change_right (j : q.Joint p r h) {Y : P.Swatch} (hY : 0 ≤ Y) :
    Joint p q (Y, r.2) h :=
  ⟨j.left, j.right.change hY, j.cross⟩

lemma bare_remainder (q : Request P L) (X : P.Swatch) :
    ((X, q.2) : Request P L) + bare (q.1 - X) = q :=
  Prod.ext (add_sub_cancel _ _) (add_zero _)

end Request
end OAI.NumberTheory.BSD.Paints
