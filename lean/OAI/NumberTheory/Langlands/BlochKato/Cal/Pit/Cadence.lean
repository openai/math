module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Glyph

/-!
# Glyph identities

Numerical heart of LR correspondence, just in signals. A single
Cayley–Hamilton recurrence for every glyph will take care both of
axis emission to negative arcs and of medium transfer to bounded
arcs.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
open _root_.Filter


variable {μ : Mission} {k m n : ℕ}

section
variable (f g : Point μ k)

lemma twist_rpm (e : ℕ) : twist (-(e:ℤ)) f = rpm f ^ e := by
  rw [twist_neg,twist_nat]

lemma rpm_cancel (d : ℕ) :
    rpm f ^ d * twist d f = 1 := by
  rw [← twist_rpm, ← twist_add,neg_add_cancel,twist_zero]

lemma shift_factor (d e : ℕ) :
    twist (-(e:ℤ)) (f*g) * twist ((d:ℤ)+e) g = rpm f ^ e * twist d g := by
  rw [map_mul, twist_rpm, mul_assoc, ← twist_add, add_left_comm, neg_add_cancel, add_zero]

/-- H → D. -/
lemma etch_id (r) (d e : ℤ) :
    colPin (1 : Tabloid (rank μ r) (Sig μ.D k)) *
        (primary none (d+e)).mark g =
      (burin r e).mark g * (primary r d).mark g := by
  rw [primary_none,mul_crest,burin_mark,primary_mark,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← colPin_mul, ← map_mul, inv_mul_cancel, map_one,
    ← twist_add, add_comm]

/-- D → T in terms of axis map. -/
lemma brush_id (r) (e : ℤ) :
    (brush r e).mark (f*g) * (burin r e).mark g =
      (brush r e).mark f := by
  rw [brush_mark,burin_mark,brush_mark,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    ← opPin_mul,← map_mul,mul_inv_cancel_right,map_mul,mul_assoc,← twist_add,
    neg_add_cancel,twist_zero,mul_one]

lemma pulse_id (r) (d e : ℕ) :
    (pulse μ _ e).mark (f*g) * (primary r ((d:ℤ)+e)).mark g =
      rpm f ^ e • (primary r d).mark g := by
  rw [pulse_mark,primary_mark,primary_mark,Matrix.smul_mul,Matrix.one_mul,
    smul_smul,shift_factor,mul_smul]

/-- Spectral trace price. -/
def bill (f : Point μ k) (r) (e : ℕ) :=
  rpm f ^ e * (plate r f⁻¹).trace

lemma chirp_id (r) (d e : ℕ) :
    (chirp r e).mark (f*g) * (primary r ((d:ℤ)+e)).mark g =
      bill f r e • (primary none d).mark g := by
  have tr : (plate r (f*g)⁻¹ * plate r g).trace = (plate r f⁻¹).trace := by
    rw [Matrix.trace_mul_comm, ← map_mul, mul_inv_rev, mul_inv_cancel_left]
  rw [chirp_mark,primary_mark,primary_none,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,shift_factor,row_mul_colPin,tr,bill,crest,
    smul_smul,smul_smul,mul_right_comm]

lemma fax_id (r) (e : ℕ) :
    (chirp r e).mark (f*g) * (primary r e).mark g =
      crest 1 (bill f r e) := by
  have h := chirp_id f g r 0 e
  rw [Nat.cast_zero,zero_add,primary_none,twist_zero,crest,one_smul] at h
  exact h

end

abbrev jump (i : Fin n) : ℕ := i.val + 1

lemma ch_top {R : Type} [CommRing R] [Nontrivial R] (A : Tabloid n R) :
    A ^ n = ∑ i : Fin n, (-chord A (jump i)) • A ^ (n - jump i) := by
  have d := A.charpoly_natDegree_eq_dim
  rw [Fintype.card_fin] at d
  have h := A.aeval_self_charpoly
  have e := A.charpoly_monic.coeff_natDegree
  rw [d] at e
  rw [Polynomial.aeval_eq_sum_range,d,Finset.sum_range_succ,e,one_smul,
    ← Finset.sum_range_reflect,← Fin.sum_univ_eq_sum_range] at h
  rw [eq_neg_of_add_eq_zero_right h,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [neg_smul,chord,show n - 1 - i.val = n - jump i by unfold jump; omega]

lemma ch_rotation (r : Face μ) (f : Point μ k) :
    (1 : Tabloid (rank μ r) (Sig μ.D k)) =
      ∑ i : Fin (rank μ r), (-chord (plate r f⁻¹) (jump i)) • plate r (f ^ jump i) := by
  have h : plate r f⁻¹ ^ rank μ r * plate r (f ^ rank μ r) = 1 := by
    rw [← map_pow, ← map_mul, inv_pow, inv_mul_cancel, map_one]
  rw [← h,ch_top,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mul, ← map_pow, ← map_mul]
  have e : f⁻¹ ^ (rank μ r - jump i) * f ^ rank μ r = f ^ jump i := by
    rw [inv_pow,inv_mul_eq_iff_eq_mul,← pow_add,Nat.sub_add_cancel i.isLt]
  rw [e]

def tailNote (r : Face μ) (s : Turn) (h : Point μ k) (i : Fin (rank μ r)) :=
  chord (plate r (s.flip h)⁻¹) (jump i)

lemma rotate (r : Face μ) (s : Turn) (h g : Point μ k) :
    plate r (s.flip g) =
      ∑ i : Fin (rank μ r),
        (-tailNote r s h i) • plate r (s.flip (h ^ jump i * g)) := by
  cases s with
  | face =>
    change plate r g = _
    calc
      _ = 1 * plate r g := (one_mul _).symm
      _ = _ := by
        rw [ch_rotation r h,Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Matrix.smul_mul,← map_mul]; rfl
  | back =>
    change plate r g⁻¹ = _
    calc
      _ = plate r g⁻¹ * 1 := (mul_one _).symm
      _ = _ := by
        rw [ch_rotation r h⁻¹,Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Matrix.mul_smul,← map_mul,inv_pow, ← mul_inv_rev]; rfl

namespace Glyph

variable (G : Glyph μ m n)

/-- Recurrence coefficient with N total rpm/d per shift. -/
def amount (N d : ℕ) (f h : Point μ k) (i : Fin (rank μ G.r)) :=
  -(rpm f ^ (N - d * jump i) * tailNote G.r G.s h i)

lemma recurrence {N d} (b : d * rank μ G.r ≤ N) (f h g : Point μ k)
    (a : twist G.c h = rpm f ^ d) :
    rpm f ^ N • G.mark g =
      ∑ i : Fin (rank μ G.r), G.amount N d f h i • G.mark (h ^ jump i * g) := by
  unfold mark
  conv_lhs =>
    rw [rotate _ _ h g,map_sum,Finset.smul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  rw [amount,map_mul,map_pow,a,← pow_mul]
  conv_lhs => rw [← Nat.sub_add_cancel (show d * jump i ≤ N from (Nat.mul_le_mul_left d i.isLt).trans b),
    pow_add]
  ring

end Glyph

/-- Amounts payable along spectral steps (or inverses). -/
lemma Notes.amount {f : ∀ k, Point μ k} (h : Notes f)
    (G : Glyph μ m n) (v : Turn)
    {N d} (b : d * rank μ G.r + μ.d ≤ N)
    (i : Fin (rank μ G.r)) :
    Priced (fun k => G.amount N d (f k) (v.flip (f k)) i) := by
  have e : ∃ s : Turn, ∀ k, (G.s.flip (v.flip (f k)))⁻¹ = s.flip (f k) := by
    cases G.s <;> cases v
    · exact ⟨.back,fun _ => rfl⟩
    · exact ⟨.face,fun _ => inv_inv _⟩
    · exact ⟨.face,fun _ => inv_inv _⟩
    · exact ⟨.back,fun _ => inv_inv _⟩
  obtain ⟨s,e⟩ := e
  have l : μ.d ≤ N - d*jump i := by
    have : d*jump i ≤ d*rank μ G.r := Nat.mul_le_mul_left d i.isLt
    omega
  simp only [Glyph.amount,tailNote,e]
  refine more s G.r i l
where
  more (s : Turn) (r : Face μ) (i : Fin (rank μ r)) {u}
      (l : μ.d ≤ u) :
      Priced (fun k => -(rpm (f k) ^ u * chord (plate r (s.flip (f k))) (jump i))) := by
    cases r with
    | some r => exact (h.plus s r i.isLt l).neg
    | none =>
      refine (h.trace none l).congr (.of_forall fun _ => ?_)
      have e : jump i = 1 := by
        have : i.val < 1 := i.isLt
        unfold jump; omega
      rw [e,trace_chord,mul_neg,plate_none,plate_none]

/-- Axis LR. To send D → T, need to cover axis Duo from the aid.
To send aid → T here, we pay from the shifted inputs. -/
lemma axis_id (f g : Point μ k)
    (r : Face μ) {e : ℕ} (b : μ.d * rank μ r ≤ e) :
    (brush r e).mark f * (primary r μ.d).mark g =
      ∑ i : Fin (rank μ r),
        (primary r μ.d).amount (e+μ.d) μ.d f f⁻¹ i •
          (primary r μ.d).mark (f⁻¹ ^ i.val * g) := by
  calc
    _ = rpm f ^ (e+μ.d) • (primary r μ.d).mark (f*g) := by
      rw [brush_mark,primary_mark,primary_mark,Matrix.smul_mul,Matrix.mul_smul,
        smul_smul,smul_smul, ← colPin_mul, ← map_mul]
      rw [twist_rpm,pow_add, map_mul (twist _),
        mul_assoc, ← mul_assoc (rpm f ^ μ.d), rpm_cancel, one_mul]
    _ = _ := by
      have s : twist (μ := μ) μ.d f⁻¹ = rpm f ^ μ.d := twist_nat _ _
      rw [(primary r μ.d).recurrence (b.trans (Nat.le_add_right ..)) f f⁻¹ _ s]
      exact Finset.sum_congr rfl fun i _ => by rw [jump,pow_succ,mul_assoc,inv_mul_cancel_left]

namespace Glyph

variable (G : Glyph μ m n)

abbrev total (e : ℕ) := e * rank μ G.r + μ.d

/-- Medium LR. -/
lemma flag_id (f g : Point μ k) {p} (h : Flag 0 p f)
    {e : ℕ} (l : G.c = -(e : ℤ)) :
    (p.val ^ G.total e : ℕ) • G.mark g =
      ∑ i : Fin (rank μ G.r),
        G.amount (G.total e) e f f i • G.mark (f ^ jump i * g) := by
  rw [← G.recurrence (Nat.le_add_right ..) f f g (by rw [l,twist_rpm]),
    h.rpm_prime,← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

end Glyph


end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
