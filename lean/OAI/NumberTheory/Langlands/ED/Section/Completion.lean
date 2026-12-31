module

public import OAI.NumberTheory.Langlands.ED.Section.Deck
public import OAI.NumberTheory.Langlands.ED.CoreExtension
import OAI.NumberTheory.Langlands.ED.DomainBasic
import OAI.NumberTheory.Langlands.ED.Section.Deck.Efface
import OAI.NumberTheory.Langlands.ED.Section.High
import OAI.NumberTheory.Langlands.ED.Width.WidthCone

/-!
# Positive definite completion

We prove all widths in the positive definite completion give positive
lines. Work over the diagonal nonnegative domain. Its positive-line
monoid contains some ample translate of each width. Use square pencils
to show twice-squares lie in the "interior closure" (positive after
adding any positive ample multiple). Start from an ample translate;
iterating the pencil, the same offset works for *all* multiples of the
twice-square. Then rescale.

By decomposition into squares this suffices. Translate to the given domain.

Also: all lines are positive for the integer diagonal domain.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Section

open scoped Ac
open Division Division.Laws

variable {d : Type} [Fintype d] [Division] [Laws] {C : Ac} [Abel C]

lemma square_pair (J : Deck d C) (W) (x : d → GaussRat) :
    ShortExactA (bip.lift (J.line.map (sqS W x)) (J.line.map (sqT W x)))
      (bip.desc (-J.line.map (sqT (W + twice x) x)) (J.line.map (sqS (W + twice x) x))) := by
  apply J.power_square x 1 <;> simp [symbol_sqS, symbol_sqT]

section Diagonal

omit [Division] [Laws]

lemma ample_diag (d : Type) [Fintype d] : ample d = Width.diag (fun _ => 2) := by
  classical
  have h : (fun _ : d => (2:ℚ)) = ∑ i : d, Pi.single i 2 := by
    ext
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h, ← Width.diagLinear_apply, map_sum]
  simp [ample, axis_eq_diag, Width.diagLinear_apply]

lemma ample_positive (d : Type) [Fintype d] : (ample d).Positive := by
  rw [ample_diag, Width.positive_diag_iff]
  norm_num

def diagonal (d : Type) : Set (Width d) :=
  { W | ∃ x : d → ℚ, (∀ i, 0 ≤ x i) ∧ W = Width.diag x }

omit [Fintype d] in
lemma diagonal_zero : 0 ∈ diagonal d :=
  ⟨0,fun _ => le_rfl, Width.diag_zero.symm⟩

omit [Fintype d] in
lemma diagonal_add {U V} (hu : U ∈ diagonal d) (hv : V ∈ diagonal d) :
    U + V ∈ diagonal d := by
  obtain ⟨u,hu,rfl⟩ := hu
  obtain ⟨v,hv,rfl⟩ := hv
  exact ⟨u+v,fun i => add_nonneg (hu i) (hv i), (Width.diag_add _ _).symm⟩

omit [Fintype d] in
lemma diagonal_smul {U} (hu : U ∈ diagonal d) {q : ℚ} (hq : 0 ≤ q) :
    q • U ∈ diagonal d := by
  obtain ⟨u,hu,rfl⟩ := hu
  exact ⟨q • u,fun i => mul_nonneg hq (hu i), (Width.diag_smul _ _).symm⟩

lemma diagonal_ample {q : ℚ} (hq : 0 ≤ q) : q • ample d ∈ diagonal d :=
  diagonal_smul ⟨_, fun _ => by norm_num, ample_diag d⟩ hq

omit [Fintype d] in
lemma diagonal_front : Front (diagonal d) := by
  classical
  exact ⟨⟨_, diagonal_zero⟩, fun hu i =>
    diagonal_add hu ⟨Pi.single i 2,by intro; rw [Pi.single_apply]; split <;> norm_num, axis_eq_diag _⟩⟩

lemma integer_add {U V} (hu : U ∈ integerDiag d) (hv : V ∈ integerDiag d) :
    U + V ∈ integerDiag d := by
  obtain ⟨x,rfl⟩ := hu
  obtain ⟨y,rfl⟩ := hv
  refine ⟨x+y, ?_⟩
  rw [← Width.diag_add]
  congr 1
  ext
  simp

lemma integer_neg (n : ℕ) : -(n • ample d) ∈ integerDiag d := by
  refine ⟨fun _ => -(n*2), ?_⟩
  rw [ample_diag, ← Nat.cast_smul_eq_nsmul ℚ, ← neg_smul, ← Width.diag_smul]
  congr 1
  ext
  simp

lemma integer_front : Front (integerDiag d) := by
  classical
  refine ⟨⟨_, integer_neg 0⟩, fun hu i => integer_add hu ⟨Pi.single i 2, ?_⟩⟩
  rw [axis_eq_diag]
  congr 1
  ext
  rw [Pi.single_apply, Pi.single_apply]
  split <;> norm_num

end Diagonal

namespace Deck

variable {J : Deck d C}

lemma integer_all {X} (hx : J.vb X) : J.Pos (integerDiag d) X :=
  pos_all integer_front (fun n _ hw => integer_add (integer_neg n) hw) hx

def P (J : Deck d C) (W : Width d) : Prop := J.Pos (diagonal d) (J.line W)

variable {U V : Width d}

lemma P.add (hu : J.P U) (hv : J.P V) : J.P (U + V) := by
  change J.Pos _ _ at hu hv ⊢
  exact (hv.map (J.preserves (J.vb_line U)) (J.closed_pos _) (fun W hw => by
    have h := (hu.twist (fun _ hx => diagonal_add hw hx)).iso (J.mul W U)
    rw [add_comm] at h
    exact h.iso (J.mul U W).symm)).iso (J.mul U V)

lemma P.shrink (hu : J.P U) (q : ℚ) : J.P (q ^ 2 • U) := by
  obtain ⟨F,h,e⟩ := J.rescale q
  exact ((show J.Pos _ _ from hu).map h (J.closed_pos _) (fun W hw =>
    (Pos.line (diagonal_smul hw (sq_nonneg q))).iso (e W).some.symm)).iso (e U).some

lemma P.twice_iterate (hu : J.P U) {x} (hv : J.P (U + twice x)) (m : ℕ) :
    J.P (U + m • twice x) := by
  induction m using Nat.twoStepInduction with
  | zero => simpa
  | one => simpa
  | more m h k =>
    rw [succ_nsmul, ← add_assoc] at k
    rw [succ_nsmul, succ_nsmul, ← add_assoc, ← add_assoc]
    exact Pos.cok h diagonal_front (Pos.bip k k) (J.vb_line _) (square_pair J _ x)

def Inside (J : Deck d C) : AddSubmonoid (Width d) where
  carrier := { W | ∀ q : ℚ, 0 < q → J.P (q • ample d + W) }
  zero_mem' q h := by rw [add_zero]; exact Pos.line (diagonal_ample h.le)
  add_mem' := by
    intro U V hu hv q h
    have e : q • ample d + (U+V) = (q/2) • ample d + U + ((q/2) • ample d + V) := by module
    rw [e]
    exact P.add (hu _ (by positivity)) (hv _ (by positivity))

lemma twice_inside (J : Deck d C) (x) : twice x ∈ J.Inside := by
  intro q hq
  obtain ⟨n,hn⟩ := pos_high diagonal_front (J.vb_line (twice x))
  have h : J.P ((n:ℚ) • ample d + twice x) := by
    rw [Nat.cast_smul_eq_nsmul, add_comm]
    exact (hn _ (by rw [sub_self]; exact .zero)).iso (J.mul _ _)
  obtain ⟨m,hm⟩ := exists_nat_gt (max ((n:ℚ)/q) 1)
  have hm' := (le_max_right _ _).trans_lt hm
  have hm0 : 0 < (m:ℚ) := by linarith
  have le : (n:ℚ) ≤ (m:ℚ)^2 * q := by
    rw [← div_le_iff₀ hq]
    exact le_trans ((le_max_left _ _).trans hm.le) (by nlinarith)
  have grow : J.P (((m:ℚ)^2 * q) • ample d + (m ^ 2) • twice x) := by
    have e := P.add (J := J) (Pos.line (diagonal_ample (sub_nonneg.mpr le)))
      (P.twice_iterate (Pos.line (diagonal_ample (Nat.cast_nonneg n))) h (m^2))
    rwa [← add_assoc, ← add_smul, sub_add_cancel] at e
  have a := grow.shrink (m:ℚ)⁻¹
  rw [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow, mul_smul, ← smul_add, inv_pow,
    inv_smul_smul₀ (by positivity : (m:ℚ)^2 ≠ 0)] at a
  exact a

lemma sq_inside (J : Deck d C) (x) : Width.sq x ∈ J.Inside := by
  have h := J.twice_inside ((1/2:ℚ) • x)
  convert J.Inside.add_mem h h using 1
  rw [twice, Width.sq_smul]
  module

end Deck

def SplitSquares (d : Type) : Prop :=
  ∀ W : Width d, W.Nonneg → W ∈ AddSubmonoid.closure (Set.range Width.sq)

lemma completed_pos (J : Deck d C) (sp : SplitSquares d) {D} (hd : IsDomain D)
    {V} (hv : V ∈ completed D) :
    J.Pos D (J.line V) := by
  rcases hv with h | ⟨W,hw,h⟩
  · exact .line h
  obtain ⟨q,hq,p⟩ := h.exists_sub_smul (ample d)
  have le : AddSubmonoid.closure (Set.range Width.sq) ≤ J.Inside := by
    rw [AddSubmonoid.closure_le]
    rintro _ ⟨x,rfl⟩
    exact J.sq_inside x
  have pos : J.Pos (diagonal d) (J.line (V-W)) := by
    have a := le (sp _ p.nonneg) q hq
    rwa [add_sub_cancel] at a
  have t (X) (hx : X ∈ diagonal d) : W+X ∈ D := by
    obtain ⟨x,hx,rfl⟩ := hx
    exact hd.add_diag hw x hx
  simpa using (pos.twist t).iso (J.mul _ _)

theorem completed_same (J : Deck d C) (sp : SplitSquares d) {D} (hd : IsDomain D) :
    J.Pos (completed D) = J.Pos D := by
  ext M
  exact ⟨fun h => h.subset (J.closed_pos _) (fun _ => completed_pos J sp hd),
    fun h => h.subset (J.closed_pos _) (fun _ hw => .line (.inl hw))⟩

theorem pos_eq_vb (J : Deck d C) {D} (hd : integerDiag d ⊆ D) :
    J.Pos D = J.vb := by
  ext M
  exact ⟨fun h => h.vb, fun h => (Deck.integer_all h).subset (J.closed_pos _)
    (fun _ hw => .line (hd hw))⟩

theorem pos_univ (J : Deck d C) : J.Pos Set.univ = J.vb :=
  pos_eq_vb J (Set.subset_univ _)

/-- All sufficiently positive diagonal twists. -/
theorem high_diagonal (J : Deck d C) {D} (hd : IsDomain D) {M} (hm : J.vb M) :
    ∃ c : ℚ, ∀ x : d → ℚ, (∀ i, c ≤ x i) →
      J.Pos D (J.tensor M (J.line (Width.diag x))) := by
  obtain ⟨n,h⟩ := Deck.pos_high (D := D) ⟨hd.nonempty, hd.axis⟩ hm
  let y : d → ℚ := (n:ℚ) • fun _ => 2
  have p := h (Width.diag y) (by
    dsimp only [y]
    rw [Width.diag_smul, Nat.cast_smul_eq_nsmul, ample_diag, sub_self]
    exact .zero)
  refine ⟨n * 2, fun x hx => ?_⟩
  let W := Width.diag (x - y)
  have t : ∀ V ∈ D, W + V ∈ D :=
    fun V hv => add_comm V W ▸ hd.add_diag hv (x-y) (fun i => sub_nonneg.mpr (hx i))
  have eq : W + Width.diag y = Width.diag x := by rw [← Width.diag_add, sub_add_cancel]
  rw [← eq]
  exact ((p.twist t).iso ((J.exchange M (J.line W)).app _)).iso
    ((J.tensor M).iso (J.mul W _))

end OAI.NumberTheory.Langlands.ED.Section
