module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Exhaust
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Buy

/-! # Cells and simple profiles -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk


open Filter OAI.NumberTheory.RankCircuits Spectrum Momentum MeasureTheory
open scoped RealInnerProductSpace Pointwise

open Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Scene} {p : Nat.Primes} {α : Type}


/-! ### Cut induction -/

/-- Cell U has been resolved (inside/outside) on V. -/
def Resolves (U V : Set E) := V ⊆ U ∨ Disjoint V U

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma Resolves.mono {U V W : Set E} (h : Resolves U V) (s : W ⊆ V) :
    Resolves U W :=
  h.imp s.trans (fun g => g.mono_left s)


/-- Combine properties by cuts. -/
def ByCut (P : Set E → Prop) :=
  ∀ (V : Set E) u b, IsCut V u b →
    P (V ∩ half u b) → P (V ∩ half (-u) (-b)) → P V


lemma ByCut.on {P Q : Set E → Prop} (h : ByCut P)
    (m : ∀ ⦃V W⦄, Q V → W ⊆ V → Q W) :
    ByCut (fun V => Q V → P V) :=
  fun V u b ok l r q => h V u b ok (l (m q Set.inter_subset_left))
    (r (m q Set.inter_subset_left))


lemma ByCut.one {P : Set E → Prop} (h : ByCut P) {U : Set E} (c : IsCell U)
    (base : ∀ V, IsCell V → Resolves U V → P V) :
    ∀ V, IsCell V → P V := by
  induction c with
  | univ => exact fun V i => base V i (.inl (Set.subset_univ _))
  | empty => exact fun V i => base V i (.inr (by simp))
  | @cut U c u b hu hb ih =>
    apply ih
    intro V i r
    rcases r with s|d
    · have ok : IsCut V u b := ⟨i,hu,fun h => hb (s h)⟩
      apply h V u b ok
      · exact base _ ok.left (.inl (Set.inter_subset_inter_left _ s))
      · apply base _ ok.flip.left
        refine .inr (Set.disjoint_left.mpr ?_)
        rintro q ⟨-,l⟩ ⟨-,r⟩
        simp only [mem_half, inner_neg_left, neg_lt_neg_iff] at l r
        exact l.not_gt r
    · exact base V i (.inr (d.mono_right Set.inter_subset_left))


def Homogeneous (l : List (Block E)) (V : Set E) :=
  ∀ b ∈ l, Resolves b.U V


lemma ByCut.blocks {P : Set E → Prop} (h : ByCut P) (l : List (Block E))
    (base : ∀ V, IsCell V → Homogeneous l V → P V) :
    ∀ V, IsCell V → P V := by
  induction l generalizing P with
  | nil => exact fun V i => base V i (by simp [Homogeneous])
  | cons b l ih =>
    refine h.one b.region (ih (P:=fun V => Resolves b.U V → P V) (h.on (fun _ _ => Resolves.mono)) ?_)
    exact fun V i r e => base V i (List.forall_mem_cons.mpr ⟨e,r⟩)


lemma homogeneous_cons (b : Block E) (l : List (Block E)) (V) :
    Homogeneous (b :: l) V ↔ Resolves b.U V ∧ Homogeneous l V :=
  List.forall_mem_cons

lemma homogeneous_append (l m : List (Block E)) (V) :
    Homogeneous (l ++ m) V ↔ Homogeneous l V ∧ Homogeneous m V := by
  simp [Homogeneous, or_imp, forall_and]


lemma Homogeneous.profile_eq {l : List (Block E)} {V} (h : Homogeneous l V)
    {q r} (hq : q ∈ V) (hr : r ∈ V) : profile l q = profile l r := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨s,t⟩ := (homogeneous_cons ..).mp h
    simp only [profile, ih t]
    rcases s with s|d
    · simp [s hq,s hr]
    · simp [Set.disjoint_left.mp d hq, Set.disjoint_left.mp d hr]


lemma profile_zero (l : List (Block E)) : profile l 0 = 0 :=
  le_antisymm (simpleProfile_le le_rfl (fun b _ hb => (b.away hb).elim)) (profile_nonneg ..)


/-! ### Simple on a cell -/

def part (F : Frame S) (x : F.M) (f : α → Ainf p) (k : ℕ)
    (l : List (Block F.M)) (V : Set F.M) : Ledger S p α :=
  stamp S p (F.site x) f +
    (l.map fun b => cell F x f k (b.U ∩ V) b.a).sum


section
variable (F : Frame S) (x : F.M) (f : α → Ainf p) (k : ℕ)
variable (l : List (Block F.M)) (V : Set F.M)

@[simp] lemma part_univ :
    part F x f k l Set.univ = simple F x f k l := by simp [part,simple]

@[simp] lemma part_nil :
    part F x f k [] V = stamp S p (F.site x) f := by simp [part]

@[simp] lemma part_cons (b) :
    part F x f k (b :: l) V =
      cell F x f k (b.U ∩ V) b.a + part F x f k l V := by
  simp [part,add_left_comm]

@[simp] lemma simple_nil : simple F x f k [] = stamp S p (F.site x) f := by simp [simple]

@[simp] lemma simple_cons (b) :
    simple F x f k (b :: l) =
      cell F x f k b.U b.a + simple F x f k l := by
  simp [simple,add_left_comm]


variable [Finite α] [Nonempty α]

instance : Token (part F x f k l V) := by
  induction l with
  | nil => rw [part_nil]; infer_instance
  | cons b l ih => rw [part_cons]; infer_instance

instance : Token (simple F x f k l) := by rw [← part_univ]; infer_instance


lemma simple_append (m) :
    simple F x f k (l ++ m) = simple F x f k l + simple F x f k m := by
  simp only [simple, List.map_append,List.sum_append]
  rw [add_add_add_comm (stamp ..) _ (stamp ..), token_sq]


lemma stamp_le_simple :
    stamp S p (F.site x) f ≤ simple F x f k l := by
  induction l with
  | nil => simp
  | cons b l ih => rw [simple_cons]; buy [ih]


variable {V} [CellAPI]

lemma part_cut {u b} (h : IsCut V u b) :
    part F x f k l V =
      part F x f k l (V ∩ half u b) +
      part F x f k l (V ∩ half (-u) (-b)) := by
  induction l with
  | nil => simp only [part_nil,token_sq]
  | cons r l ih =>
    rw [part_cons, part_cons, part_cons, ih,
      (r.sane.inter h.cell).laws.cut x f k _ h.dir b,
      Set.inter_assoc, Set.inter_assoc, add_add_add_comm]


lemma cell_max (h : Away V) (a b : ℝ) :
    cell F x f k V (max a b) =
      cell F x f k V a + cell F x f k V b := by
  rcases le_total a b with e|e
  · rw [max_eq_right e, add_comm]
    exact (free_iff.mpr (h.laws.mono x f k (e.trans (le_posPart _)))).eq.symm
  · rw [max_eq_left e]
    exact (free_iff.mpr (h.laws.mono x f k (e.trans (le_posPart _)))).eq.symm


@[simp] lemma cell_empty (a : ℝ) :
    cell F x f k ∅ a = stamp S p (F.site x) f :=
  Away.empty.laws.empty _ _ _ _ rfl


lemma part_trivial (d : ∀ b ∈ l, Disjoint V b.U) :
    part F x f k l V = stamp S p (F.site x) f := by
  induction l with
  | nil => simp
  | cons b l ih =>
    obtain ⟨db,dl⟩ := List.forall_mem_cons.mp d
    rw [part_cons, ih dl, Set.disjoint_iff_inter_eq_empty.mp db.symm,
      cell_empty, token_sq]


@[simp] lemma part_empty :
    part F x f k l ∅ = stamp S p (F.site x) f :=
  part_trivial _ _ _ _ _ (by simp)


lemma part_center (h : Homogeneous l V) (h0 : 0 ∈ V) :
    part F x f k l V = stamp S p (F.site x) f :=
  part_trivial _ _ _ _ _ fun b hb => (h b hb).resolve_left
    (fun s => b.away (s h0))


lemma part_homogeneous (h : Homogeneous l V) (a : Away V)
    {q} (hq : q ∈ V) :
    part F x f k l V = cell F x f k V (profile l q) := by
  induction l with
  | nil => simpa [profile] using (a.laws.zero x f k).symm
  | cons b l ih =>
    obtain ⟨s,t⟩ := (homogeneous_cons ..).mp h
    simp only [part_cons, ih t, profile, cell_max F x f k a]
    rcases s with s|d
    · rw [Set.indicator_of_mem (s hq), Set.inter_eq_self_of_subset_right s]
    · rw [Set.indicator_of_notMem (Set.disjoint_left.mp d hq),
        Set.disjoint_iff_inter_eq_empty.mp d.symm,
        cell_empty, a.laws.zero]

end


/-! ### Cellwise payment -/

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma integral_cut {g : E → ℝ} (i : Integrable g (Λ E))
    {V u b} (h : IsCut V u b) :
    (∫ q in V, g q ∂Λ E) =
      (∫ q in V ∩ half u b, g q ∂Λ E) +
      (∫ q in V ∩ half (-u) (-b), g q ∂Λ E) := by
  have v := h.cell.isOpen.measurableSet
  have l := h.left.isOpen.measurableSet
  have r := h.flip.left.isOpen.measurableSet
  rw [← integral_indicator v, ← integral_indicator l, ← integral_indicator r,
    ← integral_add (i.indicator l) (i.indicator r)]
  apply integral_congr_ae
  filter_upwards [ae_inner_ne h.dir b] with q hq
  by_cases hv : q ∈ V
  · rcases hq.lt_or_gt with e|e
    · simp [Set.indicator, hv, e, e.not_gt]
    · simp [Set.indicator, hv, e, e.not_gt]
  · simp [Set.indicator, hv]


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
def Splittable {A : Type*} [Add A] (x : Set E → A) :=
  ∀ ⦃V u b⦄, IsCut V u b →
    x V = x (V ∩ half u b) + x (V ∩ half (-u) (-b))


lemma pay_parts {A : Type*} [AddCommMonoid A] [PartialOrder A] [IsOrderedAddMonoid A]
    [Purse A]
    (l : List (Block E))
    {x y : Set E → A} (sx : Splittable x) (sy : Splittable y)
    {g : E → ℝ} (i : Integrable g (Λ E)) (g0 : g 0 = 0)
    (const : ∀ V, IsCell V → Homogeneous l V →
      ∀ q ∈ V, ∀ r ∈ V, g q = g r)
    (nil : y ∅ ≤ x ∅)
    (center : ∀ V, IsCell V → Homogeneous l V → 0 ∈ V → y V ≤ x V)
    (away : ∀ V, Away V → Homogeneous l V → ∀ q ∈ V,
      y V ≤ x V + cash (g q * (Λ E).real V)) :
    y Set.univ ≤ x Set.univ + cash (∫ q, g q ∂Λ E) := by
  have h : ByCut (fun V => y V ≤ x V + cash (∫ q in V, g q ∂Λ E)) := by
    intro V u b ok p r
    rw [sy ok, sx ok, integral_cut i ok, map_add,
      add_add_add_comm (x _) (x _)]
    exact add_le_add p r
  rw [← setIntegral_univ]
  refine h.blocks l ?_ _ .univ
  intro V v t
  have bill (q) (hq : q ∈ V) :
      (∫ r in V, g r ∂Λ E) = g q * (Λ E).real V := by
    rw [setIntegral_congr_fun v.isOpen.measurableSet
         (show V.EqOn g (fun _ => g q) from fun _ hr => const V v t _ hr _ hq),
        setIntegral_const, smul_eq_mul, mul_comm]

  by_cases h0 : 0 ∈ V
  · simpa [bill 0 h0,g0] using center V v t h0
  rcases V.eq_empty_or_nonempty with e|⟨q,hq⟩
  · simpa [e] using nil
  rw [bill q hq]
  exact away V ⟨v,h0⟩ t q hq


variable [Finite α] [Nonempty α] [CellAPI]


lemma simple_pay (F : Frame S) (x : F.M) (f : α → Ainf p) (k)
    (l m : List (Block F.M)) :
    simple F x f k l ≤ simple F x f k m +
      cash (k * ∫ q, (profile l q - profile m q)⁺ ∂Λ _) := by
  rw [← part_univ, ← part_univ, ← integral_const_mul]
  refine pay_parts (l ++ m) (fun _ _ _ => part_cut F x f k _) (fun _ _ _ => part_cut F x f k _)
    (((profile_int l).sub (profile_int m)).pos_part.const_mul _)
    (by simp [profile_zero]) ?_ (by simp) ?_ ?_
  · intro V v hom q hq r hr
    obtain ⟨hl,hm⟩ := (homogeneous_append ..).mp hom
    simp only [hl.profile_eq hq hr, hm.profile_eq hq hr]
  · intro V v hom h0
    obtain ⟨hl,hm⟩ := (homogeneous_append ..).mp hom
    rw [part_center _ _ _ _ _ hl h0, part_center _ _ _ _ _ hm h0]
  · intro V a hom q hq
    obtain ⟨hl,hm⟩ := (homogeneous_append ..).mp hom
    rw [part_homogeneous _ _ _ _ _ hl a hq, part_homogeneous _ _ _ _ _ hm a hq]
    have b := a.laws.pay x f k (profile m q) (profile l q)
    rw [posPart_eq_self.mpr (profile_nonneg l q),
        posPart_eq_self.mpr (profile_nonneg m q)] at b
    exact (le_add_of_nonneg_left (token_nn _)).trans b
