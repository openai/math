module
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Wide

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open scoped Classical


variable {I J K P S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable [AddCommGroup P] [PartialOrder P]

/-- Index for one entry per unordered pair, given an order on the axes. -/
@[ext]
structure UpperPair (I : Type*) [LT I] where
  i : I
  j : I
  lt : i < j

section
variable [LinearOrder I]

namespace UpperPair

theorem ne (p : UpperPair I) : p.i ≠ p.j := p.lt.ne

instance : DecidableEq (UpperPair I) := fun p q =>
  decidable_of_iff (p.i = q.i ∧ p.j = q.j) ⟨fun h => UpperPair.ext h.1 h.2,by rintro rfl; simp⟩

instance [Fintype I] : Fintype (UpperPair I) :=
  Fintype.ofInjective (fun p => (p.i,p.j)) (fun _ _ h =>
    UpperPair.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)

instance [Finite I] : Finite (UpperPair I) :=
  letI := Fintype.ofFinite I
  inferInstance

end UpperPair

namespace SeamTuple

def ofUpper (x : UpperPair I → S) : SeamTuple I S where
  atPair i j :=
    if h : i < j then x ⟨i,j,h⟩ else if h : j < i then rev (x ⟨j,i,h⟩) else 0
  diagonal _ := by simp
  symm i j := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [h,h.not_gt]
    · simp
    · simp [h,h.not_gt]

@[simp] theorem ofUpper_lt (x : UpperPair I → S) {i j} (h : i < j) :
    ofUpper x i j = x ⟨i,j,h⟩ := by simp [ofUpper,h]

@[simp] theorem ofUpper_gt (x : UpperPair I → S) {i j} (h : j < i) :
    ofUpper x i j = rev (x ⟨j,i,h⟩) := by simp [ofUpper,h,h.not_gt]
@[simp] theorem ofUpper_pair (x : UpperPair I → S) (p : UpperPair I) :
    ofUpper x p.i p.j = x p := ofUpper_lt _ p.lt

variable {s t : SeamTuple I S}

theorem le_iff_upper : s ≤ t ↔ ∀ p : UpperPair I, s p.i p.j ≤ t p.i p.j := by
  refine ⟨fun h _ => h _ _,fun h i j => ?_⟩
  rcases lt_trichotomy i j with h'|rfl|h'
  · exact h ⟨_,_,h'⟩
  · simp
  · rw [← s.symm, ← t.symm,rev_le_rev]
    exact h ⟨_,_,h'⟩

theorem ext_upper (h : ∀ p : UpperPair I, s p.i p.j = t p.i p.j) : s = t :=
  le_antisymm (le_iff_upper.mpr fun _ => (h _).le) (le_iff_upper.mpr fun _ => (h _).ge)

theorem null_iff_upper [Apart S] [Nulls S] [SeamSite S] :
    s.Null ↔ ∀ p : UpperPair I, s p.i p.j ∈ nulls S := by
  refine ⟨fun h _ => h _ _,fun h i j => ?_⟩
  rcases lt_trichotomy i j with h'|rfl|h'
  · exact h ⟨_,_,h'⟩
  · simp
  · rw [← s.symm, rev_mem_nulls_iff]
    exact h ⟨_,_,h'⟩

theorem ofUpper_inverse (s : SeamTuple I S) :
    ofUpper (fun p => s p.i p.j) = s :=
  ext_upper (fun _ => ofUpper_pair _ _)

theorem pair_upper_zero {p q : UpperPair I} (h : p ≠ q) (x : S) :
    pair p.i p.j x q.i q.j = 0 := by
  refine pair_outside _ (fun e => h (UpperPair.ext e.1.symm e.2.symm)) ?_
  intro e
  exact p.lt.not_gt (by simpa [e.1,e.2] using q.lt)

theorem sum_pair_upper (x : UpperPair I → S) (u : Finset (UpperPair I)) (p : UpperPair I) :
    (∑ q ∈ u, pair q.i q.j (x q)) p.i p.j =
      if p ∈ u then x p else 0 := by
  rw [sum_apply]
  split
  · next h =>
      rw [Finset.sum_eq_single_of_mem p h (fun _ _ e => pair_upper_zero e _),
        pair_left p.ne]
  · next h =>
      exact Finset.sum_eq_zero (fun _ hq => pair_upper_zero (by rintro rfl; contradiction) _)

theorem ofUpper_sum_pair [Fintype I] (x : UpperPair I → S) :
    ofUpper x = ∑ p, pair p.i p.j (x p) := by
  refine ext_upper (fun _ => ?_)
  rw [ofUpper_pair,sum_pair_upper,_root_.ite_eq_left (Finset.mem_univ _)]

theorem sum_pair_eq [Fintype I] (s : SeamTuple I S) :
    ∑ p : UpperPair I, pair p.i p.j (s p.i p.j) = s :=
  (ofUpper_sum_pair _).symm.trans (ofUpper_inverse _)

end SeamTuple

end
namespace SeamTuple

instance [IsDirectedOrder S] : IsDirectedOrder (SeamTuple I S) := by
  let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  constructor
  intro s t
  choose u hu hv using (fun p : UpperPair I => exists_ge_ge (s p.i p.j) (t p.i p.j))
  refine ⟨ofUpper u,le_iff_upper.mpr (fun p => ?_),le_iff_upper.mpr (fun p => ?_)⟩
  · rw [ofUpper_pair]; exact hu _
  · rw [ofUpper_pair]; exact hv _

variable [Apart S] [Nulls S] [SeamSite S] [IsOrderedAddMonoid S]

theorem exists_null_ge (s : SeamTuple I S) : ∃ t, s ≤ t ∧ t.Null := by
  let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  choose x hx h using (fun p : UpperPair I => SeamSite.exists_null_ge (s p.i p.j))
  refine ⟨ofUpper x,le_iff_upper.mpr (fun p => ?_),null_iff_upper.mpr (fun p => ?_)⟩
  · rw [ofUpper_pair]; exact h _
  · rw [ofUpper_pair]; exact hx _

theorem exists_null_le (s : SeamTuple I S) : ∃ t, t ≤ s ∧ t.Null := by
  obtain ⟨_,h,hn⟩ := exists_null_ge (-s)
  exact ⟨_,neg_le.mp h,hn.neg⟩

end SeamTuple
namespace Twist

instance [IsDirectedOrder P] [IsDirectedOrder S] : IsDirectedOrder (Twist I P S) := by
  constructor
  intro D E
  obtain ⟨s,h₁,h₂⟩ := exists_ge_ge D.seam E.seam
  choose p h₃ h₄ using (fun i => exists_ge_ge (D.pole i) (E.pole i))
  exact ⟨⟨p,s⟩,⟨h₃,h₁⟩,⟨h₄,h₂⟩⟩

section

variable [Apart S] [Nulls S] [SeamSite S] [IsOrderedAddMonoid S]

theorem exists_null_ge {I P S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S]
    [AddCommGroup P] [PartialOrder P] [Apart S] [Nulls S] [SeamSite S] [IsOrderedAddMonoid S]
    (D : Twist I P S) : ∃ E, D ≤ E ∧ E.Null := by
  obtain ⟨t,h,hn⟩ := D.seam.exists_null_ge
  exact ⟨⟨D.pole,t⟩,⟨le_rfl,h⟩,hn⟩

theorem exists_null_le {I P S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S]
    [AddCommGroup P] [PartialOrder P] [Apart S] [Nulls S] [SeamSite S] [IsOrderedAddMonoid S]
    (D : Twist I P S) : ∃ E, E ≤ D ∧ E.Null := by
  obtain ⟨t,h,hn⟩ := D.seam.exists_null_le
  exact ⟨⟨D.pole,t⟩,⟨le_rfl,h⟩,hn⟩

variable [Finite I] {W : Type*} [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
variable [IsOrderedAddMonoid P] [Apart P] [PoleSite P]
variable [IsOrderedAddMonoid W] [IsDirectedOrder W]

theorem exists_null_ge_wideWith (D : Twist I P S) (m : I → W) :
    ∃ E, D ≤ E ∧ E.Null ∧ E.WideWith m := by
  obtain ⟨F,h,hn⟩ := D.exists_null_ge
  obtain ⟨_,hp,hw⟩ := F.exists_rectangle_wideWith m
  exact ⟨_, h.trans (le_add_of_nonneg_right (rectangle_nonneg hp)),
    hn.add (Null.rectangle _), hw⟩

end

section

variable [Fintype I]

theorem sum_unary_eq (p : I → P) :
    ∑ i, unary (S := S) i (p i) = rectangle p := by
  ext <;> simp [pole_unary_apply]

variable [LinearOrder I]

theorem sum_pair_eq (s : SeamTuple I S) :
    ∑ p : UpperPair I, pair (P := P) p.i p.j (s p.i p.j) = ⟨0,s⟩ := by
  apply Twist.ext
  · simp
  · simp [SeamTuple.sum_pair_eq]

theorem sum_components (D : Twist I P S) :
    (∑ i, unary i (D.pole i)) +
      (∑ p : UpperPair I, pair p.i p.j (D.seam p.i p.j)) = D := by
  rw [sum_unary_eq,sum_pair_eq]
  apply Twist.ext <;> simp

end
variable [Finite I]

theorem of_components (R : Twist I P S → Prop) (hz : R 0)
    (ha : ∀ X Y, R X → R Y → R (X+Y)) (D : Twist I P S)
    (hp : ∀ i, R (unary i (D.pole i)))
    (hs : ∀ i j, i ≠ j → R (pair i j (D.seam i j))) : R D := by
  let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  let := Fintype.ofFinite I
  rw [← sum_components D]
  exact ha _ _ (Finset.sum_induction _ _ ha hz (fun _ _ => hp _))
    (Finset.sum_induction _ _ ha hz (fun p _ => hs _ _ p.ne))

open SharedCat
variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]

theorem cut_of_components (R : Cut (Twist I P S) → Prop) (hz : R 0)
    (ha : ∀ x y, R x → R y → R (x+y)) (d : Cut (Twist I P S))
    (hp : ∀ i, R (unaryCut i ⟨d.val.pole i,d.2.1 i⟩))
    (hs : ∀ i j, i ≠ j → R (seamCut i j ⟨d.val.seam i j,d.2.2 i j⟩)) : R d := by
  let R' (D) := ∃ h, R ⟨D,h⟩
  have h : R' d.val := by
    refine of_components R' ⟨le_rfl,hz⟩ ?_ _ ?_ ?_
    · rintro _ _ ⟨hx,h₁⟩ ⟨hy,h₂⟩
      exact ⟨add_nonneg hx hy,ha _ _ h₁ h₂⟩

    · exact fun i => ⟨unary_nonneg _ (d.2.1 _),hp i⟩
    · exact fun i j h => ⟨pair_nonneg _ _ (d.2.2 _ _),hs i j h⟩
  obtain ⟨_,h⟩ := h
  exact h

theorem cut_induction (R : Cut (Twist I P S) → Prop) (hz : R 0)
    (ha : ∀ x y, R x → R y → R (x+y))
    (hp : ∀ i p, R (unaryCut i p))
    (hs : ∀ i j, i ≠ j → ∀ s, R (seamCut i j s))
    (d : Cut (Twist I P S)) : R d :=
  cut_of_components R hz ha d (fun _ => hp _ _) (fun _ _ h => hs _ _ h _)

end Twist
namespace SeamTuple


variable {W : Type*} [AddCommGroup W] [PartialOrder W] [Mass S W]
variable [Apart S] [Nulls S]
variable [IsOrderedAddMonoid W] [IsOrderedAddMonoid S] [Finite I]

theorem Fits.transfer_add
    (R : SeamTuple I S → (I → W) → Prop)
    (step : ∀ (s : SeamTuple I S) (i j : I), i ≠ j →
      ∀ (x : S) (q : SwitchPair S), q.Fits x → ∀ w,
      (∀ v, w ≤ v → v ≤ w + (pair i j q.total).offset → R s v) →
      R (s + pair i j x) w)
    {t b} (ht : Fits t Set.univ b)
    (s : SeamTuple I S) (w : I → W)
    (h : ∀ v, w ≤ v → v ≤ w + b → R s v) : R (s + t) w := by
  let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  let := Fintype.ofFinite I
  obtain ⟨c,hc,hb⟩ := fits_def.mp ht
  choose q hq ql qr using
    (fun p : UpperPair I => hc.applies p.i trivial p.j trivial)
  let x (p : UpperPair I) := pair p.i p.j (t p.i p.j)
  let m (p : UpperPair I) := pair p.i p.j (q p).total
  have hbound : (∑ p, m p).offset ≤ b := by
    intro i
    unfold offset
    refine le_trans ?_ (hb i trivial)
    rw [due_univ_eq_sum, finsum_eq_sum_of_fintype]
    apply Finset.sum_le_sum
    intro j _
    have he : ∑ p, m p = ofUpper (fun p => (q p).total) := (ofUpper_sum_pair _).symm
    rw [he]
    rcases lt_trichotomy i j with h'|rfl|h'
    · rw [ofUpper_lt _ h',ql]
    · simpa using hc.nonneg (i := i) (j := i) trivial trivial
    · rw [ofUpper_gt _ h',qr]
  have iter (u : Finset (UpperPair I)) (w' : I → W)
      (hu : ∀ v, w' ≤ v → v ≤ w' + (∑ p ∈ u, m p).offset → R s v) :
      R (s + ∑ p ∈ u, x p) w' := by
    induction u using Finset.induction generalizing w' with
    | empty => simpa using hu _ le_rfl (by simp)
    | @insert p u hp ih =>
      rw [Finset.sum_insert hp, add_comm (x p), ← add_assoc]
      apply step _ _ _ p.ne _ _ (hq p)
      intro v hv hv'
      apply ih
      intro z hz hz'
      apply hu _ (hv.trans hz)
      rw [Finset.sum_insert hp, offset_add, ← add_assoc]
      exact hz'.trans (add_le_add hv' le_rfl)
  rw [← sum_pair_eq t]
  exact iter _ _ (fun v hv hv' => h v hv (hv'.trans (add_le_add le_rfl hbound)))
theorem Fits.transfer_sub
    (R : SeamTuple I S → (I → W) → Prop)
    (step : ∀ (s : SeamTuple I S) (i j : I), i ≠ j →
      ∀ (x : S) (q : SwitchPair S), q.Fits x → ∀ w,
      (∀ v, w - (pair i j q.total).offset ≤ v → v ≤ w → R s v) →
      R (s + pair i j x) w)
    {t b} (ht : Fits t Set.univ b)
    (s : SeamTuple I S) (w : I → W)
    (h : ∀ v, w - b ≤ v → v ≤ w → R s v) : R (s + t) w := by
  rw [← neg_neg w]
  refine ht.transfer_add (fun s w' => R s (-w')) ?_ _ _ ?_
  · intro s' i j hij x q hq w' hw'
    apply step _ _ _ hij _ _ hq
    intro v hlo hhi
    rw [← neg_neg v]
    exact hw' _ (le_neg.mpr hhi) (neg_le.mpr (by
      simpa [sub_eq_add_neg,add_comm] using hlo))
  · intro v hlo hhi
    exact h _ (le_neg.mpr (by simpa [sub_eq_add_neg,add_comm] using hhi)) (neg_le.mpr hlo)

end SeamTuple
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
