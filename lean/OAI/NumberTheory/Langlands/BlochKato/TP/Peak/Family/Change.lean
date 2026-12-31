module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.ScaleAPI

/-! Two-sided pressure changes along a legal run. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Tensor Spec.SE Tap Classical

variable {ι Ω A R I J K : Type} [Ring A]

namespace Family

open Filter Topology MeasureTheory

variable [Algebra ℚ A] {μ : Measure (Mom ι)} {a : ℝ} (F : Family μ a A Ω)
  {G S T U : Scene ι A R} {e d : ℝ} {Z : Zone A R}

/-- Upper-bounding the cost of a transition, lower-bounding it when
the goal taps are also present. -/
def Change (G S T : Scene ι A R) (e : ℝ) :=
  ∃ (x y : ℕ → ℝ) (k : ℝ), k ≤ e ∧ Rate F.z (x-y) k ∧
    ∀ᶠ n in atTop, (F.w n).P T ≤ (F.w n).P S + x n ∧
                  (F.w n).P (S ∪ G) + y n ≤ (F.w n).P (T ∪ G)

private theorem chain {x y z : EReal} {c d : ℝ}
    (h : y ≤ x + c) (k : z ≤ y + d) : z ≤ x + (↑(c+d) : EReal) := by
  rw [EReal.coe_add,← add_assoc]; exact k.trans (add_le_add h le_rfl)

private theorem discount {x y : EReal} {c d : ℝ}
    (h : y + d ≤ x + c) : y ≤ x + (↑(c-d) : EReal) := by
  have k := add_le_add h (le_refl (↑(-d) : EReal))
  rwa [add_assoc,add_assoc,← EReal.coe_add,← EReal.coe_add,add_neg_cancel,
    EReal.coe_zero, add_zero, ← sub_eq_add_neg] at k

private theorem join (h : F.Change G S T e) (k : F.Change G T U d) :
    F.Change G S U (e+d) := by
  obtain ⟨x,y,c,le,r,h⟩ := h
  obtain ⟨u,v,b,le',r',k⟩ := k
  refine ⟨x+u, y+v, c+b, add_le_add le le', ?_, ?_⟩
  · rw [show x + u - (y + v) = x - y + (u - v) by abel]
    exact r.add r'
  · filter_upwards [h,k] with n hn kn
    refine ⟨chain hn.1 kn.1,?_⟩
    rw [Pi.add_apply,EReal.coe_add,← add_assoc]
    exact le_trans (add_le_add hn.2 le_rfl) kn.2

private theorem up (st : S ⊆ T) {x} {k} (le : k ≤ e) (r : Rate F.z x k)
    (h : ∀ᶠ n in atTop, (F.w n).P T ≤ (F.w n).P S + x n) :
    F.Change G S T e := by
  refine ⟨x,0,k,le,by rwa [sub_zero],?_⟩
  filter_upwards [h] with n hn
  refine ⟨hn,?_⟩
  rw [Pi.zero_apply,EReal.coe_zero,add_zero]
  exact (F.w n).mono (Set.union_subset_union st (Set.Subset.refl G))

private theorem free_of (st : S ⊆ T) (h : ∀ n, (F.w n).P T ≤ (F.w n).P S) :
    F.Change G S T 0 :=
  F.up st le_rfl .zero (.of_forall fun n => by
    rw [Pi.zero_apply,EReal.coe_zero,add_zero]; exact h n)

private theorem upgrade (hs : Z.OK S) (B : Bundle ι) {f} (old : B.taps f ⊆ S)
    {c h k} (le : k ≤ e) (r : Rate F.z (F.bill (raise B c h) - F.bill (stock B)) k) :
    F.Change G S (insert (f, .mark c, h) S) e := by
  apply F.up (Set.subset_insert _ _) le r
  filter_upwards [F.exact_bill (raise B c h),F.exact_bill (stock B)] with n x y
  apply discount
  rw [← x,← y]
  exact (F.w n).upgrade hs B old c h

private theorem cheap (hs : Z.OK S) {f o} (leg : Legal (insert (f,o) S))
    (h : ∀ n, (F.w n).Cheap S f o) :
    F.Change G S (insert (f,o) S) 0 :=
  F.free_of (Set.subset_insert _ _) fun n => (h n).free hs.fin leg

private theorem free_change (hs : Z.OK S) {t} (leg : Legal (insert t S))
    (old : T ⊆ S) (ded : Free a T t) : F.Change G S (insert t S) 0 := by
  cases ded with
  | zero => exact F.cheap hs leg fun _ => .zero
  | weaken _ _ le => exact F.cheap hs leg fun _ => .weaken (.tap (old rfl)) le
  | smul => exact F.cheap hs leg fun _ => .smul (.tap (old rfl)) _
  | add => exact F.cheap hs leg fun _ => .add (.tap (old (.inl rfl))) (.tap (old (.inr rfl)))
  | mul => exact F.cheap hs leg fun _ => .mul (.tap (old (.inl rfl))) (.tap (old (.inr rfl)))
  | mark _ B c h le => exact F.upgrade hs B old le_rfl (F.free B c h le)
  | @root f c m h k hn le =>
    have r := (F.small c).mul (m * (k - h))
    rw [zero_mul] at r
    apply F.up (Set.subset_insert _ _) le_rfl r
    exact .of_forall fun n =>
      ((F.w n).root hn le (old (.inl rfl)) (old (.inr rfl))).price hs.fin leg

private theorem step_sub (st : Step μ a S T e) : S ⊆ T := by
  cases st with
  | split => exact Set.subset_union_left
  | _ => exact Set.subset_insert _ _

private theorem step (hg : Z.OK G) (fresh : ∀ i, Fresh S i → Fresh G i)
    (st : Step μ a S T e) (ht : Z.OK T) :
    F.Change G S T e := by
  have hs := ht.subset (step_sub st)
  cases st with
  | free old ded => exact F.free_change hs ht.legal old ded
  | operator _ f r cent h old =>
    exact F.free_of (Set.subset_insert _ _) fun n =>
      ((F.w n).operator f r cent h old).free hs.fin ht.legal
  | pay B c h le cap f old =>
    obtain ⟨_,l,r⟩ := F.pay B c cap h le
    exact F.upgrade hs B old l r
  | split B f old i hi dir b =>
    refine ⟨_,_,_,le_rfl,F.overlap B dir b,?_⟩
    have bothFresh : Fresh (S ∪ G) i := by
      rintro t (h|h)
      · exact hi t h
      · exact fresh i hi t h
    filter_upwards [F.exact_bill (red B dir b),F.exact_bill (blue B dir b),
      F.exact_bill (stock B),F.exact_bill (both B dir b)] with n x y z p
    constructor
    · rw [Pi.sub_apply,Pi.add_apply]
      apply discount
      rw [EReal.coe_add,←add_assoc,←x,←y,←z]
      exact (F.w n).split_upper hs B old hi dir b
    · rw [←p,Set.union_right_comm]
      exact (F.w n).split_lower (hs.union hg) B (fun _ h => .inl (old h)) bothFresh dir b

private theorem init_sub (run : Run μ a S T e) : S ⊆ T := by
  induction run with
  | init => exact Set.Subset.rfl
  | next _ st _ _ ih => exact ih.trans (step_sub st)

theorem run (hg : Z.OK G) (fresh : ∀ i, Fresh S i → Fresh G i)
    (run : Run μ a S T e) (ht : Z.OK T) : F.Change G S T e := by
  induction run with
  | init => exact F.free_of Set.Subset.rfl (fun _ => le_rfl)
  | next prev st _ _ ih =>
    apply F.join (ih (ht.subset (step_sub st)))
    exact F.step hg (fun i hi => fresh i (fun t h => hi t (init_sub prev h))) st ht

theorem finish (h : F.Change G S T e) (done_ : G ⊆ T)
    {u v : ℕ → ℝ} (p : ∀ᶠ n in atTop, (F.w n).P S = u n)
    (q : ∀ᶠ n in atTop, (F.w n).P (S ∪ G) = v n)
    (r : Rate F.z (v-u) d) : d ≤ e := by
  obtain ⟨x,y,c,le,k,h⟩ := h
  refine le_trans (le_of_tendsto_of_tendsto r k ?_) le
  filter_upwards [p,q,h] with n l m t
  rw [Set.union_eq_self_of_subset_right done_,l,m,← EReal.coe_add,← EReal.coe_add] at t
  have a' := EReal.coe_le_coe_iff.mp (t.2.trans t.1)
  exact mul_le_mul_of_nonneg_left (by simp only [Pi.sub_apply]; linarith) (F.nn _)

end Family

end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
