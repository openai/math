module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.KitGood
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Bill
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Stamp

/-!
# Calculus of robust bounds

At this level no rules about the oscillator extraction are assumed or used.
The rules are purely formal, using the definition of robustness and
monotonicity of bills with respect to stock.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC

variable {p : ℕ} [Fact p.Prime] {N L L' : Type}

section

variable {s : Scale} {S : Set (Offer s p N L)}

@[simp] theorem usesStock_nil : UsesStock S [] := by simp [UsesStock]

@[simp] theorem usesStock_cons {a w} : UsesStock S (a :: w) ↔ a ∈ S ∧ UsesStock S w := by
  simp [UsesStock]

@[simp] theorem usesStock_append {u v} : UsesStock S (u ++ v) ↔ UsesStock S u ∧ UsesStock S v := by
  simp [UsesStock, or_imp, forall_and]

theorem UsesStock.mono {w S'} (h : UsesStock S w) (hS : S ⊆ S') : UsesStock S' w :=
  fun a ha => hS (h a ha)

@[simp] theorem usesStock_empty {w : List (Offer s p N L)} : UsesStock ∅ w ↔ w = [] := by
  cases w <;> simp

theorem roll_append (u v) (T : Stamp s p N L) : roll (u ++ v) T = roll v (roll u T) := by
  induction u generalizing T with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem Kit.Sub.legal_stamp {K J : Kit s p N L} (h : K.Sub J) (hK : K.Good) (hJ : J.Good)
    {T : Stamp s p N L} (ht : T.Legal K.osc) : T.Legal J.osc :=
  ht.extend h.osc hK.toValid hJ.toValid

end

variable [Finite L] [Finite L'] {c : LocalScene p N} {P : Probe c.D.data L}
variable {K J H : Kit c.s p N L} {T : Stamp c.s p N L} {w : List (Offer c.s p N L)}
variable {S R : Set (Offer c.s p N L)}

theorem bill_le_iff {Q} :
    bill c K T ≤ Q ↔ ∀ w, UsesStock K.stock w →
      c.frame.quote c.reader K.osc (roll w T) ≤ Q := by
  simp [bill]

theorem roll_le_bill (h : UsesStock K.stock w) :
    c.frame.quote c.reader K.osc (roll w T) ≤ bill c K T :=
  bill_le_iff.mp le_rfl _ h

theorem quote_le_bill : c.frame.quote c.reader K.osc T ≤ bill c K T :=
  roll_le_bill usesStock_nil

theorem total_le_iff {Q} :
    total c P K T ≤ Q ↔ ∀ w, UsesStock K.stock w →
      P * c.frame.quote c.reader K.osc (roll w T) ≤ Q := by
  simp [total, bill]

theorem roll_le_total (h : UsesStock K.stock w) :
    P * c.frame.quote c.reader K.osc (roll w T) ≤ total c P K T :=
  total_le_iff.mp le_rfl _ h

theorem quote_le_total : P * c.frame.quote c.reader K.osc T ≤ total c P K T :=
  roll_le_total usesStock_nil

theorem bill_roll_le (h : UsesStock K.stock w) : bill c K (roll w T) ≤ bill c K T := by
  refine bill_le_iff.mpr fun u hu => ?_
  rw [← roll_append]
  exact roll_le_bill (by simpa using And.intro h hu)

theorem total_roll_le (h : UsesStock K.stock w) : total c P K (roll w T) ≤ total c P K T := by
  unfold total
  gcongr P * ?_
  exact bill_roll_le h

theorem bill_token_le {a} (ha : a ∈ K.stock) : bill c K (a.token.pair T) ≤ bill c K T :=
  bill_roll_le (w := [a]) (by simpa)

theorem total_token_le {a} (ha : a ∈ K.stock) : total c P K (a.token.pair T) ≤ total c P K T :=
  total_roll_le (w := [a]) (by simpa)

theorem bill_mono (he : K.osc = J.osc) (hs : K.stock ⊆ J.stock) :
    bill c K T ≤ bill c J T := by
  refine bill_le_iff.mpr fun w hw => ?_
  rw [he]
  exact roll_le_bill (hw.mono hs)

theorem bill_add : bill c K T ≤ bill c (K.add S) T :=
  bill_mono rfl Set.subset_union_left

theorem total_mono (he : K.osc = J.osc) (hs : K.stock ⊆ J.stock) :
    total c P K T ≤ total c P J T := by
  unfold total
  gcongr P * ?_
  exact bill_mono he hs

theorem total_add : total c P K T ≤ total c P (K.add S) T :=
  total_mono rfl Set.subset_union_left

theorem total_add_mono (h : S ⊆ R) : total c P (K.add S) T ≤ total c P (K.add R) T :=
  total_mono rfl (Set.union_subset_union Set.Subset.rfl h)

theorem total_mul_bg (Q) : total c (Q * P) K T = Q * total c P K T := mul_assoc ..

variable {x y x' y' ε ε' : ℝ}

namespace Bounded

theorem mono (h : Bounded c P K J x y) (hx : x' ≤ x) (hy : y ≤ y') :
    Bounded c P K J x' y' where
  source := h.source
  target := h.target
  sub := h.sub
  bounds g _ hH hs ha _ ht :=
    let hb := h.bounds g hH hs ha ht

    ⟨(Probe.shift_mono le_rfl (by exact_mod_cast hx)).trans hb.1,
     hb.2.trans (Probe.shift_mono le_rfl (by exact_mod_cast hy))⟩

theorem refl (hK : K.Good) : Bounded c P K K 0 0 where
  source := hK
  target := hK
  sub := .refl _
  bounds g _ _ hs _ _ _ := by simp [hs.union_right]

theorem trans (h : Bounded c P K J x y) (h' : Bounded c P J H x' y') :
    Bounded c P K H (x+x') (y+y') where
  source := h.source
  target := h'.target
  sub := h.sub.trans h'.sub
  bounds g _ hb hs ha _ ht := by
    have ha₁ := ha.mono (.refl _) (.refl _) (h'.sub.pull g)
    have b₁ := h.bounds g hb hs ha₁ ht
    have hc := ha₁.compat hs (h.sub.pull g)
    have ha₂ := ha.mono (h.sub.pull g) (.refl _) (.refl _)
    have hbj := hb.union (h.target.pull g) hc
    have b₂ := h'.bounds g hbj hc.sub_union_right
      (ha₂.union_left (Kit.apart_self_left _ _))
      (Kit.sub_union_left.legal_stamp hb hbj ht)
    rw [Kit.union_assoc, (h'.sub.pull g).union_left] at b₂
    rw [EReal.coe_add, EReal.coe_add, ← Probe.shift_shift, ← Probe.shift_shift]
    exact ⟨(Probe.shift_mono b₁.1 le_rfl).trans b₂.1, b₂.2.trans (Probe.shift_mono b₁.2 le_rfl)⟩

theorem pull (h : Bounded c P K J x y) (g : L' → L) :
    Bounded c (P.pull g) (K.pull g) (J.pull g) x y where
  source := h.source.pull _
  target := h.target.pull _
  sub := h.sub.pull _

  bounds g' _ hb hs ha _ ht := by
    rw [← Kit.pull_comp] at hs
    rw [← Kit.pull_comp, ← Probe.pull_comp]
    exact h.bounds _ hb hs ha ht

theorem union (h : Bounded c P K J x y) (hb : H.Good) (hs : K.Sub H) (ha : K.Apart H J) :
    Bounded c P H (H.union J) x y where
  source := hb
  target := hb.union h.target (ha.compat hs h.sub)
  sub := Kit.sub_union_left
  bounds g _ hb' hs' ha' _ ht := by
    have hj := (ha.compat hs h.sub).sub_union_right
    have ha'' := (ha.pull g).trans (ha'.mono (.refl _) (.refl _) (hj.pull g))
    rw [Kit.pull_union, ← Kit.union_assoc, hs'.union_right]
    exact h.bounds _ hb' ((hs.pull _).trans hs') ha'' ht

theorem mul_bg (h : Bounded c P K J x y) (Q) : Bounded c (Q * P) K J x y where
  source := h.source
  target := h.target
  sub := h.sub
  bounds g _ hb hs ha _ ht := by
    rw [Probe.pull_mul, total_mul_bg, total_mul_bg, ← Probe.mul_shift, ← Probe.mul_shift]
    obtain ⟨h₁,h₂⟩ := h.bounds g hb hs ha ht
    constructor <;> gcongr

theorem local_bounds (h : Bounded c P K J x y) (ht : T.Legal K.osc) :
    (total c P K T).shift x ≤ total c P J T ∧
    total c P J T ≤ (total c P K T).shift y := by
  simpa [h.sub.union_left] using h.bounds id h.source (by simp) (by simp) ht

theorem spend (h : Bounded c P K J x y) (he : y - x ≤ ε) : Spend c P K J ε :=
  ⟨x, h.mono le_rfl (by linarith)⟩

end Bounded

namespace Spend

theorem mono (h : Spend c P K J ε) (he : ε ≤ ε') : Spend c P K J ε' := by
  obtain ⟨_,h⟩ := h
  exact h.spend (by linarith)

theorem refl (hK : K.Good) : Spend c P K K 0 :=
  (Bounded.refl hK).spend (by simp)

theorem sub (h : Spend c P K J ε) : K.Sub J :=
  h.elim fun _ h => h.sub

theorem source (h : Spend c P K J ε) : K.Good :=
  h.elim fun _ h => h.source

theorem target (h : Spend c P K J ε) : J.Good :=
  h.elim fun _ h => h.target

theorem trans (h : Spend c P K J ε) (h' : Spend c P J H ε') :
    Spend c P K H (ε+ε') := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,h'⟩ := h'
  exact (h.trans h').spend (by linarith)

theorem pull (h : Spend c P K J ε) (g : L' → L) :
    Spend c (P.pull g) (K.pull g) (J.pull g) ε :=
  h.imp fun _ h => h.pull g

theorem mul_bg (h : Spend c P K J ε) (Q) : Spend c (Q * P) K J ε :=
  h.imp fun _ h => h.mul_bg Q

theorem union (h : Spend c P K J ε) (hb : H.Good) (hs : K.Sub H) (ha : K.Apart H J) :
    Spend c P H (H.union J) ε :=
  h.imp fun _ h => h.union hb hs ha

end Spend

namespace Charge

theorem local_bound (h : Charge c P K S ε) (ht : T.Legal K.osc) :
    total c P (K.add S) T ≤ (total c P K T).shift ε := by
  simpa using h.bound id h.good (by simp) ht

theorem target (h : Charge c P K S ε) : (K.add S).Good :=
  h.good.add h.legal

theorem bounded (h : Charge c P K S ε) : Bounded c P K (K.add S) 0 ε where
  source := h.good
  target := h.target
  sub := Kit.sub_add
  bounds g _ hb hs _ _ ht := by
    rw [Kit.pull_add, Kit.union_add, hs.union_right, EReal.coe_zero, Probe.shift_zero]
    exact ⟨total_add, h.bound g hb hs ht⟩

theorem of_bounded (h : Bounded c P K (K.add S) x ε) : Charge c P K S ε where
  good := h.source
  legal := h.target.legal_of_add
  bound g _ hb hs _ ht := by
    have ha := (h.bounds g hb hs (fun _ _ hi => hi) ht).2
    rwa [Kit.pull_add, Kit.union_add, hs.union_right] at ha

theorem spend (h : Charge c P K S ε) : Spend c P K (K.add S) ε :=
  h.bounded.spend (by simp)

theorem mono (h : Charge c P K S ε) (he : ε ≤ ε') : Charge c P K S ε' :=
  .of_bounded (h.bounded.mono le_rfl he)

theorem pull (h : Charge c P K S ε) (g : L' → L) :
    Charge c (P.pull g) (K.pull g) ((fun a => a.pull g) '' S) ε := by
  apply of_bounded (x := 0)
  rw [← Kit.pull_add]
  exact h.bounded.pull g

theorem mul_bg (h : Charge c P K S ε) (Q) : Charge c (Q * P) K S ε :=
  .of_bounded (h.bounded.mul_bg Q)

theorem extend (h : Charge c P K S ε) (hs : K.Sub J) (hJ : J.Good) :
    Charge c P J S ε := by

  have hb := h.bounded.union hJ hs (fun _ _ hi => hi)
  rw [Kit.union_add, hs.union_right] at hb
  exact of_bounded hb

theorem subset (h : Charge c P K S ε) (hS : R ⊆ S) : Charge c P K R ε where
  good := h.good
  legal := h.legal.mono hS
  bound g _ hb hs _ ht :=
    (total_add_mono (Set.image_mono hS)).trans (h.bound g hb hs ht)

theorem of_stock (hK : K.Good) (hS : S ⊆ K.stock) : Charge c P K S 0 := by
  apply of_bounded (x := 0)
  rw [Kit.add_eq_of_subset hS]
  exact Bounded.refl hK

theorem empty (hK : K.Good) : Charge c P K ∅ 0 :=
  .of_stock hK (Set.empty_subset _)

theorem trans (h : Charge c P K S ε) (h' : Charge c P (K.add S) R ε') :
    Charge c P K (S ∪ R) (ε + ε') := by
  have hb := h.bounded.trans h'.bounded
  rw [Kit.add_add] at hb
  exact of_bounded hb

theorem union (h : Charge c P K S ε) (h' : Charge c P K R ε') :
    Charge c P K (S ∪ R) (ε + ε') :=
  h.trans (h'.extend Kit.sub_add h.target)

/-- Reflect through a stock augmentation. -/
theorem reflect_add (h : Charge c P (K.add S) R ε') (h₀ : Charge c P K S ε) :
    Charge c P K R (ε + ε') :=
  (h₀.trans h).subset Set.subset_union_right

theorem of_forall_pos (h : ∀ r : ℝ, 0 < r → Charge c P K S (ε + r)) :
    Charge c P K S ε where
  good := (h _ one_pos).good
  legal := (h _ one_pos).legal

  bound g _ hb hs _ ht := Probe.le_of_le_shift fun r hr => by
    rw [Probe.shift_shift, ← EReal.coe_add]
    exact (h r hr).bound g hb hs ht

/-- A price bound only needs to cover every finite subset of offers. -/
theorem of_finite (h : ∀ U : Set (Offer c.s p N L), U ⊆ S → U.Finite → Charge c P K U ε) :
    Charge c P K S ε where
  good := (h ∅ (Set.empty_subset _) Set.finite_empty).good
  legal a ha := (h _ (Set.singleton_subset_iff.mpr ha) (Set.finite_singleton a)).legal a rfl
  bound g H hb hs _ ht := by
    refine total_le_iff.mpr fun w hw => ?_
    have : ∃ U ⊆ S, U.Finite ∧
        UsesStock (H.add ((fun a => a.pull g) '' U)).stock w := by
      induction w with
      | nil => exact ⟨∅,Set.empty_subset _,Set.finite_empty,usesStock_nil⟩
      | cons a w ih =>
        obtain ⟨ha,hw'⟩ := usesStock_cons.mp hw
        obtain ⟨U,hU,hfin,hu⟩ := ih hw'
        rcases ha with ha|⟨a',ha',rfl⟩
        · exact ⟨U,hU,hfin,usesStock_cons.mpr ⟨.inl ha,hu⟩⟩
        · refine ⟨insert a' U, Set.insert_subset ha' hU, hfin.insert _, usesStock_cons.mpr
            ⟨.inr ⟨a',Set.mem_insert _ _,rfl⟩, hu.mono ?_⟩⟩
          exact Set.union_subset_union Set.Subset.rfl (Set.image_mono (Set.subset_insert _ _))
    obtain ⟨U,hU,hfin,hu⟩ := this
    exact (roll_le_total hu).trans ((h U hU hfin).bound g hb hs ht)

theorem of_available (hK : K.Good) (h : ∀ a ∈ S, Available c P K a) :
    Charge c P K S 0 := by
  apply of_finite
  intro U hs hfin
  induction U,hfin using Set.Finite.induction_on with
  | empty => exact empty hK
  | @insert a U _ _ ih =>
    rw [Set.insert_subset_iff] at hs
    simpa using Charge.union (h a hs.1) (ih hs.2)

theorem available (h : Charge c P K S 0) {a} (ha : a ∈ S) : Available c P K a :=
  h.subset (Set.singleton_subset_iff.mpr ha)

theorem of_subset_directed {ι : Type*} [Nonempty ι] {A : ι → Set (Offer c.s p N L)}
    (hd : Directed (· ⊆ ·) A) (h : ∀ i, Charge c P K (A i) ε)
    (hS : S ⊆ ⋃ i, A i) : Charge c P K S ε := by
  apply of_finite
  intro U hs hfin
  have ht : (hfin.toFinset : Set _) ⊆ ⋃ i, A i := by simpa using hs.trans hS
  obtain ⟨i,hi⟩ := hd.exists_mem_subset_of_finset_subset_biUnion ht
  exact (h i).subset (by simpa using hi)

end Charge

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

