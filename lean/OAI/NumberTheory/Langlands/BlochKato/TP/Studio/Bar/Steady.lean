module

import Mathlib.Tactic.Abel

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Null
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Change
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Still

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

namespace Bar

open Function DC

variable {R E : Type} [Ring R] [AddCommGroup E] [Module R E]
variable {P S B : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
variable {t : Bar P S B} {X : Twist P S → Submodule R E}

local notation "D" => Twist P S

variable {F : Fabric R (Twist P S)} {η : E →ₗ[R] F.A} {g : t.Wind}
variable (c : t.Cast X F η) (h : t.Fueled X g)

namespace Cast

include c h

lemma raw_lower (I : Finset ℕ) :
    ∀ d, t.Raw .cold I d → (F.w d).cx.AtLeast I.card := by
  apply c.change_packet h
  intro d nd raw
  apply c.null_lower h I d nd
  exact fun i hi => neg_nonneg.mp (raw.scores_nonneg h.ok hi)

lemma raw_upper (I : Finset ℕ) :
    ∀ d, t.Raw .hot (I : Set ℕ)ᶜ d → (F.w d).cx.AtMost I.card := by
  apply c.change_packet h
  intro d nd raw
  exact c.null_upper h I d nd (fun _ hi => raw.scores_nonneg h.ok hi)

lemma pure {d : D} (hd : t.bed.Wide d) :
    (F.slot ∅ d).Pure 0 := by
  have k := c.raw_upper h ∅ d
  simp only [Finset.coe_empty,Set.compl_empty,Finset.card_empty] at k
  rw [(Hom.quasi_of_bijective _ (F.rf_empty_bij d)).pure_iff.symm]
  exact (c.pos.w d).pure (by simpa using k hd)

lemma quiet {d e} (hd : t.bed.Wide d) (he : t.bed.Wide e) (l : d ≤ e)
    (eq : t.sat X d = t.sat X e) :
    Quiet F ∅ d e := by
  refine ⟨l,fun n => ?_⟩
  by_cases ne : n ≠ 0
  · have := c.pure h hd n ne
    have := c.pure h he n ne
    exact ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0,Subsingleton.elim ..⟩⟩
  replace ne := not_not.mp ne; subst n
  let j (d : D) := fun x : F.W d => ((F.rf ∅ d).H 0)
    ((F.w d).cx.mkH 0 (F.Wcycles d x))
  have bj (d) : Bijective (j d) :=
    ((Hom.quasi_of_bijective _ (F.rf_empty_bij d)) 0).comp
      ((c.pos.w d).bij.comp (F.Wcycles d).bijective)
  let f := Submodule.inclusion (F.W_mono l)
  have bf : Bijective f := by
    refine ⟨Submodule.inclusion_injective _, fun y => ⟨⟨y.1,?_⟩, rfl⟩⟩
    rw [← c.w h.toSeed,eq,c.w h.toSeed]
    exact y.2
  have sq : ((F.up ∅ l).H 0) ∘ j d = j e ∘ f := by
    ext x; rfl
  rw [← (bj d).of_comp_iff,sq]
  exact (bj e).comp bf

end Cast

open Filter

/-- Stability at a twist for both increase and decrease. -/
def Still (F : Fabric R D) (g : t.Wind) (K : Set D) (i : ℕ) (d : D) : Prop :=
  ∀ᶠ ε in g.tiny, ε ≤ g.cap → ∀ a, 0 ≤ a → t.bed.pole a ≤ ε →
    Quiet F K d (d + mark i a) ∧ Quiet F K (d - mark i a) d

namespace Cast

include c h

lemma still_empty (i : ℕ) (d : D) : Still F g ∅ i d := by
  obtain ⟨v,_,wide⟩ := h.ok.bed.hot_after d
  let w := Finsupp.single i g.cap
  have wn : 0 ≤ w := Finsupp.single_nonneg.mpr g.nonneg
  refine h.ok.bed.liftWide (Still F g ∅ i) ?_ d Set.univ
    (fun j => t.bed.w d j + v j + w j) ?_ ?_
  · intro e j _ _ _ _ m x y z
    filter_upwards [x,y,z] with ε x y z cap a ha la
    specialize x cap a ha la
    specialize y cap a ha la
    specialize z cap a ha la
    have crt := (c.covered h) j m
    constructor <;> apply quiet_down crt
    · convert x.1 using 1; abel
    · convert y.1 using 1; abel
    · convert z.1 using 1; abel
    · convert x.2 using 1; abel
    · convert y.2 using 1; abel
    · convert z.2 using 1; abel
  · refine (v + w).support.finite_toSet.subset (fun j hj => Finsupp.mem_support_iff.mpr ?_)
    intro eq
    rw [Finsupp.add_apply] at eq
    exact hj.2 (by rw [add_assoc,eq,add_zero])
  · intro e eq _ lo
    have we := wide e eq (fun j => le_trans (le_add_of_nonneg_right (wn j)) (lo j trivial))
    filter_upwards [h.still e i] with ε k cap a ha la
    obtain ⟨u,v⟩ := k cap a ha la
    have l : e ≤ e + mark i a := le_add_of_nonneg_right (mark_nonneg.mpr ha)
    have wu : t.bed.Wide (e + mark i a) :=
      we.of_le (by simp) (fun _ _ => h.ok.bed.w_mono l _)
    refine ⟨c.quiet h we wu l u.symm, c.quiet h ?_ we (sub_le_self _ (mark_nonneg.mpr ha)) v⟩
    apply wide _ (by simp [eq])
    intro j
    rw [Bed.w_sub,Bed.shift_mark,le_sub_iff_add_le]
    exact le_trans (add_le_add le_rfl (Finsupp.single_le_single.mpr (la.trans cap) j)) (lo j trivial)

lemma still {K : Set D} (fin : K.Finite) (reg : F.Reg K) (i : ℕ) :
    ∀ d, Still F g K i d := by
  induction K, fin using Set.Finite.induction_on with
  | empty => exact c.still_empty h i
  | @insert b K hb _ ih =>
    specialize ih (reg.subset (Set.subset_insert ..))
    intro d
    filter_upwards [ih d, ih (d-b)] with ε x y cap a ha la
    obtain ⟨u,v⟩ := y cap a ha la
    rw [sub_right_comm] at v
    rw [← add_sub_right_comm] at u
    exact ⟨Quiet.above (reg.monic hb) u (x cap a ha la).1,
      Quiet.above (reg.monic hb) v (x cap a ha la).2⟩

end Cast
end Bar
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
