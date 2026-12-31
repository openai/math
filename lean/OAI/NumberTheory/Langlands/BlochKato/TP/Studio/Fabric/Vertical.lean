module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

/-!
# Vertical short exact sequences

A short exact sequence on `w` at each twist remains short exact on slots at a set
regular in the quotient term. Intended for vertical (coefficient) sequences.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open DC Function

variable {R D : Type} [Ring R] [PartialOrder D]

/-- A twist-preserving map. -/
def Goes (F G : Fabric R D) (f : F.A ⟶d G.A) : Prop :=
  ∀ d, F.w d ≤ (G.w d).comap f

variable {F G H : Fabric R D} {f : F.A ⟶d G.A} {g : G.A ⟶d H.A}

namespace Goes

/-- Restriction at a twist. -/
def atW (h : F.Goes G f) (d) : (F.w d).cx ⟶d (G.w d).cx :=
  f.restrict _ _ (fun _ hx => h d hx)

lemma atW_val (h : F.Goes G f) (d) (x : (F.w d).space) :
    ((h.atW d).f x : (G.w d).space).val = f.f x := rfl

lemma comp (h : G.Goes H g) (h' : F.Goes G f) : F.Goes H (g.comp f) :=
  fun d _ hx => h d (h' d hx)

variable [AddCommGroup D]

lemma goes_iff : F.Goes G f ↔ F.Carries G f 0 := by simp [Goes, Carries]

lemma carries (h : F.Goes G f) : F.Carries G f 0 := goes_iff.mp h

lemma den (h : F.Goes G f) (K d) : F.den K d ≤ (G.den K d).comap f :=
  F.den_le fun _ hc hn _ hx => G.le_den hc hn d (h _ hx)

def map (h : F.Goes G f) (K d) : F.slot K d ⟶d G.slot K d :=
  f.interval _ _ _ _ (h.den K d) (h d)

lemma map_rf (h : F.Goes G f) (K d) (x) :
    (h.map K d).f ((F.rf K d).f x) = (G.rf K d).f ((h.atW d).f x) := rfl

lemma map_comp (h : G.Goes H g) (h' : F.Goes G f) (K d) (x) :
    ((h.comp h').map K d).f x = (h.map K d).f ((h'.map K d).f x) := by
  obtain ⟨x,rfl⟩ := F.rf_surj K d x
  rfl

variable {K L : Set D} {d e : D}

lemma map_to (h : F.Goes G f) (u : F.To K d L e) (v : G.To K d L e) (x) :
    (h.map L e).f (u.map.f x) = v.map.f ((h.map K d).f x) := by
  obtain ⟨x,rfl⟩ := F.rf_surj K d x
  rfl

lemma map_res (h : F.Goes G f) (u : K ⊆ L) (d x) :
    (h.map L d).f ((F.res u d).f x) = (G.res u d).f ((h.map K d).f x) :=
  h.map_to _ _ x

lemma map_cut (h : F.Goes G f) (K c d x) :
    (h.map _ d).f ((F.cut K c d).f x) = (G.cut K c d).f ((h.map K d).f x) :=
  h.map_res _ d x

lemma map_up [IsOrderedAddMonoid D] (h : F.Goes G f) (K) (u : d ≤ e) (x) :
    (h.map K e).f ((F.up K u).f x) = (G.up K u).f ((h.map K d).f x) :=
  h.map_to _ _ x

lemma map_surj (h : F.Goes G f) (K) (s : Surjective (h.atW d).f) :
    Surjective (h.map K d).f := by
  intro y
  obtain ⟨x,rfl⟩ := G.rf_surj K d y
  obtain ⟨z,rfl⟩ := s x
  exact ⟨_, h.map_rf K d z⟩

lemma den_map (h : F.Goes G f) (s : ∀ d, Surjective (h.atW d).f) (K d) :
    (F.den K d).map f = G.den K d := by
  apply le_antisymm (DC.Sub.map_le_iff_le_comap.mpr (h.den K d))
  refine G.den_le fun c hc hn y hy => ?_
  obtain ⟨x,hx⟩ := s (d-c) ⟨y,hy⟩
  exact ⟨x.1,F.le_den hc hn d x.2,congrArg Subtype.val hx⟩

end Goes

/-- Short exact on all twists (not necessarily ambient). -/
structure Vertical (F G H : Fabric R D) (f : F.A ⟶d G.A) (g : G.A ⟶d H.A) : Prop where
  left : F.Goes G f
  right : G.Goes H g
  ses (d : D) : SES (left.atW d).f (right.atW d).f

variable [AddCommGroup D]

lemma mem_den_finite {K : Set D} {d : D} {x : F.A} (hx : x ∈ (F.den K d).space) :
    ∃ L : Set D, L.Finite ∧ L ⊆ K ∧ x ∈ (F.den L d).space := by
  let I := {L : Set D // L.Finite ∧ L ⊆ K}
  let : Nonempty I := ⟨⟨∅,Set.finite_empty,Set.empty_subset _⟩⟩
  have le : F.den K d ≤ ⨆ i : I, F.den i.1 d := F.den_le fun c hc hn =>
    le_iSup_of_le ⟨{c},Set.finite_singleton _,Set.singleton_subset_iff.mpr hc⟩
      (F.le_den (Set.mem_singleton c) hn d)
  have hm := le hx
  rw [DC.Sub.iSup_space, Submodule.mem_iSup_of_directed] at hm
  · obtain ⟨i,hi⟩ := hm
    exact ⟨_,i.2.1,i.2.2,hi⟩
  · intro i j
    exact ⟨⟨_,i.2.1.union j.2.1,Set.union_subset i.2.2 j.2.2⟩,
      F.den_subset Set.subset_union_left d,F.den_subset Set.subset_union_right d⟩

namespace Vertical

variable (h : F.Vertical G H f g)

lemma surj (K d) : Surjective (h.right.map K d).f :=
  h.right.map_surj K (h.ses d).surj

lemma zero (K d x) : (h.right.map K d).f ((h.left.map K d).f x) = 0 := by
  obtain ⟨x,rfl⟩ := F.rf_surj K d x
  rw [Goes.map_rf,Goes.map_rf,(h.ses d).zero,map_zero]

variable [IsOrderedAddMonoid D]

lemma ex (K d) : Function.Exact (h.left.map K d).f (h.right.map K d).f := by
  intro y
  refine ⟨fun hy => ?_, ?_⟩
  · obtain ⟨b,rfl⟩ := G.rf_surj K d y
    rw [Goes.map_rf,H.rf_zero, ← h.right.den_map (fun d => (h.ses d).surj)] at hy
    obtain ⟨c,hc,e⟩ := hy
    let c' : (G.w d).cx := ⟨c,G.den_le_w K d hc⟩
    have z : (h.right.atW d).f (b - c') = 0 := by
      rw [map_sub, sub_eq_zero]
      exact Subtype.ext e.symm
    obtain ⟨a,ha⟩ := ((h.ses d).ex _).mp z
    refine ⟨(F.rf K d).f a, ?_⟩
    rw [Goes.map_rf,ha,map_sub,(G.rf_zero K d c').mpr hc,sub_zero]
  · rintro ⟨x,rfl⟩
    exact h.zero K d x

private lemma inj_step {K : Set D} {c : D} (hc : H.Monic K c) {d}
    (ih : Injective (h.left.map K d).f) : Injective (h.left.map (insert c K) d).f := by
  have l := sub_le_self d hc.nonneg
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y,rfl⟩ := F.cut_surj K c d x
  rw [Goes.map_cut] at hx
  obtain ⟨b,hb⟩ := (G.exact_cut K hc.nonneg d _).mp hx
  have z : (h.right.map K (d-c)).f b = 0 := by
    apply hc.inj d
    rw [map_zero, ← h.right.map_up, hb, h.zero]
  obtain ⟨a,rfl⟩ := (h.ex _ _ _).mp z
  rw [F.exact_cut K hc.nonneg d]
  exact ⟨a,ih ((h.left.map_up K l a).trans hb)⟩

lemma inj {K : Set D} (hK : H.Reg K) (d) : Injective (h.left.map K d).f := by
  have finite {L : Set D} (hL : L.Finite) (hl : H.Reg L) :
      Injective (h.left.map L d).f := by
    induction L, hL using Set.Finite.induction_on with
    | empty =>
      intro x y
      obtain ⟨x,rfl⟩ := F.rf_surj ∅ d x
      obtain ⟨y,rfl⟩ := F.rf_surj ∅ d y
      rw [Goes.map_rf,Goes.map_rf]
      intro e
      rw [(h.ses d).inj ((G.rf_empty_bij d).1 e)]
    | @insert c L hc _ ih =>
      exact h.inj_step (hl.monic hc) (ih (hl.subset (Set.subset_insert ..)))
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨x,rfl⟩ := F.rf_surj K d x
  rw [Goes.map_rf,G.rf_zero] at hx
  obtain ⟨L,hL,hs,he⟩ := mem_den_finite hx
  have e : (F.rf L d).f x = 0 := by
    apply finite hL (hK.subset hs)
    rw [Goes.map_rf,map_zero,G.rf_zero]
    exact he
  rw [← F.res_rf hs,e,map_zero]

variable {K : Set D}

lemma slot_ses (hK : H.Reg K) (d) : SES (h.left.map K d).f (h.right.map K d).f :=
  ⟨h.inj hK d,h.ex K d,h.surj K d⟩

lemma short (hK : H.Reg K) (d) : DC.Short (h.left.map K d) (h.right.map K d) :=
  .ofSES (h.slot_ses hK d)

include h

lemma reg_iff (hK : H.Reg K) : F.Reg K ↔ G.Reg K := by
  constructor
  · intro hl c hc L hL hn
    have mr := hK hc hL hn
    have ml := hl hc hL hn
    refine ⟨ml.nonneg, fun d => ?_⟩
    rw [injective_iff_map_eq_zero]
    intro y hy
    have z : (h.right.map L (d-c)).f y = 0 := by
      apply mr.inj d
      rw [← h.right.map_up,hy,map_zero,map_zero]
    obtain ⟨x,rfl⟩ := (h.ex _ _ _).mp z
    have : x = 0 := by
      apply ml.inj d
      apply h.inj (hK.subset hL)
      rw [h.left.map_up,hy,map_zero,map_zero]
    rw [this,map_zero]
  · intro hm c hc L hL hn
    have mm := hm hc hL hn
    refine ⟨mm.nonneg, fun d x y e => ?_⟩
    apply h.inj (hK.subset hL)
    apply mm.inj d
    rw [← h.left.map_up, ← h.left.map_up, e]

variable {c : D}

omit [IsOrderedAddMonoid D] in
lemma guard_right (g : G.Guard K c) : H.Guard K c := by
  refine ⟨g.nonneg, fun d y hy => ?_⟩
  obtain ⟨x,e⟩ := (h.ses d).surj ⟨y,hy⟩
  have := h.right.den K _ (g.le d x.2)
  change ((h.right.atW d).f x).1 ∈ (H.den K (d+c)).space at this
  rw [e] at this
  exact this

lemma guard_left (hK : H.Reg K) (g : G.Guard K c) : F.Guard K c := by
  refine ⟨g.nonneg, fun d x hx => ?_⟩
  have le : d ≤ d+c := le_add_of_nonneg_right g.nonneg
  apply (F.rf_zero K _ ⟨x,F.mono le hx⟩).mp
  apply h.inj hK
  rw [map_zero,Goes.map_rf,G.rf_zero]
  exact g.le d (h.left d hx)

end Vertical

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
