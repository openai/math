module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Add

/-!
# Grades and binary operations on scores

Projection to a grade preserves binary operations against a score
whose levels are comparable to both ends of the grade. It gives a
one-sided inequality given comparability just with one end.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score

open Set

variable {L : Type*} [CompleteLattice L]
  {K : Type*} [CompleteLattice K]
  {f g : Score L}
  {x y : L}

/-- The given lattice element is comparable to every level. -/
def AlignedAt (f : Score L) (x : L) : Prop :=
  ∀ t, x ≤ f.level t ∨ f.level t ≤ x

lemma alignedAt_bot (f : Score L) : f.AlignedAt ⊥ :=
  fun _ => .inl bot_le

lemma alignedAt_top (f : Score L) : f.AlignedAt ⊤ :=
  fun _ => .inr le_top

lemma alignedAt_level (f : Score L) (a : ℝ) : f.AlignedAt (f.level a) :=
  fun t => (le_total t a).imp (fun h => f.antitone h) (fun h => f.antitone h)

lemma alignedAt_strict (f : Score L) (a : ℝ) : f.AlignedAt (f.strict a) :=
  fun t => (le_or_gt t a).imp
    (fun h => (f.strict_le_level a).trans (f.antitone h)) (fun h => f.level_le_strict h)


lemma AlignedAt.op (h : f.AlignedAt x) :
    f.op.AlignedAt (OrderDual.toDual x) := by
  intro t
  by_cases e : ∃ b > -t, x ≤ f.level b
  · obtain ⟨_,hb,hx⟩ := e
    exact .inr (hx.trans (f.level_le_strict hb))
  · left
    exact iSup₂_le fun b hb => (h b).resolve_left (fun hx => e ⟨b,hb,hx⟩)

lemma alignedAt_const (c : ℝ) (x : L) : (const c).AlignedAt x := by
  intro t
  rw [level_const]
  split
  · exact .inl le_top
  · exact .inr bot_le

lemma AlignedAt.shift (h : f.AlignedAt x) (c) : (f.shift c).AlignedAt x :=
  fun t => h (t-c)

lemma AlignedAt.scale (h : f.AlignedAt x) (c) : (f.scale c).AlignedAt x := by
  rcases le_or_gt c 0 with hc|hc
  · rw [scale_of_nonpos _ hc]
    exact alignedAt_const _ _
  · intro t
    rw [level_scale _ hc]
    exact h _

lemma AlignedAt.map (h : f.AlignedAt x) {φ : L → K} (hm : IsMap φ) :
    (f.map φ hm).AlignedAt (φ x) :=
  fun t => (h t).imp (fun hx => hm.mono hx) (fun hx => hm.mono hx)

lemma restrictMap_inf (x a b : L) :
    restrictMap x (a ⊓ b) = restrictMap x a ⊓ restrictMap x b :=
  Subtype.ext (by
    rw [Iic.coe_inf, coe_restrictMap, coe_restrictMap, coe_restrictMap]
    calc
      _ = (a ⊓ b) ⊓ (x ⊓ x) := by rw [inf_idem]
      _ = _ := by ac_rfl)


private lemma distr [IsModularLattice L] {a b : L} (h : x ≤ a ∨ a ≤ x) :
    (a ⊔ b) ⊓ x = (a ⊓ x) ⊔ (b ⊓ x) := by
  rcases h with h|h
  · rw [inf_eq_right.mpr (h.trans le_sup_left), inf_eq_right.mpr h,
      sup_eq_left.mpr inf_le_right]
  · rw [sup_inf_assoc_of_le _ h, inf_eq_left.mpr h]

lemma restrictMap_sup [IsModularLattice L] {a b : L} (h : x ≤ a ∨ a ≤ x) :
    restrictMap x (a ⊔ b) = restrictMap x a ⊔ restrictMap x b :=
  Subtype.ext (distr h)

section
variable [Fact (x ≤ y)] [IsModularLattice L] {a b : L}

lemma gradeMap_sup (h : y ≤ a ∨ a ≤ y) :
    gradeMap x y (a ⊔ b) = gradeMap x y a ⊔ gradeMap x y b := by
  apply Subtype.ext
  rw [Icc.coe_sup,coe_gradeMap,coe_gradeMap,coe_gradeMap,distr h]
  calc
    _ = (a ⊓ y) ⊔ (b ⊓ y) ⊔ (x ⊔ x) := by rw [sup_idem]
    _ = _ := by ac_rfl

lemma gradeMap_inf (h : x ≤ a ∨ a ≤ x) :
    gradeMap x y (a ⊓ b) = gradeMap x y a ⊓ gradeMap x y b := by
  apply Subtype.ext
  have alt (a) : (gradeMap x y a : L) = (a ⊔ x) ⊓ y := by
    rw [coe_gradeMap,sup_comm _ x,sup_comm a x,sup_inf_assoc_of_le _ Fact.out]
  rw [Icc.coe_inf,alt,alt,alt]
  have e : a ⊓ b ⊔ x = (a ⊔ x) ⊓ (b ⊔ x) := distr (L := Lᵒᵈ) h.symm
  rw [e]
  exact congrArg Subtype.val (restrictMap_inf y (a ⊔ x) (b ⊔ x))

end

variable [HasGap L]

lemma AlignedAt.inf (hf : f.AlignedAt x) (hg : g.AlignedAt x) :
    (f ⊓ g).AlignedAt x := by
  intro t
  rw [level_inf]
  rcases hf t with h|h
  · rcases hg t with h'|h'
    · exact .inl (le_inf h h')
    · exact .inr (inf_le_right.trans h')
  · exact .inr (inf_le_left.trans h)

lemma AlignedAt.sup (hf : f.AlignedAt x) (hg : g.AlignedAt x) :
    (f ⊔ g).AlignedAt x := by
  intro t
  rw [level_sup]
  rcases hf t with h|h
  · exact .inl (h.trans le_sup_left)
  rcases hg t with h'|h'
  · exact .inl (h'.trans le_sup_right)
  · exact .inr (sup_le h h')

lemma AlignedAt.add (hf : f.AlignedAt x) (hg : g.AlignedAt x) :
    (f + g).AlignedAt x := by
  intro t
  apply or_iff_not_imp_right.mpr
  intro h
  rw [le_level_add_iff]
  intro a b ht
  rcases hf a with ha|ha
  · exact ha.trans le_sup_left
  rcases hg b with hb|hb
  · exact hb.trans le_sup_right
  · exact (h ((level_add_le_sup ht.le).trans (sup_le ha hb))).elim

section
variable [HasGap K] (f g) (φ : L → K) (h : IsMap φ)

lemma map_add_ge_levels
    (hi : ∀ a b, φ (f.level a ⊓ g.level b) = φ (f.level a) ⊓ φ (g.level b)) :
    f.map φ h + g.map φ h ≤ (f+g).map φ h := by
  rw [add_le_iff']
  intro a b
  rw [level_map, level_map, level_map, ← hi]
  exact h.mono (inf_le_level_add le_rfl)

lemma map_add_le_levels
    (hs : ∀ a b, φ (f.level a ⊔ g.level b) = φ (f.level a) ⊔ φ (g.level b)) :
    (f+g).map φ h ≤ f.map φ h + g.map φ h := by
  rw [le_add_iff']
  intro a b
  rw [level_map, level_map, level_map, ← hs]
  exact h.mono (level_add_le_sup le_rfl)

end

lemma restrict_inf (f g : Score L) (x : L) :
    (f ⊓ g).restrict x = f.restrict x ⊓ g.restrict x :=
  map_inf_of _ _ _ _ (restrictMap_inf x)

lemma AlignedAt.restrict_sup (h : f.AlignedAt x) (g : Score L) :
    (f ⊔ g).restrict x = f.restrict x ⊔ g.restrict x := by
  obtain ⟨_,_,_⟩ := gap L
  exact ext (fun t => restrictMap_sup (h t))

lemma restrict_add_ge (f g : Score L) (x : L) :
    f.restrict x + g.restrict x ≤ (f+g).restrict x :=
  map_add_ge _ _ _ _ (restrictMap_inf x)

lemma AlignedAt.restrict_add (h : f.AlignedAt x) (g : Score L) :
    (f+g).restrict x = f.restrict x + g.restrict x := by
  obtain ⟨_,_,_⟩ := gap L
  exact le_antisymm
    (map_add_le_levels f g _ (isMap_restrict x) fun a _ => restrictMap_sup (h a))
    (restrict_add_ge f g x)

variable [Fact (x ≤ y)]

lemma AlignedAt.grade_inf (h : f.AlignedAt x) (g : Score L) :
    (f ⊓ g).grade x y = f.grade x y ⊓ g.grade x y := by
  obtain ⟨_,_,_⟩ := gap L
  exact ext (fun t => gradeMap_inf (h t))

lemma AlignedAt.grade_sup (h : f.AlignedAt y) (g : Score L) :
    (f ⊔ g).grade x y = f.grade x y ⊔ g.grade x y := by
  obtain ⟨_,_,_⟩ := gap L
  exact ext (fun t => gradeMap_sup (h t))

lemma AlignedAt.grade_add_ge (h : f.AlignedAt x) (g : Score L) :
    f.grade x y + g.grade x y ≤ (f+g).grade x y := by
  obtain ⟨_,_,_⟩ := gap L
  exact map_add_ge_levels f g _ (isMap_grade x y) (fun a _ => gradeMap_inf (h a))

lemma AlignedAt.grade_add_le (h : f.AlignedAt y) (g : Score L) :
    (f+g).grade x y ≤ f.grade x y + g.grade x y := by
  obtain ⟨_,_,_⟩ := gap L
  exact map_add_le_levels f g _ (isMap_grade x y) (fun a _ => gradeMap_sup (h a))

lemma AlignedAt.grade_add (hx : f.AlignedAt x) (hy : f.AlignedAt y) (g : Score L) :
    (f+g).grade x y = f.grade x y + g.grade x y :=
  le_antisymm (hy.grade_add_le g) (hx.grade_add_ge g)

variable {a : ℝ}

omit [HasGap L] in
lemma gradeMap_top_of {u : L} (h : y ≤ u) :
    gradeMap x y u = ⊤ := by
  apply Subtype.ext
  rw [coe_gradeMap,inf_eq_right.mpr h,sup_eq_left.mpr Fact.out]
  rfl

omit [HasGap L] in
lemma gradeMap_bot_of {u : L} (h : u ≤ x) :
    gradeMap x y u = ⊥ := by
  apply Subtype.ext
  rw [coe_gradeMap,sup_eq_right.mpr (inf_le_left.trans h)]
  rfl

lemma grade_ge_of_level (h : y ≤ f.level a) : const a ≤ f.grade x y :=
  (const_le_iff _).mpr (gradeMap_top_of h)

lemma grade_le_of_strict (h : f.strict a ≤ x) : f.grade x y ≤ const a := by
  rw [le_const_iff,strict_grade]
  exact gradeMap_bot_of h

lemma grade_add_ge_of_level (h : y ≤ f.level a) (g : Score L) :
    (g.grade x y).shift a ≤ (f+g).grade x y := by
  obtain ⟨_,_,_⟩ := gap L
  intro b
  rw [level_shift,level_grade,level_grade]
  have hx : x ≤ y := Fact.out
  have e : gradeMap x y (f.level a ⊓ g.level (b-a)) = gradeMap x y (g.level (b-a)) := by
    rw [gradeMap_inf (.inl (hx.trans h)),gradeMap_top_of h,top_inf_eq]
  rw [← e]
  exact (isMap_grade x y).mono (inf_le_level_add (by linarith))

lemma grade_add_le_of_strict (h : f.strict a ≤ x) (g : Score L) :
    (f+g).grade x y ≤ (g.grade x y).shift a := by
  obtain ⟨_,_,_⟩ := gap L
  rw [le_iff_slack]
  intro b c hbc
  rw [level_shift,level_grade,level_grade]
  let d := c-b+a
  have hd : a < d := by unfold d; linarith
  have hx : f.level d ≤ x := (f.level_le_strict hd).trans h
  have e : gradeMap x y (f.level d ⊔ g.level (b-a)) = gradeMap x y (g.level (b-a)) := by
    rw [gradeMap_sup (.inr (hx.trans Fact.out)),gradeMap_bot_of hx,bot_sup_eq]
  rw [← e]
  exact (isMap_grade x y).mono (level_add_le_sup (by unfold d; linarith))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score
