module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Glass.Bracket
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.BasicAPI

/-!
# Split bracket formulas, twists on chamber models
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Section
open scoped ENNReal

variable {D : DivSys} {F : Fam D} {E : Type} [CompleteLattice E] [Ranked E]

open Set

private lemma project {a b x z : F} (dj : a ⊓ b = ⊥) (key : z ≤ a ⊔ b) (u : x ≤ a) :
    (z ⊔ b) ⊓ a ≤ x ↔ z ≤ x ⊔ b := by
  constructor
  · intro h
    have k := sup_le_sup h (le_refl b)
    rw [inf_sup_assoc_of_le _ le_sup_right, inf_of_le_left (sup_le key le_sup_right)] at k
    exact le_sup_left.trans k
  · intro h
    refine (inf_le_inf (sup_le h le_sup_right) le_rfl).trans ?_
    rw [sup_inf_assoc_of_le _ u, inf_comm b, dj,sup_bot_eq]

private lemma pair {a b x y z : F} (dj : a ⊓ b = ⊥) (key : z ≤ a ⊔ b)
    (u : x ≤ a) (v : y ≤ b) :
    z ≤ x ⊔ y ↔ (z ⊔ b) ⊓ a ≤ x ∧ (z ⊔ a) ⊓ b ≤ y := by
  rw [project dj key u, project ((inf_comm ..).trans dj) (key.trans_eq (sup_comm ..)) v,
    sup_comm y a, ← le_inf_iff]
  rw [sup_inf_assoc_of_le _ (u.trans le_sup_left), ← inf_sup_assoc_of_le _ v,
    inf_comm b, dj,bot_sup_eq]

private lemma meet_pair {a b x x' y y' : F} (dj : a ⊓ b = ⊥)
    (u : x ≤ a) (v : y ≤ b) (u' : x' ≤ a) (v' : y' ≤ b) :
    (x ⊔ y) ⊓ (x' ⊔ y') = (x ⊓ x') ⊔ (y ⊓ y') := by
  let z := (x ⊔ y) ⊓ (x' ⊔ y')
  have key : z ≤ a ⊔ b := inf_le_left.trans (sup_le_sup u v)
  refine le_antisymm ((pair dj key (inf_le_left.trans u) (inf_le_left.trans v)).mpr ?_)
    (le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le_sup inf_le_right inf_le_right))
  obtain ⟨p,q⟩ := (pair dj key u v).mp inf_le_left
  obtain ⟨p',q'⟩ := (pair dj key u' v').mp inf_le_right
  exact ⟨le_inf p p',le_inf q q'⟩

private lemma seal_one {a b x y : F} (dj : a ⊓ b = ⊥)
    (u : x ≤ a) (v : y ≤ b) (sx : F.bd x = x) :
    (F.bd (x ⊔ y) ⊔ b) ⊓ a ≤ x := by
  have t : F.bd (x ⊔ y) ⊔ b ≤ F.bd (x ⊔ b) :=
    sup_le (F.bd.monotone (sup_le_sup le_rfl v)) (le_sup_right.trans (F.le_bd _))
  refine (inf_le_inf t (F.le_bd a)).trans ?_
  rw [← F.bd_inf, sup_inf_assoc_of_le _ u, inf_comm b, dj, sup_bot_eq, sx]

private lemma seal_pair {a b x y : F} (dj : a ⊓ b = ⊥)
    (ab : F.bd (a ⊔ b) = a ⊔ b) (u : x ≤ a) (v : y ≤ b)
    (sx : F.bd x = x) (sy : F.bd y = y) : F.bd (x ⊔ y) = x ⊔ y := by
  have k := (F.bd.monotone (sup_le_sup u v)).trans_eq ab
  refine le_antisymm ((pair dj k u v).mpr ⟨seal_one dj u v sx, ?_⟩) (F.le_bd _)
  rw [sup_comm x y]
  exact seal_one ((inf_comm ..).trans dj) v u sy

namespace Glass
variable (g : Glass F E) {S : Stencil E}

/-- Weight in a set of chambers. -/
abbrev sectionAt (x : S.I → F) (s : Set S.I) :=
  row (fun i => x i ⊓ g.inc (S.pin i)) s

private lemma disj (sp : S.Split) {s : Set S.I} {i} (no : i ∉ s) :
    g.inc (S.pin i) ⊓ g.inc (row S.pin s) = ⊥ := by
  have hs : IsLowerSet s := fun _ _ l h => sp l ▸ h
  have e : Iic i ∩ s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨h,k⟩ =>
    no (sp (mem_Iic.mp h) ▸ k)
  rw [← map_inf, ← row_principal S.mono i, ← S.row_inter (isLowerSet_Iic _) hs,
    e,row_empty,map_bot]

private lemma set_le (x : S.I → F) (s) :
    g.sectionAt x s ≤ g.inc (row S.pin s) :=
  row_le fun _ h => inf_le_right.trans (g.mono (le_row _ h))

lemma bracket_inf (sp : S.Split) (x y : S.I → F) :
    g.bracket S x ⊓ g.bracket S y = g.bracket S (fun i => x i ⊓ y i) := by
  unfold bracket
  generalize univ = s
  induction s, toFinite s using Set.Finite.induction_on with
  | empty => simp
  | @insert i s no _ ih =>
    rw [row_insert,row_insert,row_insert, meet_pair (g.disj sp no)
      inf_le_right (g.set_le x s) inf_le_right (g.set_le y s), ih,
      inf_inf_inf_comm, inf_idem]

lemma bd_inc (a) : F.bd (g.inc a) = g.inc a := by
  rw [← g.rep, Fam.bd_rep]

lemma seal_set (sp : S.Split) {x : S.I → F} (h : ∀ i, F.bd (x i) = x i) (s) :
    F.bd (g.sectionAt x s) = g.sectionAt x s := by
  unfold sectionAt
  induction s, toFinite s using Set.Finite.induction_on with
  | empty => simp
  | @insert i s no _ ih =>
    rw [row_insert]
    refine seal_pair (g.disj sp no) ?_ inf_le_right (g.set_le x s) ?_ ih
    · rw [← map_sup,g.bd_inc]
    · rw [F.bd_inf,h,g.bd_inc]

lemma bd_bracket (sp : S.Split) {x : S.I → F} (h : ∀ i, F.bd (x i) = x i) :
    F.bd (g.bracket S x) = g.bracket S x :=
  g.seal_set sp h _

variable (S)

/-- Literal chamber sum of scalar lines. -/
def plate (d : S.I → D) := g.bracket S (fun i => (F.line (d i)).val)

lemma plate_const (d) : g.plate S (fun _ => d) = (F.line d).val :=
  g.flat S (Quiet.scalar _)

lemma plate_mono {d d' : S.I → D} (l : ∀ i, d i ≤ d' i) :
    g.plate S d ≤ g.plate S d' :=
  g.bracket_mono fun i => F.line_mono (l i)

lemma plate_bounds (d : S.I → D) : F.Small (g.plate S d) ∧ F.Large (g.plate S d) := by
  obtain ⟨a,lo⟩ := (Set.finite_range d).bddBelow
  obtain ⟨b,hi⟩ := (Set.finite_range d).bddAbove
  constructor
  · refine (F.line b).small.mono ?_
    rw [← g.plate_const S]
    exact g.plate_mono S fun i => hi (Set.mem_range_self i)
  · refine (F.line a).large.mono ?_
    rw [← g.plate_const S]
    exact g.plate_mono S fun i => lo (Set.mem_range_self i)

def split (sp : S.Split) (d : S.I → D) : F.Model where
  val := g.plate S d
  small := (g.plate_bounds _ _).1
  large := (g.plate_bounds _ _).2
  closed := g.bd_bracket sp (fun _ => (F.line _).closed)

open Fam
variable [F.Sound] [BasicAPI]

lemma twist_split (sp : S.Split) (d : S.I → D) (e : D) :
    twist e (g.split S sp d) = g.split S sp (fun i => e + d i) := by
  apply Model.val_injective
  rw [← F.basic.turn_model]
  let x i := (F.line (d i)).val
  let y i := (F.line (e+d i)).val
  change F.turn e (g.sectionAt x univ) = g.sectionAt y univ
  generalize univ = s
  induction s, toFinite s using Set.Finite.induction_on with
  | empty =>
    rw [sectionAt,sectionAt,row_empty,row_empty]
    simpa only [F.basic.rep_bot] using F.basic.turn_rep e ⊥
  | @insert i s _ _ ih =>
    have inc : F.turn e (g.inc (S.pin i)) = g.inc (S.pin i) := by
      rw [← g.rep,F.basic.turn_rep]
    have xy : F.turn e (x i) = y i := by
      unfold x y
      rw [F.basic.turn_model, F.basic.twist_line]
    unfold sectionAt at ih ⊢
    rw [row_insert,F.basic.turn_sup,F.basic.turn_inf,inc,xy,ih,
      ← row_insert (fun i => y i ⊓ g.inc (S.pin i)) i]
    exact g.seal_set sp (fun i => (F.line (e+d i)).closed) _

end Glass

end OAI.NumberTheory.Langlands.BlochKato.Sheets
