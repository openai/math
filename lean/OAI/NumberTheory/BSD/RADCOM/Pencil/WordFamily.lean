module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Word
import OAI.NumberTheory.BSD.RADCOM.Pencil.Assoc
import OAI.NumberTheory.BSD.RADCOM.Pencil.WordAPI

/-!
# Simultaneous strict products

`Family.fuse`: family of product presentations with an intersection
property. Produces a single pencil realizing all of them.
This supplies the inductive step of the word theorem. This file
discharges `WordService` relative to `Pen.Laws`.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Pen.WordFamily
open Sheet Filter
variable {T : Tower} {C : Sheet} {ι : Type*}

/-! ## Gluing on cofinal grids -/

section
variable [T.Laws] [Laws] [C.Tensor] [C.Tag] [C.Linear KB]
variable (P : ι → Pen T C) (D : ι → Set (HMat ℕ)) (color : Set ℝ)

/-- Glue pens agreeing on chart overlaps. Tag off the charts. -/
theorem glue [Nonempty ι] (ink : color.Nonempty) (fine : ∀ i, (P i).Fine)
    (supp : ∀ i j, (P i).supp = (P j).supp)
    (dom : ∀ i j, (P i).dom = (P j).dom)
    (sub : ∀ i, D i ⊆ (P i).dom)
    (large : ∀ i, ∀ᶠ q : ℚ in atTop, q • HMat.diagId (P i).supp ∈ D i)
    (overlap : ∀ i j, (P i).EqOn (P j) (D i ∩ D j))
    (colors : ∀ i, ∀ u ∈ D i, ((P i).obj u).Colors color) :
    ∃ F : Pen T C, F.Fine ∧ F.Colors color ∧
      ∀ i, F.supp = (P i).supp ∧ F.dom = (P i).dom ∧ F.EqOn (P i) (D i) := by
  let i₀ : ι := Classical.ofNonempty
  have large' (i j) : ∀ᶠ q : ℚ in atTop, q • HMat.diagId (P i).supp ∈ D j := by
    rw [supp i j]; exact large j
  have cmp (i) : ∃ a, (P i₀).IsoOn (P i) a (D i) ∧ Set.EqOn a (P i₀).id (D i₀ ∩ D i) := by
    obtain ⟨iso,e⟩ := (overlap i₀ i).extend (fine i₀).lex (fine i).lex
      (Set.inter_subset_inter (sub i₀) (sub i))
      (cofinal_of_eventually_diag ((large' i i₀).and (large i)))
    exact ⟨_, (iso.right (dom i i₀).le).mono (sub i), e⟩
  choose a ha e using cmp
  have coherent (i j) : Set.EqOn (a i) (a j) (D i ∩ D j) := by
    apply ((ha i).toHomOn.mono Set.inter_subset_left).eq_of_cofinal
      (((ha j).toHomOn.mono Set.inter_subset_right).of_eqOn (.refl ..) (overlap i j))
      (fine i).lex (Set.inter_subset_left.trans (sub i))
      (Set.inter_subset_right (s := D i₀))
      (cofinal_of_eventually_diag ((large' i i₀).and ((large i).and (large' i j))))
    intro u hu
    exact (e i ⟨hu.1,hu.2.1⟩).trans (e j ⟨hu.1,hu.2.2⟩).symm
  have move (u) : ∃ f : C.Arr, f.src = (P i₀).obj u ∧ f.Iso ∧ f.tgt.Colors color ∧
      ∀ i, u ∈ D i → a i u = f := by
    by_cases h : ∃ i, u ∈ D i
    · obtain ⟨i,hu⟩ := h
      exact ⟨_, (ha i).src hu, (ha i).isIso hu, by rw [(ha i).tgt hu]; exact colors i u hu,
        fun j hv => coherent j i ⟨hv,hu⟩⟩
    · obtain ⟨r,hr⟩ := ink
      exact ⟨_, Ob.src_enter _ r, Ob.iso_enter .., by rw [Ob.tgt_enter]; exact .tag _ hr,
        fun i hu => (h ⟨i,hu⟩).elim⟩
  choose f src iso colored matchEq using move
  have h := ((P i₀).isoOn_relabel (D := (P i₀).dom) (fun u _ => src u) (fun u _ => iso u)).symm
  refine ⟨(P i₀).relabel f,
    ⟨h.ex_congr (fine i₀).ex rfl rfl,
      h.linear (fine i₀).linear Set.Subset.rfl, (fine i₀).nonempty⟩,
    fun u _ => colored u, fun i => ⟨supp i₀ i, dom i₀ i, ?_⟩⟩
  exact ((ha i).congr fun u => matchEq u i).eqOn_relabel

end

/-! ## Family of products -/

variable [C.Tensor]

/-- L,R and L',R' are two product presentations where the latter is
obtained from the former by moving a factor across. -/
def Shift (L R L' R' : Pen T C) : Prop :=
  ∃ M, L'.Product L M ∧ R.Product M R' ∧ Domain M.supp M.dom

theorem Shift.matching [T.BasicLaws] {L R L' R' H H' : Pen T C} (s : Shift L R L' R')
    (p : H.Product L R) (q : H'.Product L' R') (h : H.Act) (h' : H'.Act)
    (hl : Domain L.supp L.dom) (hr : Domain R'.supp R'.dom) :
    H.supp = H'.supp ∧ H.dom = H'.dom ∧
      H.EqOn H' (boxDom L.dom R.dom ∩ boxDom L'.dom R'.dom) := by
  obtain ⟨M,pl,pr,hm⟩ := s
  refine ⟨(q.assoc_supp pl.toJoint p.toJoint pr.toJoint).symm,
    (q.assoc_dom pl p pr hl.toWidths hm.toWidths hr.toWidths).symm, ?_⟩
  rw [Set.inter_comm, pl.assoc_overlap pr hl hm hr q.disjoint]
  exact (q.assoc_eqOn pl.toJoint p.toJoint pr.toJoint h' h hl.toWidths hm.toWidths hr.toWidths).symm

variable [C.Linear KB] [C.Tag]

/-- A family of matching product presentations. For every pair of
indices, there is another index giving a common refinement by a shift,
with left support the intersection of the two left supports. -/
structure Family (L R : ι → Pen T C) (c : Set ℝ) : Prop where
  ink : c.Nonempty
  left (i) : (L i).Fine
  right (i) : (R i).Fine
  colors_left (i) : (L i).Colors c
  colors_right (i) : (R i).Colors c
  meet (i j) : ∃ k, (L k).supp = (L i).supp ∩ (L j).supp ∧
    Shift (L k) (R k) (L i) (R i) ∧ Shift (L k) (R k) (L j) (R j)

namespace Family
variable {L R P : ι → Pen T C} {c : Set ℝ}

theorem matching [T.BasicLaws] (fam : Family L R c)
    (prod : ∀ i, (P i).Product (L i) (R i)) (act : ∀ i, (P i).Act)
    (i j : ι) :
    (P i).supp = (P j).supp ∧ (P i).dom = (P j).dom ∧
      (P i).EqOn (P j) (boxDom (L i).dom (R i).dom ∩ boxDom (L j).dom (R j).dom) := by
  obtain ⟨k,hk,si,sj⟩ := fam.meet i j
  let box a := boxDom (L a).dom (R a).dom
  have hl a := (fam.left a).domain
  have hr a := (fam.right a).domain
  obtain ⟨li,di,ei⟩ := si.matching (prod k) (prod i) (act k) (act i) (hl k) (hr i)
  obtain ⟨lj,dj,ej⟩ := sj.matching (prod k) (prod j) (act k) (act j) (hl k) (hr j)
  have split (a) {w} (hw : w ∈ box a) : SplitAt (L a).supp w :=
    (hl a).toWidths.splitAt (hr a).toWidths (prod a).disjoint hw
  have sub : box i ∩ box j ⊆ box k := by
    rintro w ⟨hi,hj⟩
    apply ((prod k).boxDom_iff_splitAt (hl k) (hr k) (di.ge ((prod i).subset hi))).mpr
    rw [hk]
    exact (split i hi).inter (split j hj)
  exact ⟨li.symm.trans lj, di.symm.trans dj,
    (ei.symm.mono (Set.subset_inter sub Set.inter_subset_left)).trans
      (ej.mono (Set.subset_inter sub Set.inter_subset_right))⟩

variable [T.Laws] [Laws] [Nonempty ι]

theorem fuse_of_products (fam : Family L R c)
    (prod : ∀ i, (P i).Product (L i) (R i)) (fine : ∀ i, (P i).Fine) :
    ∃ F : Pen T C, F.Fine ∧ F.Colors c ∧ ∀ i, F.Product (L i) (R i) := by
  have m := fam.matching prod (fun i => (fine i).act)
  obtain ⟨F,hf,col,h⟩ := glue P (fun i => boxDom (L i).dom (R i).dom) c fam.ink fine
    (fun i j => (m i j).1) (fun i j => (m i j).2.1) (fun i => (prod i).subset)
    (fun i => by
      rw [(prod i).supp]
      exact boxDom_eventually_diag ((fam.left i).eventually_diag (fam.left i).nonempty)
        ((fam.right i).eventually_diag (fam.right i).nonempty) (prod i).disjoint)
    (fun i j => (m i j).2.2)
    (by
      rintro i _ ⟨u,hu,v,hv,rfl⟩
      rw [(prod i).obj hu hv]
      exact .mul (fam.colors_left i hu) (fam.colors_right i hv))
  exact ⟨F, hf, col, fun i => (prod i).of_eqOn (h i).1 (h i).2.1 (h i).2.2⟩

theorem fuse [C.Reg] [C.Compatible KB] (fam : Family L R c) (ready : ∀ i, (L i).Ready (R i)) :
    ∃ F : Pen T C, F.Fine ∧ F.Colors c ∧ ∀ i, F.Product (L i) (R i) :=
  fam.fuse_of_products (P := fun i => (L i).prod (R i)) (fun i => (ready i).product)
    (fun i => ⟨(ready i).ex (fam.left i).ex (fam.right i).ex, (ready i).linear,
      (ready i).product.nonempty (fam.left i).nonempty (fam.right i).nonempty⟩)

end Family

/-! ## Word induction step -/

variable {α : Type} [DecidableEq α]
variable {P : Finset α → Pen T C} {color : α → Set ℝ} {S a b : Finset α} {V : C.Ob → Prop}

/-- Word data with the top product missing. -/
structure MissingTop (P : Finset α → Pen T C) (color : α → Set ℝ) (S : Finset α)
    (V : C.Ob → Prop) : Prop where
  input : WordInput P color S V
  strict {a : Finset α} : a ⊂ S → StrictOn P color a
  large : 1 < S.card

namespace MissingTop
variable (h : MissingTop P color S V)
include h

theorem product (hd : Disjoint a b) (hab : a ∪ b ⊂ S) :
    (P (a ∪ b)).Product (P a) (P b) :=
  (h.strict hab).product Finset.subset_union_left Finset.subset_union_right hd

theorem supp (ha : a ⊂ S) : (P a).supp = a.biUnion fun i => (P {i}).supp :=
  (h.strict ha).supp Finset.Subset.rfl

theorem colors (ha : a ⊂ S) : (P a).Colors (⋃ i ∈ a, color i) :=
  (h.strict ha).colors Finset.Subset.rfl

theorem colors_full (ha : a ⊂ S) : (P a).Colors (⋃ i ∈ S, color i) :=
  (h.colors ha).mono (Set.biUnion_subset_biUnion_left ha.1)

theorem apart (ha : a ⊂ S) (hb : b ⊂ S) (hd : Disjoint a b) :
    (P a).Apart (P b) :=
  (h.colors ha).apart (h.colors hb) (h.input.separate_iUnion ha.1 hb.1 hd)

theorem disjoint (ha : a ⊂ S) (hb : b ⊂ S) (hd : Disjoint a b) :
    Disjoint (P a).supp (P b).supp := by
  rw [h.supp ha, h.supp hb]
  exact h.input.disjoint_biUnion ha.1 hb.1 hd

theorem inter (ha : a ⊂ S) (hb : b ⊂ S) :
    (P (a ∩ b)).supp = (P a).supp ∩ (P b).supp := by
  rw [h.supp ha, h.supp hb, h.supp ((Finset.inter_subset_left (s₁ := a)).trans_ssubset ha)]
  exact h.input.inter_biUnion ha.1 hb.1

theorem shift (hab : a ⊆ b) (hb : b ⊂ S) (ha : S \ a ⊂ S) :
    Shift (P a) (P (S \ a)) (P b) (P (S \ b)) := by
  have e : b \ a ∪ (S \ b) = S \ a := by
    ext
    simp only [Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun h => h.elim (fun k => ⟨hb.1 k.1,k.2⟩) (fun k => ⟨k.1,fun z => k.2 (hab z)⟩),
      fun k => if t : _ ∈ b then Or.inl ⟨t,k.2⟩ else Or.inr ⟨k.1,t⟩⟩
  refine ⟨P (b \ a), ?_, ?_, ((h.strict (Finset.sdiff_subset.trans_ssubset hb)).ex
    Finset.Subset.rfl).toDomain⟩
  · have e₁ := Finset.union_sdiff_of_subset hab
    have p := h.product Finset.disjoint_sdiff (e₁.symm ▸ hb)
    rwa [e₁] at p
  · exact e ▸ h.product (Finset.disjoint_sdiff.mono_left Finset.sdiff_subset) (e.symm ▸ ha)

variable [T.Laws] [Laws]

theorem sound (ha : a ⊂ S) : (P a).Sound V :=
  (h.strict ha).sound (h.input.mono ha.1) Finset.Subset.rfl

theorem ready (ha : a ⊂ S) (hb : b ⊂ S) (hd : Disjoint a b) : (P a).Ready (P b) :=
  h.input.closed.ready (h.sound ha) (h.sound hb) (h.disjoint ha hb hd)

variable [C.Reg] [C.Compatible KB]

theorem top :
    ∃ F : Pen T C, F.Fine ∧ F.Colors (⋃ i ∈ S, color i) ∧
      ∀ ⦃a b : Finset α⦄, a ⊂ S → b ⊂ S → Disjoint a b → a ∪ b = S → F.Product (P a) (P b) := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (lt_trans Nat.zero_lt_one h.large)
  let J := {a : Finset α // a ⊂ S ∧ i ∈ a}
  have : Nonempty J :=
    ⟨⟨{i}, ⟨Finset.singleton_subset_iff.mpr hi,
      fun h' => (not_le.mpr h.large) (by simpa using Finset.card_le_card h')⟩, by simp⟩⟩
  have co (j : J) : S \ j.1 ⊂ S :=
    ⟨Finset.sdiff_subset, fun k => (Finset.mem_sdiff.mp (k hi)).2 j.2.2⟩
  have fam : Family (fun j : J => P j.1) (fun j => P (S \ j.1)) (⋃ i ∈ S, color i) := by
    refine ⟨(h.input.ink hi).mono (Set.subset_biUnion_of_mem hi),
      fun j => (h.sound j.2.1).fine, fun j => (h.sound (co j)).fine,
      fun j => h.colors_full j.2.1, fun j => h.colors_full (co j), ?_⟩
    intro j k
    let m : J := ⟨j.1 ∩ k.1, Finset.inter_subset_left.trans_ssubset j.2.1,
      Finset.mem_inter.mpr ⟨j.2.2,k.2.2⟩⟩
    exact ⟨m, h.inter j.2.1 k.2.1, h.shift Finset.inter_subset_left j.2.1 (co m),
      h.shift Finset.inter_subset_right k.2.1 (co m)⟩
  obtain ⟨F,fine,col,prod⟩ := fam.fuse fun j => h.ready j.2.1 (co j) Finset.disjoint_sdiff
  have left {a b} (ha : a ⊂ S) (hd : Disjoint a b) (e : a ∪ b = S) (hi : i ∈ a) :
      F.Product (P a) (P b) := by
    have : S \ a = b := by
      rw [← e, Finset.union_comm, Finset.union_sdiff_self, Finset.sdiff_eq_self_of_disjoint hd.symm]
    rw [← this]; exact prod ⟨a,ha,hi⟩
  refine ⟨F,fine,col, ?_⟩
  intro a b ha hb hd e
  rw [← e] at hi
  rcases Finset.mem_union.mp hi with ha'|hb'
  · exact left ha hd e ha'
  · exact (left hb hd.symm ((Finset.union_comm ..).trans e) hb').symm (h.apart hb ha hd.symm)

/-- Fill in a missing top word. -/
theorem extend :
    ∃ Q, (∀ ⦃a⦄, a ⊂ S → Q a = P a) ∧ StrictOn Q color S := by
  obtain ⟨F,fine,col,prod⟩ := h.top
  let Q a := if a = S then F else P a
  have qS : Q S = F := ite_eq_left rfl
  have eq {a} (ha : a ⊂ S) : Q a = P a := ite_eq_right (Finset.ssubset_iff_subset_ne.mp ha).2
  have em : ∅ ⊂ S := Finset.empty_ssubset.mpr
    (Finset.card_pos.mp (lt_trans Nat.zero_lt_one h.large))
  refine ⟨Q, fun _ => eq, .of_nonempty (by rw [eq em]; exact h.input.unit) ?_ ?_⟩
  · intro a ha _
    by_cases e : a = S
    · rw [e,qS]
      exact ⟨fine.ex, fine.linear, col⟩
    · have pa := Finset.ssubset_iff_subset_ne.mpr ⟨ha,e⟩
      rw [eq pa]
      exact ⟨(h.sound pa).ex, (h.sound pa).linear, h.colors pa⟩
  · rintro a b ha hb hd ⟨i,hi⟩ ⟨j,hj⟩
    have pa : a ⊂ S := ⟨ha, fun t => Finset.disjoint_right.mp hd hj (t (hb hj))⟩
    have pb : b ⊂ S := ⟨hb, fun t => Finset.disjoint_left.mp hd hi (t (ha hi))⟩
    rw [eq pa, eq pb]
    by_cases e : a ∪ b = S
    · rw [e,qS]; exact prod pa pb hd e
    · have pab := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.union_subset ha hb,e⟩
      rw [eq pab]
      exact h.product hd pab

end MissingTop

/-! ## Dependent choices -/

/-- Well-founded local constraint recursion. -/
theorem local_choice {A B : Type*} [PartialOrder A] [WellFoundedLT A] [Nonempty B]
    (G : (A → B) → A → Prop)
    (congr : ∀ ⦃f g x⦄, (∀ y ≤ x, f y = g y) → G f x → G g x)
    (step : ∀ f x, (∀ y < x, G f y) → ∃ g, (∀ y < x, g y = f y) ∧ G g x) :
    ∃ f, ∀ x, G f x := by
  classical
  choose! next agree good using step
  let recStep (x : A) (r : ∀ y : A, y < x → B) :=
    next (fun y => if h : y < x then r y h else Classical.ofNonempty) x x
  let f : A → B := wellFounded_lt.fix recStep
  refine ⟨f, fun x => wellFounded_lt.induction x ?_⟩
  intro x ih
  let p : A → B := fun y => if _ : y < x then f y else Classical.ofNonempty
  have gp (y) (hy : y < x) : G p y :=
    congr (fun _ h => by symm; exact dite_eq_left (lt_of_le_of_lt h hy)) (ih y hy)
  refine congr ?_ (good p x gp)
  intro y hy
  rcases lt_or_eq_of_le hy with h | rfl
  · exact (agree p x gp y h).trans (dite_eq_left h)
  · exact (wellFounded_lt.fix_eq recStep y).symm

variable [T.Laws] [Laws] [C.Reg] [C.Compatible KB]

theorem exists_word (P : Finset α → Pen T C) (color : α → Set ℝ) :
    ∃ Q, WordOutput P color Q := by
  let G (Q : Finset α → Pen T C) (S : Finset α) :=
    ((S.card ≤ 1 ∨ StrictOn P color S) → Q S = P S) ∧
    (∀ V, WordInput P color S V → StrictOn Q color S)
  have aux : ∃ Q, ∀ S, G Q S := by
    refine local_choice G ?_ ?_
    · intro F F' S e g
      exact ⟨fun h => (e S le_rfl).symm.trans (g.1 h),
        fun V h => (g.2 V h).congr fun a ha => (e a ha).symm⟩
    intro F S ih
    by_cases hfix : S.card ≤ 1 ∨ StrictOn P color S
    · refine ⟨P, fun a ha => ((ih a ha).1 ?_).symm, fun _ => rfl, fun _ h => ?_⟩
      · exact hfix.imp ((Finset.card_le_card ha.le).trans) (fun r => r.mono ha.le)
      · exact hfix.elim h.strict_small (fun h => h)
    have large : 1 < S.card := lt_of_not_ge (mt Or.inl hfix)
    by_cases hi : ∃ V, WordInput P color S V
    · obtain ⟨V,h⟩ := hi
      have eq (a) (ha : a ⊆ S) (small : a.card ≤ 1) : F a = P a := by
        have ne : a ≠ S := fun e => (not_le.mpr large) (e ▸ small)
        exact (ih a (lt_of_le_of_ne ha ne)).1 (.inl small)
      have mtp : MissingTop F color S V :=
        ⟨h.congr (eq ∅ (Finset.empty_subset S) (by simp))
            (fun i hi => eq {i} (Finset.singleton_subset_iff.mpr hi) (by simp)),
          fun {a} ha => (ih a ha).2 V (h.mono ha.1), large⟩
      obtain ⟨Q,e,q⟩ := mtp.extend
      exact ⟨Q,fun _ h => e h, fun h => (hfix h).elim, fun _ _ => q⟩
    · exact ⟨F,fun _ _ => rfl, fun h => (hfix h).elim, fun _ h => (hi ⟨_,h⟩).elim⟩
  obtain ⟨Q,q⟩ := aux
  have q₀ := (q ∅).1 (.inl (by simp))
  have q₁ (i) := (q {i}).1 (.inl (by simp))
  have sound {S V} (h : WordInput P color S V) :=
    ((q S).2 V h).sound (h.congr q₀ (fun i _ => q₁ i)) Finset.Subset.rfl
  exact ⟨Q, q₀, q₁, fun h => (q _).2 _ h,
    fun _ p => (q _).1 (.inr p), fun h => (sound h).all, fun h => (sound h).nonempty⟩

end OAI.NumberTheory.BSD.RADCOM.Pen.WordFamily

namespace OAI.NumberTheory.BSD.RADCOM.Pen

public theorem wordService [Laws] : WordService where
  build := WordFamily.exists_word

end OAI.NumberTheory.BSD.RADCOM.Pen
