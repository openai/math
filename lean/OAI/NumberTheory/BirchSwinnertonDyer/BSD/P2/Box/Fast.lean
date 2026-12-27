module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Bridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Rep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Basic
public import Mathlib.Data.Set.Card

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Tameness of box families

For our efficient log parameters the live count and total route length
can be polynomial in relative size; box widths and left-node widths
can be scaled-moderate (no lower bound).
-/

namespace BSD.P2.Box

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {ι κ I : Type} {b : Budget ι}
variable {P : Type*} [AddCommGroup P] [Lattice P] [Mass P ℝ] {r : P}
variable {D E : ι → Box I r} {u t : ι → Route I P}

structure Fast (b : Budget ι) (D : ι → Box I r) : Prop where
  size : Poly b.v (fun i => (D i).live.ncard)
  width : ∃ f, ScaledModerate b.v b.T f ∧ ∀ i a, mass (D i a) ≤ f i

structure Short (b : Budget ι) (u : ι → Route I P) : Prop where
  len : Poly b.v (fun i => (u i).length)
  width : ∃ f, ScaledModerate b.v b.T f ∧ ∀ i a s, s ∈ u i a → mass s.left ≤ f i

lemma Fast.base (b : Budget ι) : Fast b (fun _ => (Box.base : Box I r)) :=
  ⟨Poly.const _ _, _, ScaledModerate.const _ _ (mass r), fun _ _ => le_rfl⟩

lemma Short.base (b : Budget ι) : Short b (fun _ => (Box.base : Route I P)) :=
  ⟨Poly.const _ _, _, ScaledModerate.const _ _ 0, by simp⟩

lemma Fast.comp (h : Fast b D) (g : κ → ι) : Fast (b.comp g) (fun i => D (g i)) := by
  obtain ⟨f, hf, hf'⟩ := h.width
  exact ⟨h.size.comp g, _, hf.comp g, fun i => hf' _⟩

lemma Fast.mono (h : Fast b D) {b'} (e : b.Le b') : Fast b' D := by
  obtain ⟨f, hf, hf'⟩ := h.width
  exact ⟨e.rel.trans h.size, _, hf.mono e.rel e.scaleRatio, hf'⟩

lemma Short.comp (h : Short b u) (g : κ → ι) : Short (b.comp g) (fun i => u (g i)) := by
  obtain ⟨f, hf, hf'⟩ := h.width
  exact ⟨h.len.comp g, _, hf.comp g, fun i => hf' _⟩

lemma Short.mono (h : Short b u) {b'} (e : b.Le b') : Short b' u := by
  obtain ⟨f, hf, hf'⟩ := h.width
  exact ⟨e.rel.trans h.len, _, hf.mono e.rel e.scaleRatio, hf'⟩

lemma Fast.shrink (h : Fast b D) (h' : Fast b E)
    {F : ι → Box I r} (hl : ∀ i, (F i).live ⊆ (D i).live ∪ (E i).live)
    (hw : ∀ i a, F i a ≤ D i a ∨ F i a ≤ E i a) : Fast b F := by
  obtain ⟨f, hf, hf'⟩ := h.width
  obtain ⟨g, hg, hg'⟩ := h'.width
  refine ⟨(h.size.add h'.size).of_le' ?_, _, hf.max hg, fun i a => ?_⟩
  · intro i
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (Set.ncard_le_ncard (hl i) ((D i).finite_live.union (E i).finite_live)).trans
      (Set.ncard_union_le _ _)
  rcases hw i a with e|e
  · exact (OrderHomClass.monotone mass e).trans ((hf' i a).trans le_sup_left)
  · exact (OrderHomClass.monotone mass e).trans ((hg' i a).trans le_sup_right)

lemma Short.append (h : Short b u) (h' : Short b t) : Short b (fun i => u i ++ t i) := by
  obtain ⟨f, hf, hf'⟩ := h.width
  obtain ⟨g, hg, hg'⟩ := h'.width
  refine ⟨?_, _, hf.max hg, fun i a s hs => ?_⟩
  · simpa using h.len.add h'.len
  rcases List.mem_append.mp hs with hs|hs
  · exact (hf' i a s hs).trans le_sup_left
  · exact (hg' i a s hs).trans le_sup_right

lemma Short.step {s : ι → Node P} (a : ι → I)
    (w : ∃ f, ScaledModerate b.v b.T f ∧ ∀ i, mass (s i).left ≤ f i) :
    Short b (fun i => Box.step (a i) (s i)) := by
  obtain ⟨f,hf,hf'⟩ := w
  refine ⟨by simpa using Poly.const b.v 1, _, hf, fun i a' t ht => ?_⟩
  by_cases e : a' = a i
  · simp [e] at ht
    exact ht ▸ hf' _
  · simp [e] at ht

lemma length_le {u : Route I P} (hl : ∀ a, (u a).length ≤ 1)
    {S : Set I} (hf : S.Finite) (h : u.live ⊆ S) : u.length ≤ S.ncard := by
  rw [length, finsum_eq_sum_of_support_subset _ (s := hf.toFinset), Set.ncard_eq_toFinset_card _ hf]
  · simpa using Finset.sum_le_sum (fun a (_ : a ∈ hf.toFinset) => hl a)
  · rw [hf.coe_toFinset]
    exact fun a ha => h (fun e => ha (by simp [e]))

lemma Short.returning (h : Fast b D) (h' : Fast b E) (ret : ∀ i, Return (D i) (E i)) :
    Short b (fun i => (ret i).route) := by
  obtain ⟨f,hf,hf'⟩ := h.width
  refine ⟨(h.size.add h'.size).of_le' ?_, _, hf, fun i a s hs => ?_⟩
  · intro i; rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (length_le (ret i).size ((D i).finite_live.union (E i).finite_live)
      (ret i).live_subset).trans (Set.ncard_union_le _ _)
  · rw [((ret i).node a s hs).2]; exact hf' i a

variable [Positive r]

lemma Fast.card (h : Fast b D) :
    ScaledModerate b.v b.T (fun i => Fintype.card (D i).Index) := by
  obtain ⟨f,hf,hf'⟩ := h.width
  let S i := (D i).finite_live.toFinset
  apply ScaledModerate.congr
    (ScaledModerate.prod (fun i (a : S i) => count r (D i a)) ?_ ?_) (fun i => ?_)
  · refine h.size.congr fun i => ?_
    rw [Set.ncard_eq_toFinset_card _ (D i).finite_live, Fintype.card_coe]
  · refine (((hf.abs.div_const (mass r)).add (ScaledModerate.const _ _ 1)).comp Sigma.fst).of_le' ?_
    rintro ⟨i,a⟩
    change |(count r (D i a) : ℝ)| ≤ |f i| / mass r + 1
    rw [abs_of_nonneg (Nat.cast_nonneg _), count]
    exact (Nat.cast_le.mpr (Nat.ceil_mono (div_le_div_of_nonneg_right
      ((hf' i a).trans (le_abs_self _)) (ref_pos r).le))).trans
        (Nat.ceil_lt_add_one (div_nonneg (abs_nonneg _) (ref_pos r).le)).le
  · rw [Index.card _ (S i) (by simp [S]), Nat.cast_prod]
    exact Finset.prod_attach _ (fun a => (count r (D i a) : ℝ))

variable [IsOrderedAddMonoid P] [Fresh P]

lemma Short.cpath (h : Fast b D) (k : ∀ i, (D i).Index) :
    Short b (fun i => Box.cpath (D i) (k i)) := by
  refine ⟨h.size.of_le' ?_, _, ScaledModerate.const _ _ (mass r),
    fun i a s hs => (col_node _ _ _ _ hs).2⟩
  intro i; rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast length_le (fun _ => col_length ..) (D i).finite_live (cpath_live _ (k i))

lemma Short.dpath (h : Fast b D) (k : ∀ i, (D i).Index) :
    Short b (fun i => Box.dpath (D i) (k i)) := by
  refine ⟨h.size.of_le' ?_, _, ScaledModerate.const _ _ (mass r),
    fun i a s hs => (row_node _ _ _ _ hs).2⟩
  intro i; rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast length_le (fun _ => row_length ..) (D i).finite_live (dpath_live _ (k i))

variable {C : Type*} [Category C] [Preadditive C] (V : Box I r ⥤ C) [Binary V]
variable {V} {A : Type*} [Ring A]

namespace Rep

/-- Short route criterion for plots. -/
def Quick (ρ : Rep V A) (L : Plot A) : Prop :=
  ∀ ⦃ι : Type⦄ ⦃b : Budget ι⦄ ⦃u : ι → Route I P⦄
    (h : ∀ i, IsLoop r (u i)), Short b u → L.Tame b (fun i => ρ.loop (h i))

namespace Quick
variable {ρ : Rep V A} {L : Plot A} (q : ρ.Quick L)
include q

lemma entry (hD : Fast b D) (hE : Fast b E)
    (h : ∀ i, (u i).Valid (D i) (E i)) (hu : Short b u)
    (j : ∀ i, (E i).Index) (k : ∀ i, (D i).Index) :
    L.Tame b (fun i => Proj.Hom.matrix ((h i).eval ρ.rect) (j i) (k i)) :=
  (q (fun i => ((valid_d _ (k i)).append (h i)).append (valid_c _ (j i)))
    (((Short.dpath hD k).append hu).append (Short.cpath hE j))).congr
      (fun i => (ρ.entry_eval (h i) (j i) (k i)).symm)

lemma eval (hD : Fast b D) (hE : Fast b E)
    (h : ∀ i, (u i).Valid (D i) (E i)) (hu : Short b u) :
    L.Good b (fun i => Proj.Hom.matrix ((h i).eval ρ.rect)) := by
  refine Plot.Good.test hE.card hD.card ?_
  intro κ g j k
  exact q.entry (hD.comp g) (hE.comp g) (fun i => h _) (hu.comp g) j k

lemma map (hD : Fast b D) (hE : Fast b E) (h : ∀ i, D i ≤ E i) :
    L.Good b (fun i => Proj.Hom.matrix (inc ρ.rect (h i))) := by
  simpa only [Valid.eval_base] using
    q.eval hD hE (fun i => valid_base.mpr (h i)) (Short.base b)

lemma obj (hD : Fast b D) :
    L.Good b (fun i => (ρ.rect.obj (D i)).proj) := by
  simpa only [inc_id, Proj.Hom.matrix_id] using q.map hD hD (fun _ => le_rfl)

lemma proj (hD : Fast b D) (hE : Fast b E) {a : ι → I} {F : ι → Box I r}
    (h : ∀ i, Split (a i) (D i) (E i) (F i)) :
    L.Good b (fun i => Proj.Hom.matrix ((h i).proj ρ.rect)) := by
  obtain ⟨f,hf,hf'⟩ := hE.width
  simpa only [Split.eval_node] using
    q.eval hD hE (fun i => (h i).valid_node) (Short.step a ⟨_, hf, fun i => hf' i (a i)⟩)

lemma back (hD : Fast b D) (hE : Fast b E) (h : ∀ i, D i ≤ E i) :
    L.Good b (fun i => Proj.Hom.matrix (Box.back ρ.rect (h i))) := by
  refine Plot.Good.test hD.card hE.card ?_
  intro κ g j k
  choose ret hr using fun i => back_eval ρ.rect (h (g i)) (j i)
  exact (q.entry (hE.comp g) (hD.comp g) (fun i => (ret i).valid)
    (Short.returning (hD.comp g) (hE.comp g) ret) j k).congr (fun i => by rw [hr i])

end Quick

lemma Supported.back {ρ : Rep V A} {M : Support I A} (hs : ρ.Supported M) {S : Set I}
    {D E : Box I r} (e : D ≤ E) (hD : D.live ⊆ S) (hE : E.live ⊆ S) :
    Proj.Hom.over (Box.back ρ.rect e) (M S) := by
  intro j i
  obtain ⟨ret,hr⟩ := back_eval ρ.rect e j
  rw [hr]
  exact hs.eval ret.valid hE hD (ret.live_subset.trans (Set.union_subset hD hE)) _ _

end Rep

lemma Rep.Quick.cross {ρ : Rep V A} {L : Plot A} (q : ρ.Quick L)
    (hD : Fast b D) (hE : Fast b E) {a : ι → I} {T F : ι → Box I r}
    (e : ∀ i, D i ≤ T i) (h : ∀ i, Split (a i) (T i) (E i) (F i)) :
    L.Good b (fun i => Proj.Hom.matrix (inc ρ.rect (e i) ≫ (h i).proj ρ.rect)) := by
  obtain ⟨f,hf,hf'⟩ := hE.width
  refine (q.eval hD hE (fun i => (h i).valid_node.mono (e i) le_rfl)
    (Short.step a ⟨_, hf, fun i => hf' i (a i)⟩)).congr (fun i => ?_)
  rw [← Split.eval_node, Valid.inc_eval]

omit [IsOrderedAddMonoid P] [Fresh P] [Positive r]

lemma Fast.update (h : Fast b D) (a : ι → I) {p : ι → P}
    (hp : ScaledModerate b.v b.T (fun i => max (mass (p i)) 0)) :
    Fast b (fun i => (D i).update (a i) (p i)) := by
  obtain ⟨f,hf,hf'⟩ := h.width
  refine ⟨(h.size.add (Poly.const _ 1)).of_le' ?_, _, hp.max hf, fun i k => ?_⟩
  · intro i
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have hi : ((D i).update (a i) (p i)).live ⊆ insert (a i) (D i).live := by
      intro j hj
      by_cases e : j = a i
      · exact Or.inl e
      · exact Or.inr (fun t => hj (by rw [update_of_ne _ e,t]))
    exact_mod_cast (Set.ncard_le_ncard hi ((D i).finite_live.insert _)).trans (Set.ncard_insert_le ..)
  · by_cases e : k = a i
    · rw [e,update_self]; exact le_sup_left.trans le_sup_left
    · rw [update_of_ne _ e]; exact (hf' i k).trans le_sup_right

lemma Fast.single (a : ι → I) {p : ι → P}
    (hp : ScaledModerate b.v b.T (fun i => max (mass (p i)) 0)) :
    Fast b (fun i => (Box.single (a i) (p i) : Box I r)) :=
  (Fast.base b).update a hp

lemma Fast.joint_iff :
    Fast b D ↔ Poly b.v (fun i => (D i).live.ncard) ∧
    ScaledModerate (b.v ∘ Prod.fst) (b.T ∘ Prod.fst) (fun i => max (mass (D i.1 i.2)) 0) := by
  constructor
  · intro h; obtain ⟨f,hf,hf'⟩ := h.width
    refine ⟨h.size, ((hf.max (ScaledModerate.const _ _ 0)).comp Prod.fst).of_le' fun i => ?_⟩
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le_max (hf' _ _) le_rfl
  · rintro ⟨hs,hw⟩
    obtain ⟨g,hg⟩ := hw.bound
    exact ⟨hs, _, ScaledModerate.envelope g,
      fun i a => le_sup_left.trans ((le_abs_self _).trans (hg (i,a)))⟩

end BSD.P2.Box

end OAI.NumberTheory.BirchSwinnertonDyer
