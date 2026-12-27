module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wire.Depth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory SharedCat

variable {α ι : Type*} {s : Finset ι}

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] [Length.Complete C]

namespace Term

inductive IsInfOf (f : ι → Term α) : Finset ι → Term α → Prop where
  | singleton (i) : IsInfOf f {i} (f i)
  | cons (i : ι) {s e} (h : i ∉ s) (hs : s.Nonempty) (he : IsInfOf f s e) :
      IsInfOf f (s.cons i h) ((f i).inf e)

lemma exists_isInfOf (hs : s.Nonempty) (f : ι → Term α) :
    ∃ e, IsInfOf f s e := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => exact ⟨_,.singleton _⟩
  | cons i t h ht ih =>
    obtain ⟨e,he⟩ := ih; exact ⟨_,.cons i h ht he⟩

/-- A finite min term, in some order. -/
def infFinset (hs : s.Nonempty) (f : ι → Term α) : Term α :=
  (exists_isInfOf hs f).choose

lemma isInfOf_infFinset (hs : s.Nonempty) (f : ι → Term α) :
    IsInfOf f s (infFinset hs f) := (exists_isInfOf hs f).choose_spec

variable {L : Type*} [CompleteLattice L] [Score.HasGap L]

lemma eval_infFinset (hs : s.Nonempty) (f : ι → Term α) (g : α → Score L) :
    (infFinset hs f).eval g = s.inf' hs (fun i => (f i).eval g) := by
  have he := isInfOf_infFinset hs f
  generalize infFinset hs f = e at *
  induction he with
  | singleton => simp
  | cons i _ ht _ ih => rw [eval, Finset.inf'_cons ht, ih ht]

lemma evalSup_infFinset (hs : s.Nonempty) (f : ι → Term α) (g : α → Score L) :
    (infFinset hs f).evalSup g = s.sup' hs (fun i => (f i).evalSup g) := by
  have he := isInfOf_infFinset hs f
  generalize infFinset hs f = e at *
  induction he with
  | singleton => simp
  | cons i _ ht _ ih => rw [evalSup, Finset.sup'_cons ht, ih ht]

lemma mem_vars_infFinset (hs : s.Nonempty) (f : ι → Term α) (a) :
    a ∈ (infFinset hs f).vars ↔ ∃ i ∈ s, a ∈ (f i).vars := by
  have he := isInfOf_infFinset hs f
  generalize infFinset hs f = e at *
  induction he with
  | singleton => simp
  | cons i _ ht _ ih =>
    rw [mem_vars_inf, propext (ih ht)]
    simp_rw [Finset.mem_cons, or_and_right, exists_or]
    simp

end Term

namespace Score

variable {L : Type*} [CompleteLattice L] [HasGap L]

lemma level_inf' (hs : s.Nonempty) (f : ι → Score L) (t : ℝ) :
    (s.inf' hs f).level t = s.inf' hs (fun i => (f i).level t) :=
  map_finset_inf' (InfHom.mk (fun g : Score L => g.level t) (fun _ _ => rfl)) hs f

end Score

namespace Pole

lemma smul_pos_of_pos {x : ℝ} {p : Pole} (hx : 0 < x) (hp : 0 < p) : 0 < x • p :=
  (smul_nonneg hx.le hp.le).lt_of_ne (smul_ne_zero hx.ne' hp.ne').symm

lemma sum_eq_sup' (hs : s.Nonempty) {f : ι → Pole} (hf : ∀ i ∈ s, 0 ≤ f i)
    (hu : ∀ i ∈ s, ∀ j ∈ s, ∀ x, f i x ≠ 0 → f j x ≠ 0 → i = j) :
    ∑ i ∈ s, f i = s.sup' hs f := by
  refine le_antisymm (fun x => ?_) (Finset.sup'_le _ _ (fun _ hi => Finset.single_le_sum hf hi))
  rw [sum_apply]
  by_cases h : ∃ i ∈ s, f i x ≠ 0
  · obtain ⟨i,hi,hx⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi (fun j hj ne => by
      by_contra hc
      exact ne (hu j hj i hi x hc hx))]
    exact Finset.le_sup' f hi x
  push Not at h
  rw [Finset.sum_eq_zero h]
  obtain ⟨i,hi⟩ := hs
  exact ((hf i hi).trans (Finset.le_sup' f hi)) x

end Pole

namespace Wire

variable {W : Wire C} {r : ℝ} {p q d : Pole}

namespace HasLengthsBelow

lemma depth_sup (hw : W.HasLengthsBelow r p) {a b : Pole} (ha : 0 < a) (hb : 0 < b) :
    W.depth p (a ⊔ b) = W.depth p a ⊓ W.depth p b := by
  refine Score.ext fun t => ?_
  have e : t⁺ • (a ⊔ b) = (t⁺ • a) ⊔ (t⁺ • b) :=
    Pole.ext fun _ => mul_max_of_nonneg _ _ (posPart_nonneg t)
  rw [Score.level_inf, depth_level_clip hw (ha.trans_le le_sup_left), depth_level_clip hw ha,
    depth_level_clip hw hb, e, sub_sup, W.clipCut_inf]

lemma depth_smul (hw : W.HasLengthsBelow r p) {x : ℝ} (hx : 0 < x) (hd : 0 < d) :
    W.depth p (x • d) = (W.depth p d).scale x⁻¹ := by
  refine Score.ext fun t => ?_
  rw [Score.level_scale _ (inv_pos.mpr hx), hw.depth_level_smul hd,
    hw.depth_level_smul (Pole.smul_pos_of_pos hx hd), smul_smul, div_inv_eq_mul]

lemma depth_sup' (hw : W.HasLengthsBelow r p) (hs : s.Nonempty) {f : ι → Pole}
    (hf : ∀ i ∈ s, 0 < f i) :
    W.depth p (s.sup' hs f) = s.inf' hs (fun i => W.depth p (f i)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons i s _ hs ih =>
    simp only [Finset.forall_mem_cons] at hf
    have ht : 0 < s.sup' hs f :=
      let ⟨j,hj⟩ := hs
      (hf.2 j hj).trans_le (Finset.le_sup' f hj)
    rw [Finset.sup'_cons hs, Finset.inf'_cons hs, hw.depth_sup hf.1 ht, ih hf.2]

lemma depth_sum (hw : W.HasLengthsBelow r p) (hs : s.Nonempty) {f : ι → Pole}
    (hf : ∀ i ∈ s, 0 < f i) {a : ι → ℝ} (ha : ∀ i ∈ s, 0 < a i)
    (hu : ∀ i ∈ s, ∀ j ∈ s, ∀ x, f i x ≠ 0 → f j x ≠ 0 → i = j) :
    W.depth p (∑ i ∈ s, a i • f i) =
      s.inf' hs (fun i => (W.depth p (f i)).scale (a i)⁻¹) := by
  have h i hi := Pole.smul_pos_of_pos (ha i hi) (hf i hi)
  rw [Pole.sum_eq_sup' hs (fun i hi => (h i hi).le)
    (fun i hi j hj x h₁ h₂ => hu i hi j hj x (right_ne_zero_of_mul h₁)
      (right_ne_zero_of_mul h₂)), hw.depth_sup' hs h]
  exact Finset.inf'_congr _ rfl (fun i hi => hw.depth_smul (ha i hi) (hf i hi))

lemma pull_shift_depth (hw : W.HasLengthsBelow r q) (hp : p ≤ q)
    (hd : 0 < d) {b : ℝ} (h : ∀ x, d x ≠ 0 → q x - p x = b * d x) (t : ℝ) :
    (((W.depth q d).shift (-b)).level t).pull (W.incl hp) =
      (W.depth p d).level t := by
  rw [Score.level_shift, hw.depth_level_smul hd, (hw.mono hp).depth_level_smul hd,
    W.pull_clipCut]
  apply W.cut_congr
  ext x
  simp only [Pole.inf_apply, Pole.sub_apply, Pole.smul_apply, sub_neg_eq_add]
  by_cases hx : d x = 0
  · simp [hx, hp x]
  · rw [add_mul, ← h x hx, show q x - (t * d x + (q x - p x)) = p x - t * d x by ring]

/-- Lift a depth by combining shifted depths in disjoint directions. -/
lemma pull_depth_mix (hw : W.HasLengthsBelow r q) (hp : p ≤ q)
    (hs : s.Nonempty) {f : ι → Pole} (hf : ∀ i ∈ s, 0 < f i)
    {a b : ι → ℝ} (ha : ∀ i ∈ s, 0 < a i) (sum_eq : ∑ i ∈ s, a i • f i = d)
    (hu : ∀ i ∈ s, ∀ j ∈ s, ∀ x, f i x ≠ 0 → f j x ≠ 0 → i = j)
    (hb : ∀ i ∈ s, ∀ x, f i x ≠ 0 → q x - p x = b i * f i x) (t : ℝ) :
    ((s.inf' hs (fun i =>
      ((W.depth q (f i)).shift (-b i)).scale (a i)⁻¹)).level t).pull (W.incl hp) =
        (W.depth p d).level t := by
  rw [← sum_eq, (hw.mono hp).depth_sum hs hf ha hu, Score.level_inf', Score.level_inf']
  refine (map_finset_inf'
    (InfHom.mk _ (Subobject.pull_inf (W.incl hp))) hs _).trans ?_
  refine Finset.inf'_congr _ rfl fun i hi => ?_
  simp only [Function.comp_apply, Score.level_scale _ (inv_pos.mpr (ha i hi))]
  exact hw.pull_shift_depth hp (hf i hi) (hb i hi) _

end HasLengthsBelow

/-- Criterion for a cell recipe lifting a positive depth through a drop Δ. -/
def IsLiftRecipe (Δ d : Pole) (e : Term Cell) : Prop :=
  ∃ (s : Finset Cell) (hs : s.Nonempty) (a b : Cell → ℝ),
    (∀ c ∈ s, 0 < a c) ∧ (∑ c ∈ s, a c • c.pole) = d ∧
    (∀ c ∈ s, ∀ k ∈ s, ∀ x, c.pole x ≠ 0 → k.pole x ≠ 0 → c = k) ∧
    (∀ c ∈ s, ∀ x, c.pole x ≠ 0 → Δ x = b c * c.pole x) ∧
    e = Term.infFinset hs (fun c => ((Term.atom c).shift (-b c)).scale (a c)⁻¹)

lemma exists_isLiftRecipe (Δ : Pole) (hd : 0 < d) : ∃ e, IsLiftRecipe Δ d e := by
  obtain ⟨_,s,hp,hA,hΔ⟩ := d.exists_adapted₂ Δ
  let a (c : Cell) := d c.center
  let b (c : Cell) := Δ c.center
  let s' := s.filter fun c => 0 < a c
  have ha {c} (hc : c ∈ s') := (Finset.mem_filter.mp hc).2
  have hsub : s' ⊆ s := Finset.filter_subset _ _
  have sum_eq : ∑ c ∈ s', a c • c.pole = d := by
    refine (Finset.sum_subset hsub ?_).trans (hA.expand hp).symm
    intro c hc hn
    have : a c = 0 := by
      exact le_antisymm (not_lt.mp (fun h => hn (Finset.mem_filter.mpr ⟨hc,h⟩))) (hd.le _)
    rw [this, zero_smul]
  have hs : s'.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h =>
    hd.ne ((by rw [h, Finset.sum_empty] : 0 = ∑ c ∈ s', a c • c.pole).trans sum_eq)
  have mem {c : Cell} {x} (h : c.pole x ≠ 0) : x ∈ c.set := by
    by_contra hn
    simp [hn] at h
  refine ⟨_,s',hs,a,b, fun _ hc => ha hc,sum_eq,?_,?_,rfl⟩
  · exact fun _ hc _ hk _ hx hy => hp.unique (hsub hc) (hsub hk) (mem hx) (mem hy)
  · intro c hc x hx
    rw [hΔ.constant c (hsub hc) x (mem hx)]
    simp [mem hx, b]

open Classical in
/-- Term in cell variables giving a lift of the depth through a drop Δ. -/
def depthRecipe (Δ d : Pole) : Term Cell :=
  if h : 0 < d then (exists_isLiftRecipe Δ h).choose else .const 0

lemma vars_depthRecipe {Δ : Pole} {c : Cell} (hc : c ∈ (depthRecipe Δ d).vars)
    {x} (hx : c.pole x ≠ 0) : 0 < d x := by
  unfold depthRecipe at hc
  split at hc
  · rename_i hd
    obtain ⟨s,hs,a,b,ha,sum_eq,-,-,he⟩ := (exists_isLiftRecipe Δ hd).choose_spec
    rw [he, Term.mem_vars_infFinset] at hc
    simp only [Term.vars_scale, Term.vars_shift, Term.vars_atom, Finset.mem_singleton] at hc
    obtain ⟨_,hc,rfl⟩ := hc
    rw [← sum_eq, Pole.sum_apply]
    exact Finset.sum_pos' (fun k hk => mul_nonneg (ha k hk).le (k.pole_nonneg x))
      ⟨c,hc,mul_pos (ha c hc) ((c.pole_nonneg x).lt_of_ne hx.symm)⟩
  · simp at hc

def cellDepth (W : Wire C) (p : Pole) (c : Cell) := W.depth p c.pole

namespace HasLengthsBelow

lemma pull_depthRecipe (hw : W.HasLengthsBelow r q) (hp : p ≤ q)
    (d : Pole) (t : ℝ) :
    (((depthRecipe (q-p) d).eval (W.cellDepth q)).level t).pull (W.incl hp)
      = (W.depth p d).level t := by
  unfold depthRecipe
  split
  · rename_i hd
    obtain ⟨s,hs,a,b,ha,sum_eq,hu,hb,he⟩ := (exists_isLiftRecipe (q-p) hd).choose_spec
    rw [he, Term.eval_infFinset]
    exact hw.pull_depth_mix hp hs (fun i _ => i.pole_pos) ha sum_eq hu hb _
  · rename_i hd
    rw [W.depth_of_not_pos p hd, Term.eval, Score.zero_eq, Score.level_const, Score.level_const]
    split
    · rw [Subobject.pull_top]
    · rw [Subobject.pull_bot, Subobject.kernel_eq_bot_iff]
      infer_instance

lemma eval_depthRecipe (hw : W.HasLengthsBelow r p) (d : Pole) :
    (depthRecipe 0 d).eval (W.cellDepth p) = W.depth p d :=
  Score.ext fun t => by
    simpa only [sub_self, Sheet.incl_refl, Subobject.pull_id] using hw.pull_depthRecipe le_rfl d t

lemma readable_cellDepth (hw : W.HasLengthsBelow r p) (d : Pole) :
    Readable (W.cellDepth p) (W.depth p d) :=
  ⟨_,hw.eval_depthRecipe d⟩

lemma readable_depth {J : Type*} (hw : W.HasLengthsBelow r p)
    (jets : J → Score (Subobject (W.obj p))) (d : Pole) :
    Readable (W.readout p jets) (W.depth p d) :=
  (hw.readable_cellDepth d).transfer fun _ => .atom (W.readout p jets) (.inl _)

end HasLengthsBelow

open Classical in
/-- Gate (0-level) cutting out the smaller top, as a function of the drop. -/
def cutRecipe (d : Pole) : Term Cell :=
  if 0 < d then (depthRecipe 0 d).shift (-1) else .const 0

lemma HasLengthsBelow.cutRecipe_level (hw : W.HasLengthsBelow r q) (hp : p ≤ q) :
    ((cutRecipe (q-p)).eval (W.cellDepth q)).level 0 = W.cut hp := by
  rcases hp.eq_or_lt with rfl|h
  · simp [cutRecipe]
  rw [cutRecipe, _root_.ite_eq_left (sub_pos.mpr h), Term.eval, hw.eval_depthRecipe,
    Score.level_shift, zero_sub, neg_neg, ← Wire.cut_level hw h]

lemma HasLengthsBelow.isGate_cut {J : Type*} (hw : W.HasLengthsBelow r q)
    (jets : J → Score (Subobject (W.obj q))) (hp : p ≤ q) :
    IsGate (W.readout q jets) (W.cut hp) :=
  ⟨(cutRecipe (q-p)).rename Sum.inl, by rw [Term.eval_rename]; exact hw.cutRecipe_level hp⟩

/-- Lift of each readout atom. -/
def liftRecipe {J : Type*} (d : Pole) : Cell ⊕ J → Term (Cell ⊕ J)
  | .inl c => (depthRecipe d c.pole).rename Sum.inl
  | .inr j => .atom (.inr j)

lemma HasLengthsBelow.pull_liftRecipe {J : Type*} (hw : W.HasLengthsBelow r q)
    {j : ∀ p, J → Score (Subobject (W.obj p))}
    (hj : W.RestrictsBelow j q) (hp : p ≤ q) (a : Cell ⊕ J) (t : ℝ) :
    (((liftRecipe (q-p) a).eval (W.readout q (j q))).level t).pull (W.incl hp)
      = (W.readout p (j p) a).level t := by
  cases a with
  | inl c =>
    rw [liftRecipe, Term.eval_rename]
    exact hw.pull_depthRecipe hp c.pole t
  | inr a => exact hj.pull hp le_rfl a t

end Wire
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
