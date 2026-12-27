module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Add
import Mathlib.Order.Zorn
import Mathlib.Tactic.Linarith

/-!
# Opposites and positive paths

In a gap lattice, scores admitting an additive opposite are exactly those
whose levels are complemented. A score `f` of this kind can reach any
strictly higher (uniform slack) score by finitely many small positive
additions, in the bounded case.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score

open Set Filter Topology SharedCat

section Compl

variable {L : Type*} [CompleteLattice L] [HasGap L]


variable {ι : Type*}

lemma isCompl_iSup_iInf {x y : ι → L}
    (hx : Directed (· ≤ ·) x) (hy : Directed (· ≥ ·) y)
    (hc : ∀ i, IsCompl (x i) (y i)) : IsCompl (⨆ i, x i) (⨅ i, y i) := by
  obtain ⟨_,_,_⟩ := gap L
  constructor
  · rw [disjoint_iff, inf_comm, LengthLattice.inf_iSup _ hx]
    exact bot_unique (iSup_le fun i => (hc i).disjoint inf_le_right
      (inf_le_left.trans (iInf_le y i)))
  · rw [codisjoint_iff, LengthLattice.sup_iInf _ hy]
    exact top_unique (le_iInf fun i => (hc i).codisjoint
      ((le_iSup x i).trans le_sup_left) le_sup_right)


lemma isCompl_extend {x y u v : L} (hu : IsCompl x u) (hv : IsCompl y v)
    (h : x ≤ y) : IsCompl x (y ⊓ u ⊔ v) := by
  obtain ⟨_,_,_⟩ := gap L
  constructor
  · have hb : y ⊓ (y ⊓ u ⊔ v) ≤ u := by
      rw [sup_comm, ← inf_sup_assoc_of_le v inf_le_left, hv.inf_eq_bot, bot_sup_eq]
      exact inf_le_right
    exact fun _ hx hz => hu.disjoint hx ((le_inf (hx.trans h) hz).trans hb)
  · rw [codisjoint_iff, ← sup_assoc, sup_comm x, inf_sup_assoc_of_le _ h,
        hu.symm.sup_eq_top, inf_top_eq, hv.sup_eq_top]

lemma exists_compl_between {x y z u v : L} (hu : IsCompl x u) (hv : IsCompl y v)
    (h : v ≤ u) (hx : x ≤ z) (hy : z ≤ y) (hz : IsComplemented z) :
    ∃ w, IsCompl z w ∧ v ≤ w ∧ w ≤ u := by
  obtain ⟨w,hw⟩ := hz
  exact ⟨(x ⊔ (y ⊓ w ⊔ v)) ⊓ u,
    (isCompl_extend (isCompl_extend hw hv hy).dual hu.dual hx).dual,
    le_inf (le_sup_of_le_right le_sup_right) h, inf_le_right⟩


private lemma isCompl_sup_inf {x y : ι → L}
    (hc : ∀ i, IsCompl (x i) (y i))
    (hr : ∀ i j, (x i ≤ x j ∧ y j ≤ y i) ∨ (x j ≤ x i ∧ y i ≤ y j)) :
    IsCompl (⨆ i, x i) (⨅ i, y i) :=
  isCompl_iSup_iInf
    (fun i j => (hr i j).elim (fun h => ⟨j,h.1,le_rfl⟩) (fun h => ⟨i,le_rfl,h.1⟩))
    (fun i j => (hr i j).elim (fun h => ⟨j,h.2,le_rfl⟩) (fun h => ⟨i,le_rfl,h.2⟩))
    hc

private lemma isCompl_inf_sup {x y : ι → L}
    (hc : ∀ i, IsCompl (x i) (y i))
    (hr : ∀ i j, (x i ≤ x j ∧ y j ≤ y i) ∨ (x j ≤ x i ∧ y i ≤ y j)) :
    IsCompl (⨅ i, x i) (⨆ i, y i) :=
  (isCompl_sup_inf (fun i => (hc i).dual) (fun i j => (hr i j).symm)).dual

lemma exists_antitone_compl [LinearOrder ι] {x : ι → L} (hx : Monotone x)
    (hc : ∀ i, IsComplemented (x i)) :
    ∃ y : ι → L, Antitone y ∧ ∀ i, IsCompl (x i) (y i) := by
  let A := {p : ι × L // IsCompl (x p.1) p.2}

  let r : A → A → Prop := fun a b => a.val.1 ≤ b.val.1 ∧ b.val.2 ≤ a.val.2
  have : Std.Refl r := ⟨fun _ => ⟨le_rfl,le_rfl⟩⟩
  obtain ⟨s,⟨hs,hm⟩,-⟩ := (IsChain.empty (r := r)).exists_maxChain
  have anti {a b} (ha : a ∈ s) (hb : b ∈ s) (lt : a.val.1 < b.val.1) :
      b.val.2 ≤ a.val.2 :=
    ((hs.total ha hb).resolve_right (fun h => lt.not_ge h.1)).2
  suffices he : ∀ i, ∃ y, ∃ (h : IsCompl (x i) y), (⟨(i,y),h⟩ : A) ∈ s by
    let y i := (he i).choose
    exact ⟨y, fun i j le => by
      rcases le.eq_or_lt with rfl | lt
      · exact le_rfl
      · exact anti (he i).choose_spec.choose_spec (he j).choose_spec.choose_spec lt,
      fun i => (he i).choose_spec.choose⟩
  intro i
  let I := {a : A // a ∈ s ∧ a.val.1 < i}
  let J := {a : A // a ∈ s ∧ i ≤ a.val.1}
  have hf {a b} (ha : a ∈ s) (hb : b ∈ s) :
      (x a.val.1 ≤ x b.val.1 ∧ b.val.2 ≤ a.val.2) ∨
      (x b.val.1 ≤ x a.val.1 ∧ a.val.2 ≤ b.val.2) :=
    (hs.total ha hb).imp (fun h => ⟨hx h.1,h.2⟩) (fun h => ⟨hx h.1,h.2⟩)

  have hI := isCompl_sup_inf (fun a : I => a.val.property)
    (fun a b => hf a.property.1 b.property.1)
  have hJ := isCompl_inf_sup (fun a : J => a.val.property)
    (fun a b => hf a.property.1 b.property.1)
  obtain ⟨w, hw, hj, hi⟩ := exists_compl_between hI hJ
    (iSup_le fun b => le_iInf fun a => anti a.property.1 b.property.1
      (a.property.2.trans_le b.property.2))
    (iSup_le fun a => hx a.property.2.le)
    (le_iInf fun b => hx b.property.2) (hc i)
  let z : A := ⟨(i,w),hw⟩
  have hmz : IsChain r (insert z s) := by
    apply hs.insert
    intro a ha _
    rcases lt_or_ge a.val.1 i with lt | le
    · exact Or.inr ⟨lt.le, (le_iInf_iff.mp hi ⟨a,ha,lt⟩)⟩
    · exact Or.inl ⟨le, (iSup_le_iff.mp hj ⟨a,ha,le⟩)⟩
  exact ⟨w,hw,(hm hmz (subset_insert z s)).ge (mem_insert _ _)⟩


end Compl

variable {L : Type*} [CompleteLattice L] [HasGap L]

lemma add_eq_zero_iff (f g : Score L) :
    f + g = 0 ↔ ∀ a, IsCompl (f.strict a) (g.level (-a)) := by
  constructor
  · intro h a
    constructor
    · have hi := inf_strict_left_le (f := f) (g := g) (show 0 ≤ a + -a by simp)
      rw [h, strict_zero, _root_.ite_eq_right (lt_irrefl _)] at hi
      exact disjoint_iff.mpr (bot_unique hi)
    · obtain ⟨_,_,_⟩ := gap L
      rw [codisjoint_iff, g.left (-a), iInf_subtype']
      rw [LengthLattice.sup_iInf]
      · refine top_unique (le_iInf fun b => ?_)
        have hb : a < -b.val := by linarith [b.property]
        have hi := level_add_le_sup (f := f) (g := g) (show -b.val + b.val ≤ 0 by simp)
        rw [h, level_zero, _root_.ite_eq_left le_rfl] at hi
        exact hi.trans (sup_le_sup (f.level_le_strict hb) le_rfl)
      · exact Antitone.directed_ge fun _ _ le => g.antitone le
  · intro h
    rw [add_eq_iff']
    intro a b
    rw [level_zero]
    split
    · exact ⟨le_top, (h a).codisjoint
        ((f.strict_le_level _).trans le_sup_left)
        ((g.antitone (by linarith)).trans le_sup_right)⟩
    · have hi := h (-b)
      rw [neg_neg] at hi
      exact ⟨hi.disjoint (inf_le_left.trans (f.level_le_strict (by linarith))) inf_le_right,
        bot_le⟩


def HasOpp (f : Score L) : Prop := ∃ g : Score L, f + g = 0

lemma HasOpp.strict {f : Score L} (h : f.HasOpp) (a : ℝ) :
    IsComplemented (f.strict a) := by
  obtain ⟨g,hg⟩ := h
  exact ⟨_,(add_eq_zero_iff f g).mp hg a⟩

lemma HasOpp.level {f : Score L} (h : f.HasOpp) (a : ℝ) :
    IsComplemented (f.level a) := by
  obtain ⟨g,hg⟩ := h
  have hi := (add_eq_zero_iff g f).mp (by rw [add_comm,hg]) (-a)
  rw [neg_neg] at hi
  exact ⟨_,hi.symm⟩

lemma HasOpp.op {f : Score L} (h : f.HasOpp) : f.op.HasOpp := by
  obtain ⟨g,hg⟩ := h
  exact ⟨g.op,by rw [← op_add, hg, op_zero]⟩

lemma hasOpp_iff_level (f : Score L) :
    f.HasOpp ↔ ∀ a, IsComplemented (f.level a) := by
  refine ⟨HasOpp.level, fun h => ?_⟩
  let x (b : ℝ) := f.level (-b)
  have hx : Monotone x := fun _ _ le => f.antitone (neg_le_neg le)
  obtain ⟨y,hy,hc⟩ := exists_antitone_compl hx (fun _ => h _)

  have he : ⨆ b, y b = ⊤ := by
    have h := (isCompl_iSup_iInf hy.directed_le hx.directed_ge (fun b => (hc b).symm)).sup_eq_top
    rwa [show (⨅ b, x b) = ⊥ from (neg_surjective.iInf_comp _).trans f.separates,
      sup_bot_eq] at h
  have hs : ⨅ b, y b = ⊥ := by
    have h := (isCompl_iSup_iInf hx.directed_le hy.directed_ge hc).inf_eq_bot
    rwa [show (⨆ b, x b) = ⊤ from (neg_surjective.iSup_comp _).trans f.exhaustive,
      top_inf_eq] at h
  refine ⟨ofAnti y hy he hs,(add_eq_zero_iff _ _).mpr (fun a => ?_)⟩
  have hx' : f.strict a = ⨆ b < -a, x b := by
    refine le_antisymm (iSup₂_le fun c ha => ?_) (iSup₂_le fun b hb =>
      f.level_le_strict (by linarith))
    exact le_iSup₂_of_le (-c) (neg_lt_neg ha) (by simp [x])
  change IsCompl _ (⨅ b < -a, y b)
  rw [hx', iSup_subtype', iInf_subtype']
  exact isCompl_iSup_iInf
    (Monotone.directed_le fun _ _ le => hx le)
    (Antitone.directed_ge fun _ _ le => hy le)
    (fun _ => hc _)


@[simp] lemma hasOpp_op (f : Score L) : f.op.HasOpp ↔ f.HasOpp := by
  refine ⟨fun h => ?_, HasOpp.op⟩
  have k := h.op
  rw [op_op] at k
  exact k

lemma hasOpp_iff_strict (f : Score L) :
    f.HasOpp ↔ ∀ a, IsComplemented (f.strict a) := by
  refine ⟨HasOpp.strict, fun h => (hasOpp_op _).mp ((hasOpp_iff_level _).mpr (fun a => ?_))⟩
  obtain ⟨x,hx⟩ := h (-a)
  exact ⟨_,hx.dual⟩

/-- Path from f to g via a score threshold (assuming f ≤ g). -/
def bridge (f g : Score L) (a : ℝ) : Score L := g ⊓ (f ⊔ const a)

variable {f g : Score L}

lemma le_bridge (h : f ≤ g) (a) : f ≤ bridge f g a :=
  le_inf h le_sup_left

lemma bridge_le (f g : Score L) (a) : bridge f g a ≤ g := inf_le_left

lemma bridge_mono (f g : Score L) : Monotone (bridge f g) :=
  fun _ _ h => inf_le_inf le_rfl (sup_le_sup le_rfl (const_mono h))

lemma bridge_left (h : f ≤ g) {a} (ha : const a ≤ f) :
    bridge f g a = f := by
  rw [bridge, sup_eq_left.mpr ha, inf_eq_right.mpr h]

lemma bridge_right (f : Score L) {a} (ha : g ≤ const a) :
    bridge f g a = g :=
  inf_eq_left.mpr (ha.trans le_sup_right)


lemma bridge_level (h : f ≤ g) (a s) :
    (bridge f g a).level s = if s ≤ a then g.level s else f.level s := by
  simp only [bridge, level_inf, level_sup, level_const]
  split
  · simp
  · rw [sup_bot_eq, inf_eq_right.mpr (h s)]

/-- One bridge step is a small positive addition if f admits
an opposite and g has sufficient slack on the step. -/
theorem exists_add_bridge (hf : f.HasOpp) (h : f ≤ g)
    {a b : ℝ} (hab : a ≤ b) (hg : f.strict a ≤ g.level b) :
    ∃ p : Score L, 0 ≤ p ∧ p ≤ const (b-a) ∧ bridge f g a + p = bridge f g b := by
  obtain ⟨_,_,_⟩ := gap L
  obtain ⟨q,hq⟩ := hf
  let p := const 0 ⊔ ((g.shift (-a) ⊓ q.shift b) ⊓ const (b-a))
  have hp : const 0 ≤ p := le_sup_left
  have hp' : p ≤ const (b-a) :=
    sup_le (const_mono (sub_nonneg.mpr hab)) inf_le_right
  refine ⟨p,hp,hp',add_eq_iff'.mpr ?_⟩
  intro s t
  rcases le_or_gt t 0 with ht | ht
  · have he : p.level t = ⊤ := top_unique <| by simpa [ht] using hp t
    rw [he, sup_top_eq, inf_top_eq]
    exact ⟨((bridge_mono f g hab) s).trans ((bridge f g b).antitone (by linarith)), le_top⟩

  have he : p.level t = if t ≤ b-a then g.level (t+a) ⊓ q.level (t-b) else ⊥ := by
    simp only [p, level_sup, level_inf, level_shift, level_const, _root_.ite_eq_right ht.not_ge,
      sub_neg_eq_add, bot_sup_eq]
    split <;> simp
  rw [bridge_level h]
  rcases le_or_gt s a with hs | hs
  · rw [_root_.ite_eq_left hs]
    refine ⟨?_, ((bridge_le f g b _).trans (g.antitone (by linarith))).trans le_sup_left⟩
    rw [he]
    split
    · rw [bridge_level h, _root_.ite_eq_left (by linarith : s+t ≤ b)]
      exact inf_le_right.trans (inf_le_left.trans (g.antitone (by linarith)))
    · exact inf_le_right.trans bot_le
  rw [_root_.ite_eq_right hs.not_ge, bridge_level h, he]
  have hc : IsCompl (f.strict (b-t)) (q.level (t-b)) := by
    simpa using (add_eq_zero_iff f q).mp hq (b-t)
  rcases le_or_gt (s+t) b with hst | hst
  swap
  · rw [_root_.ite_eq_right hst.not_ge]
    refine ⟨?_, (f.antitone (by linarith)).trans le_sup_left⟩
    split
    · exact le_trans (hc.disjoint
        (inf_le_left.trans (f.level_le_strict (by linarith)))
        (inf_le_right.trans inf_le_right)) bot_le
    · exact inf_le_right.trans bot_le

  rw [_root_.ite_eq_left hst, _root_.ite_eq_left (by linarith : t ≤ b-a)]
  have h₁ : f.level s ≤ g.level (s+t) :=
    ((f.level_le_strict hs).trans hg).trans (g.antitone hst)
  have h₂ : f.strict (b-t) ≤ f.level s :=
    (f.strict_le_level _).trans (f.antitone (by linarith))
  have h₃ : g.level (s+t) ≤ g.level (t+a) := g.antitone (by linarith)
  refine ⟨inf_le_left.trans h₁,?_⟩
  rw [inf_comm, ← sup_inf_assoc_of_le _ (h₁.trans h₃)]
  exact le_inf ((le_top.trans hc.sup_eq_top.ge).trans (sup_le_sup h₂ le_rfl)) h₃

theorem exists_add_bridge_shift (hf : f.HasOpp) (h : f ≤ g)
    {a b δ : ℝ} (hab : a ≤ b) (hδ : b-a ≤ δ) :
    ∃ p : Score L, 0 ≤ p ∧ p ≤ const (b-a) ∧
      bridge f (g.shift δ) a + p = bridge f (g.shift δ) b := by
  apply exists_add_bridge hf _ hab
  · rw [level_shift]
    exact ((f.strict_le_level _).trans (h a)).trans (g.antitone (by linarith))
  · exact h.trans (fun t => by rw [level_shift]; exact g.antitone (by linarith))


/-- Positive path with n small additions reaching g with slack δ. -/
theorem exists_path (hf : f.HasOpp) (h : f ≤ g)
    (n : ℕ) {a b δ : ℝ} (ha : const a ≤ f) (hb : g ≤ const b)
    (hδ : 0 ≤ δ) (hn : b+δ ≤ a+n*δ) :
    ∃ k p : ℕ → Score L,
      k 0 = f ∧ k n = g.shift δ ∧
      (∀ i, f ≤ k i ∧ k i ≤ g.shift δ) ∧
      ∀ i, 0 ≤ p i ∧ p i ≤ const δ ∧ k i + p i = k (i+1) := by
  let k (i : ℕ) := bridge f (g.shift δ) (a + i*δ)
  have step (i : ℕ) : ∃ p, 0 ≤ p ∧ p ≤ const δ ∧ k i + p = k (i+1) := by
    have he : a+(↑(i+1):ℝ)*δ - (a+i*δ) = δ := by push_cast; ring
    simpa only [he, k] using exists_add_bridge_shift hf h
      (sub_nonneg.mp (hδ.trans_eq he.symm)) he.le
  have hle : f ≤ g.shift δ := h.trans (fun t => by
    rw [level_shift]; exact g.antitone (by linarith))
  refine ⟨k, fun i => (step i).choose, ?_, bridge_right f ?_,
    fun _ => ⟨le_bridge hle _,bridge_le _ _ _⟩, fun i => (step i).choose_spec⟩
  · simpa [k] using bridge_left hle ha
  · refine le_trans ?_ (const_mono hn)
    rwa [← shift_const, shift_le_shift]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score
