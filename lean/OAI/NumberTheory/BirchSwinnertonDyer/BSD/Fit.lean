module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PondControl

/-!
# Light windows and fit tests

For sharp bounds we only use stars with leaf masses bounded by a
constant, and arity growing at most linearly in horizon.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open scoped NNReal

namespace P3.Stars.Window

variable {I J : Type*} {u v : I → ℝ} {w w' : I → Window}

structure Light (u : I → ℝ) (w : I → Window) : Prop where
  control : Control u w
  bounded : ∃ M, ∀ i, (w i).mass ≤ M

namespace Light

lemma const (u : I → ℝ) (w : Window) : Light u (fun _ => w) :=
  ⟨.const u w,_,fun _ => le_rfl⟩

lemma zero (u : I → ℝ) : Light u (fun _ => 0) := const ..

lemma congr (h : Light u w) (e : ∀ i, w i = w' i) : Light u w' := funext e ▸ h

lemma mono (h : Light u w) (hu : Lin v u) : Light v w :=
  ⟨h.control.mono hu,h.bounded⟩

lemma comp (h : Light u w) (f : J → I) : Light (u ∘ f) (fun i => w (f i)) := by
  obtain ⟨M,b⟩ := h.bounded
  exact ⟨h.control.comp f,M,fun i => b _⟩

lemma smaller (h : Light u w) (c : Control u w') (le : ∀ i, w' i ≤ w i) : Light u w' := by
  obtain ⟨M,b⟩ := h.bounded
  exact ⟨c,M,fun i => (mass_mono (le i)).trans (b i)⟩

lemma split (p : I → Prop)
    (h : Light (fun i : Subtype p => u i) (fun i => w i))
    (h' : Light (fun i : {i // ¬p i} => u i) (fun i => w i)) : Light u w := by
  obtain ⟨M,b⟩ := h.bounded
  obtain ⟨N,c⟩ := h'.bounded
  refine ⟨.split p h.control h'.control,max M N,fun i => ?_⟩
  by_cases hi : p i
  · exact le_max_of_le_left (b ⟨i,hi⟩)
  · exact le_max_of_le_right (c ⟨i,hi⟩)

lemma or (h : Light u w) (h' : Light u w')
    {z} (e : ∀ i, z i = w i ∨ z i = w' i) : Light u z :=
  split (fun i => z i = w i)
    ((h.comp _).congr fun i => i.property.symm)
    ((h'.comp _).congr fun i => ((e i).resolve_left i.property).symm)

lemma ite (h : Light u w) (h' : Light u w') (p : I → Prop) [DecidablePred p] :
    Light u (fun i => if p i then w i else w' i) :=
  h.or h' (by intro i; split <;> simp)

lemma add (h : Light u w) (h' : Light u w') : Light u (fun i => w i + w' i) := by
  obtain ⟨M,b⟩ := h.bounded
  obtain ⟨N,c⟩ := h'.bounded
  exact ⟨h.control.add h'.control,M+N,fun i => by rw [mass_add]; exact add_le_add (b _) (c _)⟩

lemma shift (h : Light u w) {x} (hx : Lin u x) :
    Light u (fun i => (w i).shift (x i)) :=
  ⟨h.control.shift hx,by simpa using h.bounded⟩

lemma mul_plateau (h : Light u w) (a b : I → ℝ) {d : I → ℝ}
    (hd : ∀ i, 0 < d i) (hi : ExpLin u (fun i => (d i)⁻¹)) :
    Light u (fun i => w i * plateau (a i) (b i) (d i)) :=
  h.smaller (h.control.mul_plateau a b hd hi) fun i t =>
    mul_le_of_le_one_right ((w i).nonneg t) (plateau_le_one ..)

lemma smul_le_one (h : Light u w) {c : I → ℝ≥0} (hc : ∀ i, c i ≤ 1) :
    Light u (fun i => c i • w i) := by
  refine h.smaller (h.control.smul ((ExpLin.const _ 1).of_le' fun i => ?_))
    (fun i => smul_le_of_le_one_left (w i).nonneg (hc i))
  simpa using hc i

end Light

/-- Scale thickness down to the given mass. -/
def scaleDown (w : Window) (m : ℝ) : Window :=
  min 1 (m / w.mass).toNNReal • w

lemma scaleDown_le (w : Window) (m : ℝ) : w.scaleDown m ≤ w :=
  smul_le_of_le_one_left w.nonneg (min_le_left ..)

lemma scaleDown_mass (w : Window) {m : ℝ} (pos : 0 < m) (le : m ≤ w.mass) :
    (w.scaleDown m).mass = m := by
  have hm := pos.trans_le le
  rw [scaleDown,mass_smul,NNReal.coe_min,NNReal.coe_one,
    Real.coe_toNNReal _ (by positivity),
    min_eq_right ((div_le_one hm).mpr le), div_mul_cancel₀ _ hm.ne']

lemma Light.scaleDown (h : Light u w) (m : I → ℝ) :
    Light u (fun i => (w i).scaleDown (m i)) :=
  h.smul_le_one fun _ => min_le_left ..

end P3.Stars.Window

namespace P4.Slice.Test
open P3.Stars

variable {I J ι : Type}

section Sparse
variable {p : Aster ι Unit → Prop} {a b : Test p}

/-- Restriction supported on at most one axis. -/
structure Sparse (a b : Test p) : Prop extends Restrict a b where
  thin : ∃ i, ∀ j, j ≠ i → b.Leaf j → a.Leaf j ∧ b.wind j = a.wind j

lemma Graft.sparse [DecidableEq ι] {i} (h : a.Graft b i) : a.Sparse b := by
  refine ⟨h.restrict,i,fun j ne hj => ?_⟩
  have hj' : a.Leaf j := ⟨(Finset.mem_insert.mp (h.face ▸ hj.1)).resolve_left ne,
    fun e => hj.2 (e.trans h.center.symm)⟩
  exact ⟨hj', h.wind hj'⟩

lemma Shrink.sparse (h : a.Shrink b) (i)
    (e : ∀ j, j ≠ i → a.Leaf j → b.wind j = a.wind j) : a.Sparse b :=
  ⟨h.toRestrict,i,fun j ne hj =>
    have ha := (h.leaf_iff _).mpr hj
    ⟨ha,e j ne ha⟩⟩

lemma Sparse.refl (a : Test p) : a.Sparse a :=
  (Shrink.refl a).sparse _ fun _ (_ : _ ≠ a.center) _ => rfl

lemma Shrink.edge_le (h : a.Shrink b) (j) : b.edge j ≤ a.edge j := by
  by_cases hb : b.Leaf j
  · have ha := (h.leaf_iff _).mpr hb
    rw [edge_leaf ha, edge_leaf hb]; exact h.wind ha
  · rw [edge_not_leaf hb]; exact (a.edge j).nonneg

end Sparse

variable {p : I → Aster ι Unit → Prop}

structure Fit (u : I → ℝ) (a : ∀ i, Test (p i)) : Prop where
  card : Lin u (fun i => (a i).face.card)
  edges : Window.Light (fun x : I × ι => u x.1) (fun x => (a x.1).edge x.2)

namespace Fit

variable {u : I → ℝ} {a b : ∀ i, Test (p i)}

lemma edge (h : Fit u a) (j : I → ι) :
    Window.Light u (fun i => (a i).edge (j i)) :=
  h.edges.comp fun i => (i,j i)

lemma wind (h : Fit u a) {j : I → ι} (hj : ∀ i, (a i).Leaf (j i)) :
    Window.Light u (fun i => (a i).wind (j i)) :=
  (h.edge j).congr fun i => edge_leaf (hj i)

lemma bounded (h : Fit u a) : ∃ M, ∀ i j, (a i).Leaf j → ((a i).wind j).mass ≤ M := by
  obtain ⟨M,h⟩ := h.edges.bounded
  exact ⟨M, fun i j hj => edge_leaf hj ▸ h (i,j)⟩

lemma control (h : Fit u a) : Control u u a := ⟨h.card.poly,h.edges.control⟩

lemma comp (h : Fit u a) (f : J → I) : Fit (u ∘ f) (fun j => a (f j)) :=
  ⟨h.card.comp f,h.edges.comp fun x : J × ι => (f x.1,x.2)⟩

lemma mono (h : Fit u a) {v} (hu : Lin v u) : Fit v a :=
  ⟨h.card.mono hu,h.edges.mono (hu.comp Prod.fst)⟩

lemma congr (h : Fit u a) (e : ∀ i, a i = b i) : Fit u b := funext e ▸ h

lemma incl (h : Fit u a) {q : I → Aster ι Unit → Prop} (r : ∀ i, p i ≤ q i) :
    Fit u (fun i => (a i).incl (r i)) := ⟨h.card,h.edges⟩

lemma split (d : I → Prop)
    (h : Fit (fun i : Subtype d => u i) (fun i => a i))
    (h' : Fit (fun i : {i // ¬d i} => u i) (fun i => a i)) : Fit u a where
  card := by
    obtain ⟨M,m,e⟩ := h.card
    obtain ⟨N,n,f⟩ := h'.card
    refine ⟨max M N, le_max_of_le_left m, fun i => ?_⟩
    by_cases hi : d i
    · exact (e ⟨i,hi⟩).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
    · exact (f ⟨i,hi⟩).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  edges := .split (fun x => d x.1)
    (h.edges.comp fun x : {x : I × ι // d x.1} => (⟨_,x.property⟩,x.val.2))
    (h'.edges.comp fun x : {x : I × ι // ¬d x.1} => (⟨_,x.property⟩,x.val.2))

lemma ite (h : Fit u a) (h' : Fit u b) (d : I → Prop) [DecidablePred d] :
    Fit u (fun i => if d i then a i else b i) :=
  split d ((h.comp _).congr fun i => (_root_.ite_eq_left i.property).symm)
          ((h'.comp _).congr fun i => (_root_.ite_eq_right i.property).symm)

lemma of_leaf
    (card : Lin u (fun i => (a i).face.card))
    (leaves : Window.Light (fun x : Σ i, {j // (a i).Leaf j} => u x.1)
      (fun x => (a x.1).wind x.2)) :
    Fit u a where
  card := card
  edges := .split (fun x => (a x.1).Leaf x.2)
    ((leaves.comp fun x : {x : I × ι // (a x.1).Leaf x.2} => ⟨_,_,x.property⟩).congr
      fun x => (edge_leaf x.property).symm)
    ((Window.Light.zero _).congr fun x => (edge_not_leaf x.property).symm)

lemma of_control
    (hc : Control u u a)
    (card : Lin u (fun i => (a i).face.card))
    (b : ∃ M, ∀ i j, (a i).Leaf j → ((a i).wind j).mass ≤ M) :
    Fit u a := by
  obtain ⟨M,h⟩ := b
  exact of_leaf card ⟨(hc.comp (fun x : Σ i, {j // (a i).Leaf j} => x.1)).wind
    (fun x => x.2.property), M, fun x => h _ _ x.2.property⟩

lemma shrink (h : Fit u a) (e : ∀ i, (a i).Shrink (b i))
    (hc : Control u u b) : Fit u b :=
  ⟨h.card.congr fun i => by rw [(e i).face],
    h.edges.smaller hc.edges fun _ => (e _).edge_le _⟩

lemma card_of_sub (h : Fit u a) (sub : ∀ i, (b i).face ⊆ (a i).face) :
    Lin u (fun i => (b i).face.card) :=
  h.card.of_le fun i => by simpa using Finset.card_le_card (sub i)

lemma sub (h : Fit u a) (e : ∀ i, (b i).Restrict (a i))
    (wind : ∀ i j, (b i).Leaf j → (a i).wind j = (b i).wind j) : Fit u b :=
  of_leaf (h.card_of_sub fun i => (e i).sub)
    (((h.comp (fun x : Σ i, {k // (b i).Leaf k} => x.1)).wind fun x => (e x.1).leaf x.2.property).congr
      fun x => wind _ _ x.2.property)

lemma of_graft [DecidableEq ι] (h : Fit u b) {j : I → ι} (e : ∀ i, (a i).Graft (b i) (j i)) :
    Fit u a :=
  h.sub (fun i => (e i).restrict) fun i _ hj => (e i).wind hj

lemma sparse (h : Fit u a) (card : Lin u (fun i => (b i).face.card))
    (j : I → ι) (e : ∀ i k, k ≠ j i → (b i).Leaf k → (b i).wind k = (a i).edge k)
    (light : Window.Light u (fun i => (b i).edge (j i))) : Fit u b := by
  refine of_leaf card (((h.comp (fun x : Σ i, {k // (b i).Leaf k} => x.1)).edge fun x => x.2.val).or
    (light.comp Sigma.fst) fun x => ?_)
  by_cases p : x.2.val = j x.1
  · exact .inr ((edge_leaf x.2.property).symm.trans (congrArg _ p))
  · exact .inl (e _ _ p x.2.property)

lemma graft [DecidableEq ι] (h : Fit u a) {j : I → ι} (e : ∀ i, (a i).Graft (b i) (j i))
    (light : Window.Light u (fun i => (b i).wind (j i))) : Fit u b := by
  refine h.sparse ?_ j ?_ (light.or (.zero _) fun i => ?_)
  · exact (h.card.add (Lin.const _ 1)).congr fun i => by simp [(e i).face,(e i).fresh]
  · intro i k ne hb
    have ha : (a i).Leaf k :=
      ⟨(Finset.mem_insert.mp ((e i).face ▸ hb.1)).resolve_left ne,
        fun p => hb.2 (p.trans (e i).center.symm)⟩
    rw [edge_leaf ha,(e i).wind ha]
  · by_cases hj : (b i).Leaf (j i)
    · exact .inl (edge_leaf hj)
    · exact .inr (edge_not_leaf hj)

lemma rename (h : Fit u a)
    {κ : Type} {q : I → Aster κ Unit → Prop}
    (r : ∀ i, Renaming (p i) (q i)) :
    Fit u (fun i => (a i).rename (r i)) := by
  refine of_control (h.control.rename r) (by simpa using h.card) ?_
  obtain ⟨M,b⟩ := h.bounded
  refine ⟨M,fun i j hj => ?_⟩
  obtain ⟨k,hk,rfl⟩ := (a i).val.exists_of_rename_leaf _ hj
  rw [wind_rename]
  exact b _ _ hk

end Fit
end P4.Slice.Test
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
