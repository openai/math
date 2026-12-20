module
public import OAI.NumberTheory.BSD.RADCOM.C10.Foliage.Pane
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.AtomLaw
public import OAI.NumberTheory.BSD.RADCOM.C10.Sweep.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.TenSheet
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Tag
import OAI.NumberTheory.BSD.RADCOM.C10.Actual.Functor

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10.Foliage
open C09 Weaver Sheet
open scoped Classical

def hueCode : Hue ↪ ℕ ⊕ Shade ⊕ ℕ ⊕ ℕ where
  toFun
    | .anc i => .inl i
    | .spr i => .inr (.inl i)
    | .ind i => .inr (.inr (.inl i))
    | .extra i => .inr (.inr (.inr i))
  inj' := by rintro (_|_|_|_) (_|_|_|_) h <;> cases h <;> rfl

def palette : (Hue × ℕ) ⊕ ℕ ↪ ℝ := by
  have : Countable Hue := hueCode.injective.countable
  exact .trans ⟨_, (Countable.exists_injective_nat _).choose_spec⟩ (Infinite.natEmbedding ℝ)

def color (c : Hue) (k : ℕ) : ℝ := palette (.inl (c, k))

lemma color_inj {c d k l} (h : color c k = color d l) : c = d ∧ k = l := by
  cases palette.injective h; exact ⟨rfl, rfl⟩

def extra : ℕ ↪ ℝ := .trans .inr palette

variable {W : Coh} [W.Core] {G : QGroup}
variable (L : Weaver W G) [L.Ready] (a : ℕ) (x : NW)

def slots : Plug → Finset (Fin x.n)
  | .ind .. => {⟨0, x.n_pos⟩}
  | _ => .univ

def width : Plug → ℝ
  | .anc => 1
  | .ind w .. | .spr w .. => w x

def slice (r : ℝ) {n} (i : Fin n) : Portion :=
  initial (Sweep.length a (min r 1) i)

@[simp] lemma slice_one {n} (i : Fin n) : slice a 1 i = initial 1 := by simp [slice]

def shape : Plug → Fin x.n → Portion
  | .anc, _ => initial 1
  | .spr _ r, i => slice a r i
  | .ind _ l r, _ => ⟨l, r⟩

variable (c d e : Hue)

def plug (p : Plug) :=
  (slots x p).ten fun i => L.pane (color c i) (width x p) (shape a x p i)

def go (p q : Plug) :=
  if p.To q then
    (slots x p).ten fun i =>
      L.move (color c i) (color d i) (width x p) (shape a x p i) (shape a x q i)
  else (plug L a x c p).zero (plug L a x d q)

variable {p q u : Plug}

lemma slots_to (h : p.To q) : slots x p = slots x q := by cases h <;> rfl
lemma width_to (h : p.To q) : width x p = width x q := by cases h <;> rfl

lemma shape_to (h : p.To q) (i) : (shape a x q i).seg ⊆ (shape a x p i).seg := by
  cases h with
  | refl => exact le_rfl
  | ind h => exact h
  | spr hp h h' =>
    simp only [shape, slice, min_eq_left h', min_eq_left (h.trans h')]
    exact Set.Ico_subset_Ico_right (Sweep.length_mono a hp h i)

lemma go_on (p q) : go L a x c d p q :ₒ plug L a x c p ⟶ plug L a x d q := by
  unfold go
  split
  · rename_i h
    unfold plug
    rw [slots_to x h, width_to x h]
    exact Arr.ten_on fun _ _ => L.move_on ..
  · constructor <;> simp

lemma colors (p) : (plug L a x c p).Colors (Set.range (color c)) :=
  Ob.colors_ten fun _ _ =>
    (L.pane_colors ..).mono (Set.singleton_subset_iff.mpr ⟨_, rfl⟩)

lemma apart (p q) (h : c ≠ d) :
    (plug L a x c p).Apart (plug L a x d q) := by
  apply (colors ..).apart (colors ..)
  apply Set.disjoint_left.mpr
  rintro _ ⟨_, rfl⟩ ⟨_, e⟩
  exact h (color_inj e.symm).1

lemma apart_extra (p) (Y : W.N.Ob) (k) :
    (plug L a x c p).Apart (Y.tag (extra k)) := by
  apply (colors ..).apart (.tag _ (Set.mem_singleton _))
  apply Set.disjoint_left.mpr
  rintro _ ⟨_, rfl⟩ h
  cases palette.injective (Set.mem_singleton_iff.mp h)

lemma plug_ind (w l r) :
    plug L a x c (.ind w l r) = L.pane (color c 0) (w x) ⟨l, r⟩ := by
  rw [plug, slots, Finset.ten_singleton]
  rfl

variable [L.Masked]

lemma go_self (p) : go L a x c c p p = (plug L a x c p).id := by
  simp [go, plug, Plug.To.refl, Ob.id_ten, L.move_self]

lemma go_epi (h : p.To q) : (go L a x c d p q).Epi := by
  rw [go, ite_eq_left h]
  exact Arr.epi_ten fun i _ => L.move_epi _ _ _ (shape_to a x h i)

lemma go_comp (h : p.To q) (h' : q.To u) :
    go L a x d e q u ⊚ go L a x c d p q = go L a x c e p u := by
  rw [go, go, go, ite_eq_left h, ite_eq_left h', ite_eq_left (h.trans h'), slots_to x h, width_to x h,
    Arr.ten_comp_ten]
  · exact Finset.ten_congr rfl fun i _ =>
      L.move_comp _ _ _ _ (shape_to a x h i) (shape_to a x h' i)
  · exact fun _ _ => (L.move_on ..).tgt.trans (L.move_on ..).src.symm

lemma go_natural (p q) :
    go L a x c d q q ⊚ go L a x c c p q = go L a x d d p q ⊚ go L a x c d p p := by
  by_cases h : p.To q
  · rw [go_comp _ _ _ _ _ _ h (.refl _), go_comp _ _ _ _ _ _ (.refl _) h]
  · have z (i) : go L a x i i p q = (plug L a x i p).zero (plug L a x i q) := ite_eq_right h
    rw [z c, z d, Arr.zero_comp, Arr.comp_zero,
      (go_on ..).src, (go_on ..).tgt]

lemma rk_ten {ι} (s : Finset ι) (f : ι → W.N.Ob) :
    (s.ten f).rk = ∏ i ∈ s, (f i).rk := by
  let k : W.N.Ob →* ℝ := ⟨⟨Ob.rk, Ob.rk_one⟩, Ob.rk_mul⟩
  exact (Finset.map_ten k s f).trans (Finset.ten_eq_prod ..)

lemma rk_anc : (plug L a x c .anc).rk = 1 := by
  simp [plug, width, shape, rk_ten, L.pane_rank, size_initial zero_le_one]

lemma rk_spr_le (w r) : (plug L a x c (.spr w r)).rk ≤ 1 := by
  rw [plug, rk_ten]
  refine Finset.prod_le_one₀ (fun _ _ => Ob.rk_nonneg _) fun i _ => (L.pane_rank_le ..).trans ?_
  rw [shape, slice, size_initial (Sweep.length_pos ..).le]
  exact Sweep.length_le_one a (min_le_right ..) i

lemma rk_spr {w : NW → ℝ} {r : ℝ} (hw : 1 ≤ w) (hp : 0 < r) (hr : r ≤ 1) :
    (plug L a x c (.spr w r)).rk = r ^ a := by
  rw [plug, rk_ten, ← Sweep.prod_length a x.n_pos hp]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [width, shape, slice, min_eq_left hr, L.pane_rank, size_initial (Sweep.length_pos ..).le]
  exact min_eq_left (le_max_of_le_left ((Sweep.length_le_one a hr i).trans (hw x)))

lemma rk_ind_le (w l r) : (plug L a x c (.ind w l r)).rk ≤ max (r - l) 0 := by
  rw [plug_ind]
  exact L.pane_rank_le ..

lemma rk_ind {w : NW → ℝ} {l r : ℝ} (hl : l ≤ r) (hw : ∀ y, r - l ≤ w y) :
    (plug L a x c (.ind w l r)).rk = r - l := by
  rw [plug_ind, L.pane_rank]
  simp only [Portion.size, max_eq_left (sub_nonneg.mpr hl)]
  exact min_eq_left (le_max_of_le_left (hw _))

omit [L.Masked] in
lemma go_ind (w) {l r l' r' : ℝ} (h : Set.Ico l' r' ⊆ Set.Ico l r) :
    go L a x c d (.ind w l r) (.ind w l' r') =
      L.move (color c 0) (color d 0) (w x) ⟨l, r⟩ ⟨l', r'⟩ := by
  rw [go, ite_eq_left (Plug.To.ind h), slots, Finset.ten_singleton]
  rfl

end OAI.NumberTheory.BSD.RADCOM.C10.Foliage
