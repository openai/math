module

public import OAI.NumberTheory.BSD.C04.G.S.Plane

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C04.G.Search

open MeasureTheory ShaFiniteness HeckeWeil.AR HeckeWeil.M.Gauss

@[ext] structure Slot (L : Type*) [RankLat L] where
  lo : L
  hi : L
  le : lo ≤ hi

variable {L : Type*} [RankLat L]

namespace Slot

def full : Slot L := ⟨⊥, ⊤, bot_le⟩

variable (s : Slot L)

def width := len s.hi - len s.lo
def delta (f : F L) := pair (indic s.hi) f - pair (indic s.lo) f

lemma width_nonneg : 0 ≤ s.width := sub_nonneg.mpr (len_mono s.le)
lemma delta_mono : Monotone s.delta := fun _ _ => pair_mono_diff (ind_mono s.le)

lemma delta_indic (U : L) : s.delta (indic U) = len (s.hi ⊓ U) - len (s.lo ⊓ U) := by
  unfold delta indic; rw [pair_ind, pair_ind]

lemma delta_dil (f : F L) {a : ℝ} (ha : 0 ≤ a) : s.delta (dil a f) = a * s.delta f := by
  rw [delta, pair_dil_right ha, pair_dil_right ha, ← mul_sub]; rfl

lemma delta_anchor (a : ℝ) : s.delta (anchor a) = a * s.width := by
  rw [delta, pair_anchor, pair_anchor, len_ind, len_ind, ← mul_sub]; rfl

lemma delta_shift (f : F L) (a : ℝ) :
    s.delta (shift f a) = s.delta f + a * s.width := by
  unfold delta width
  rw [pair_shift_right, pair_shift_right, len_ind, len_ind]; ring

lemma full_width : (full (L := L)).width = total L := by simp [width, full]
lemma full_delta (f : F L) : full.delta f = len f := by
  change pair (ind (X := F L) ⊤) f - pair (ind (X := F L) ⊥) f = _
  rw [ind_top, ind_bot, pair_anchor_left, pair_zero_left, sub_zero, one_mul]

/-- Seeing a positive level throughout the grade suffices for an increment lower bound. -/
lemma delta_ge {f : F L} (hf : 0 ≤ f) {t : ℝ} (ht : 0 < t) (seen : s.hi ≤ s.lo ⊔ cut f t) :
    t * s.width ≤ s.delta f := by
  let U : L := cut f t
  have h : dil t (indic U) ≤ f := by
    rw [le_iff_cut]
    intro u
    rw [cut_dil ht, cut_ind]
    split
    · rename_i he
      have : u ≤ 0 := by simpa using (div_le_iff₀ ht).mp he
      simpa [cut_zero, this] using cut_mono hf u
    · split
      · rename_i he
        exact (isFil_cut f).anti (by simpa using (div_le_iff₀ ht).mp he : u ≤ t)
      · exact bot_le
  have e : s.lo ⊔ U = s.hi ⊔ U :=
    le_antisymm (sup_le_sup s.le le_rfl) (sup_le seen le_sup_right)
  have d : s.delta (indic U) = s.width := by
    rw [delta_indic, width]
    have h' := len_val s.lo U
    rw [e] at h'
    linarith only [h', len_val s.hi U]
  exact le_trans (by rw [s.delta_dil _ ht.le, d]) (s.delta_mono h)

end Slot

variable {r : ℕ}

/-- Observation: read the slot endpoints in one factor. -/
structure Query (L : Type*) [RankLat L] (r : ℕ) where
  fac : Fin r
  slot : Slot L

abbrev Key (L : Type*) [RankLat L] (r : ℕ) := Fin r → F L

def diag (r : ℕ) (f : F L) : Key L r := fun _ => f

namespace Query

variable (q q' : Query L r)

def Apart : Prop := q.fac = q'.fac → q.slot.hi ≤ q'.slot.lo ∨ q'.slot.hi ≤ q.slot.lo

def one (U : L) : Key L r := fun i => if i = q.fac then indic U else 0
def keys : Set (Key L r) := {q.one q.slot.lo, q.one q.slot.hi}

lemma low : q.one q.slot.lo ∈ q.keys := Or.inl rfl
lemma high : q.one q.slot.hi ∈ q.keys := Or.inr rfl

/-- Exposed increment. -/
def X : RV (Key L r) := coord (q.one q.slot.hi) - coord (q.one q.slot.lo)

lemma finite : q.keys.Finite := (Set.finite_singleton _).insert _

lemma meas {p} (h : q.keys ⊆ p) : Measurable[fields p] q.X :=
  (fields_eval (h q.high)).sub (fields_eval (h q.low))

lemma separate {ω ω'} (h : q.X ω ≠ q.X ω') : ∃ k ∈ q.keys, ω k ≠ ω' k := by
  by_contra! hn
  exact h (congrArg₂ (· - ·) (hn _ q.high) (hn _ q.low))

variable {J : Type*} [RankLat J] {G : Key L r → F J} (hG : IsoGaussPi G)

include hG

section
variable {p} (W : Plane G p) (hq : q.keys ⊆ p)
include hq

lemma cov {k} (hk : k ∈ p) :
    W.c q.X (coord k) = q.slot.delta (k q.fac) / r := by
  have e (U : L) (hu : q.one U ∈ p) :
      W.c (coord (q.one U)) (coord k) = pair (indic U) (k q.fac) / r := by
    rw [W.cov_pi hG hu hk]
    simp [one, apply_ite pair, ite_apply]
  rw [X, Model.c_sub_left, e _ (hq q.high), e _ (hq q.low), ← sub_div]
  rfl

lemma var : W.c q.X q.X = q.slot.width / r := by
  conv_lhs => arg 3; rw [X]
  rw [Model.c_sub_right, q.cov hG W hq (hq q.high), q.cov hG W hq (hq q.low)]
  simp [one, Slot.delta_indic, inf_eq_left.mpr q.slot.le, inf_eq_right.mpr q.slot.le, Slot.width]

lemma orth (hq' : q'.keys ⊆ p) (apart : q.Apart q') :
    W.c q.X q'.X = 0 := by
  conv_lhs => arg 3; rw [X]
  rw [Model.c_sub_right, q.cov hG W hq (hq' q'.high), q.cov hG W hq (hq' q'.low)]
  by_cases e : q.fac = q'.fac
  · simp only [one, ite_eq_left e, Slot.delta_indic]
    rcases apart e with a | a
    · simp [inf_eq_left.mpr a, inf_eq_left.mpr (q.slot.le.trans a),
        inf_eq_left.mpr (a.trans q'.slot.le), inf_eq_left.mpr (q.slot.le.trans (a.trans q'.slot.le))]
    · simp [inf_eq_right.mpr a, inf_eq_right.mpr (q'.slot.le.trans a),
        inf_eq_right.mpr (a.trans q.slot.le), inf_eq_right.mpr (q'.slot.le.trans (a.trans q.slot.le))]
  · simp [one, e]

end

lemma exists_plane {ι : Type*} (qs : ι → Query L r) (s : Set ι)
    (apart : s.Pairwise fun i i' => (qs i).Apart (qs i')) (f : F L) :
    ∃ p, diag r f ∈ p ∧ (∀ i ∈ s, (qs i).keys ⊆ p) ∧ Nonempty (Plane G p) := by
  let C a := {U | ∃ i ∈ s, (qs i).fac = a ∧
    (U = (qs i).slot.lo ∨ U = (qs i).slot.hi)}
  have chain a : IsChain (· ≤ ·) (C a) := by
    rintro U ⟨i, hi, e, hu⟩ V ⟨i', hi', e', hv⟩ _
    have sandwich (s : Slot L) (U : L) (h : U = s.lo ∨ U = s.hi) :
        s.lo ≤ U ∧ U ≤ s.hi := by
      rcases h with rfl | rfl <;> simp [s.le]
    obtain ⟨a1, a2⟩ := sandwich _ _ hu
    obtain ⟨b1, b2⟩ := sandwich _ _ hv
    by_cases eq : i = i'
    · subst i'; rcases hu with rfl | rfl
      · exact Or.inl b1
      · exact Or.inr b2
    exact (apart hi hi' eq (e.trans e'.symm)).imp
      (fun h => a2.trans (h.trans b1)) (fun h => b2.trans (h.trans a1))
  choose p flat obs test using fun a => chains_flat (X := F L)
    (chain a) (isFil_cut f).anti.isChain_range
  refine ⟨{x | ∀ a, x a ∈ p a},
    fun a => (flat a).of_cuts (fun t => test a _ ⟨t, rfl⟩), ?_,
    hG.plane fun a => (flat a).flat⟩
  intro i hi k hk a
  obtain ⟨U, hu, rfl⟩ : ∃ U, (U = (qs i).slot.lo ∨ U = (qs i).slot.hi) ∧ k = (qs i).one U := by
    rcases hk with h | h
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, h⟩
  unfold one
  split
  · rename_i e; exact obs a U ⟨i, hi, e.symm, hu⟩
  · exact (flat a).flat.zero_mem

end Query

end OAI.NumberTheory.BSD.C04.G.Search
