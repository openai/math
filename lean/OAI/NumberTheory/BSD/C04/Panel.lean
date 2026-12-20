module

public import OAI.NumberTheory.BSD.Cat.Qlen

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD

@[ext (iff := false)] structure Panel
    (L : Type*) [ValLat L] [BoundedOrder L] (G : Type*) where
  width : ℝ
  pos : 0 < width
  pkt : G → ℝ → L
  mono (g : G) : Monotone (pkt g)
  law (s : Finset G) (d : G → ℝ) :
    len (s.sup fun g => pkt g (d g)) =
      len (⊤ : L) * min 1 ((∑ g ∈ s, max (d g) 0) / width)

namespace Panel

variable {L : Type*} [ValLat L] [BoundedOrder L] {G H : Type*}
variable (P : Panel L G)

/-- A cut stable for all panel partition projectors, phrased intrinsically. -/
def Stable (x : L) : Prop :=
  ∀ (s : Finset G) (d : G → ℝ), (∑ g ∈ s, max (d g) 0) = P.width →
    (s.sup fun g => x ⊓ P.pkt g (d g)) = x

/-- Packets of `Q` are stable for `P`. -/
def Comm (Q : Panel L H) : Prop := ∀ g t, P.Stable (Q.pkt g t)

include P in
lemma len_bot : len (⊥ : L) = 0 := by simpa using P.law ∅ (fun _ => 0)

include P in
lemma len_nonneg (x : L) : 0 ≤ len x :=
  P.len_bot ▸ len_mono bot_le

lemma len_pkt (g : G) (t : ℝ) :
    len (P.pkt g t) = len (⊤ : L) * min 1 (max t 0 / P.width) := by
  simpa using P.law {g} (fun _ => t)

lemma len_pkt_of_mem (g : G) {t : ℝ} (h : t ∈ Set.Icc 0 P.width) :
    len (P.pkt g t) = len (⊤ : L) * (t / P.width) := by
  rw [P.len_pkt, max_eq_left h.1, min_eq_right ((div_le_one P.pos).mpr h.2)]

/-- The panel law on packets specified by a finite index set of distinct labels. -/
lemma law_image {ι : Type*} {s : Finset ι} {g : ι → G} (h : Set.InjOn g s) (d : ι → ℝ) :
    len (s.sup fun i => P.pkt (g i) (d i)) =
      len (⊤ : L) * min 1 ((∑ i ∈ s, max (d i) 0) / P.width) := by
  classical
  let d' : G → ℝ := fun y =>
    if h : ∃ i ∈ s, g i = y then d h.choose else 0
  have hd i (hi : i ∈ s) : d' (g i) = d i := by
    have hex : ∃ j ∈ s, g j = g i := ⟨i, hi, rfl⟩
    simp only [d', dite_eq_left hex]
    rw [h hex.choose_spec.1 hi hex.choose_spec.2]
  have h' := P.law (s.image g) d'
  rw [Finset.sum_image h, Finset.sup_image] at h'
  have h1 : (s.sup fun i => P.pkt (g i) (d i)) = (s.sup fun i => P.pkt (g i) (d' (g i))) :=
    Finset.sup_congr rfl fun i hi => by rw [hd i hi]
  have h2 : (∑ i ∈ s, max (d i) 0) = ∑ i ∈ s, max (d' (g i)) 0 :=
    Finset.sum_congr rfl fun i hi => by rw [hd i hi]
  rw [h1, h2]
  exact h'

section
variable [Strict L]

lemma pkt_of_nonpos (g : G) {t : ℝ} (ht : t ≤ 0) : P.pkt g t = ⊥ := by
  symm
  apply eq_of_len_eq bot_le
  rw [P.len_bot, P.len_pkt, max_eq_right ht]
  simp

lemma pkt_of_ge (g : G) {t : ℝ} (ht : P.width ≤ t) : P.pkt g t = ⊤ := by
  apply eq_of_len_eq le_top
  rw [P.len_pkt, min_eq_left, mul_one]
  exact (one_le_div P.pos).mpr (le_max_of_le_left ht)

@[simp] lemma pkt_zero (g : G) : P.pkt g 0 = ⊥ := P.pkt_of_nonpos _ le_rfl

@[simp] lemma pkt_width (g : G) : P.pkt g P.width = ⊤ := P.pkt_of_ge _ le_rfl

lemma span {s : Finset G} {d : G → ℝ} (h : P.width ≤ ∑ g ∈ s, max (d g) 0) :
    (s.sup fun g => P.pkt g (d g)) = ⊤ := by
  apply eq_of_len_eq le_top
  rw [P.law, min_eq_left ((one_le_div P.pos).mpr h), mul_one]

end

def relabel (f : H ↪ G) : Panel L H where
  width := P.width
  pos := P.pos
  pkt := P.pkt ∘ f
  mono g := P.mono (f g)
  law _ d := P.law_image f.injective.injOn d

@[simp] lemma relabel_width (f : H ↪ G) : (P.relabel f).width = P.width := rfl

@[simp] lemma relabel_pkt (f : H ↪ G) (g : H) : (P.relabel f).pkt g = P.pkt (f g) := rfl

/-- Change units by multiplying all depths and width by a positive scalar. -/
def scale (r : ℝ) (hr : 0 < r) : Panel L G where
  width := r * P.width
  pos := mul_pos hr P.pos
  pkt g t := P.pkt g (t / r)
  mono g _ _ h := P.mono g (div_le_div_of_nonneg_right h hr.le)
  law s d := by
    have heq (i : G) : max (d i / r) 0 = max (d i) 0 / r := by
      have hm : Monotone (fun t => t / r) :=
        fun _ _ h => div_le_div_of_nonneg_right h hr.le
      rw [hm.map_max, zero_div]
    rw [P.law s (fun i => d i / r)]
    have hsum : (∑ i ∈ s, max (d i / r) 0) = (∑ i ∈ s, max (d i) 0) / r := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s h ih => rw [Finset.sum_insert h, ih, Finset.sum_insert h, add_div, heq]
    rw [hsum, div_mul_eq_div_div]

@[simp] lemma scale_width (r : ℝ) (hr : 0 < r) : (P.scale r hr).width = r * P.width := rfl

@[simp] lemma scale_pkt (r : ℝ) (hr : 0 < r) (g : G) (t : ℝ) :
    (P.scale r hr).pkt g t = P.pkt g (t / r) := rfl

end BSD.Panel
