module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Cut

/-!
# Grouping of marks

Several legs of a pencil may move onto one site. A joint mark at that
site then uses some encoding of all those legs. We specify one such
encoding—for pulling tables around arbitrary position maps. It sends
all-zeros to zero, all-ones to one (on nonempty blocks), and uses the
identity on singleton blocks.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical

namespace Mark

variable {I J : Type}

private def encode (p : Finset I) (x : p → ℕ) : ℕ :=
  if h : ∃ i : p, ∀ j, j = i then x h.choose
  else if x = 0 then 0 else if x = 1 then 1
  else (nonempty_embedding_nat (p → ℕ)).some x + 2

private theorem encode_injective (p : Finset I) : Function.Injective (encode p) := by
  intro x y h
  unfold encode at h
  split at h
  · rename_i a
    funext i
    rwa [a.choose_spec i]
  split_ifs at h <;> try cases h
  · subst x y; rfl
  · subst x y; rfl
  · exact (nonempty_embedding_nat _).some.injective (Nat.add_right_cancel h)

private theorem encode_zero (p : Finset I) : encode p 0 = 0 := by
  unfold encode
  split <;> simp

private theorem encode_one {p : Finset I} (h : p.Nonempty) : encode p 1 = 1 := by
  have : Nonempty p := h.to_subtype
  unfold encode
  split <;> simp

/-- Code for the values of a mark on one block. -/
private def code (p : Finset I) (m : Mark I) : ℕ :=
  encode p (fun i => m i)

private theorem code_zero_iff {p : Finset I} {m : Mark I} :
    code p m = 0 ↔ ∀ i ∈ p, m i = 0 := by
  rw [code, ← encode_zero p, (encode_injective p).eq_iff]
  simp [funext_iff, encode_zero]

def group (p : Finset I) (f : I → J) (m : Mark I) : Mark J :=
  Finsupp.onFinset (p.image f) (fun j => code (p.filter (f · = j)) m) fun j hj => by
    contrapose! hj
    apply code_zero_iff.mpr
    intro i hi
    obtain ⟨hip, rfl⟩ := Finset.mem_filter.mp hi
    exact False.elim (hj (Finset.mem_image_of_mem _ hip))

variable {p : Finset I} {f g : I → J} {m n : Mark I} {j : J}

private theorem group_apply :
    m.group p f j = code (p.filter (f · = j)) m := by
  simp [group]

theorem group_eq_iff :
    m.group p f j = n.group p f j ↔ ∀ i ∈ p, f i = j → m i = n i := by
  rw [group_apply, group_apply, code, code, (encode_injective _).eq_iff]
  simp [funext_iff]

theorem group_vanish :
    m.group p f j = 0 ↔ ∀ i ∈ p, f i = j → m i = 0 := by
  rw [group_apply, code_zero_iff]
  simp

theorem group_zero (p : Finset I) (f : I → J) : (0 : Mark I).group p f = 0 :=
  Finsupp.ext fun _ => group_vanish.mpr fun _ _ _ => rfl

theorem group_inj (hm : m.On p) (hn : n.On p) (h : m.group p f = n.group p f) :
    m = n := by
  ext i
  by_cases hi : i ∈ p
  · exact group_eq_iff.mp (congr($(h) (f i))) i hi rfl
  · rw [hm.vanish hi, hn.vanish hi]

theorem group_on {t : Set J} (hm : m.On p) :
    (m.group p f).On t ↔ m.On (f ⁻¹' t) := by
  constructor
  · intro h i hi
    by_contra hn
    exact Finsupp.mem_support_iff.mp hi (group_vanish.mp (h.vanish hn) i (hm hi) rfl)
  · intro h j hj
    by_contra hn
    exact Finsupp.mem_support_iff.mp hj
      (group_vanish.mpr fun i _ e => h.vanish (show f i ∉ t from e ▸ hn))

theorem group_congr (m : Mark I) (h : Set.EqOn f g p) :
    m.group p f = m.group p g := by
  ext j
  rw [group_apply, group_apply, Finset.filter_congr (show ∀ i ∈ p, f i = j ↔ g i = j from
    fun _ hi => by rw [h hi])]

theorem group_one (h : ∀ i ∈ p, m i = 1) (hj : j ∈ p.image f) :
    m.group p f j = 1 := by
  obtain ⟨i, hi, e⟩ := Finset.mem_image.mp hj
  rw [group_apply, code, show (fun a : p.filter (f · = j) => m a) = 1 from
    funext fun a => h a (Finset.mem_filter.mp a.property).1]
  exact encode_one ⟨i, Finset.mem_filter.mpr ⟨hi, e⟩⟩

theorem group_of_injOn (m : Mark I) (h : Set.InjOn f p) {i} (hi : i ∈ p) :
    m.group p f (f i) = m i := by
  rw [group_apply, code, encode]
  let j : p.filter (f · = f i) := ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
  have e (k) : k = j := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp k.property
    exact Subtype.ext (h h₁ hi h₂)
  rw [dite_eq_left (show ∃ l : p.filter (f · = f i), ∀ a, a = l from ⟨j, e⟩)]
  exact congrArg (fun a => m a.val) (e _)

theorem group_id (h : m.On p) : m.group p id = m := by
  ext i
  by_cases hi : i ∈ p
  · exact group_of_injOn _ (Set.injOn_id _) hi
  · have ha : (m.group p id).On p := (group_on h).mpr h
    rw [ha.vanish hi, h.vanish hi]

end Mark

end OAI.NumberTheory.Langlands.BlochKato.Price
