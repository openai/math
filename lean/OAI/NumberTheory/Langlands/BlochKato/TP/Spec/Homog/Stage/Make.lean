module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Homog.Stage

/-!
# Building the homogeneous certificate
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Homog.Stage

open AddMonoidAlgebra

variable {ι T Atom A : Type} [Fintype ι] [Ring A] (V : Stage ι T Atom A)

theorem words (h a : ℕ) (x : Idx (ι → ℤ) Atom) :
    (letterIdx V.j h a x).2.toMul.toList = x.2.toMul.toList.map V.j := by
  simp [letterIdx]

theorem length (h a : ℕ) (x : Idx (ι → ℤ) Atom) :
    (letterIdx V.j h a x).2.toMul.length = x.2.toMul.toList.length := by
  change List.length _ = _
  rw [V.words,List.length_map]

theorem left (h a : ℕ) (x : Idx (ι → ℤ) Atom) :
    ∀ z ∈ (letterIdx V.j h a x).2.toMul.toList, z.isLeft := by
  rw [V.words]
  intro z hz
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
  rfl

theorem bounds (t) (x) (hx : x ∈ (V.poly t).coeff.support) :
    (∀ i, x.1 i ≤ V.k t * (bound ι V.p.C * V.p.N)) ∧ x.2.toMul.length ≤ V.k t * V.p.L ∧
    (∀ z ∈ x.2.toMul.toList, z.isLeft) := by
  obtain ⟨y,hy,rfl⟩ := mem_map hx
  rw [V.length]
  exact ⟨fun i => ((V.clear t y hy).max i).trans (V.p.size _), ((V.formula t).small y hy).2,
    V.left _ _ _⟩

theorem slot (t) (x) (hx : x ∈ (V.poly t).coeff.support) (i) :
    -(V.B t i).2 + K ι V.p.C - V.p.δ ≤ (x.1 (some i) : ℝ) / V.p.N / V.k t ∧
    (x.1 (some i) : ℝ) / V.p.N / V.k t ≤ (V.B t i).1 + K ι V.p.C + V.p.δ := by
  obtain ⟨y,hy,rfl⟩ := mem_map hx
  exact V.p.slot ((V.formula t).small y hy).2 (V.pos t) (V.clear t y hy)
    i ((V.formula t).shift y hy i)

theorem driver (t) (ht : V.s.DriverOnly t) (x) (hx : x ∈ (V.poly t).coeff.support) :
    ∀ z ∈ x.2.toMul.toList, SE.pass V.s.passenger z = false := by
  obtain ⟨y,hy,rfl⟩ := mem_map hx
  rw [V.words]
  intro z hz
  obtain ⟨_,hb,rfl⟩ := List.mem_map.mp hz
  exact ht y hy _ hb

@[expose] def make : SE.Cert V.B V.extra (K ι V.p.C) (bound ι V.p.C)
    V.p.L V.p.N V.p.δ A Atom where
  passenger := V.s.passenger
  passengers := V.valid.passengers
  drivers := V.valid.drivers
  g := V.g
  commute := V.commute
  g_bound := by
    intro a x hx
    obtain ⟨nz,h⟩ := V.g_bound _ _ hx
    exact ⟨nz,fun i => (h i).trans V.p.atom_short⟩
  g_wide := by
    intro t x hx
    obtain ⟨nz,h⟩ := V.g_bound _ _ hx
    exact ⟨nz,fun i => (h i).trans (by simpa [lvl] using V.p.size 1)⟩
  letter := V.letter
  special := V.letter_extra
  direct_bound := by
    intro t ht
    rw [V.direct _ ht]
    intro x hx
    simpa only [V.one t ht, one_mul] using V.bounds t x hx
  direct_slot := by
    intro t ht
    rw [V.direct _ ht]
    intro x hx i
    simpa only [V.one t ht, Nat.cast_one, div_one] using V.slot t x hx i
  k := fun t => V.k t
  k_pos := fun _ => V.pos _
  k_bound := fun t => (V.bound_k t).trans (Nat.pow_le_pow_right V.p.L_pos (Nat.le_add_left _ _))
  power := fun t => V.poly t
  power_eq := V.power
  power_bound := by
    intro t x hx
    obtain ⟨h,h',l⟩ := V.bounds _ _ hx
    exact ⟨h,h',fun z hz =>
      ⟨l z hz,V.driver t (V.valid.extra_power _ t.property).1 x hx z hz⟩⟩
  power_slot := fun _ => V.slot _

theorem safe (t) (ht : V.s.DriverOnly t) : V.make.safe t := by
  change ∀ x ∈ (V.letter t).coeff.support, _
  by_cases h : t ∈ V.extra
  · rw [show V.letter t = _ from V.letter_extra ⟨_,h⟩]
    intro x hx
    simp [Y] at hx
    subst x
    simp
    rfl
  · rw [V.direct _ h]
    exact V.driver t ht

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Homog.Stage
