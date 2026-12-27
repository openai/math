module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WideBasic


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Preadditive
open BSD.P4.Wide

namespace BSD.P4.Tide

universe v u
variable {𝒞 : Type u} [Category.{v} 𝒞] [Preadditive 𝒞]
variable {A B C D U V K : 𝒞}

/-- A deformation retraction on two-term complexes. -/
structure Excess (f : A ⟶ C) (g : B ⟶ D) (i : A ⟶ B) (j : C ⟶ D) where
  p : B ⟶ A
  q : D ⟶ C
  h : D ⟶ B
  square : i ≫ g = f ≫ j
  back : g ≫ q = p ≫ f
  i_p : i ≫ p = 𝟙 _
  j_q : j ≫ q = 𝟙 _
  j_h : j ≫ h = 0
  p_i : p ≫ i + g ≫ h = 𝟙 _
  q_j : q ≫ j + h ≫ g = 𝟙 _

namespace Excess

attribute [reassoc] square back i_p j_q j_h

variable {f : A ⟶ C} {g : B ⟶ D} {i : A ⟶ B} {j : C ⟶ D}

/-- The situation of two cutoffs, before and after a pole increase;
`u`, `v` project to the added bands. -/
def ofIso {u : B ⟶ U} {v : D ⟶ V} (s : Splitting i u) (t : Splitting j v)
    (e : U ≅ V) (hs : i ≫ g = f ≫ j) (he : g ≫ v = u ≫ e.hom) :
    Excess f g i j where
  p := s.r
  q := (𝟙 _ - v ≫ e.inv ≫ s.s ≫ g) ≫ t.r
  h := v ≫ e.inv ≫ s.s
  square := hs
  i_p := s.i_r
  back := by
    have hs' : 𝟙 _ - u ≫ s.s = s.r ≫ i := sub_eq_of_eq_add s.total.symm
    rw [← Category.assoc, comp_sub, ← Category.assoc g v, he, Category.assoc, e.hom_inv_id_assoc]
    rw [Category.comp_id, ← Category.assoc u s.s]
    simpa only [sub_comp, Category.assoc, Category.id_comp,
      show i ≫ g ≫ t.r = f by
        rw [← Category.assoc, hs, Category.assoc, t.i_r, Category.comp_id]] using
          hs' =≫ (g ≫ t.r)
  j_q := by
    rw [← Category.assoc, comp_sub, t.zero_assoc, Category.comp_id, Limits.zero_comp, sub_zero, t.i_r]
  j_h := by rw [t.zero_assoc, Limits.zero_comp]
  p_i := by
    rw [← Category.assoc g v, he, Category.assoc, e.hom_inv_id_assoc, s.total]
  q_j := by
    have hz : (𝟙 _ - v ≫ e.inv ≫ s.s ≫ g) ≫ v = 0 := by
      simp only [sub_comp, Category.id_comp, Category.assoc, he, s.s_p_assoc, e.inv_hom_id,
        Category.comp_id, sub_self]
    have hh := (𝟙 _ - v ≫ e.inv ≫ s.s ≫ g) ≫= t.total
    rw [comp_add, ← Category.assoc _ v, hz, Limits.zero_comp, add_zero, Category.comp_id] at hh
    simp only [Category.assoc, hh, sub_add_cancel]

variable (e : Excess f g i j)

theorem q_j_comp {Z : 𝒞} (z : D ⟶ Z) (hz : g ≫ z = 0) :
    e.q ≫ j ≫ z = z := by
  simpa [add_comp, hz] using e.q_j =≫ z

include e in
theorem detect {Z : 𝒞} {z w : D ⟶ Z} (hz : g ≫ z = 0) (hw : g ≫ w = 0)
    (h : j ≫ z = j ≫ w) : z = w := by
  rw [← e.q_j_comp z hz, h, e.q_j_comp w hw]

def down {π : D ⟶ K} (s : Splitting g π) : Splitting f (j ≫ π) where
  r := j ≫ s.r ≫ e.p
  s := s.s ≫ e.q
  zero := by rw [← e.square_assoc, s.zero, Limits.comp_zero]
  i_r := by simp only [← e.square_assoc, s.i_r_assoc, e.i_p]
  s_p := by rw [Category.assoc, e.q_j_comp _ s.zero, s.s_p]
  total := by
    simpa only [comp_add, add_comp, Category.id_comp, Category.comp_id,
      Category.assoc, e.back, e.j_q] using j ≫= (s.total =≫ e.q)

def up {π : C ⟶ K} (s : Splitting f π) : Splitting g (e.q ≫ π) where
  r := (e.q ≫ s.r ≫ i) + e.h
  s := s.s ≫ j
  zero := by rw [e.back_assoc, s.zero, Limits.comp_zero]
  i_r := by rw [comp_add, e.back_assoc, s.i_r_assoc, e.p_i]
  s_p := by rw [Category.assoc, e.j_q_assoc, s.s_p]
  total := by
    have hh := e.q ≫= (s.total =≫ j)
    simp only [comp_add, add_comp, Category.assoc, Category.id_comp] at hh
    simp only [add_comp, Category.assoc, e.square, add_right_comm _ (e.h ≫ g), hh, e.q_j]

end Excess

/-- Extend a splitting to a whole directed family when the
excesses in all transition squares are isomorphisms (or more
generally, we have deformation retractions as above). -/
theorem Excess.directed {I : Type*} [Preorder I] [IsDirectedOrder I]
    {X Y : I → 𝒞} (f : ∀ a, X a ⟶ Y a)
    {i : ∀ {a b}, a ≤ b → (X a ⟶ X b)}
    (j : ∀ {a b}, a ≤ b → (Y a ⟶ Y b))
    (tr : ∀ {a b c} (hab : a ≤ b) (hbc : b ≤ c), j hab ≫ j hbc = j (hab.trans hbc))
    (e : ∀ {a b} (hab : a ≤ b), Excess (f a) (f b) (i hab) (j hab))
    (o : I) (π : Y o ⟶ K) (s : Splits (f o) π) :
    ∃ r : ∀ a, Y a ⟶ K, r o = π ∧
      (∀ {a b} (hab : a ≤ b), j hab ≫ r b = r a) ∧
      (∀ a, Splits (f a) (r a)) := by
  let R {a} (ha : o ≤ a) := (e ha).q ≫ π
  have split {a} (ha : o ≤ a) : Splits (f a) (R ha) := ⟨(e ha).up s.some⟩
  have start {a} (ha : o ≤ a) : j ha ≫ R ha = π := by simp only [R, (e ha).j_q_assoc]
  have compat {a b} (ha : o ≤ a) (h : a ≤ b) : j h ≫ R (ha.trans h) = R ha := by
    refine (e ha).detect ((e h).down (split _).some).zero (split ha).some.zero ?_
    rw [start, ← Category.assoc, tr, start]
  choose b hb hb' using exists_ge_ge o
  refine ⟨fun a => j (hb' a) ≫ R (hb a), start _, ?_, fun a => ?_⟩
  · intro a c h
    dsimp only
    obtain ⟨z, ha, hc⟩ := exists_ge_ge (b a) (b c)
    rw [← compat (hb c) hc, ← compat (hb a) ha]
    simp only [← Category.assoc, tr]
  · exact ⟨(e (hb' a)).down (split _).some⟩

section
variable {i : A ⟶ B} {p : B ⟶ C}

/-- Normalize a splitting to a chosen retraction. -/
noncomputable def lift (s : Splits i p) (r : B ⟶ A) : C ⟶ B :=
  s.some.s ≫ (𝟙 _ - r ≫ i)

@[reassoc]
theorem lift_p (s : Splits i p) (r : B ⟶ A) : lift s r ≫ p = 𝟙 _ := by
  simp only [lift, Category.assoc, sub_comp, Category.id_comp, s.some.zero,
    Limits.comp_zero, sub_zero, s.some.s_p]

@[reassoc]
theorem p_lift (s : Splits i p) {r : B ⟶ A} (hr : i ≫ r = 𝟙 _) :
    p ≫ lift s r = 𝟙 _ - r ≫ i := by
  have hz : i ≫ (𝟙 _ - r ≫ i) = 0 := by
    rw [comp_sub, Category.comp_id, ← Category.assoc, hr, Category.id_comp, sub_self]
  have h := s.some.total =≫ (𝟙 _ - r ≫ i)
  rw [add_comp, Category.assoc, hz, Limits.comp_zero, zero_add, Category.id_comp, Category.assoc] at h
  exact h
end


namespace Excess

variable {f : A ⟶ C} {g : B ⟶ D} {i : A ⟶ B} {j : C ⟶ D}
variable (e : Excess f g i j)

include e in
theorem pushout_ext {x y : D ⟶ K} (hj : j ≫ x = j ≫ y) (hg : g ≫ x = g ≫ y) : x = y := by
  rw [← Category.id_comp x, ← Category.id_comp y, ← e.q_j]
  simp only [add_comp, Category.assoc, hj, hg]

def desc (x : C ⟶ K) (y : B ⟶ K) : D ⟶ K := e.q ≫ x + e.h ≫ y

@[reassoc]
theorem j_desc (x : C ⟶ K) (y : B ⟶ K) : j ≫ e.desc x y = x := by
  rw [desc, comp_add, e.j_q_assoc, e.j_h_assoc, Limits.zero_comp, add_zero]

@[reassoc]
theorem g_desc {x : C ⟶ K} {y : B ⟶ K} (h : f ≫ x = i ≫ y) :
    g ≫ e.desc x y = y := by
  rw [desc, comp_add, e.back_assoc, h]
  simpa only [add_comp, Category.assoc, Category.id_comp] using e.p_i =≫ y

end Excess

section Port
variable {T L Y P : 𝒞}
  {f : T ⟶ U} {β : L ⟶ B} {γ : Y ⟶ P}
  {itl : T ⟶ L} {ity : T ⟶ Y} {itb : U ⟶ B} {itp : U ⟶ P}
  {i : A ⟶ L} {π : L ⟶ Y}
  (e : Excess f β itl itb) (k : Excess f γ ity itp) (s : Splitting i π)
  (hs : ity ≫ s.s = itl)

include k s hs e
theorem β_desc :
    β ≫ e.desc itp (π ≫ γ) = π ≫ γ := by
  apply e.g_desc
  rw [← hs, Category.assoc, s.s_p_assoc, k.square]

@[reassoc]
theorem γ_desc :
    γ ≫ k.desc itb (s.s ≫ β) = s.s ≫ β := by
  apply k.g_desc
  rw [← Category.assoc, hs, e.square]

omit k in
private theorem β_r :
    β ≫ e.desc 0 s.r = s.r := by
  apply e.g_desc
  rw [Limits.comp_zero, ← hs, Category.assoc]
  have : s.s ≫ s.r = 0 := by
    simpa [comp_add, add_comp, s.i_r, s.s_p_assoc] using s.s ≫= (s.total =≫ s.r)
  rw [this, Limits.comp_zero]

def pushPort (e : Excess f β itl itb) (k : Excess f γ ity itp)
    (s : Splitting i π) (hs : ity ≫ s.s = itl) :
    Splitting (i ≫ β) (e.desc itp (π ≫ γ)) where
  r := e.desc 0 s.r
  s := k.desc itb (s.s ≫ β)
  zero := by rw [Category.assoc, β_desc e k s hs, s.zero_assoc, Limits.zero_comp]
  i_r := by rw [Category.assoc, β_r e s hs, s.i_r]
  s_p := by
    apply k.pushout_ext
    · rw [k.j_desc_assoc, e.j_desc, Category.comp_id]
    rw [← Category.assoc, γ_desc e k s hs, Category.assoc, β_desc e k s hs, s.s_p_assoc,
      Category.comp_id]
  total := by
    apply e.pushout_ext
    · rw [comp_add, e.j_desc_assoc, Limits.zero_comp, zero_add, e.j_desc_assoc, k.j_desc,
        Category.comp_id]
    rw [comp_add, ← Category.assoc, β_r e s hs, ← Category.assoc β, β_desc e k s hs,
      Category.assoc π, γ_desc e k s hs, Category.comp_id]
    simpa only [add_comp, Category.assoc, Category.id_comp] using s.total =≫ β

end Port
end BSD.P4.Tide
namespace BSD.P4.Tide.Excess

universe v' u'
variable {𝒞 : Type u'} [Category.{v'} 𝒞] [Preadditive 𝒞]
variable {A B C D E F : 𝒞} {f : A ⟶ D} {g : B ⟶ E} {k : C ⟶ F}
  {i : A ⟶ B} {j : D ⟶ E} {i' : B ⟶ C} {j' : E ⟶ F}

def trans (e : Excess f g i j) (d : Excess g k i' j') :
    Excess f k (i ≫ i') (j ≫ j') where
  p := d.p ≫ e.p
  q := d.q ≫ e.q
  h := d.q ≫ e.h ≫ i' + d.h
  square := by rw [Category.assoc, d.square, e.square_assoc]
  back := by rw [d.back_assoc, e.back, Category.assoc]
  i_p := by rw [Category.assoc, d.i_p_assoc, e.i_p]
  j_q := by rw [Category.assoc, d.j_q_assoc, e.j_q]
  j_h := by simp [comp_add, d.j_q_assoc, d.j_h, e.j_h_assoc]
  p_i := by
    have h := d.p ≫= (e.p_i =≫ i')
    simp only [add_comp, Category.assoc, comp_add, Category.id_comp] at h
    rw [Category.assoc, comp_add, d.back_assoc, ← add_assoc, h, d.p_i]
  q_j := by
    have h := d.q ≫= (e.q_j =≫ j')
    simp only [add_comp, Category.assoc, comp_add, Category.id_comp] at h
    simp only [Category.assoc, add_comp, d.square, ← add_assoc, h, d.q_j]

end BSD.P4.Tide.Excess

end OAI.NumberTheory.BirchSwinnertonDyer
