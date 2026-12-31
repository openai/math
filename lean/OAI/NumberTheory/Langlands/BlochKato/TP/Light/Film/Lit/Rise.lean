module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Film.Lamp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Beam.Valid.Raise

/-!
# Light: growing film

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light

namespace Film

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {E : Point} {A : Type} [AddCommGroup A] [Module E.R A]
  {D : Type} [AddCommGroup D] {p : Film K E A D}
  {d : D} {a b : Pole K} {F G : Profile K} {r : ℝ}

namespace Lit
variable (l : p.Lit R)
include l

lemma grow_x (ha : 0 ≤ a) (d) : p.w d ≤ p.w (d + p.x a) := l.valid.grow ha d

lemma u_add_x (d a) : p.u (d + p.x a) = p.u d + Pole.width a := l.valid.u_add ..

lemma v_add_x (d a) : p.v (d + p.x a) = p.v d := l.valid.v_add ..

lemma f_add_x (d a) : p.f (d + p.x a) = p.f d := l.valid.f_add ..

lemma mono_x (h : a ≤ b) (d) : p.w (d - p.x b) ≤ p.w (d - p.x a) := by
  simpa using l.shrink_x (sub_nonneg.mpr h) (d - p.x a)

lemma w_sup_x (h : a ⊓ b = 0) (t : 0 ≤ p.u (d - p.x a - p.x b)) :
    p.w (d - p.x a) ⊔ p.w (d - p.x b) = p.w d :=
  l.valid.w_sup h t

lemma z_sup_x (g : R.Rated F r) (h : a ⊓ b = 0) (t : p.Wide r (d - p.x a - p.x b)) :
    p.z F (d - p.x a) ⊔ p.z F (d - p.x b) = p.z F d :=
  l.valid.z_sup g.gentle h (t.high g)

lemma z_shrink_x (g : Gentle F) (ha : 0 ≤ a) (d) : p.z F (d - p.x a) ≤ p.z F d :=
  l.valid.z_down g ha d

lemma widen_x (ha : 0 ≤ a) (w : p.Wide r (d - p.x a)) : p.Wide r d := by
  rw [Wide,l.u_x,l.v_x] at w
  exact ⟨w.1.trans_le (sub_le_self _ (Pole.width_nonneg ha)), w.2⟩

lemma grow_y (ha : 0 ≤ a) (d) : p.w d ≤ p.w (d + p.y a) := l.valid.swap.grow ha d

lemma v_add_y (d a) : p.v (d + p.y a) = p.v d + Pole.width a := l.valid.swap.u_add ..

lemma u_add_y (d a) : p.u (d + p.y a) = p.u d := l.valid.swap.v_add ..

lemma f_add_y (d a) : p.f (d + p.y a) = p.f d := l.valid.swap.f_add ..

lemma mono_y (h : a ≤ b) (d) : p.w (d - p.y b) ≤ p.w (d - p.y a) := by
  simpa using l.shrink_y (sub_nonneg.mpr h) (d - p.y a)

lemma w_sup_y (h : a ⊓ b = 0) (t : 0 ≤ p.v (d - p.y a - p.y b)) :
    p.w (d - p.y a) ⊔ p.w (d - p.y b) = p.w d :=
  l.valid.swap.w_sup h t

lemma z_sup_y (g : R.Rated F r) (h : a ⊓ b = 0) (t : p.Wide r (d - p.y a - p.y b)) :
    p.z F (d - p.y a) ⊔ p.z F (d - p.y b) = p.z F d :=
  l.valid.swap.z_sup g.gentle h (t.high g).swap

lemma z_shrink_y (g : Gentle F) (ha : 0 ≤ a) (d) : p.z F (d - p.y a) ≤ p.z F d :=
  l.valid.swap.z_down g ha d

lemma widen_y (ha : 0 ≤ a) (w : p.Wide r (d - p.y a)) : p.Wide r d := by
  rw [Wide,l.v_y,l.u_y] at w
  exact ⟨w.1,w.2.trans_le (sub_le_self _ (Pole.width_nonneg ha))⟩

/-- Equalizer on seam images over disjoint increments. -/
lemma divide (g : R.Rated F r) (h : a ⊓ b = 0) (w : p.Wide r d)
    {x y} (hx : x ∈ p.w (d + p.x a)) (hy : y ∈ p.w (d + p.x b))
    (hz : x - y ∈ p.z F (d + p.x a + p.x b)) :
    ∃ z ∈ p.w d, x - z ∈ p.z F (d + p.x a) ∧ y - z ∈ p.z F (d + p.x b) := by
  have e : d + p.x a + p.x b - p.x a = d + p.x b := by abel
  rw [← l.z_sup_x g h (by rwa [e,add_sub_cancel_right]), e, add_sub_cancel_right] at hz
  obtain ⟨j,hj,i,hi,eq⟩ := Submodule.mem_sup.mp hz
  have id : x - i = y + j := by rw [sub_eq_iff_eq_add.mp eq.symm]; abel
  have m := l.meet_x h (d + p.x a + p.x b)
  rw [e,add_sub_cancel_right, add_sub_cancel_right] at m
  refine ⟨x-i, m.le ⟨?_, Submodule.sub_mem _ hx (l.z_le g.gentle _ hi)⟩, ?_, ?_⟩
  · rw [id]
    exact Submodule.add_mem _ hy (l.z_le g.gentle _ hj)
  · simpa using hi
  · rw [id]
    simpa using hj

end Lit
end Film
end OAI.NumberTheory.Langlands.BlochKato.TP.Light
