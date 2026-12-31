module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX.Fold
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Cone

/-! # Naturality and LES compatibility of comparison -/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX

open Function

open GroupTheory.Langlands.GC (Cx)

namespace Fold

variable {R : Type} [Ring R] {F : Amp R}
  {X₁ X₂ X₃ S₁ S₂ S₃ : Cx} {Y₁ Y₂ Y₃ : DC R}

structure Square (A : Fold F X₁ S₁ Y₁) (B : Fold F X₂ S₂ Y₂)
    (f : Cx.Hom X₁ X₂) (s : Cx.Hom S₁ S₂) (g : DC.Hom Y₁ Y₂) : Prop where
  small : ∀ i x, B.res.f i (f.f i x) = s.f i (A.res.f i x)
  big : ∀ i x, B.send i (F.map (f.f i) x) = g.f (A.send i x)

variable {A : Fold F X₁ S₁ Y₁} {B : Fold F X₂ S₂ Y₂} {C : Fold F X₃ S₃ Y₃}
  {f : Cx.Hom X₁ X₂} {s : Cx.Hom S₁ S₂} {g : DC.Hom Y₁ Y₂}
  {f' : Cx.Hom X₂ X₃} {s' : Cx.Hom S₂ S₃} {g' : DC.Hom Y₂ Y₃}

theorem Square.nat (u : Square A B f s g)
    (i : ℕ) (x : F.obj (S₁.H i)) :
    B.alpha i (F.map (s.h i) x) = g.H i (A.alpha i x) := by
  obtain ⟨z,rfl⟩ := A.map_ink_surj i x
  rw [← F.comp, A.alpha_ink, g.H_cls _ (A.send_cycle z), ← u.big, ← F.comp]
  apply B.alpha_family
  · exact fun t ↦ f.cycle t.2
  intro t
  simp only [AddMonoidHom.comp_apply, u.small, A.ink_val]
  exact (s.h_cls (A.res.cycle t.2)).symm

/-- A bounded group presenting all snake witnesses. -/
private lemma exists_witness (large : Cx.Exact f f')
    (ba : ∀ j, Bound (X₁.X j)) (bb : ∀ j, Bound (X₂.X j)) (i : ℕ) :
    ∃ (T : Type) (_ : AddCommGroup T)
      (a : T →+ X₁.X (i+1)) (b : T →+ X₂.X i) (c : T →+ X₃.cycles i),
      Bound T ∧ Surjective c ∧
      (∀ t, f.f _ (a t) = X₂.d _ (b t)) ∧
      (∀ t, f'.f _ (b t) = c t) := by
  let fst := AddMonoidHom.fst (X₁.X (i+1)) (X₂.X i)
  let snd := AddMonoidHom.snd (X₁.X (i+1)) (X₂.X i)
  let T := ((f.f _).comp fst - (X₂.d _).comp snd).ker
  let a := fst.comp T.subtype
  let b := snd.comp T.subtype
  have ha (t) : f.f _ (a t) = X₂.d _ (b t) := sub_eq_zero.mp t.2
  let c := ((f'.f _).comp b).codRestrict (X₃.cycles i)
    (fun t ↦ show X₃.d _ (f'.f _ (b t)) = 0 by rw [f'.comm, ← ha, large.comp])
  refine ⟨T, inferInstance, a, b, c, ((ba _).prod (bb _)).subgroup T, ?_, ha, fun _ ↦ rfl⟩
  intro z
  obtain ⟨y,x,hy,hx⟩ := large.exists_boundary_pair z.2
  exact ⟨⟨(x,y),sub_eq_zero.mpr hx.symm⟩,Subtype.ext hy⟩

theorem connecting (u : Square A B f s g) (v : Square B C f' s' g')
    (large : Cx.Exact f f') (small : Cx.Exact s s') (geo : DC.Short g g')
    (i : ℕ) (x : F.obj (S₃.H i)) :
    A.alpha (i+1) (F.map (small.δ i) x) =
      geo.δ _ _ (by simp) (C.alpha i x) := by
  obtain ⟨T,inst,a,b,c,hT,surj,ha,hb⟩ := exists_witness large A.bounded B.bounded i
  obtain ⟨z,rfl⟩ := C.map_ink_surj i x
  obtain ⟨z,rfl⟩ := F.surj hT c surj z
  rw [C.alpha_ink,
    ← F.cross _ _ c (X₃.cycles i).subtype hb, v.big,
    ← F.comp (C.ink i), ← F.comp]

  rw [A.alpha_family a]
  · symm
    apply geo.δ_cls _ _ _ (A.homog ..) (B.homog ..)
    rw [← u.big, F.cross _ _ _ _ ha, B.d]
  · exact fun t ↦ large.cycle_left (ha t).symm
  · intro t
    simp only [AddMonoidHom.comp_apply, C.ink_val]
    symm
    apply small.δ_cls (C.res.cycle (c t).2) (B.res.f i (b t))
    · rw [← v.small, hb]
    · rw [B.res.comm, ← u.small, ha]

def Compared (A : Fold F X₁ S₁ Y₁) : Prop :=
  Surjective (A.alpha 1) ∧ Injective (A.alpha 2)

/-- The two four-lemma arguments. -/
theorem extension (u : Square A B f s g) (v : Square B C f' s' g')
    (large : Cx.Exact f f') (small : Cx.Exact s s') (geo : DC.Short g g')
    (a : A.Compared) (c : C.Compared) : B.Compared := by
  have square (x) : A.alpha 2 (F.map (small.δ 1) x) =
      geo.δ (1:ℕ) (2:ℕ) rfl (C.alpha 1 x) := connecting u v large small geo 1 x
  constructor
  · intro y
    obtain ⟨z,hz⟩ := c.1 (g'.H _ y)
    have ker : F.map (small.δ 1) z = 0 := by
      apply a.2
      rw [square, hz, map_zero]
      exact (geo.exact_H_δ _ _ _).apply_apply_eq_zero y
    obtain ⟨x,rfl⟩ := ((F.exact_map (B.bound_H 1) _ _ (small.exact_right 1)) _).mp ker
    have k : g'.H _ (y - B.alpha 1 x) = 0 := by rw [map_sub, ← v.nat, hz, sub_self]
    obtain ⟨w,hw⟩ := (geo.exact_H _ _).mp k
    obtain ⟨w,rfl⟩ := a.1 w
    exact ⟨F.map (s.h 1) w + x, by rw [map_add, u.nat, hw, sub_add_cancel]⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have ker : F.map (s'.h 2) x = 0 := by
      apply c.2
      rw [v.nat, hx, map_zero, map_zero]
    obtain ⟨w,rfl⟩ := (F.exact_map (A.bound_H 2) _ _ (small.exact_mid 2) _).mp ker
    rw [u.nat] at hx
    obtain ⟨z,hz⟩ := (geo.exact_δ_H (1:ℕ) (2:ℕ) rfl _).mp hx
    obtain ⟨z,rfl⟩ := c.1 z
    rw [← square] at hz
    rw [← a.2 hz]
    exact (F.exact_map (C.bound_H 1) _ _ (small.exact_left 1)).apply_apply_eq_zero z

end Fold
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX
