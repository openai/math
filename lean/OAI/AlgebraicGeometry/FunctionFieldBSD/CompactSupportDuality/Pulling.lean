module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Pulling

/-! # Pulling coefficients stable under extensions -/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Pocket

section
variable {S : Site} {T : Site}
variable {A : AbSh S} {B : AbSh S} {D : AbSh S}
variable {A' : AbSh T} {B' : AbSh T} {D' : AbSh T}
variable {f : A.Hom B} {g : B.Hom D} {f' : A'.Hom B'} {g' : B'.Hom D'}


private lemma eq_base (u : A.Arrow A') (v : B.Arrow B')
    (h : v.comp f.arrow = f'.arrow.comp u) :
    v.base = u.base :=
  (Geom.id_comp _).symm.trans ((congrArg AbSh.Arrow.base h).trans (Geom.comp_id _))

private lemma eq_app {u v : A.Arrow A'} (h : u = v) (x : T.pt) :
    HEq (u.app x) (v.app x) := by cases h; rfl

private lemma five (s : AbSh.ShortExact f g) (s' : AbSh.ShortExact f' g')
    (u : A.Arrow A') (v : B.Arrow B') (w : D.Arrow D')
    (h : v.comp f.arrow = f'.arrow.comp u) (k : w.comp g.arrow = g'.arrow.comp v)
    (x : T.pt) (ha : Bijective (u.app x)) (hd : Bijective (w.app x)) :
    Bijective (v.app x) := by
  have h₁ := eq_base _ _ h
  have h₂ := eq_base _ _ k
  rcases u with ⟨b,u,_⟩
  rcases v with ⟨c,v,_⟩
  rcases w with ⟨d,w,_⟩
  obtain rfl : b = c := h₁.symm
  obtain rfl : b = d := h₂.symm

  refine AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    0 (f.app (b x)) (g.app (b x)) 0 0 (f'.app x) (g'.app x) 0
    (.id ℤ) (u x) (v x) (w x) (.id ℤ)
    (by simp) (eq_of_heq (eq_app h.symm x)) (eq_of_heq (eq_app k.symm x)) (by simp)
    ?_ (s.exact _) ?_ ?_ (s'.exact _) ?_
    surjective_id ha hd injective_id
  · exact (LinearMap.exact_zero_iff_injective ℤ (f.app _).toIntLinearMap).mpr (s.inj _)
  · exact (LinearMap.exact_zero_iff_surjective ℤ (g.app _).toIntLinearMap).mpr (s.surj _)
  · exact (LinearMap.exact_zero_iff_injective ℤ (f'.app _).toIntLinearMap).mpr (s'.inj _)
  · exact (LinearMap.exact_zero_iff_surjective ℤ (g'.app _).toIntLinearMap).mpr (s'.surj _)
end

variable {S : Site} {T : Bool → Site}
variable {A : Pocket S T} {B : Pocket S T} {D : Pocket S T}
variable {f : A.Hom B} {g : B.Hom D} {r : ∀ v, Geom (T v) S}

lemma ShortExact.pulling (s : ShortExact f g) (ha : A.Pulling r) (hd : D.Pulling r) :
    B.Pulling r where
  base v := (eq_base _ _ (f.res v)).trans (ha.base v)
  bijective v x := five s.U (s.L v) _ _ _ (f.res v) (g.res v) x
    (ha.bijective v x) (hd.bijective v x)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Pocket
