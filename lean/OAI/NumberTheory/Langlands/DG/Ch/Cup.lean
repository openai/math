module

public import OAI.NumberTheory.Langlands.DG.ShiftH

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Ch

/-- Differential graded bilinear action. -/
structure Cup (A B C : Ch) where
  act : A →ₗ[ℚ] B →ₗ[ℚ] C
  deg {m n a b} : Deg m a → Deg n b → Deg (m+n) (act a b)
  d {m a} (ha : Deg m a) (b) : C.d (act a b) = act (A.d a) b + sign m • act a (B.d b)

namespace Cup

variable {A B C : Ch} (P : Cup A B C) {m n k : ℤ}

def onZ (e : m+n=k) (a : A.cycles m) (b : B.cycles n) : C.cycles k :=
  ⟨P.act a.1 b.1,by
    subst k
    exact ⟨P.deg a.2.1 b.2.1, by
      change C.d _ = _
      rw [P.d a.2.1,a.2.2,b.2.2]
      simp⟩⟩

def onRightZ (e : m+n=k) (a : A.cycles m) : B.cycles n →ₗ[ℚ] C.cycles k where
  toFun := P.onZ e a
  map_add' _ _ := Subtype.ext (map_add (P.act a.1) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (P.act a.1) _ _)

def onRight (e : m+n=k) (a : A.cycles m) : B.H n →ₗ[ℚ] C.H k :=
  Submodule.mapQ _ _ (P.onRightZ e a) (by
    rintro b ⟨t,ht,h⟩
    refine ⟨sign m • P.act a.1 t,?_,?_⟩
    · rw [show k-1=m+(n-1) by omega]
      exact (P.deg a.2.1 ht).smul _
    · rw [map_smul,P.d a.2.1,a.2.2,h,map_zero,LinearMap.zero_apply,zero_add,
        smul_smul,sign_sq,one_smul]
      rfl)

theorem onRight_π (e : m+n=k) (a : A.cycles m) (b : B.cycles n) :
    P.onRight e a (B.π n b) = C.π k (P.onZ e a b) := rfl

def onLeftZ (e : m+n=k) : A.cycles m →ₗ[ℚ] B.H n →ₗ[ℚ] C.H k where
  toFun := P.onRight e
  map_add' a a' := LinearMap.ext (by
    intro b
    obtain ⟨b,rfl⟩ := B.π_surjective n b
    rw [LinearMap.add_apply,onRight_π,onRight_π,onRight_π,← map_add]
    exact congrArg _ (Subtype.ext (map_add (P.act.flip b.1) _ _)))
  map_smul' q a := LinearMap.ext (by
    intro b
    obtain ⟨b,rfl⟩ := B.π_surjective n b
    rw [LinearMap.smul_apply,onRight_π,onRight_π,← map_smul]
    exact congrArg _ (Subtype.ext (map_smul (P.act.flip b.1) _ _)))

def mul (e : m+n=k) : A.H m →ₗ[ℚ] B.H n →ₗ[ℚ] C.H k :=
  Submodule.liftQ _ (P.onLeftZ e) (by
    rintro a ⟨t,ht,h⟩
    apply LinearMap.ext
    intro b
    obtain ⟨b,rfl⟩ := B.π_surjective n b
    change C.π k (P.onZ e a b) = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨P.act t b.1,?_,?_⟩
    · rw [show k-1=m-1+n by omega]
      exact P.deg ht b.2.1
    · rw [P.d ht,b.2.2,h,map_zero,smul_zero,add_zero]
      rfl)

theorem mul_π (e : m+n=k) (a : A.cycles m) (b : B.cycles n) :
    P.mul e (A.π m a) (B.π n b) = C.π k (P.onZ e a b) := rfl

end Cup
end Ch
end OAI.NumberTheory.Langlands.DG
