module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Adic.Journey
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower.TowerAction
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Monodromy

/-! # Realization of rational monodromy -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open Function

variable {ℓ : ℕ} {T : Tower ℓ} {S : Site} {X : Spc} {p : S.Pt X}

namespace Tower.Motion

variable (m : Motion (Loop p) T) (h : S.PathBase X) (t : T.FiniteLevels)

def monodromy (n) : Monodromy p (T.obj n) where
  act := {
    toFun := fun a => (m.act a).app n
    map_one' := congrArg (fun j => j.app n) m.one
    map_mul' := fun a b => congrArg (fun j => j.app n) (m.mul a b)
  }
  trivial := (m.locally 1 n).mono fun _ e => e.trans (congrArg (fun j => j.app n) m.one)

@[instance_reducible]
def inflate (t : T.FiniteLevels) : Adic ℓ S X where
  obj n := (m.monodromy n).inflate h
  step n := by
    have := t n
    have := t (n+1)
    exact (m.monodromy _).map (m.monodromy _) h (T.step n) (fun a x => ((m.act a).comm n x).symm)
  killed n _ := T.killed n

lemma lisse : (m.inflate h t).Lisse := by
  intro n
  have := t n
  exact (m.monodromy n).lisse h

lemma via (a : Loop p) : (m.lisse h t).via a = m.act a := by
  ext n x
  have := t n
  exact (m.monodromy n).loop h a x

lemma route (q) : (m.lisse h t).via (h.route p q) = T.id := by
  ext n x
  have := t n
  exact (m.monodromy n).route h q x

end Tower.Motion

namespace Adic

def Sound [Fact ℓ.Prime] (A : Adic ℓ S X) := ∀ p, (A.pt p).Sound

variable [Fact ℓ.Prime]

lemma realize (h : S.PathBase X)
    {V : Type*} [AddCommGroup V] [Module ℚ_[ℓ] V] [Module.Finite ℚ_[ℓ] V]
    (ρ : Loop p →* Module.End ℚ_[ℓ] V)
    (c : ∀ x (f : V →ₗ[ℚ_[ℓ]] ℚ_[ℓ]), Continuous (fun g => f (ρ g x))) :
    ∃ (A : Adic ℓ S X) (a : A.Lisse) (_ : A.Sound)
      (e : (A.pt p).Q ≃ₗ[ℚ_[ℓ]] V), ∀ g x, e (a.rep p g x) = ρ g (e x) := by
  obtain ⟨T,s,m,e,w⟩ := Tower.exists_motion ρ c
  have t := s.finiteLevels
  exact ⟨_,m.lisse h t,fun _ => s,e,fun g x => by rw [Lisse.rep_apply,m.via]; exact w g x⟩

lemma Lisse.replace {B : Adic ℓ S X} (b : B.Lisse) (h : S.PathBase X) (t : (B.pt p).FG) :
    ∃ (A : Adic ℓ S X) (_ : A.Lisse) (_ : A.Sound)
      (f : A.Hom B), ∀ q, Bijective (f.pt q).Q := by
  have := t.Q
  obtain ⟨A,a,s,e,w⟩ := realize h (b.rep p) (b.continuous_rep t)
  obtain ⟨k,f,hf⟩ := a.full_Q b h (s p) t e.toLinearMap (fun g x => (w g x).symm)
  refine ⟨A,a,s,f,fun q => a.bijective_Q b (h.route p q) f ?_⟩
  rw [hf]
  exact (Tower.pow_smul_bijective ℓ _ k).comp e.bijective

end Adic

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
