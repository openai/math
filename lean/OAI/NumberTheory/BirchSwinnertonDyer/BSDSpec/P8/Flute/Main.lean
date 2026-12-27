module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute.Theorem
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Lens
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Sung
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute.Exchange
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute.Melody
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute.Scale
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.ComparatorArtin
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.ModelsMain
import OAI.NumberTheory.BirchSwinnertonDyer.IndepLight


set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute

open Abelian Trace BSD BSD.Common BSD.P8.Flute

variable {N : ℕ} [NeZero N] {a : ℕ → ℂ} {η : DirichletCharacter ℂ N}

private lemma mellin (s : Stage a η) (σ : Emb a)
    (A : AV ℚ) (e : A.spec.Coeff) (he : IsIdempotentElem e)
    (h : Note (coeff σ) (neb s.mem σ) N A.spec e) :
    Mellin (coeff σ) (multiplicity A.spec e (unit ℚ).ρ) := by
  have := s.finite
  obtain ⟨ω,hω⟩ := exists_extend σ
  have eig : Eigen (coeff σ) (η.ringHomComp ω.toRingHom) := by
    have ha : ω ∘ a = coeff σ := funext fun n => hω (toE a n)
    exact ha ▸ s.conjugate ω
  obtain ⟨D,c,hD,hc,h0,hg⟩ := melody artin A e he h
  refine sung eig hD hc h0 fun p hp hn v hv => ?_
  have hd : η.ringHomComp ω.toRingHom p = neb s.mem σ p :=
    hω (toEta s.mem (p : ZMod N))
  rw [hd]; exact hg p hp hn v hv

omit [NeZero N] in
private lemma strong {b : ℕ → ℂ} (A : AV ℚ) (e : A.spec.Coeff)
    (h : ∀ (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ],
      Lens N a b ℓ (A.projRep ℓ (coeffEquiv _ e))) :
    StrongNote a b N A e := by
  intro ℓ _
  unfold model
  refine ⟨(Rho.dim_dual _).trans (h ℓ).dim, ?_⟩
  intro v
  obtain ⟨v,rfl⟩ := FPlace.equivPrime.surjective v
  intro hv
  have h' : ¬ v.p.val ∣ ℓ.val * N := (show v.p.val = q v.toPrime from v.q_eq) ▸ hv
  obtain ⟨hi,hp⟩ := (h ℓ).good v
    (fun d => h' (dvd_mul_of_dvd_right d _))
    (by rintro rfl; exact h' (dvd_mul_right ..))
  exact good_dual v hi hp

private lemma book (s : Stage a η) : Songbook a η := by
  have := s.finite
  obtain ⟨A,ρ,e,hd,g,h⟩ := s.model
  obtain ⟨ρ',e',g',he'⟩ := exchange A g
  have u (σ : Emb a) : StrongNote (coeff σ) (neb s.mem σ) N A (e' σ) := by
    apply strong
    intro ℓ _
    rw [he']
    exact h σ ℓ
  refine ⟨s.finite,s.mem,exists_extend,s.conjugate,?_,?_⟩
  · exact ⟨A.spec,ρ',e', A.spec_isAV, A.spec_dim.trans hd, g',
      fun σ => (u σ).attached (g'.idem σ)⟩
  · intro B _ f hb σ
    have hf := hb.gallery.idem σ
    have n := (u σ).note (g'.idem σ) hb.av.av (f σ) hf (hb.attaches σ)
    exact ⟨n,mellin s σ hb.av.av (f σ) hf n⟩

public theorem theorem_flute : Theorem where
  forms _ _ h := book (stage h)
  general := by intro _ _ _ _ _ _ _ _ _; exact scale models

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute
