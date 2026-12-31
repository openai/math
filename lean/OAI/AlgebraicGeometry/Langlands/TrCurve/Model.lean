module
public import OAI.AlgebraicGeometry.Langlands.TrCurve.EtaleCore
public import OAI.AlgebraicGeometry.Langlands.TrCurve.Permutation
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower.Scalar

/-!
Regular models via permutation systems.
-/

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.TrCurve
open EtaleTheory
open scoped Topology

variable {S : Site} {X : Spc} {p : S.Pt X} {I : Type 1} [Finite I]

section
variable (h : S.PathBase X) (C : Carousel p I) (ℓ : ℕ) [Fact ℓ.Prime] (q : S.Pt X)

def columns : (I → ℤ_[ℓ]) →ₗ[ℤ_[ℓ]] ((Permutation h C ℓ).pt q).lim :=
  Tower.linear (.mk' (fun v =>
    { val := fun n i => (v i • Tower.scalarOne ℓ).val n
      compat := fun n => funext fun i => (v i • Tower.scalarOne ℓ).compat n })
    (fun v w => Tower.lim.ext' fun _ => funext fun i =>
      show ((v i + w i) • Tower.scalarOne ℓ).val _ = _ from
      by rw [add_smul]; rfl))

lemma columns_ok :
    ((Permutation h C ℓ).pt q).Sound ∧ Function.Bijective (columns h C ℓ q) := by
  apply Tower.sound_of (columns h C ℓ q).toAddMonoidHom
  · intro n x
    have (i : I) : ∃ a : ℤ_[ℓ], (a • Tower.scalarOne ℓ).val n = x i := by
      obtain ⟨z,e⟩ := (Tower.scalar_sound ℓ).surj n (x i)
      obtain ⟨a,rfl⟩ := (Tower.scalar_bijective ℓ).2 z
      exact ⟨a,e⟩
    choose a ha using this
    exact ⟨a,funext ha⟩
  · intro n v hv
    have (i : I) : (ℓ : ℤ_[ℓ])^(n+1) ∣ v i :=
      (Tower.scalar_ker ℓ _ n).mp (congrFun hv i)
    choose z hz using this
    exact ⟨z, funext fun i => by rw [hz, Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow]⟩

public lemma permutation_sound :
    ((Permutation h C ℓ).pt q).Sound := (columns_ok h C ℓ q).1

def permBasis : Module.Basis I ℤ_[ℓ] (((Permutation h C ℓ).pt p).lim) :=
  (Pi.basisFun _ _).map (.ofBijective _ (columns_ok h C ℓ p).2)

lemma permBasis_val [DecidableEq I] (i : I) (n) (j) :
    (permBasis h C ℓ i).val n j = if i = j then (Tower.scalarOne ℓ).val n else 0 := by
  simp only [permBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  change ((Pi.single i 1 : I → ℤ_[ℓ]) j • Tower.scalarOne ℓ).val n = _
  by_cases e : i = j
  · simp [e]
  · simp [e,Ne.symm e]
end

public theorem Core.test_permutations {ℓ : ℕ} [Fact ℓ.Prime]
    (D : Core ℓ p) (h : S.PathBase X)
    (ok : ∀ {I : Type 1} [Finite I] (C : Carousel p I)
      (g : Equiv.Perm I) (hg : ∀ γ, Commute (C.act γ) g),
      D.Identity (permutation_lisse h C ℓ) (deck h C ℓ g hg))
    {A : Adic ℓ S X} (l : Liss A) (s : (A.pt p).Sound) (a : A.Hom A) :
    D.Identity l a := by
  classical
  apply D.test h l s a
  intro G _ _ q hq
  let C : Carousel p G :=
    { act := (MulAction.toPermHom G G).comp q
      trivial := by
        filter_upwards [hq] with γ e
        rw [MonoidHom.comp_apply, e, map_one] }
  have commute (g : G) (γ) : Commute (C.act γ) (Equiv.mulRight g) :=
    Equiv.ext fun i => (mul_assoc (q γ) i g).symm
  refine ⟨⟨_,permutation_lisse h C ℓ, permutation_sound h C ℓ p,
    permBasis h C ℓ, ?_, fun g => deck h C ℓ _ (commute g), ?_, fun g => ok _ _ _⟩⟩
  · intro n γ g
    funext i
    rw [permutation_loop,permBasis_val,permBasis_val]
    simp only [Equiv.Perm.inv_def, Equiv.eq_symm_apply]
    rfl
  · intro n g g'
    funext i
    change (permBasis h C ℓ g').val n ((Equiv.mulRight g).symm i) = _
    rw [permBasis_val,permBasis_val]
    simp only [Equiv.eq_symm_apply]
    rfl

end OAI.AlgebraicGeometry.Langlands.TrCurve
