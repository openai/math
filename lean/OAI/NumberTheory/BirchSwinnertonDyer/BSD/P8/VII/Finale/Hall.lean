module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale.Rich
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale.Saturate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage.Growth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Residual

/-!
# Growth, irreducibility and a transvection
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale

open Common BSDSpec BSDSpec.Abelian BSDSpec.Conductor BSDSpec.P8.VII
open _root_.CategoryTheory CategoryTheory Filter _root_.Function Function Set

open Law BSDSpec.P8.Law ResidualImage

variable (J : AV ℚ)

@[expose] def Rigid : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (u : J.HomOver J.toGS F), ∃ n : ℤ, u = n • 𝟙 _

private lemma spans (r : Rigid J) (U : Subgroup (GalAbs ℚ)) [U.Normal]
    (ho : IsOpen (U : Set (GalAbs ℚ))) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ v : Space J p, v ≠ 0 →
      Submodule.span (ZMod p.val) (range fun g : U.map (J.ρₙ p.val) => g.val v) = ⊤ := by
  obtain ⟨F, _, _, _, hr⟩ := realize U ho
  let i := GalAbs.lift ℚ F
  let B := J.bc (algebraMap ℚ F)
  filter_upwards [B.residual_faltings] with p hf v hv
  obtain ⟨X⟩ := transport i (A := J) (B := B) (CategoryTheory.Iso.refl _) p
  let Γ := U.map (J.ρₙ p.val)
  let S := Submodule.span (ZMod p.val) (range fun g : Γ => g.val v)
  let T := S.map X.iso.toLinearMap
  have tv : X.iso v ∈ T := ⟨v,Submodule.subset_span ⟨1,rfl⟩,rfl⟩
  have stab (σ : GalAbs F) (y) (hy : y ∈ T) : B.ρₙ p.val σ y ∈ T := by
    let g := J.ρₙ p.val (GalAbs.restrict i σ)
    have hg : g ∈ Γ := ⟨_,hr.le ⟨σ,rfl⟩,rfl⟩
    have inc : S ≤ S.comap g.toLinearMap :=
      Submodule.span_le.mpr (by
        rintro _ ⟨a,rfl⟩
        exact Submodule.subset_span ⟨⟨g,hg⟩ * a,rfl⟩)
    obtain ⟨x,hx,rfl⟩ := hy
    exact ⟨g x,inc hx,X.equivariance σ x⟩
  obtain ⟨u,mem,id⟩ := hf.1 T stab
  obtain ⟨n,eq⟩ := r F u
  have scalar (x : B.Short p.val) :
      GS.NatHom.short u p.val x = (n : ZMod p.val) • x := by
    subst u
    rw [Int.cast_smul_eq_zsmul]
    rfl
  have hn : (n : ZMod p.val) = 1 :=
    smul_left_injective _ ((map_ne_zero_iff X.iso X.iso.injective).mpr hv)
      (by dsimp only; rw [one_smul,← scalar]; exact id _ tv)
  refine top_unique fun v _ => ?_
  have ht := mem (X.iso v)
  rw [scalar,hn,one_smul] at ht
  obtain ⟨x,hx,eq⟩ := ht
  exact X.iso.injective eq ▸ hx

theorem hall (r : Rigid J) {P : Biext J.toGS J.toGS}
    (du : P.IsDuality) (s : P.IsAdjoint P.flip (𝟙 _) (𝟙 _))
    (one : ∀ᶠ p in cofinite, ∃ v, v ≠ 0 ∧ Ray (splitImage J p) v) :
    ∀ᶠ p in cofinite, Nonempty (Big J p) := by
  obtain ⟨U,-,ho,hn,growing⟩ := growth J ⊤ (by simp)
  obtain ⟨B,C,b,ev⟩ := growing 1
  filter_upwards [ev, eventually_large (3*C^2), spans J r U ho, one] with p w gt span start
  have t := tight_pairing p du s
  obtain ⟨v,hv,h⟩ := start
  refine big_of_ray _ t (saturate t _ v ?_ (span v hv) b w gt)
  rintro ⟨-,σ,-,rfl⟩
  refine h.transport (J.ρₙ p.val σ) ?_
  intro L l
  obtain ⟨f,hf,rfl⟩ := (mem_splitImage J p L).mp l
  exact ⟨_, (mem_splitImage ..).mpr ⟨_,(split_conj p σ f).mpr hf,rfl⟩,fun x => by simp⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale
