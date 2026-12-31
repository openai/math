module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.PaintSource
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu.Chern
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Psh.Color
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.PaintDetect
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu.Residue

/-!
# The Kummer palette

Compatible representatives from compatible lifts of one Pic cocycle.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

set_option autoImplicit false

open CategoryTheory NumberTheory.Langlands.AG Space

variable [Concrete] {X Z : Spc} [IsScheme X] {ℓ : ℕ} [Fact ℓ.Prime]

lemma palette_c (inv : InvertibleOn X ℓ) {i : Z ⟶ X} (hi : ClosedImm i)
    (x : Pic X) (hx : ∀ {U : Spc} (j : U ⟶ X),
      Disjoint (Set.range (ptMap i)) (Set.range (ptMap j)) → Pic.pull j x = 0) :
    ∃ a : Palette ℓ i, ∀ n, (Mu X (ℓ^(n+1))).R.π 2 (a.z n) = Mu.c (inv.pow _) x := by
  let j := (X.onSet (Set.range (ptMap i))ᶜ).ι
  have hj : OpenImm j := openImm_onSet hi.pt.isClosed_range.isOpen_compl
  have := hj.mono
  have := hj.scheme
  have h : (Gm X).pullH etale j 1 (Gm.c etale x) = 0 := by
    rw [(Gm.framedEt _).pull_c (Gm.framedEt _) j x,
      hx j (by rw [range_ptMap_onSet]; exact disjoint_compl_right),map_zero]
  refine Exists.elim (Psh.color (etChart hj.etale)
    (fun n => Mu.ses (inv.pow (n+1)))
    (fun n => (Mu.down X (pow_dvd_pow ℓ (Nat.le_succ _))).psh) ?_ ?_ _ h) ?_
  · intro n
    rw [Mu.inclusion_down]
    have e : ℓ^(n+1+1)/ℓ^(n+1) = ℓ^(0+1) := by
      rw [pow_succ ℓ (n+1),Nat.mul_div_cancel_left _ (NeZero.pos _),pow_one]
    rw [e]
  · intro n
    ext U t y
    change (ℓ^(n+1+1)) • y = ℓ^(n+1) • ℓ^(0+1) • y
    rw [pow_succ ℓ (n+1),mul_smul,pow_one]
  · intro z hz
    refine ⟨⟨hi,inv,z,?_,_,j,hj,?_,?_⟩,fun n => (hz n).1⟩
    · exact fun n => Subtype.ext (hz n).2.2
    · rw [range_ptMap_onSet]
      exact fun _ => em _
    · exact fun n => (hz n).2.1

lemma kummerPaint [IntegralBC] [PicDescent] [LynFacts] [CurveAPI] [CurveBeam] : PaintSource := by
  intro X Z _ ℓ _ inv i hi x hx
  obtain ⟨a,e⟩ := palette_c inv hi x hx
  refine ⟨a, fun {K} _ _ v h => ?_⟩
  apply a.detect v
  have := (CurveAPI.lyn (spec K)).proper.finiteType.representable.scheme
  have iv := inv.pull v
  obtain ⟨ζ,hζ⟩ := Mu.primitive_exists ℓ (iv.atField (Lyn.pole _ 0))
  let b := (Mu.Basis.ofRoot ζ hζ).pull (Lyn.π (spec K))
  intro n
  refine ⟨b.toResidue.comp (Mu.down _ (dvd_pow_self ℓ (Nat.succ_ne_zero _))), ?_⟩
  rw [e,Mu.pull_c,Sh.Hom.comp_H, AddMonoidHom.comp_apply]
  intro he
  have t := (b.bijective_to.H 2).injective (he.trans (map_zero _).symm)
  rw [Mu.down_c _ iv] at t
  obtain ⟨y,ey⟩ := (Mu.c_eq_zero iv _).mp t
  exact h y ey.symm

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
