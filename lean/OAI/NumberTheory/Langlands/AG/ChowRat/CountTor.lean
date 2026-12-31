module

public import OAI.NumberTheory.Langlands.AG.ChowRat.Cross
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.PushAffine

/-!
# Counting diagonal Tors

Convenience wrapper theorem to aid verification of statement semantics,
especially for `charge:pullback` (Paper 4), derived pullback **class**.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

namespace ChowRat
open Space

variable {k : Type} [Field k]

/-- A weak-complex resolution for the diagonal structure sheaf;
includes cartesian maps up to homotopy
and augmentation compatible up to homotopy, resolving on affine opens. -/
def IsDiagonalResolution {X : Space k} (P : WPerf (X ×ₛ X)) : Prop :=
  P.Supp (doubleSet X) ∧
    P.Resolves ((QC.push (doublePoint X)).obj (QC.unit X))

/-- On every generator, `diagTor` computes alternating diagonal Tor.
Sheaves on `Z × Y` with support in `Z ×[X] Y`;
use dévissage convention, not requiring scheme-theoretic support proof.
With respect to any weak resolution as above (existence included). -/
def CountTor (k : Type) [Field k] : Prop :=
  ∀ {X Z Y W : Space k} [QP X] [QP Z] [QP Y],
    Smooth (toPt X) →
    ∀ {i : Z ⟶ X} {f : Y ⟶ X} {a : W ⟶ Z} {b : W ⟶ Y} (q : IsPullback a b i f),
    let s := Set.range (ptMap (prod.lift a b))
    let j := G.push (prod.lift a b) Set.univ s
    (∃ P : WPerf (X ×ₛ X), IsDiagonalResolution P) ∧
    QC.HasPush (doublePoint X) ∧
    Function.Bijective j ∧
    ∀ (D : WK (doubleSet X)), diagonalClass D →
    ∃ L : G.all Z →ₗ[ℚ] G s,
      (∀ ξ, j (diagTor q D ξ) = L ξ) ∧
      ∀ (P : WPerf (X ×ₛ X)) (_ : IsDiagonalResolution P) (F : QC Z), F.IsFinite →
        let Q := P.pull (prod.map i f)
        let M := (QC.pull (prod.fst : Z ×ₛ Y ⟶ Z)).obj F
        let Tor (T : ℤ → QC (Z ×ₛ Y)) := ∀ n, Nonempty (Q.TorSystem M n (T n))
        (∃ T, Tor T) ∧
        ∀ T, Tor T →
          (∀ n, (T n).CohOn s) ∧ Set.Finite {n | ¬Limits.IsZero (T n)} ∧
          L (G.cl _ F) = ∑ᶠ n, (-1 : ℚ)^n • G.cl s (T n)

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChowModelAPI k] [ChowCharge k]
variable [GBasic k] [GPushAPI k] [CapAPI k] [CapResolveAPI k]

lemma CountTor.holds (A : AnchorRR k) (C : Cross k) : CountTor k := by
  intro X Z Y W _ _ _ hs i f a b q
  obtain ⟨_, hs', hΔ, hD⟩ := C.diag hs
  obtain ⟨_, _, hj, hflat, e⟩ := C.calcTor q
  rw [e]
  have hO : (QC.unit X).CohOn Set.univ :=
    QC.IsFinite.cohOn (fun A _ => inferInstanceAs (Module.Finite A A))
  have hr : Set.MapsTo (ptMap (doublePoint X)) Set.univ (doubleSet X) :=
    fun x _ => ⟨_, rfl⟩
  have hΔO := hO.push hΔ.finiteMap.proper hr
  have R := CapResolveAPI.resolves hΔO ((A.smooth hs' (doubleSet X)).2 _ hΔO.finite)
  refine ⟨R, hΔ.affine.hasPush, G.closed_devissage hj ((Set.image_univ).trans e), ?_⟩
  intro D h
  refine ⟨(WK.cap Set.inter_subset_left (WK.pull (prod.map i f) Set.Subset.rfl D)).comp
    (G.pull prod.fst Set.univ Set.univ), fun ξ => A.dev_eq hj e _, ?_⟩
  rintro P ⟨hp, ha⟩ F hf Q M Tor
  refine ⟨WK.tor Q M, ?_⟩
  have eq : D = WK.of P hp := by
    apply hD.unique h
    rw [diagonalClass, CapResolveAPI.resolves_gclass hp hΔO ha, coherentUnit,
      G.push_affine hΔ.finiteMap.proper hΔ.affine hr hO]
  have hp' := hp.pull (prod.map i f) Set.Subset.rfl
  have hm : M.CohOn Set.univ := hf.cohOn.pull _ (Set.subset_univ _)
  intro T ht
  obtain ⟨hc, ht'⟩ := WK.tor_coh hp' hm ht
  refine ⟨fun n => (hc n).mono Set.inter_subset_left, ht', ?_⟩
  rw [eq, WK.pull_of, LinearMap.comp_apply, GBasic.pull_cl hflat (Set.subset_univ _) hf.cohOn]
  exact WK.cap_spec _ hp' hm _ ht

end ChowRat
end OAI.NumberTheory.Langlands.AG
