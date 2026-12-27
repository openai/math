module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Scheme
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PrefixSum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Resolve
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Removal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Removals.RemovalsContract
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TintAbsolute

/-!
# The fast properties at fixed root

Assemble:
* shrinking cubes resolved by ribbon prisms;
* absolute split MV squares;
* removal system for insertions.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat BSD.P3.Stars

namespace BSD.P6.Epoch

/- Absolute insertion exactness via fast removals. -/
section

variable {I : Type} [LinearOrder I] {J : Finset I}
    {C : Type*} [Category* C] [Preadditive C] [FDel C]
    {X : Subsets J ⥤ Fast C} (R : Removals (X ⋙ Fast.forget C))
    (h : ∀ ⦃i s t⦄ (d : AddsFr i s t), Del 0 (R.r d))

private def fastRem : Removals X where
  r d := ⟨_, h d⟩
  retract d := Fast.hom_ext (R.retract d)
  naturality d d' l := Fast.hom_ext (R.naturality d d' l)

include h in
private lemma insert_exact [HasFastSums C] (n : ℤ) (hn : n < J.card) :
    AbsoluteExactAt ((cubeFr J).cochain X) n := by
  let T : Empty → Fast C := Empty.elim
  have p : (cubeFr J).Contractible n (Tint.top T X) :=
    (fastRem R h).contractible hn (fun _ _ _ _ _ _ _ => trivial)
  exact (cubeFr J).absolute_of_contractible X p le_rfl

private lemma of_removals [HasFastSums C]
    {G : Type} [Group G] {P : Aster I G → Prop} {F : Subtype P ⥤ C}
    (t : Timed F) (x : I) {ℓ : ℝ} {bw : I → ℝ}
    (p : ∀ {J} (E : Insertion P J), E.Large ℓ bw →
      ∃ R : Removals (E.diagram F),
        ∀ ⦃i s t⦄ (d : AddsFr i s t), Del 0 (R.r d)) :
    AbsInsert (t.fixed x) ℓ bw := by
  intro J E h n hn
  obtain ⟨R,hR⟩ := p (E.relax (fixed_le _ _)) h
  exact insert_exact (X := E.diagram (t.fixed x)) R hR n hn

end

variable {s J : Finset ℝ} {I : Type} {b : Bgt I} {k : I → Docking}
    (e : Epoch) (hs : e.Zone s) (hk : b.Orb k) (q : ℝ → ℝ)
    (x : ℝ)

/-- Identify a fixed-root shrinking cube with a pruned family. -/
private lemma prune_eq (E : Shrinking (Fixed (short s) x) J) :
    E.diagram ((e.timed hs hk q).fixed x) =
      (hk.prune e (q E.base.root) (E.relax (fixed_le _ _))).cube hs := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
  intro r t f
  let D := E.relax (fixed_le _ _)
  exact heq_of_eq (Fast.hom_ext (e.scheme_same hs hk q (D.stars.map f) rfl))

private lemma fixed_arrow {A B : Aster ℝ Unit}
    (le : A ≤ B) (hA : Fixed (short s) x A) (hB : Fixed (short s) x B) :
    arrow ((e.timed hs hk q).fixed x) le hA hB =
      (hk.good e (q A.root) ⟨A,hA.1⟩).frost (hk.good e (q B.root) ⟨B,hB.1⟩) hs
        (fun _ => le) (fun _ => hA.2.trans hB.2.symm)
        (fun _ => (congrArg q (hA.2.trans hB.2.symm)).le) :=
  Fast.hom_ext (e.scheme_same hs hk q (homOfLE le : (⟨A,hA.1⟩ : Short s) ⟶ ⟨B,hB.1⟩)
    (hA.2.trans hB.2.symm))

private theorem fixed_subdivision : Subdivision ((e.timed hs hk q).fixed x) where
  empty A h := (hk.good e (q A.val.root) ⟨_,A.property.1⟩).fast_dead hs (fun _ => h)
  pullback c h := by
    let a : Petal s := ⟨c,h.parent.1,h.left.1,h.right.1,h.meet.1⟩
    rw [fixed_arrow,fixed_arrow,fixed_arrow,fixed_arrow]
    obtain ⟨sq⟩ := (hk.calix e (q c.parent.root) a).split hs
    exact sq.isPullback

private theorem fixed_shrink : AbsShrink ((e.timed hs hk q).fixed x) := by
  intro J E n hn
  rw [prune_eq]
  exact Prune.exact _ _ n hn

private theorem fixed_insert :
    AbsInsert ((e.timed hs hk q).fixed x) horizon (fun _ => e.R.b) := by
  apply of_removals
  intro J E h
  exact ⟨e.removals hs hk q (sweet_of_large h),
    fun _ _ _ d => e.removals_del hs hk q (sweet_of_large h) d⟩

public theorem fast12_impl :
    Fast12 (e.scheme hs hk q) horizon (fun _ => e.R.b) where
  timed := e.timed hs hk q
  fixed x := {
    toSubdivision := fixed_subdivision e hs hk q x
    shrink := fixed_shrink e hs hk q x
    insert := fixed_insert e hs hk q x
  }

end BSD.P6.Epoch

end OAI.NumberTheory.BirchSwinnertonDyer
