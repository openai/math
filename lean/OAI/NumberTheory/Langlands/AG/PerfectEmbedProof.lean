module

public import OAI.NumberTheory.Langlands.AG.PerfectEmbedAPI.PerfectEmbed
public import OAI.NumberTheory.Langlands.AG.EmbeddingProof
import OAI.NumberTheory.Langlands.AG.PerfectionScheme

/-! High powers on perfect schemes of locally p-finite type. -/

public section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open QC Space

variable {k : Type} [CommRing k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  {X : Space k} [IsPerfect p X] {A : CommAlgCat.{0} k} {ι : Type}

private lemma probe_of_immersed [Finite ι] (j : X ⟶ AffSpace (Spec (baseAlg k)) ι)
    (hj : Immersion (perfection.homLift p j)) :
    HasProbe (toPt X) (IsPerfect p) := by
  refine ⟨ι, inferInstance, fun i ↦ (AffSpace.coord _ i).pull j, ?_⟩
  intro T V b a c hb hv hV _ h
  have := hb.isPerfect p
  choose t ht using h
  let l := AffSpace.lift (c ≫ (ptIso k).hom) t
  have he : b ≫ perfection.homLift p j = a ≫ perfection.homLift p l := by
    apply perfection.hom_ext
    simp only [Category.assoc, perfection.homLift_proj]
    exact AffSpace.hom_ext (by rw [← cancel_mono (ptIso k).inv]; subsingleton) (fun i ↦ ht i)
  have := hv.qcSepScheme
  have hs : Separated (perfection.homLift p l ≫ toPt _) := by
    rw [Subsingleton.elim (_ ≫ _) (toPt V)]
    exact QcSepScheme.sep V
  exact Immersion.of_comp (he ▸ hb.immersion.comp hj) hs.of_comp

omit [PerfectRing k p] in
private lemma psurj {B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
    (f : A ⟶ B) (y : B) (n : ℕ) (h : y ^ p ^ n ∈ f.hom.range) : y ∈ f.hom.range := by
  induction n generalizing y with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ', pow_mul] at h
    obtain ⟨x, hx⟩ := ih (y ^ p) h
    obtain ⟨z, rfl⟩ := (pfrobEquiv A p).surjective x
    refine ⟨z, (pfrobEquiv B p).injective ?_⟩
    exact (map_pow f.hom z p).symm.trans hx

private lemma closed_pgen [PerfectRing A p] (hx : IsAffine X) (g : Spec A ⟶ X)
    (s : Set A) (hs : ∀ x : A, ∃ n : ℕ, x ^ p ^ n ∈ Algebra.adjoin k s)
    (h : ∀ x ∈ s, ∃ t : (unit X).Sec, t.eval (g.app (𝟙 A)) = x) :
    ClosedImm g := by
  obtain ⟨B, ⟨e⟩⟩ := hx
  have := (isPerfect_spec p _).mp ((OpenImm.of_isIso e.hom).isPerfect p)
  obtain ⟨f,hf⟩ := Spec.map_surjective (g ≫ e.inv)
  have hg : g = Spec.map f ≫ e.hom := by rw [hf]; simp
  rw [hg] at h ⊢
  have hi : Algebra.adjoin k s ≤ f.hom.range := by
    apply Algebra.adjoin_le
    intro x hx
    obtain ⟨t, rfl⟩ := h x hx
    exact ⟨_, (t.pull e.hom).naturality f (show (Spec B).map f (𝟙 B) = f ≫ 𝟙 A by simp)⟩
  have hc : ClosedImm (Spec.map f) :=
    (affineWith_spec f).mpr (fun x ↦ by obtain ⟨n,hn⟩ := hs x; exact psurj p f x n (hi hn))
  exact hc.comp (.of_isIso _)

private def xs (x : A) : (unit (Spec A)).Sec where
  eval y := CommAlgCat.Hom.hom y x
  naturality _ e := by cases e; rfl

set_option backward.isDefEq.respectTransparency.types false in
private lemma probe_pgen (e : Spec A ≅ X)
    (s : Set A) [Finite s] (hs : ∀ x : A, ∃ n : ℕ, x ^ p ^ n ∈ Algebra.adjoin k s) :
    HasProbe (toPt X) (IsPerfect p) := by
  let Y := AffSpace (Spec (baseAlg k)) s
  let a (x : s) := (xs x.val).pull e.inv
  let j : X ⟶ Y := AffSpace.lift (toPt X ≫ (ptIso k).hom) a
  have : PerfectRing A p := (isPerfect_spec p _).mp ((OpenImm.of_isIso e.hom).isPerfect p)
  have hy : IsAffine Y := ⟨_,⟨asIso (AffSpace.ofSpec ..)⟩⟩
  apply probe_of_immersed p j
  have hc : ClosedImm (e.hom ≫ perfection.homLift p j) := by
    refine closed_pgen p (hy.perfection p) _ s hs ?_
    intro x h
    refine ⟨(AffSpace.coord _ (⟨x,h⟩ : s)).pull (perfection.proj ..), ?_⟩
    rw [Sec.eval_pull, ← Space.comp_app, Category.assoc, perfection.homLift_proj]
    change (a ⟨x,h⟩).eval (e.hom.app (𝟙 A)) = _
    unfold a
    rw [Sec.eval_pull, ← Space.comp_app, e.hom_inv_id]
    rfl
  simpa using ((OpenImm.of_isIso e.inv).immersion.comp hc.immersion)

omit [IsPerfect p X] in
private lemma lift_immersed [TargetLocal (k := k) ClosedImm] {Y Z : Space k} [IsScheme X] [IsScheme Y] [IsPerfect p Y]
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (e : f ≫ g = h)
    (M : Line Z) (L : Line X) (s : ι → L.sheaf.Sec)
    (hs : ∀ x, x ∈ Tests.locus (toPt X) (IsPerfect p) L (Set.range s))
    (u : ι → M.sheaf.Sec) (i : (QC.pull h).obj M.sheaf ≅ L.sheaf)
    (hu : ∀ a, ((u a).pull h).map i.hom = s a) : Immersion f := by
  subst h
  exact Tests.immersion (p := toPt Y) (D := IsPerfect p) (M := M.pull g)
    (fun _ _ hb _ ↦ hb.isPerfect p) hs (fun a ↦ (u a).pull g) i hu

lemma perfectEmbedProof [AmpleAPI]
    [∀ (k : Type) [CommRing k], ProperProj k]
    [∀ (k : Type) [CommRing k], TargetLocal (k := k) ClosedImm] : PerfectEmbedAPI where
  embed {k} _ p _ _ _ {X} _ {L} ha hpfg := by
    have hp {U : Space k} (j : U ⟶ X) (hj : OpenImm j) (hu : IsAffine U) :
        HasProbe (j ≫ toPt X) (IsPerfect p) := by
      have := hj.isPerfect p
      obtain ⟨A, ⟨e⟩⟩ := hu
      obtain ⟨s, hs, h⟩ := hpfg A _ ((OpenImm.of_isIso e.hom).comp hj)
      have := hs.to_subtype
      exact probe_pgen p e s h
    obtain ⟨n, d, s, hs⟩ := (Tests.eventually_tests ha @hp).exists
    have := ha.isScheme
    let f := ProjSpace.lift (toPt X) (L.pow n) s (Tests.generates hs)
    have := (ProperProj.proper (pt k) (Fin d)).finiteType.locallyFiniteType.representable.scheme
    exact ⟨d, _, lift_immersed p _ _ f (perfection.homLift_proj p f)
      _ _ _ hs (ProjSpace.coord _) (ProjSpace.liftIso ..) (ProjSpace.liftIso_hom_coord _ _ _ _)⟩

end OAI.NumberTheory.Langlands.AG
