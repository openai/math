module

public import OAI.NumberTheory.Langlands.AG.TestSections

/-!
# Proof of embedding API
-/

public section

open CategoryTheory Filter

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open QC Space Tests

variable {k : Type} [CommRing k] {X Y Z : Space k} {D : Space k → Prop} {L : Line X}
  {ι : Type} {s : ι → L.sheaf.Sec}

lemma Tests.generates {f : X ⟶ Y} (hs : ∀ p, p ∈ locus f D L (Set.range s)) :
    Generates s := by
  refine (Line.generates_iff _).mpr fun p => ?_
  obtain ⟨_, ⟨i, rfl⟩, _, hp⟩ := hs p
  exact ⟨i, hp⟩

private lemma lift_ratio {T V : Space k} {i : X ⟶ Z} {j : T ⟶ X} {a : T ⟶ V} {b : V ⟶ Z}
    (sq : j ≫ i = a ≫ b)
    {M : Line Z} {u t : M.sheaf.Sec} (hu : Set.range (ptMap b) ⊆ u.nonvanishing)
    (e : (QC.pull i).obj M.sheaf ⟶ L.sheaf) :
    ∃ g, (Sec.pullAlgHom a g).map (((u.pull i).map e).pull j).hom =
      ((t.pull i).map e).pull j := by
  obtain ⟨g, hg⟩ := (u.bijective_coeff hu).surjective (t.pull b)
  have h : (Sec.pullAlgHom a g).map (u.pull (j ≫ i)).hom = t.pull (j ≫ i) := by
    rw [sq]
    exact congrArg (Sec.pull a) hg
  refine ⟨g, Sec.ext fun A x => ?_⟩
  refine (e.app_smul (j.app x) ((Sec.pullAlgHom a g).eval x) ((u.pull i).eval _)).symm.trans ?_
  exact congrArg (e.app _) (congrArg (fun z => z.eval x) h)

variable [TargetLocal (k := k) ClosedImm]

lemma Tests.immersion [IsScheme X] [IsScheme Z] {i : X ⟶ Z} {p : Z ⟶ Y}
    (hd : ∀ ⦃V : Space k⦄ (b : V ⟶ Z), OpenImm b → IsAffine V → D V)
    (hs : ∀ p', p' ∈ locus (i ≫ p) D L (Set.range s))
    {M : Line Z} (u : ι → M.sheaf.Sec) (e : (QC.pull i).obj M.sheaf ≅ L.sheaf)
    (he : ∀ a, ((u a).pull i).map e.hom = s a) : Immersion i := by
  refine .of_open_at (relZariski _) fun x => ?_
  obtain ⟨_, ⟨r, rfl⟩, ht, hx⟩ := hs x
  have hr : (s r).nonvanishing = ptMap i ⁻¹' (u r).nonvanishing := by
    rw [← he, Sec.nonvanishing_map_iso, Sec.nonvanishing_pull _ M.isLine.isBundle]
  obtain ⟨A, v, hv, hx, hv'⟩ := IsScheme.exists_chart_subset
    ((u r).isOpen_nonvanishing M.isLine.isBundle) (hr.subset hx)
  let c : Chart Z := ⟨A, v, hv⟩
  have hc : Set.range (ptMap c.ι) = Set.range (point v) := c.range_ptMap
  rw [← hc] at hx hv'
  let sq := pb.isPullback i c.ι
  refine ⟨_, _, c.openImm, hx, ht _ _ (c.ι ≫ p) (c.openImm.pb_fst _) ?_
    (.spec _) (hd _ c.openImm (.spec _)) (sq.flip.w_assoc p) ?_⟩
  · rw [sq.range_ptMap, hr]
    exact Set.preimage_mono hv'
  · rintro _ ⟨l, rfl⟩
    rw [← he, ← he]
    exact lift_ratio sq.w hv' e.hom

lemma embedding_high [AmpleAPI] [ProperProj k] {f : X ⟶ Y}
    (ha : Ample L) (hf : FiniteType f) (hy : IsAffine Y) :
    ∀ᶠ n in atTop, VeryAmple f (L.pow n) := by
  have := ha.isScheme
  have := hy.scheme
  filter_upwards [eventually_tests (f := f) (D := fun _ => True) ha
    (fun _ _ hj hu => hasProbe_locallyFiniteType ((hj.locally _).comp hf.locallyFiniteType)
      hu hy _)] with n ⟨d, s, hs⟩
  have hp := ProperProj.proper Y (Fin d)
  have := hp.finiteType.locallyFiniteType.representable.scheme
  refine ⟨d, s, Tests.generates hs, ?_, QuasiCompact.of_comp hf.quasiCompact
    hp.separated.quasiSeparated⟩
  exact Tests.immersion (p := ProjSpace.π _ _) (D := fun _ => True)
    (fun _ _ _ _ => trivial) hs (ProjSpace.coord _) (ProjSpace.liftIso ..)
    (ProjSpace.liftIso_hom_coord _ _ _ _)

end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.AG

theorem proveEmbeddingAPI [AmpleAPI]
    [∀ k : Type, ∀ [CommRing k], ProperProj k]
    [∀ k : Type, ∀ [CommRing k], TargetLocal (k := k) ClosedImm] :
    EmbeddingAPI where
  eventually_veryAmple := embedding_high
  veryAmple_relAmple := veryAmple_rel
  veryAmple_finiteType := veryAmple_ft
  veryAmple_of_iso := veryAmple_iso
  embeds_veryAmple := veryAmple_embeds
  embeds_closedImm := embeds_closed
  embeds_span h := embeds_of_span h
  veryAmple_of_immersion hi hq := veryAmple_embeds (immersion_embeds hi hq)
  projMap_of_closedImm := projMap_closed

end OAI.NumberTheory.Langlands.AG
