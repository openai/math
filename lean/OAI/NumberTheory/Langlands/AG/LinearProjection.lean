module

public import OAI.NumberTheory.Langlands.AG.EmbeddingAPI
public import OAI.NumberTheory.Langlands.AG.QC.AmpleLocus
public import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-!
# Linear projection
-/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space QC

variable {k : Type} [CommRing k] {X Y : Space k}
variable {M : QC X}

lemma QC.Generates.of_span {ι κ : Type*} {s : ι → M.Sec} {t : κ → M.Sec}
    (h : Generates s) (hst : ∀ i, s i ∈ Submodule.span k (Set.range t)) :
    Generates t := by
  intro A x
  apply top_unique
  apply (h x).ge.trans
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have hle : Submodule.span k (Set.range t) ≤
      (Submodule.span A (Set.range fun i ↦ (t i).eval x)).comap (Sec.evalL M x) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨j, rfl⟩
  exact hle (hst i)

variable {ι κ : Type}

namespace ProjSpace

/-- Extend a basepoint-free system on the source to locally a projective map on
the target if the sections lift. -/
lemma lift_factor {Z : Space k} (f : Z ⟶ Y) (i : X ⟶ Z)
    {M : Line Z} {u : ι → M.sheaf.Sec}
    (h : Generates (fun j ↦ (u j).pull i)) :
    ∃ (V : Space k) (a : X ⟶ V) (b : V ⟶ Z) (p : V ⟶ ProjSpace Y ι),
      OpenImm b ∧ a ≫ b = i ∧ p ≫ π _ _ = b ≫ f ∧
      a ≫ p = lift (i ≫ f) (M.pull i) (fun j ↦ (u j).pull i) h := by
  let U := ⋃ j, (u j).nonvanishing
  let b := (Z.onSet U).ι
  have hb : OpenImm b := openImm_onSet (isOpen_iUnion
    (fun j ↦ (u j).isOpen_nonvanishing M.isLine.isBundle))
  have hr : Set.range (ptMap b) = U := range_ptMap_onSet _
  obtain ⟨a, rfl⟩ := hb.exists_lift i (by
    rw [hr]
    rintro _ ⟨x, rfl⟩
    obtain ⟨j, hj⟩ := Generates.exists_nonvanishing (L := M.pull i) h x
    exact Set.mem_iUnion.mpr ⟨j, ((u j).nonvanishing_pull M.isLine.isBundle i).subset hj⟩)
  have hg : Generates (fun j ↦ (u j).pull b) := by
    apply (Line.generates_iff (L := M.pull b) _).mpr
    intro x
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hr.subset (Set.mem_range_self x))
    exact ⟨j, ((u j).nonvanishing_pull M.isLine.isBundle b).symm.subset hj⟩
  exact ⟨_, a, b, lift (b ≫ f) (M.pull b) (fun j ↦ (u j).pull b) hg, hb, rfl, rfl, rfl⟩

lemma linear_projection {L : Line X} {s : ι → L.sheaf.Sec} {t : κ → L.sheaf.Sec}
    (f : X ⟶ Y) (hs : Generates s) (hst : ∀ i, s i ∈ Submodule.span k (Set.range t)) :
    ∃ (V : Space k) (a : X ⟶ V) (b : V ⟶ ProjSpace Y κ) (p : V ⟶ ProjSpace Y ι),
      OpenImm b ∧ a ≫ b = lift f L t (hs.of_span hst) ∧
      p ≫ π _ _ = b ≫ π _ _ ∧ a ≫ p = lift f L s hs := by
  let ht := hs.of_span hst
  let i := lift f L t ht
  let M := O1 Y κ
  let e := liftIso f L t ht
  let l := (Sec.mapL e.hom).comp (Sec.pullL i M.sheaf)
  have hle : Submodule.span k (Set.range t) ≤ LinearMap.range l := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨coord _ j, liftIso_hom_coord f L t ht j⟩
  have hu (j) : ∃ u : M.sheaf.Sec, (u.pull i).map e.hom = s j :=
    hle (hst j)
  choose u hu using hu
  have hg : Generates (fun j ↦ (u j).pull i) := by
    apply (hs.map (.of_isIso e.inv)).mono
    rintro _ ⟨j, rfl⟩
    refine ⟨j, ?_⟩
    change _ = (s j).map e.inv
    rw [← hu, ← Sec.map_comp, e.hom_inv_id, Sec.map_id]
  obtain ⟨V, a, b, p, hb, hab, hp, hap⟩ := lift_factor (π Y κ) i hg
  exact ⟨V, a, b, p, hb, hab, hp, hap.trans (lift_iso f (M.pull i) (fun j ↦ (u j).pull i)
    hg L s hs e hu)⟩

end ProjSpace

lemma embeds_iso {L L' : Line X} {s : ι → L.sheaf.Sec} {f : X ⟶ Y}
    (h : Embeds f L s) (e : L.sheaf ≅ L'.sheaf) :
    Embeds f L' (fun i ↦ (s i).map e.hom) := by
  have hg := h.generates.map (.of_isIso e.hom)
  have he := ProjSpace.lift_iso f _ _ h.generates L' _ hg e (fun _ ↦ rfl)
  exact ⟨hg, he ▸ h.immersion, he ▸ h.quasiCompact⟩

lemma veryAmple_iso {L L' : Line X} {f : X ⟶ Y}
    (h : VeryAmple f L) (e : L.sheaf ≅ L'.sheaf) : VeryAmple f L' :=
  let ⟨_, _, hs⟩ := h
  ⟨_, _, embeds_iso hs e⟩

lemma immersion_embeds {i : X ⟶ ProjSpace Y ι} (hi : Immersion i) (hq : QuasiCompact i) :
    Embeds (i ≫ ProjSpace.π _ _) ((ProjSpace.O1 _ _).pull i)
      (fun j ↦ (ProjSpace.coord _ j).pull i) := by
  refine ⟨fun _ x ↦ ProjSpace.span_coord (i.app x), ?_, ?_⟩
  · rwa [ProjSpace.lift_pull]
  · rwa [ProjSpace.lift_pull]

end OAI.NumberTheory.Langlands.AG
