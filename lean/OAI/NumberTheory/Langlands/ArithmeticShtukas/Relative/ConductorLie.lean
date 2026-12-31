module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Relative.Conductor
import OAI.NumberTheory.Langlands.AdeleDiscrete
import OAI.NumberTheory.Langlands.PicLie

/-!
# Relative Weil conductor levels are Lie

It suffices for the Picard quotient to admit a neighborhood of the
subgroup in which no powers are trapped. To handle all conjugates at
once, project the bad locus of pairs onto the compact quotient.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Relative
open GlobalLanglandsGroup

lemma core_lie {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (H : Subgroup G) (hc : IsClosed (H.normalCore : Set G))
    {S : Set G} (hs : IsOpen S) (hu : (H : Set G) ⊆ S)
    (hn : ∀ x : G, (∀ n : ℤ, x ^ n ∈ S) → x ∈ H) :
    IsLie (G ⧸ H.normalCore) := by
  let p := QuotientGroup.mk' H.normalCore
  let B := (fun z : G × G => z.2 * z.1 * z.2⁻¹) ⁻¹' Sᶜ
  have hB : IsClosed B := hs.isClosed_compl.preimage
    ((continuous_snd.mul continuous_fst).mul continuous_snd.inv)
  have o : IsOpen ((p ∘ Prod.fst) '' B)ᶜ :=
    (((QuotientGroup.isClosedMap_coe hc.isCompact).comp isClosedMap_fst_of_compactSpace) B hB).isOpen_compl
  refine IsLie.of_zpow (o.mem_nhds ?one) ?_
  case one =>
    rintro ⟨⟨x,y⟩, hz, e⟩
    have hx : x ∈ H.normalCore := (QuotientGroup.eq_one_iff x).mp e
    exact hz (hu (hx y))
  intro z hz
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ z
  refine (QuotientGroup.eq_one_iff x).mpr fun y => hn _ fun n => ?_
  rw [conj_zpow]
  exact of_not_not fun he => hz n ⟨(x^n,y), he, map_zpow p x n⟩

variable {F : Type} [Field F] [NumberField F] {g : Config F} {S : Finset Nat.Primes}
  (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasPicard K]

private lemma lift_open (U : Conductors g S) {T : Set (IdeleClass g.E)} (hT : IsOpen T)
    (hu : ∀ x ∈ ideles U, IdeleClass.mk _ x ∈ T)
    (hn : ∀ c : IdeleClass g.E, (∀ n : ℤ, c ^ n ∈ T) →
      ∃ x ∈ ideles U, IdeleClass.mk _ x = c) :
    IsLie (K ⧸ level K U) := by
  let P := (picard K g.i).comp (ContinuousMonoidHom.inr _ _)
  have ho := (KF K g.i).isOpen.isOpenMap_subtype_val _ (hT.preimage P.continuous)
  refine core_lie _ (level_closed K U) ho ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨x, ?_, rfl⟩
    change P x ∈ T
    change ∃ y ∈ ideles U, IdeleClass.mk _ y = P x at hx
    obtain ⟨y,hy,e⟩ := hx
    exact e ▸ hu y hy
  · intro _ hz
    have h := hz 1
    rw [zpow_one] at h
    obtain ⟨z,-,rfl⟩ := h
    refine (mem_quiet g K _ z).mpr (hn (P z) fun n => ?_)
    rw [← map_zpow]
    obtain ⟨y,hy,e⟩ := hz n
    have : y = z^n := Subtype.ext e
    exact this ▸ hy

lemma level_lie_of_arch (U : Conductors g S)
    {A : Type} [Group A] [TopologicalSpace A] [IsLie A]
    (f : IdeleClass g.E →ₜ* A)
    (hk : ∀ c, f c = 1 ↔ ∃ x ∈ Idele.finiteUnits g.E, IdeleClass.mk _ x = c) :
    IsLie (K ⧸ level K U) := by
  have : CompactSpace (Idele.finiteUnits g.E) :=
    isCompact_iff_compactSpace.mp (Idele.isCompact_finiteUnits _)
  let q := (IdeleClass.mk g.E).toMonoidHom.comp (Idele.finiteUnits g.E).subtype
  have hq : Continuous q := (IdeleClass.mk g.E).continuous.comp continuous_subtype_val
  let V := (U.1.toSubgroup.map q).comap q
  have hv : IsOpen (V : Set (Idele.finiteUnits g.E)) :=
    Subgroup.isOpen_mono (Subgroup.le_comap_map q _) U.1.isOpen
  obtain ⟨N,hN,nss⟩ := IsLie.nss_zpow A
  refine lift_open K U ((isOpen_interior (s := N) |>.preimage f.continuous).inter
    ((hv.isClosed_compl.isCompact.image hq).isClosed.isOpen_compl)) ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    have hkx : f (q x) = 1 := (hk _).mpr ⟨_,x.property,rfl⟩
    refine ⟨show f (q x) ∈ interior N from hkx.symm ▸ mem_interior_iff_mem_nhds.mpr hN, ?_⟩
    rintro ⟨y, hy, e⟩
    exact hy ⟨x,hx,e.symm⟩
  · intro c hc
    obtain ⟨x,hx,rfl⟩ := (hk c).mp (nss _ (fun n => by
      rw [← map_zpow]
      exact interior_subset (hc n).1))
    have hvx : (⟨x,hx⟩ : Idele.finiteUnits g.E) ∈ V :=
      of_not_not fun h => (hc 1).2 ⟨_,h,(zpow_one _).symm⟩
    obtain ⟨y,hy,e⟩ := hvx
    exact ⟨_,⟨y,hy,rfl⟩,e⟩

lemma level_lie (U : Conductors g S) : IsLie (K ⧸ level K U) := by
  have := isLie_archIdele g.E
  have := IsLie.codomain_of_countable_ker _ (PicZero.isOpenMap_jointArch g.E)
    (PicZero.countable_jointArch_ker g.E)
  exact level_lie_of_arch K U (PicZero.joint _) (PicZero.joint_eq_one _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Relative
