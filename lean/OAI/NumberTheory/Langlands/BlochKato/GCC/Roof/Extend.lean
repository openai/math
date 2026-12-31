module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Roof
public import OAI.NumberTheory.Langlands.CompactBasic
import OAI.NumberTheory.Langlands.QuotientSeparation
import OAI.NumberTheory.Langlands.LieCompact
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Extension to a tab via small Lie quotient

If π:G → Γ is a roof and x a homomorphism from the kernel H to an
NSS group, choose a Lie quotient of G sufficiently fine that x
descends as a homomorphism on the image of H. But this image contains
the identity component and is therefore open. Pulling back, we have
extended x over some open tab.

If H itself has NSS we thus have an equivariant retraction from
a normal open tab to H.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Roof

open Topology

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [T2Space Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ]
    (G : Roof Γ)

private lemma thin_tab (q : LieQuotient G) :
    ∃ U : Subgroup Γ, U.Normal ∧ IsOpen (U : Set Γ) ∧
      ∀ g : G.tab U, ∃ h : G.ker, q.proj h = q.proj g := by
  let C := connectedComponent (1 : q.G)
  have cq := q.proj.continuous
  have oq : IsOpenMap q.proj := q.proj.toMonoidHom.isOpenMap_of_sigmaCompact
    q.proj_surjective cq
  have key (y : q.G) (hy : y ∈ C) : ∃ h : G.ker, q.proj h = y := by
    have hc : IsClosed (G.π '' {g : G | q.proj g = y}) :=
      G.continuous.isClosedMap _ (isClosed_eq cq continuous_const)
    suffices 1 ∈ G.π '' {g : G | q.proj g = y} by
      obtain ⟨g, g1, g2⟩ := this
      exact ⟨⟨g, g2⟩, g1⟩
    by_contra h
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      hc.isOpen_compl h
    let S := (G.tab N : Set G)
    have so : IsOpen S := G.isOpen_tab N.isOpen
    have sc : IsClosed S := Subgroup.isClosed_of_isOpen _ so
    have cl : IsClopen (q.proj '' S) := ⟨cq.isClosedMap _ sc, oq _ so⟩
    have sub : C ⊆ q.proj '' S := cl.connectedComponent_subset
      ⟨1, (G.tab N).one_mem, map_one _⟩
    obtain ⟨g, hg, e⟩ := sub hy
    exact hN (show G.π g ∈ N from hg) ⟨g, e, rfl⟩
  let := IsMatrixLie.locallyPathConnectedSpace q.G
  have co : IsOpen C := isOpen_connectedComponent
  have op := G.π.isOpenMap_of_sigmaCompact G.surjective G.continuous
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (op _ (co.preimage cq)) ⟨1, by simp [C, mem_connectedComponent], map_one _⟩
  refine ⟨U, inferInstance, U.isOpen, fun g => ?_⟩
  obtain ⟨x, xc, xe⟩ := hU (G.mem_tab.mp g.property)
  obtain ⟨h, e⟩ := key (q.proj x) xc
  refine ⟨⟨(h:G) * x⁻¹ * g, ?_⟩, ?_⟩
  · have : G.π h = 1 := h.property
    simp [this, xe]
  · simp [e]

section
variable {A : Type*} [Group A] [TopologicalSpace A] [IsLie A]

private lemma expandAux (x : G.ker →* A) (hx : Continuous x) :
    ∃ (q : LieQuotient G) (U : Subgroup Γ), U.Normal ∧ IsOpen (U : Set Γ) ∧
      ∃ f : G.tab U →* A, Continuous f ∧
        (∀ g : G.tab U, ∃ h : G.ker, q.proj h = q.proj g) ∧
        ∀ (g : G.tab U) (h : G.ker), q.proj h = q.proj g → x h = f g := by
  obtain ⟨V, hV, test⟩ := IsLie.nss_zpow A
  have h1 := hx.continuousAt (x := 1)
  rw [ContinuousAt, map_one, nhds_subtype_eq_comap] at h1
  obtain ⟨W, hW, h⟩ := h1 hV
  obtain ⟨q, hq⟩ := LieQuotient.exists_kernel_subset (show W ∈ 𝓝 (1 : G) from hW)
  have eq_one (y : G.ker) (hy : q.proj y = 1) : x y = 1 := by
    apply test
    intro n
    rw [← map_zpow]
    apply h
    apply hq
    exact (q.proj_eq_one _).mp (by simp [hy])
  have eq (y z : G.ker) (hy : q.proj y = q.proj z) : x y = x z := by
    simpa [div_eq_one] using eq_one (y/z) (by simp [hy])
  obtain ⟨U, hn, ho, lift⟩ := thin_tab G q
  choose s hs using (fun g => lift g)
  have win (g : G.tab U) (y : G.ker) (hy : q.proj y = q.proj g) :
      x y = x (s g) := eq _ _ (hy.trans (hs g).symm)
  let f : G.tab U →* A := {
    toFun := fun g => x (s g)
    map_one' := by rw [← win _ 1 rfl, map_one]
    map_mul' := fun g k => by rw [← map_mul]; exact (win _ _ (by simp [hs])).symm
  }
  refine ⟨q, U, hn, ho, f, ?_, lift, win⟩
  apply continuous_iff_isClosed.mpr
  intro C hC
  let D := (q.proj ∘ G.ker.subtype) '' (x ⁻¹' C)
  have hc : IsClosed D :=
    (q.proj.continuous.comp continuous_subtype_val).isClosedMap _ (hC.preimage hx)
  have he : f ⁻¹' C = (q.proj ∘ (G.tab U).subtype) ⁻¹' D := by
    ext g
    constructor
    · exact fun hg => ⟨s g, hg, hs g⟩
    · rintro ⟨y, h, e⟩
      change x (s g) ∈ C
      rw [← win g y e]
      exact h
  rw [he]
  exact hc.preimage (q.proj.continuous.comp continuous_subtype_val)

lemma expand (x : G.ker →* A) (hx : Continuous x) :
    ∃ U : Subgroup Γ, IsOpen (U : Set Γ) ∧
      ∃ f : G.tab U →* A, Continuous f ∧ f.range ≤ x.range ∧
        ∀ (h : G.ker) (g : G.tab U), (g : G) = h → f g = x h := by
  obtain ⟨q, U, _, ho, f, hf, lift, win⟩ := expandAux G x hx
  refine ⟨U, ho, f, hf, ?_, fun h g e => (win g h (by rw [e])).symm⟩
  rintro _ ⟨g, rfl⟩
  obtain ⟨h, e⟩ := lift g
  exact ⟨h, win g h e⟩

end

/-- Equivariant retraction from a normal open tab onto the kernel. -/
structure TabRetraction where
  U : Subgroup Γ
  normal : U.Normal
  isOpen : IsOpen (U : Set Γ)
  f : G.tab U →* G.ker
  cont : Continuous f
  ret (h : G.ker) (g : G.tab U) : (g : G) = h → f g = h
  eqvt (t : G) (g k : G.tab U) : t*g = k*t → t * (f g : G) = (f k : G) * t

theorem retraction [IsLie G.ker] : Nonempty G.TabRetraction := by
  obtain ⟨q, U, n, o, f, hf, lift, win⟩ := expandAux G (MonoidHom.id _) continuous_id
  refine ⟨U, n, o, f, hf, fun h g e => (win g h (by rw [e])).symm, ?_⟩
  intro t g k e
  obtain ⟨h, j⟩ := lift g
  let y : G.ker := ⟨t*h*t⁻¹, by have : G.π h = 1 := h.property; simp [this]⟩
  have j' : q.proj y = q.proj k := by
    simp only [y, map_mul, j]
    rw [← map_mul, ← map_mul, e, mul_inv_cancel_right]
  rw [← win g h j, ← win k y j']
  exact (inv_mul_cancel_right _ _).symm

end OAI.NumberTheory.Langlands.BlochKato.GCC.Roof
