module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.ProlongDefs
import OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation.Square
import OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation.Component
import OAI.NumberTheory.Langlands.PeterWeylDual
import OAI.NumberTheory.Langlands.URep.URepBasic
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.FRep.Continuous

/-!
# Row tests on open subgroups
-/

public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation

open Langlands

open Langlands.WeilDegree _root_.NumberField

open Function _root_.Topology
variable {W : Type} [Group W] [TopologicalSpace W] [GalCompact W]
    {G : Type} [Group G] [TopologicalSpace G]
    (r : W →ₜ* G)
    {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
    {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ} {A : Label p W}

lemma row_test [PeriodRings] (full : Full A)
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
    (q : KF W e →ₜ* H) (hs : Surjective q) (hq : ∀ z : KF W e, r z = 1 → q z = 1)
    (x y : KF W e)
    (h : ∀ X : FRep (QpBar p) (AbsGal F), X.Geometric → X.Simple →
      Factors r (A.row e X) → (A.row e X).char x = (A.row e X).char y) :
    IsConj (q x) (q y) := by
  apply isConj_of_char_eq
  intro U
  obtain ⟨X,hX,hS,hI⟩ := full.exists_iso e (U.rep.comp q.toMonoidHom)
    (U.urep.isContinuous_rep.comp _ q.continuous) (U.simple.comp_of_surjective hs)
  have hf : Factors r (A.row e X) := by
    obtain ⟨E⟩ := hI
    intro z hz
    have hg : (U.rep.comp q.toMonoidHom).ρ z = 1 := by
      change U.rep.ρ (q z) = _
      rw [hq z hz, map_one]
    rw [← E.conj_apply_self] at hg
    exact (map_eq_one_iff _ (E.toLinearEquiv.conjAlgEquiv ℂ).injective).mp hg
  have hc := h X hX hS hf
  rw [hI.char] at hc
  change U.urep.char (q x) = U.urep.char (q y)
  rw [← U.urep.char_rep]
  exact hc

variable {r}

lemma Plays.eval {u : FinPlace F} {L : Source u →ₜ* G} {X : FRep ℂ (KF W e)}
    {Y : FRep ℂ (Source u)} (hp : Plays r L X Y)
    (y) (z : KF W e) (h : r z = L y) :
    X.char z = Y.char y ∧ (X.ρ z = 1 ↔ Y.ρ y = 1) := by
  obtain ⟨E, hE⟩ := hp
  have he : E.conj (X.ρ z) = Y.ρ y := by
    apply LinearMap.ext
    intro b
    change E (X.ρ z (E.symm b)) = _
    rw [hE y z h, E.apply_symm_apply]
  unfold FRep.char
  rw [← he, LinearMap.trace_conj']
  exact ⟨rfl, (map_eq_one_iff _ (E.conjAlgEquiv ℂ).injective).symm⟩

variable [PeriodRings] [LocalWDData]
    {v : FinPlace ℚ} {l : ClosureHom ℚ v.Comp}
    {L : Source v →ₜ* G}

section Top
variable [IsTopologicalGroup G] [T2Space G]

/-- At a localization, input lands in a given open subgroup exactly
on the local Weil parameters coming from the corresponding field. -/
theorem Compatible.lands (hr : Surjective r) (h : Compatible ι A r l L)
    (hk : ∀ w, r w = 1 → w ∈ KF W e) (s : Extension l e) (y) :
    (∃ z : KF W e, r z = L y) ↔ ∃ t, s.map t = y := by
  obtain ⟨w, hw⟩ := GalCompact.gal_surjective W (projection l y)
  let U := (KF W e).toSubgroup
  let V := U.map r.toMonoidHom
  have hv : L y / r w ∈ V :=
    component_le_image r hr e hk (h.component y w hw)
  calc
    _ ↔ L y ∈ V :=
      ⟨by rintro ⟨z, hz⟩; exact ⟨z, z.2, hz⟩, by rintro ⟨z,hz,h⟩; exact ⟨⟨z,hz⟩,h⟩⟩
    _ ↔ r w ∈ V := by simpa using V.mul_mem_cancel_left hv (y := r w)
    _ ↔ w ∈ KF W e := by
      change w ∈ V.comap r.toMonoidHom ↔ w ∈ U
      dsimp only [V]
      rw [Subgroup.comap_map_eq_self (show r.toMonoidHom.ker ≤ U from fun _ hx => hk _ hx)]
    _ ↔ _ := by rw [mem_KF, hw]; exact (s.range_iff y).symm

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

include K in
lemma Compatible.conj_open [ComponentArtin W] [CompactSpace G]
    (full : Full A) (hr : Surjective r)
    {L' : Source v →ₜ* G}
    (h : Compatible ι A r l L) (h' : Compatible ι A r l L') (y)
    (U : Subgroup G) (hU : IsOpen (U : Set G)) (hy : L y ∈ U) :
    ∃ t ∈ U, t * L y * t⁻¹ = L' y := by
  obtain ⟨E, _, _, f, hf⟩ := exists_field_kf
    (U.comap r.toMonoidHom) (hU.preimage r.continuous)
  have key (w) : w ∈ KF W f ↔ r w ∈ U := by
    change w ∈ (KF W f).toSubgroup ↔ _
    rw [hf]; rfl
  have hk (w) (h1 : r w = 1) : w ∈ KF W f :=
    (key _).mpr (h1.symm ▸ U.one_mem)
  obtain ⟨s⟩ := exists_extension K l f
  let q : KF W f →ₜ* U :=
    (r.comp (KF.subtype W f)).codRestrict _ fun z => (key _).mp z.2
  have hs : Surjective q := by
    rintro ⟨x, hx⟩
    obtain ⟨w, rfl⟩ := hr x
    exact ⟨⟨w, (key _).mpr hx⟩, rfl⟩
  obtain ⟨z,hz⟩ : ∃ z : KF W f, r z = L y := by
    obtain ⟨z,hz⟩ := hs ⟨_, hy⟩
    exact ⟨z, congrArg Subtype.val hz⟩
  obtain ⟨b,rfl⟩ := (h.lands hr hk s y).mp ⟨z,hz⟩
  obtain ⟨z', hz'⟩ := (h'.lands hr hk s _).mpr ⟨b,rfl⟩
  have : CompactSpace U :=
    isCompact_iff_compactSpace.mp (U.isClosed_of_isOpen hU).isCompact
  have hc : IsConj (q z) (q z') := by
    refine row_test r full q hs (fun _ eq => Subtype.ext eq) z z' ?_
    intro X hX hS hF
    rw [((h.realization s X hk hX hS hF).eval b z hz).1,
      ((h'.realization s X hk hX hS hF).eval b z' hz').1]
  obtain ⟨t, ht⟩ := isConj_iff.mp hc
  refine ⟨t, t.2, ?_⟩
  rw [← hz, ← hz']
  exact congrArg Subtype.val ht

end Top

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

include K in
theorem Compatible.conj [ComponentArtin W] [IsCompactLie G]
    (full : Full A) (hr : Surjective r)
    {L' : Source v →ₜ* G}
    (h : Compatible ι A r l L) (h' : Compatible ι A r l L') (y) :
    ConnectedConj (L y) (L' y) := by
  let C := Subgroup.connectedComponentOfOne G
  let U := C ⊔ Subgroup.zpowers (L y)
  have hC : (C : Set G) ∈ 𝓝 1 := component_isOpen.mem_nhds C.one_mem
  have hU : IsOpen (U : Set G) :=
    U.isOpen_of_mem_nhds (Filter.mem_of_superset hC (show C ≤ U from le_sup_left))
  have hy : L y ∈ U :=
    (show Subgroup.zpowers (L y) ≤ U from le_sup_right) (Subgroup.mem_zpowers _)
  obtain ⟨t, ht, he⟩ := Compatible.conj_open K full hr h h' y U hU hy
  have : C.Normal := normal_component
  obtain ⟨z, hz, _, ⟨i,rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp ht
  refine ⟨z, hz, ?_⟩
  rw [← he]
  group

end OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation
