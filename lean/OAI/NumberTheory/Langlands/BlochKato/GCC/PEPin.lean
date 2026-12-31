module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.EscPair
import OAI.NumberTheory.Langlands.FRep.ScalarBasic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-! # Projection and totality -/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC

variable {p : ℕ} [Fact p.Prime]

open Function FRep GalCompact _root_.Subgroup

private lemma embeds_circle (ι : QpBar p ≃+* ℂ) (H : Type) [Group H] [Finite H]
    [IsCyclic H] : ∃ f : H →* QpBar p, Injective f := by
  let e : H ≃* rootsOfUnity (Nat.card H) ℂ :=
    mulEquivOfCyclicCardEq (Complex.card_rootsOfUnity _).symm
  exact ⟨((ι.symm.toMonoidHom.comp (Units.coeHom _)).comp
    ((rootsOfUnity _ ℂ).subtype.comp e.toMonoidHom)),
    fun _ _ h => e.injective (Subtype.ext (Units.ext (ι.symm.injective h)))⟩

lemma spinning (ι : QpBar p ≃+* ℂ) (σ : AbsGal ℚ) {s : Set (AbsGal ℚ)}
    (o : IsOpen s) (m : 1 ∈ s) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (e : ClosureHom ℚ L),
      σ ∈ e.range ∧
      (∀ τ ∈ e.range, ∃ z : ℤ, (σ^z)⁻¹ * τ ∈ s) ∧
      ∃ X : FRep (QpBar p) (AbsGal L), X.OpenKer ∧
        ∀ x y, X.char x = X.char y → (e.galMap x)⁻¹ * e.galMap y ∈ s := by
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
  let q := QuotientGroup.mk' N.toSubgroup
  have eq (τ) : q τ = 1 ↔ τ ∈ N.toSubgroup := QuotientGroup.eq_one_iff _
  let H := zpowers (q σ)
  obtain ⟨L,_,_,e,he⟩ := fieldTab (H.comap q) (isOpen_mono (fun τ m => by
    change q τ ∈ H
    rw [(eq _).mpr m]; exact H.one_mem) N.isOpen)
  refine ⟨L,_,inferInstance,e,?_,?_,?_⟩
  · rw [he]; exact mem_zpowers _
  · rw [he]
    rintro τ ⟨z,hz⟩
    change q σ ^ z = q τ at hz
    exact ⟨z,hN ((eq _).mp (by rw [map_mul,map_inv,map_zpow,hz,inv_mul_cancel]))⟩
  obtain ⟨f,hf⟩ := embeds_circle ι H
  let u := (q.comp e.galMap.toMonoidHom).codRestrict H (fun x => by
    change e.galMap x ∈ H.comap q
    rw [← he]; exact ⟨_,rfl⟩)
  let Y := line f
  refine ⟨Y.comp u,?_,?_⟩
  · have op : IsOpen (N.toSubgroup.comap e.galMap.toMonoidHom : Set (AbsGal L)) :=
      N.isOpen.preimage e.galMap.continuous
    apply isOpen_mono _ op
    intro x hx
    change Y.ρ (u x) = 1
    rw [show u x = 1 from Subtype.ext ((eq _).mpr hx),map_one]
  · intro x y h
    unfold Y at h
    rw [char_comp,char_comp,char_line,char_line] at h
    have hxy : q (e.galMap x) = q (e.galMap y) := congrArg Subtype.val (hf h)
    exact hN ((eq _).mp (by rw [map_mul,map_inv,hxy,inv_mul_cancel]))

open FRep Function TopologicalSpace
variable {K G : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [Group G] [TopologicalSpace G] [GalCompact G]
variable {F : Type} [Field F] [NumberField F]
variable [PeriodRings] {ι : QpBar p ≃+* ℂ}
variable {A : Label p G} {B : Label p K}
variable [GeoAPI]

lemma total (a : Accurate ι A) (b : Accurate ι B) (g : G) :
    ∃ k, EscPair A B g k := by
  obtain ⟨k,h⟩ := echo_total a b g
  refine ⟨k,?_,fun e mg => (h e mg).2 mg⟩
  by_contra n
  let t := (gal G g)⁻¹ * gal K k
  obtain ⟨_,_,_,e,me,-,X,o,f⟩ := spinning ι (gal G g)
    isOpen_compl_singleton (show 1 ∈ ({t} : Set (AbsGal ℚ))ᶜ from
      Ne.symm (inv_mul_eq_one.not.mpr n))
  have mg := (mem_tab ..).mpr me
  obtain ⟨mk,d⟩ := h e mg
  have x := Eligible.of_openKer o
  have c := d mg mk X x
  rw [(a.mark e x o).char,(b.mark e x o).char,char_comp,char_comp,char_map,char_map] at c
  have c' : X.char (KF.gal G e ⟨g,mg⟩) = X.char (KF.gal K e ⟨k,mk⟩) :=
    ι.injective c
  exact f _ _ c' (Set.mem_singleton_iff.mpr (by rw [KF.galMap_gal,KF.galMap_gal]))

