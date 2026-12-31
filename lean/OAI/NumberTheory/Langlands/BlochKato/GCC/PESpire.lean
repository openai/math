module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.PEPower
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Roof
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Print
import OAI.NumberTheory.Langlands.BlochKato.GCC.WallProps
import OAI.NumberTheory.Langlands.FRep.Char
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion
import OAI.NumberTheory.Langlands.MotionRational
import OAI.NumberTheory.Langlands.FRep.Continuous

/-! # Paired and alignment interface -/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC

variable {p : ℕ} [Fact p.Prime]

open FRep Function TopologicalSpace
variable {K G : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [Group G] [TopologicalSpace G] [GalCompact G]
variable {F : Type} [Field F] [NumberField F]

open GalCompact

private lemma open_component {g : G}
    (kill : ∀ X : FRep ℂ G, X.OpenKer → X.ρ g = 1) :
    g ∈ Subgroup.connectedComponentOfOne G := by
  have cc (f : G → G) (c : Continuous f) {x y} (h : y ∈ connectedComponent x) :
      f y ∈ connectedComponent (f x) :=
    c.image_connectedComponent_subset x ⟨_,h,rfl⟩
  let N := Subgroup.connectedComponentOfOne G
  have : N.Normal := ⟨fun x hx y => by
    have u := cc (fun t => y*t*y⁻¹) (by fun_prop) (show x ∈ connectedComponent 1 from hx)
    rw [mul_one,mul_inv_cancel] at u
    exact u⟩
  let q := QuotientGroup.mk' N
  have cq : Topology.IsQuotientMap q := QuotientGroup.isQuotientMap_mk _
  let f : G → ConnectedComponents G := ConnectedComponents.mk
  have eq x y : q x = q y ↔ f x = f y := by
    rw [ConnectedComponents.coe_eq_coe]
    change (↑x : G ⧸ N) = y ↔ _
    rw [QuotientGroup.eq]
    change x⁻¹ * y ∈ connectedComponent 1 ↔ _
    constructor
    · intro h
      apply connectedComponent_eq
      simpa using cc (x * ·) (by fun_prop) h
    · intro h
      have m : y ∈ connectedComponent x := h.symm ▸ mem_connectedComponent
      simpa using cc (x⁻¹ * ·) (by fun_prop) m
  have : TotallyDisconnectedSpace (G ⧸ N) := by
    obtain ⟨r,hr⟩ := cq.surjective.hasRightInverse
    have c : Continuous (f ∘ r) := by
      apply cq.continuous_iff.mpr
      rw [show (f ∘ r) ∘ q = f from funext fun _ => (eq ..).mp (hr _)]
      exact ConnectedComponents.continuous_coe
    rw [totallyDisconnectedSpace_iff_connectedComponent_singleton]
    intro x
    apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr mem_connectedComponent)
    intro y h
    have u := c.image_connectedComponent_subset x ⟨_,h,rfl⟩
    rw [connectedComponent_eq_singleton] at u
    exact (hr y).symm.trans (((eq ..).mpr (show f (r y) = f (r x) from u)).trans (hr x))
  apply (QuotientGroup.eq_one_iff g).mp
  apply artin_separate ℂ
  intro X o
  rw [map_one]
  exact kill (X.comp q) (o.comp q cq.continuous)


private lemma transfer_component [ComponentArtin K]
    (r : G → K → Prop) (l : ∀ g, ∃ k, r g k) (t : ∀ k, ∃ g, r g k)
    (eq : ∀ g k, r g k → gal G g = gal K k)
    (match_char : ∀ X : FRep ℂ G, X.IsContinuous → ∃ f : K → ℂ, Continuous f ∧
      ∀ g k, r g k → X.char g = f k) :
    ComponentArtin G := by
  refine ⟨le_antisymm (fun g hg => open_component (fun X o => ?_)) (component_le_ker _)⟩
  obtain ⟨f,c,m⟩ := match_char X o.isContinuous
  have fin : (Set.range f).Finite :=
    ((o.finite_image isCompact_univ).image (LinearMap.trace ℂ X)).subset (by
      rintro _ ⟨k,rfl⟩
      obtain ⟨y,h⟩ := t k
      exact ⟨_, ⟨y,Set.mem_univ _,rfl⟩,m _ _ h⟩)
  let N := (gal G).toMonoidHom.ker
  have val y (hy : y ∈ N) : X.char y = f 1 := by
    obtain ⟨k,h⟩ := l y
    have mk : k ∈ Subgroup.connectedComponentOfOne K := by
      rw [← ComponentArtin.ker_eq]
      exact (eq _ _ h).symm.trans hy
    have : Finite (Set.range f) := fin
    have u := c.rangeFactorization.image_connectedComponent_subset 1
      ⟨k,mk,rfl⟩
    rw [connectedComponent_eq_singleton] at u
    exact (m _ _ h).trans (congrArg Subtype.val (Set.mem_singleton_iff.mp u))
  have : CompactSpace N := isCompact_iff_compactSpace.mp
    (show IsClosed (N : Set G) from
      isClosed_eq (gal G).continuous continuous_const).isCompact
  have i : (X.comp N.subtype).Iso (X.comp (1 : N →* G)) := by
    rw [Semisimple.iso_iff_char_eq
      (o.isContinuous.comp _ continuous_subtype_val).unitary.semisimple
      (o.isContinuous.comp _ continuous_const).unitary.semisimple]
    funext y
    exact (val y y.prop).trans (val 1 N.one_mem).symm
  have one : (X.comp (1 : N →* G)).ρ ⟨g,hg⟩ = 1 := map_one X.ρ
  exact trivial_on i.embeds one

variable [PeriodRings] [GeoAPI] {ι : QpBar p ≃+* ℂ}
variable {A : Label p G} {B : Label p K} (a : Play ι A) (b : Play ι B)
include a b

lemma paired_component [ComponentArtin K] : ComponentArtin G := by
  apply transfer_component (EscPair A B) (total a.toAccurate b.toAccurate)
    (fun k => (total b.toAccurate a.toAccurate k).imp (fun _ => EscPair.symm))
    (fun _ _ => EscPair.gal_eq)
  intro X c
  let e := ClosureHom.id ℚ
  obtain ⟨Y,y,i⟩ := a.onto e (X.comp (KF.subtype G e).toMonoidHom)
    (c.comp _ (KF.subtype G e).continuous)
  refine ⟨_, (b.continuous e y).continuous_char.comp (KF.rational K e).symm.continuous,
    fun g k h => ?_⟩
  exact (congrFun i.symm.char ((KF.rational G e).symm g)).trans (h.echo _ _ _ Y y)

variable [SecondCountableTopology G] [SecondCountableTopology K]

omit a b [PeriodRings] [GeoAPI] in
variable (G) in
abbrev spire : Roof (AbsGal ℚ) where
  Carrier := G
  π := (gal G).toMonoidHom
  continuous := (gal G).continuous
  surjective := gal_surjective G


private lemma paired_transport {U : Subgroup (AbsGal ℚ)} (o : IsOpen (U : Set (AbsGal ℚ))) :
    ∀ X : URep ((spire G).tab U), ∃ Y, Matches (G := spire G) (P := spire K)
      (EscPair A B) X Y := by
  obtain ⟨_,_,_,e,rfl⟩ := fieldTab U o
  have l : (spire G).tab e.range = (KF G e).toSubgroup :=
    Subgroup.ext fun _ => (mem_tab ..).symm
  have r : (spire K).tab e.range = (KF K e).toSubgroup :=
    Subgroup.ext fun _ => (mem_tab ..).symm
  unfold Matches
  rw [l,r]
  intro X
  obtain ⟨V,v,i⟩ := a.onto e X.rep X.isContinuous_rep
  obtain ⟨Y,j⟩ := (b.continuous e v).unitary
  refine ⟨Y,fun _ _ h hg hk => ?_⟩
  rw [← X.char_rep,← Y.char_rep,← i.char,← j.char]
  exact h.echo e hg hk _ v

lemma paired [IndGeomAPI] : Paired (spire G) (spire K) (EscPair A B) where
  left := total a.toAccurate b.toAccurate
  right k := (total b.toAccurate a.toAccurate k).imp (fun _ => EscPair.symm)
  π_eq _ _ := EscPair.gal_eq
  pow _ _ h := h.pow a b
  conj _ _ h _ _ q := h.conj a.toAccurate b.toAccurate _ _ q
  transportLR _ := paired_transport a b
  transportRL _ o Y := by
    obtain ⟨X,h⟩ := paired_transport b a o Y
    exact ⟨X,fun _ _ r hg hk => (h _ _ r.symm hk hg).symm⟩

lemma aligned_cover (h : Aligned (spire G) (spire K) (EscPair A B)) :
    ∃ c : Cover K G, ∀ {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F) {X}, Eligible X →
      ((A.row e X).comp (c.map e).toMonoidHom).Iso (B.row e X) := by
  obtain ⟨i,q,r⟩ := h
  change G ≃ₜ* K at i
  let c : Cover K G := ⟨i.symm, fun k =>
    (q (i.symm k)).symm.trans (congrArg (gal K) (i.apply_symm_apply k)), i.symm.surjective⟩
  refine ⟨c,?_⟩
  intro F _ _ e X x
  have cont := (a.continuous e x).comp _ (c.map e).continuous
  rw [cont.unitary.semisimple.iso_iff_char_eq (b.continuous e x).unitary.semisimple]
  funext k
  obtain ⟨t,u⟩ := total a.toAccurate b.toAccurate (i.symm k)
  obtain ⟨y,hy,rfl⟩ := r _ _ u
  rw [i.apply_symm_apply] at u
  have my : y ∈ KF K e := by
    change gal K y = 1 at hy
    rw [mem_tab,hy]; exact e.range.one_mem
  let z : KF K e := ⟨y,my⟩
  exact (u.echo e (c.map e k).prop (z*k*z⁻¹).prop _ x).trans
    (FRep.char_conj _ z k)
