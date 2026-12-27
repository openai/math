module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProjectiveSaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ModelExtension.ModelVertical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadEmbedding
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Closed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.VectorProperties

/-!
# Ample extension

On an abelian scheme over a complete DVR (finite residue field),
a generic very ample class extends to an ample class.
-/

set_option autoImplicit false
public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter

namespace BSD.Common

namespace Sch
/-! Below we adapt the [divisorial argument](Divisorial.lean),
allowing a PID base instead of a field. -/
variable {K : Type} [CommRing K] [IsDomain K] [IsPrincipalIdealRing K] {X : Sch K} [AlgebraicGeometry.IsIntegral X.scheme.left]
variable {p : X.scheme.left}
variable [Smooth X.scheme.hom]

lemma exists_pole_divisor_pid (x : X.ff) :
    ∃ D : X.Cartier, 0 ≤ D ∧ ∀ p, D p = 0 ↔ RegularFnAt x p := by
  have k (p : X.scheme.left) : ∃ d, pole p x d := by
    have : IsRegularRing (X.stalk p) := Regular.stalk K X.scheme.hom p
    have := Regular.factorial (X.stalk p)
    exact PoleDen.exists _ _
  choose d hd using k
  exact ⟨Cartier.mk (fun p => eqn p (d p)) (fun p =>
      ⟨d p,(eventually_pole (hd p)).mono (fun q h => pole_unique h (hd q))⟩),
    fun p => eqn_nonneg.mpr (hd p).1,fun p => pole_eq_zero (hd p)⟩

lemma exists_pole_divisor_finite_pid (s : Finset X.ff) :
    ∃ D : X.Cartier, 0 ≤ D ∧ ∀ p, D p = 0 ↔ ∀ x ∈ s, RegularFnAt x p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨D,hD,kD⟩ := exists_pole_divisor_pid x
    obtain ⟨E,hE,kE⟩ := ih
    exact ⟨D+E,add_nonneg hD hE,fun p => by
      rw [Cartier.add_apply,add_eq_zero_iff_of_nonneg (hD p) (hE p),kD,kE]
      simp⟩

variable [IsSeparated X.scheme.hom]

omit [IsDomain K] [IsPrincipalIdealRing K] [Smooth X.scheme.hom] in
lemma AffChart.mem_iff_regular_pid (c : X.AffChart) [Nontrivial c.S]
    {ι : Type} {z : ι → c.S} (h : Generates c.a z) :
    p ∈ c.opens ↔ ∀ i, RegularFnAt (c.toFF (z i)) p := by
  constructor
  · intro hp i
    exact ⟨_,DFunLike.congr_fun (c.stalkFF_germ hp) (z i)⟩
  · intro hr
    let y : (spec c.a).pts X.ff := ⟨c.toFF,c.toFF_a⟩
    have m := X.stalkFF_injective p
    have w := (X.stalkFF p).comp_algebraMap
    obtain ⟨x,hx⟩ := (h.mem_range_map _ w m y).mpr hr
    have k := c.hom.naturality _ w x
    rw [hx,show c.hom.app _ y = X.eta from c.map_toFF] at k
    have e := (X.map_stalkFF p).trans k
    rw [← c.contains_localPt]
    rw [X.map_injective_sep m w e]
    exact c.contains_app _

lemma AffChart.exists_basicOpen_pid (c : X.AffChart) [Nontrivial c.S] :
    ∃ (L : LineBundle X) (s : L.Section), s.basicOpen.opens = c.opens := by
  classical
  obtain ⟨n,z,hz⟩ := exists_generates c.finiteType
  obtain ⟨D,hD,k⟩ := exists_pole_divisor_finite_pid (Finset.univ.image (fun i => c.toFF (z i)))
  refine ⟨_,D.canonical hD,?_⟩
  ext p
  change p ∈ (D.canonical hD).basicOpen.opens ↔ p ∈ c.opens
  rw [D.canonical_open,k,c.mem_iff_regular_pid hz]
  simp

theorem divisorial_of_smooth_pid : X.Divisorial := by
  intro p
  obtain ⟨c,hc⟩ := X.exists_affChart_contains (X.localPt p)
  have hp := c.contains_localPt.mp hc
  have := c.nontrivial hp
  obtain ⟨L,s,e⟩ := c.exists_basicOpen_pid
  have a : IsAffine s.basicOpen.ι.scheme.left.opensRange := by
    rw [OpenSub.opensRange_ι,e]
    exact c.isAffineOpen
  exact ⟨L,s,e.symm ▸ hp,⟨isAffine_of_isAffineHom s.basicOpen.ι.scheme.left.isoOpensRange.hom⟩⟩

end Sch

namespace Patch
open LineBundle

variable {R : Type} [CommRing R]

lemma affine_section {X : Sch R} {L : LineBundle X} (s : L.Section) :
    IsAffineHom s.basicOpen.ι.scheme.left := by
  let a : L.frames ⟶ L.vectors := ⟨fun _ z => ⟨z.point,z.frame.val⟩,fun _ _ _ => rfl⟩
  let b : s.basicOpen.obj ⟶ L.frames := {
    app := fun _ x => ⟨x.val,⟨s.app x.val,x.property⟩⟩
    naturality := fun i h x => congrArg (TotalRaw.mk _) (LineMod.Frame.ext
      (s.naturality i h rfl).symm) }
  have pb : Sch.PtPullback b s.basicOpen.ι a s.hom := {
    w := by ext; rfl
    ext := fun _ e => Subtype.ext e
    lift := by
      rintro _ _ _ ⟨x,e⟩ y h
      obtain ⟨rfl,h⟩ := VecRaw.mk.inj h
      refine ⟨⟨x,?_⟩,congrArg (TotalRaw.mk x) (LineMod.Frame.ext h.eq.symm),rfl⟩
      exact show (L.fiber x).IsFrame (s.app x) from h.eq ▸ e.spans }
  refine MorphismProperty.of_isPullback (P := @IsAffineHom) pb.scheme ?_
  have : IsAffineHom (a.scheme.left ≫ L.vectorProj.scheme.left) := by
    rw [← Over.comp_left, ← Sch.scheme_comp, show a ≫ L.vectorProj = L.framesProj from rfl]
    infer_instance
  exact IsAffineHom.of_comp _ L.vectorProj.scheme.left

lemma affine_inf {X : Sch R} {L : LineBundle X} (s : L.Section)
    {U} (h : IsAffineOpen U) : IsAffineOpen (U ⊓ s.basicOpen.opens) := by
  have := affine_section s
  have := (h.preimage s.basicOpen.ι.scheme.left).image_of_isOpenImmersion s.basicOpen.ι.scheme.left
  rwa [Scheme.Hom.image_preimage_eq_opensRange_inf, Sch.OpenSub.opensRange_ι, inf_comm] at this

open IsLocalRing ModelExtension

variable [IsDomain R] [IsDiscreteValuationRing R]

local notation "k" => ResidueField R
local notation "ρ" => residue R

variable (F : Type) [Field F] [Algebra R F] [IsFractionRing R F]
local notation "ι" => algebraMap R F
variable {G : GS R}

include F in
lemma Primitive [G.IsSmooth] [(G.bc ι).IsAV]
    (L : LineBundle G.space) (h : Nontrivial L.Section) :
    ∃ s : L.Section, (s.bc ρ).basicOpen.opens.carrier.Nonempty := by
  by_contra hbad
  have := integral F G
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hm := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
  have aux (s : L.Section) : ∃ t : L.Section, s = π • t := by
    apply vertical_divisible hπ.prime (ff_ne F G hπ.prime)
    intro B _ f hπ
    have : maximalIdeal R ≤ RingHom.ker f :=
      hm ▸ (Ideal.span_singleton_le_iff_mem _).mpr hπ
    let i : k →+* B := Ideal.Quotient.lift _ f this
    suffices ∀ x : (G.space.bc ρ).pt i, (s.bc ρ).app x = 0 from this
    intro x
    by_contra ne
    exact hbad ⟨s,_,(Sch.OpenSub.contains_local ..).mp
      ((Section.mem_basicOpen_field _ x).mpr ne)⟩
  obtain ⟨s,hs⟩ := exists_ne (0 : L.Section)
  have aux' (n : ℕ) : ∃ t, s = (π^n) • t := by
    induction n with
    | zero => exact ⟨s, by simp⟩
    | succ n ih =>
      obtain ⟨t,e⟩ := ih
      obtain ⟨u,g⟩ := aux t
      exact ⟨u, by rw [_root_.pow_succ,mul_smul,← g,← e]⟩

  let x : G.pt ρ := 0
  let p := G.space.support x
  let e : (L.fiber (G.space.localPt p)).Frame := Classical.ofNonempty
  obtain ⟨j,hj,_⟩ := Sch.exists_map_localPt_of_eq (x := x) (p := p) rfl
  let I := Ideal.span {algebraMap R (G.space.stalk p) π}
  have hI : I ≠ ⊤ := by
    intro hz
    apply ((Ideal.span_singleton_eq_top.mp hz).map j).ne_zero
    rw [← RingHom.comp_apply, hj]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hπ.not_isUnit
  have hc : e.coord (s.app (G.space.localPt p)) ∈ ⨅ n : ℕ, I ^ n := by
    rw [Ideal.mem_iInf]
    intro n
    obtain ⟨t,e'⟩ := aux' n
    unfold I
    rw [e', Section.smul_app, map_pow, map_smul, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, smul_eq_mul]
    exact dvd_mul_right _ _
  have : IsRegularRing (G.space.stalk p) := Regular.stalk R G.space.scheme.hom p
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing I hI,Ideal.mem_bot, map_eq_zero_iff _ e.coord.injective] at hc
  apply hs
  apply Section.ext_eta
  rw [← s.germFF_app p,← Section.germFF_app _ p,hc]
  rfl

lemma ft {T : Type} [CommRing T] {H : GS T} {n} (h : H.AbDim n) : H.FiniteType :=
  have : IsProper H.scheme.hom := h.proper
  ⟨_, (inferInstance : LocallyOfFiniteType H.scheme.hom),
    (inferInstance : QuasiCompact H.scheme.hom)⟩

lemma small {n} (h : G.AbDim n) (L : LineBundle G.space)
    (hL : (L.bc ι).IsVeryAmpleClosed) :
    ∃ d : ℕ, 0 < d ∧ ∃ s : (L^d).Section,
      (s.bc ρ).basicOpen.opens.carrier.Nonempty ∧ IsAffineOpen s.basicOpen.opens := by
  have := h.isSmooth
  have := (h.bc ι).isAV
  have := (h.bc ρ).isAV
  have := ft h
  have : IsProper G.space.scheme.hom := h.proper
  have := integral F G

  let x : G.pt ρ := 0
  obtain ⟨P,s,hs,ha⟩ := Sch.divisorial_of_smooth_pid (G.space.support x)
  change P.Section at s
  have : IsProper (G.space.bc ι).scheme.hom := (h.bc ι).proper
  have hp : (s.bc ρ).basicOpen.opens.carrier.Nonempty := by
    let y : (G.space.bc ρ).pts k := x
    exact ⟨_, ((s.bc ρ).basicOpen.contains_local y).mp ((s.basicOpen.contains_local x).mpr hs)⟩

  let z : (G.bc ι).pts F := 0
  obtain ⟨d,hd,u⟩ := ((eventually_gt_atTop 0).and
    ((veryAmple_affineCover hL).eventually_nontrivial ((G.bc ι).space.support z)
      (P.bc ι)⁻¹)).exists
  let M := P⁻¹ * L^d
  obtain ⟨e⟩ : Nonempty (((P.bc ι)⁻¹ * (L.bc ι)^d).Iso (M.bc ι)) :=
    cl_eq.mp (by simp [M,cl_bc])
  have : Nontrivial (M.bc ι).Section := e.sections.injective.nontrivial
  have : Nontrivial M.Section := by
    obtain ⟨v,hv⟩ := exists_ne (0 : (M.bc ι).Section)
    obtain ⟨a,ha,b,hb⟩ := section_clear F G M v
    refine ⟨b,0,fun hz => smul_ne_zero
      ((map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr ha) hv ?_⟩
    rw [← hb,hz]
    rfl

  obtain ⟨t,ht⟩ := Primitive F M this
  obtain ⟨e⟩ : Nonempty ((P * M).Iso (L^d)) := cl_eq.mp (by simp [M])
  refine ⟨d,hd,e.sections (s.mul t),?_,?_⟩
  · have : AlgebraicGeometry.IsIntegral (G.space.bc ρ).scheme.left :=
      GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (G.bc ρ).scheme.hom
    let e' : (P.bc ρ * M.bc ρ).Iso _ := e.bc ρ
    change (e'.sections ((s.bc ρ).mul (t.bc ρ))).basicOpen.opens.carrier.Nonempty
    rw [Section.basicOpen_sections, Section.basicOpen_mul, Sch.OpenSub.opens_inf]
    exact nonempty_preirreducible_inter (s.bc ρ).basicOpen.opens.isOpen
      (t.bc ρ).basicOpen.opens.isOpen hp ht
  · rw [Section.basicOpen_sections, Section.basicOpen_mul, Sch.OpenSub.opens_inf]
    exact affine_inf t (s.basicOpen.isAffineOpen_opens.mpr ha.scheme)

open GS GS.Var in
include F in
lemma cube {n} (h : G.AbDim n) (p : G.space.Pics) : G.Cubical p := by
  have := h.isSmooth
  have := (h.bc ι).isAV
  have := ft h
  have := h.connected
  have := prod_av F G G
  have := prod_av F G (G.prod G)
  have inj : Function.Injective ((rows G G).bcCls ι) :=
    connected_injective F (G.prod (G.prod G))
  apply HPrimitive.of_rows
  apply inj
  simp only [bcCls_pair,map_add,bc_cross]
  exact AV.cubical ⟨G.bc ι,inferInstance⟩ _ _ _ _

/-! Lift a geometric special point after finite free extension. -/

variable [PerfectField (ResidueField R)] [IsAdicComplete (maximalIdeal R) R]

variable {D : Type} [Field D] [Algebra (ResidueField R) D] [Algebra.IsAlgebraic (ResidueField R) D]

lemma lift_affine [Algebra R D] [IsScalarTower R k D]
    {A : Type} [CommRing A] [Algebra R A] [Algebra.Smooth R A] (f : A →ₐ[R] D) :
    ∃ (a : Neron.Aux R) (b : a.S →ₐ[R] D) (g : A →ₐ[R] a.S), IsLocalHom b ∧ b.comp g = f := by
  classical
  obtain ⟨s,hs⟩ := (Algebra.FiniteType.out (R := R) (A := A))
  let E := IntermediateField.adjoin k (s.image f : Set D)
  have : Module.Finite k E := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  let B := E.toSubalgebra.restrictScalars R
  have : ⊤ ≤ B.comap f := by
    rw [← hs,Algebra.adjoin_le_iff]
    exact fun x hx => IntermediateField.subset_adjoin _ _ (Finset.mem_image_of_mem f hx)
  let f' : A →ₐ[R] E := f.codRestrict B (fun _ => this trivial)
  obtain ⟨a,hm,⟨e⟩⟩ := Neron.aux_residue R E
  let I := (maximalIdeal R).map (algebraMap R a.S)
  have : IsAdicComplete I a.S :=
    (IsAdicComplete.map_algebraMap_iff ..).mpr (Neron.finite_complete ..)
  obtain ⟨g,hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (I := I) (e.symm.toAlgHom.comp f')
  let h : E →ₐ[R] D := B.val
  let i := h.comp e.toAlgHom
  refine ⟨a,i.comp (Ideal.Quotient.mkₐ R I),g,⟨fun x hx => ?_⟩,?_⟩
  · by_contra hn
    have hx : (Ideal.Quotient.mkₐ R I) x = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hm.ge hn)
    exact ‹IsUnit _›.ne_zero (by rw [AlgHom.comp_apply,hx,map_zero])
  · rw [AlgHom.comp_assoc,hg]
    ext x
    change h (e (e.symm _)) = _
    rw [e.apply_symm_apply]
    rfl

local notation "τ" => RingHom.comp (algebraMap k D) ρ

lemma lift_point {X : Sch R} [Smooth X.scheme.hom] (x : X.pt τ) :
    ∃ (a : Neron.Aux R) (b : a.S →+* D)
      (hb : b.comp (algebraMap R a.S) = τ) (y : X.pts a.S), IsLocalHom b ∧ X.map b hb y = x := by
  obtain ⟨c,hc⟩ := X.exists_affChart_contains x
  obtain ⟨j,hj,m⟩ := c.exists_lift hc
  let := (τ).toAlgebra
  have : IsScalarTower R k D := .of_algebraMap_eq (fun _ => rfl)
  let := c.a.toAlgebra
  have : Algebra.Smooth R c.S := c.smooth
  let f : c.S →ₐ[R] D := ⟨j,DFunLike.congr_fun hj⟩
  obtain ⟨a,b,g,hb,hg⟩ := lift_affine f
  refine ⟨a,b.toRingHom,b.comp_algebraMap,X.map g.toRingHom g.comp_algebraMap c.pt,
    ⟨isUnit_of_map_unit b⟩,?_⟩
  rw [X.map_map, ← m]
  congr 1
  exact congrArg AlgHom.toRingHom hg

section
variable {T U : Type} [CommRing T] [CommRing U]

lemma specializes_over [IsLocalRing T] [IsLocalRing U]
    (b : T →+* U) [IsLocalHom b] {X : Sch T} [IsProper X.scheme.hom] (p : X.scheme.left) :
    ∃ q, p ⤳ X.bcProj b q := by
  obtain ⟨x,hx,m⟩ := X.scheme.hom.isClosedMap.specializingMap
    (specializes_closedPoint (X.scheme.hom p))
  obtain ⟨q,rfl,-⟩ := Scheme.exists_preimage_of_isPullback
    (X.isPullback_bc b) x (closedPoint U) (m.trans (comap_closedPoint b).symm)
  exact ⟨q,hx⟩

variable (H : GS T)

def pair (P : H.space.OpenSub) (y : H.pts T) :
    H.scheme.left.Opens :=
  (H.translate y).scheme.left ⁻¹ᵁ P.opens ⊓
    (H.translate (-y)).scheme.left ⁻¹ᵁ P.opens

lemma pair_bc (P : H.space.OpenSub) (y : H.pts T) (b : T →+* U) :
    H.space.bcProj b ⁻¹ᵁ pair H P y = pair (H.bc b) (P.bc b) (H.map b rfl y) := by
  unfold pair
  erw [← (H.map b rfl).map_neg y, ← H.translate_bc, ← H.translate_bc, Sch.OpenSub.opens_bc]
  simp only [Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, Sch.bcProj_naturality]

def Covers (P : H.space.OpenSub) {I : Type} (y : I → H.pts T) :=
  ∀ p, ∃ i, p ∈ pair H P (y i)

lemma covers_of_bc [IsLocalRing T] [IsLocalRing U] [IsProper H.space.scheme.hom]
    (b : T →+* U) [IsLocalHom b] {P : H.space.OpenSub} {I : Type} {y : I → H.pts T}
    (hy : Covers (H.bc b) (P.bc b) (fun i => H.map b rfl (y i))) :
    Covers H P y := by
  intro p
  obtain ⟨q,hq⟩ := specializes_over b (X := H.space) p
  obtain ⟨i,hi⟩ := hy q
  rw [← pair_bc] at hi
  exact ⟨i,hq.mem_open (pair H P (y i)).isOpen hi⟩

lemma ample_of_covers [IsLocalRing T] [IsProper H.space.scheme.hom]
    {L : LineBundle H.space} {s : L.Section}
    (cube : H.Cubical L.cl) (ha : IsAffineOpen s.basicOpen.opens)
    {I : Type} {y : I → H.pts T} (hy : Covers H s.basicOpen y) :
    L.IsAmpleClosed := by
  -- As ample_ac in ProjectiveSaw
  suffices (L*L).AffineCover by
    refine IsAmpleClosed.of_pow 2 (by decide) (this.ample.of_cl_eq ?_)
    simp [two_smul]
  intro p
  obtain ⟨i,hi⟩ := hy p
  let f := H.translate (y i)
  let g := H.translate (-y i)
  obtain ⟨e⟩ : Nonempty ((L.pull f * L.pull g).Iso (L*L)) :=
    cl_eq.mp (cube.translate_add_neg (y i))
  let t := e.sections ((s.pull f).mul (s.pull g))
  have eq : t.basicOpen.opens = f.scheme.left ⁻¹ᵁ s.basicOpen.opens ⊓
      g.scheme.left ⁻¹ᵁ s.basicOpen.opens := by
    simp only [t,Section.basicOpen_sections,Section.basicOpen_mul,Section.basicOpen_pull,
      Sch.OpenSub.opens_inf,Sch.OpenSub.opens_pull]
  refine ⟨t,by rw [eq]; exact hi,⟨t.basicOpen.isAffineOpen_opens.mp ?_⟩⟩
  have : IsSeparated (Limits.terminal.from H.space.scheme.left) := by
    rw [← Limits.terminal.comp_from H.space.scheme.hom]
    infer_instance
  rw [eq]
  exact (ha.preimage _).inf (ha.preimage _)

variable {E : Type} [Field E] [IsAlgClosed E] {A : GS E}

lemma finite_translates [A.IsAV] {P : A.space.OpenSub} (h : P.opens.carrier.Nonempty) :
    ∃ (I : Type) (_ : Finite I) (y : I → A.pts E), Covers A P y := by
  have hp (p : A.scheme.left) : ∃ z, p ∈ pair A P z :=
    AV.exists_translate_pair ⟨A,inferInstance⟩ p P.opens h
  have := QuasiCompact.compactSpace_of_compactSpace A.scheme.hom
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover _
    (fun z => (pair A P z).isOpen) (fun p _ => Set.mem_iUnion.mpr (hp p))
  refine ⟨I,inferInstance,Subtype.val,fun p => ?_⟩
  obtain ⟨y,hy,m⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ p))
  exact ⟨⟨y,hy⟩,m⟩

end

variable (D) [IsAlgClosed D]
include D in
lemma ample_small {n} (h : G.AbDim n) {L : LineBundle G.space} {s : L.Section}
    (he : G.Cubical L.cl)
    (hs : (s.bc ρ).basicOpen.opens.carrier.Nonempty)
    (ha : IsAffineOpen s.basicOpen.opens) : L.IsAmpleClosed := by
  have := h.isSmooth
  have := (h.bc τ).isAV

  have hτ : (s.basicOpen.bc τ).opens.carrier.Nonempty := by
    change ((s.bc ρ).basicOpen.bc (algebraMap k D)).opens.carrier.Nonempty
    have : IsProper (G.space.bc ρ).scheme.hom := (h.bc ρ).proper
    obtain ⟨p,hp⟩ := hs
    obtain ⟨q,m,-⟩ := Scheme.exists_preimage_of_isPullback
      ((G.space.bc ρ).isPullback_bc (algebraMap k D)) p (closedPoint D)
      (Subsingleton.elim ..)
    rw [Sch.OpenSub.opens_bc]
    subst p
    exact ⟨q,hp⟩
  obtain ⟨I,_,y,hy⟩ := finite_translates (A := G.bc τ) hτ
  let J := GS.pi (fun _ : I => G)
  obtain ⟨a,b,hb,z,_,hz⟩ := lift_point (X := J.space) y

  let c := algebraMap R a.S
  have : IsProper (G.bc c).space.scheme.hom := (h.bc c).proper
  have cov : Covers (G.bc c) (s.bc c).basicOpen z := by
    apply covers_of_bc _ b
    have w : Covers (G.bc τ) (s.basicOpen.bc τ) (J.space.map b hb z) := by rw [hz]; exact hy
    clear hz
    generalize τ = d at hb w
    subst d
    exact w

  have ff : c.FaithfullyFlat := RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  refine IsAmpleClosed.of_bc_free ff ?_
  apply ample_of_covers (G.bc c) (s := s.bc c) (he.bc c) _ cov
  rw [Section.basicOpen_bc, Sch.OpenSub.opens_bc]
  have : IsAffineHom (G.space.bcProj c) := MorphismProperty.of_isPullback
    (P := @IsAffineHom) (G.space.isPullback_bc c).flip inferInstance
  exact ha.preimage _

theorem ample_extend {n} (h : G.AbDim n) {L : LineBundle (G.space.bc ι)}
    (hl : L.IsVeryAmpleClosed) :
    ∃ M : LineBundle G.space, (M.bc ι).cl = L.cl ∧ M.IsAmpleClosed := by
  have := h.isSmooth
  have := (h.bc ι).isAV
  obtain ⟨p,hp⟩ := pic_surjective F G L.cl
  induction p using Sch.Pics.induction with
  | _ M =>
    obtain ⟨d,hd,s,hs,ha⟩ := small F h M (hl.of_cl_eq hp.symm)
    exact ⟨M,hp, IsAmpleClosed.of_pow d hd
      (ample_small (AlgebraicClosure k) h (cube F h _) hs ha)⟩

end Patch
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
