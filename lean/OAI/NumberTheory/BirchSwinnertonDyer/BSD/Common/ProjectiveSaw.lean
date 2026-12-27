module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Divisorial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Criterion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TranslateFlat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PanelJoin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Polarization

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Filter

variable {R : Type} [CommRing R] {X : Sch R}

/-! ## An affine basic open criterion for ampleness -/

namespace Sch

def asSection (a : X.Func) : (1 : LineBundle X).Section where
  app x := X.eval x a
  naturality := by
    rintro _ _ _ _ _ _ x _ i h rfl
    exact (eval_map_apply i h x a).symm

lemma finite_coords (X : Sch R) [X.Aff] [LocallyOfFiniteType X.scheme.hom] :
    ∃ (n : ℕ) (a : Fin n → X.Func), ∀ {S : Type} [CommRing S] {f : R →+* S}
      (x y : X.pt f), (∀ i, X.eval x (a i) = X.eval y (a i)) → x = y := by
  have := (isIso_scheme_iff (X.ofPt X.gpt)).mpr X.univ_gpt
  have : IsOpenImmersion (X.probe X.gpt) :=
    (prop_probe_iff (@IsOpenImmersion) _).mpr inferInstance
  let c : X.AffChart := ⟨X.Func,algebraMap R _,X.gpt,inferInstance⟩
  obtain ⟨n,a,h⟩ := exists_generates c.finiteType
  exact ⟨n,a,fun x y e => eval_injective (congrArg Subtype.val
    (show (⟨X.eval x,eval_over x⟩ : (spec c.a).pt _) = ⟨X.eval y,eval_over y⟩ from
      h.injective_evalCoords (funext e)))⟩

end Sch
namespace LineBundle
variable {L : LineBundle X}

lemma contains_basicOpen_coord {S : Type} [CommRing S] {f : R →+* S}
    (s : L.Section) (u : L.Total f) :
    s.basicOpen.contains u.point ↔ IsUnit (u.coord s) := LineMod.Generates.iff_coord u.frame

namespace Section

variable [IsProper X.scheme.hom] (s : L.Section)

lemma eventually_extend_func (a : s.basicOpen.obj.Func) :
    ∀ᶠ n : ℕ in atTop, ∃ t : (L^n).Section,
      ∀ {S : Type} [CommRing S] {f : R →+* S} (u : (L^n).Total f) (h : s.basicOpen.contains u.point),
        u.coord t = s.basicOpen.obj.eval ⟨u.point,h⟩ a * u.coord (s.pow n) := by
  filter_upwards [s.eventually_extend (M := 1) (Sch.asSection a)] with n hn
  obtain ⟨v,hv⟩ := hn
  refine ⟨(Iso.lid _).sections v,fun u h => ?_⟩
  have e : v.app u.point =
      LineMod.tmul (M := 1) (s.basicOpen.obj.eval ⟨_,h⟩ a) ((s.pow n).app u.point) :=
    congrArg (fun t => t.app ⟨_,h⟩) hv
  erw [Total.coord,Iso.sections_app,e,Iso.lid_app,LineMod.lid_tmul,map_smul]
  rfl

lemma eventually_separate [s.basicOpen.obj.Aff] :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Type} [CommRing S] {f : R →+* S}
      (u v : (L^n).Total f), s.basicOpen.contains u.point →
      (∀ t, u.coord t = v.coord t) → u.point = v.point := by
  have : LocallyOfFiniteType s.basicOpen.obj.scheme.hom := by
    rw [← Over.w s.basicOpen.ι.scheme]; infer_instance
  obtain ⟨r,a,ha⟩ := s.basicOpen.obj.finite_coords
  filter_upwards [eventually_all.mpr (fun i => s.eventually_extend_func (a i)),
    eventually_gt_atTop 0] with n hn hpos
  intro S _ f u v hu e
  have h : IsUnit (u.coord (s.pow n)) := by
    rwa [← contains_basicOpen_coord,s.basicOpen_pow_pos n hpos]
  have hv : s.basicOpen.contains v.point := by
    rwa [← s.basicOpen_pow_pos n hpos,contains_basicOpen_coord, ← e]
  refine congrArg Subtype.val (ha ⟨_,hu⟩ ⟨_,hv⟩ (fun i => ?_))
  obtain ⟨t,ht⟩ := hn i
  exact h.mul_left_inj.mp (by rw [← ht,e,e,ht v hv])

end Section

def AffineCover (L : LineBundle X) : Prop :=
  ∀ p : X.scheme.left, ∃ s : L.Section, p ∈ s.basicOpen.opens ∧ s.basicOpen.obj.Aff

lemma veryAmple_affineCover (h : L.IsVeryAmpleClosed) : L.AffineCover := by
  intro p
  obtain ⟨s,hs⟩ := generated_iff_cover.mp h.separates.generated p
  exact ⟨_,hs,⟨s.basicOpen.isAffineOpen_opens.mp (h.isAffineOpen s)⟩⟩

lemma AffineCover.eventually_veryAmple [IsProper X.scheme.hom] (h : L.AffineCover) :
    ∀ᶠ n : ℕ in atTop, (L^n).IsVeryAmpleClosed := by
  choose s hs hA using h
  have hg : Generated s := (generated_iff_cover (L := L) (s := s)).mpr (fun p => ⟨p,hs p⟩)
  obtain ⟨I,hI⟩ := hg.exists_finite
  filter_upwards [eventually_all.mpr (fun i : I => (s i).eventually_separate),
    eventually_gt_atTop 0] with n hn hpos
  refine isVeryAmpleClosed_iff.mpr ⟨generated_iff_cover.mpr (fun p => ?_),fun u v e => ?_⟩
  · refine ⟨(s p).pow n,?_⟩
    rw [id_eq,Section.basicOpen_pow_pos _ n hpos]
    exact hs p
  · obtain ⟨i,hi⟩ := generated_iff_cover.mp hI (X.support u.point)
    exact hn i _ _ ((Sch.OpenSub.contains_local ..).mpr hi) e

lemma AffineCover.ample [IsProper X.scheme.hom] (h : L.AffineCover) :
    L.IsAmpleClosed := ((eventually_gt_atTop 0).and h.eventually_veryAmple).exists

lemma AffineCover.eventually_nontrivial [IsProper X.scheme.hom] (h : L.AffineCover)
    (p : X.scheme.left) (M : LineBundle X) :
    ∀ᶠ n : ℕ in atTop, Nontrivial (M * L^n).Section := by
  obtain ⟨s,hs,ha⟩ := h p
  obtain ⟨V,pv,hV⟩ := M.eventual_support s hs
  filter_upwards [hV] with n hn
  obtain ⟨t,ht⟩ := hn
  refine ⟨t,0,?_⟩
  intro e
  have hp := ht pv
  rw [e] at hp
  obtain ⟨_,_,_,x,rfl⟩ := Sch.exists_support_field p
  exact (Section.mem_basicOpen_field ..).mp ((Sch.OpenSub.contains_local ..).mpr hp) rfl

end LineBundle

variable {K : Type} [Field K]

/-! ## Projectivity via the parallelogram law -/

namespace AV

variable (A : AV K)

lemma integral_space : AlgebraicGeometry.IsIntegral A.scheme.left :=
  GeometricallyIntegral.isIntegral_of_isLocallyNoetherian A.scheme.hom

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.neg_isIso (G : GS K) : IsIso (-𝟙 G) :=
  ⟨⟨-𝟙 G,by simp,by simp⟩⟩

lemma exists_translate_pair [IsAlgClosed K] (p : A.scheme.left)
    (U : A.scheme.left.Opens) (hu : (U : Set A.scheme.left).Nonempty) :
    ∃ a : A.pts K, (A.translate a).scheme.left p ∈ U ∧
      (A.translate (-a)).scheme.left p ∈ U := by
  have := A.integral_space
  obtain ⟨x,hx⟩ := A.space.exists_support_specializes p
  let V := (A.translate x).scheme.left ⁻¹ᵁ U
  let i := (-𝟙 A.toGS)
  have : IsIso i.scheme.left := (GS.isIso_scheme_iff _).mpr (GS.neg_isIso _)
  have hv : (V : Set A.scheme.left).Nonempty :=
    hu.preimage (A.translate x).scheme.left.surjective
  obtain ⟨a,ha,ha'⟩ := DenseRange.exists_mem_open (Sch.dense_support (X := A.space))
    (V.isOpen.inter (i.scheme.left ⁻¹ᵁ V).isOpen)
    (nonempty_preirreducible_inter V.isOpen (i.scheme.left ⁻¹ᵁ V).isOpen hv (hv.preimage i.scheme.left.surjective))
  have aux (b : A.pts K) (hb : A.space.support b ∈ V) :
      (A.translate b).scheme.left p ∈ U := by
    apply (hx.map (A.translate b).scheme.left.continuous).mem_open U.isOpen
    rw [GS.translate_scheme,add_comm,← GS.translate_scheme]
    exact hb
  refine ⟨a,aux a ha,aux _ ?_⟩
  change A.pts K at a
  rw [show A.space.support (-a) = i.scheme.left (A.space.support a) from Sch.support_app i.space a]
  exact ha'

open LineBundle

lemma ample_ac [IsAlgClosed K] {L : LineBundle A.space} (s : L.Section)
    (hs : (s.basicOpen.opens : Set A.scheme.left).Nonempty) (hA : s.basicOpen.obj.Aff)
    (h : A.Cubical L.cl) : L.IsAmpleClosed := by
  suffices (L*L).AffineCover by
    refine IsAmpleClosed.of_pow 2 (by decide) (this.ample.of_cl_eq ?_)
    simp [two_smul]
  have haff := s.basicOpen.isAffineOpen_opens.mpr hA.scheme
  intro p
  obtain ⟨a,ha,hb⟩ := A.exists_translate_pair p _ hs
  let f := A.translate a
  let g := A.translate (-a)
  obtain ⟨e⟩ : Nonempty ((L.pull f * L.pull g).Iso (L*L)) :=
    cl_eq.mp (h.translate_add_neg a)
  let t := e.sections ((s.pull f).mul (s.pull g))
  have eq : t.basicOpen.opens = f.scheme.left ⁻¹ᵁ s.basicOpen.opens ⊓
      g.scheme.left ⁻¹ᵁ s.basicOpen.opens := by
    simp only [t,Section.basicOpen_sections,Section.basicOpen_mul,Section.basicOpen_pull,
      Sch.OpenSub.opens_inf,Sch.OpenSub.opens_pull]
  refine ⟨t,by rw [eq]; exact ⟨ha,hb⟩,⟨t.basicOpen.isAffineOpen_opens.mp ?_⟩⟩
  have : IsSeparated (Limits.terminal.from A.scheme.left) := by
    rw [← Limits.terminal.comp_from A.scheme.hom]
    infer_instance
  rw [eq]
  exact (haff.preimage _).inf (haff.preimage _)

theorem projective_saw (h : A.space.SeeSaw) :
    ∃ L : LineBundle A.space, L.IsVeryAmpleClosed := by
  let x : A.pts K := 0
  obtain ⟨L,s,hs,ha⟩ := h.divisorial (A.space.support x)
  suffices L.IsAmpleClosed by
    obtain ⟨_,_,hv⟩ := this
    exact ⟨_,hv⟩
  let f := algebraMap K (AlgebraicClosure K)
  apply IsAmpleClosed.of_bc f
  refine (A.bc f).ample_ac (s.bc f) ?_ ?_ ((A.cubical_saw h L.cl).bc f)
  · have hx := (s.basicOpen.contains_local x).mpr hs
    let y : (A.space.bc f).pts _ := A.space.map f rfl x
    exact ⟨_, ((s.bc f).basicOpen.contains_local y).mp (s.basicOpen.contains_map hx f rfl)⟩
  · change (s.basicOpen.bc f).obj.Aff
    rw [Sch.OpenSub.obj_bc]
    infer_instance

end AV

namespace LineBundle

lemma finite_of_ample_zero {L : LineBundle X} (h : L.IsAmpleClosed) (e : L.cl = 0) :
    IsFinite X.scheme.hom := by
  have := h.isProper
  obtain ⟨u⟩ := L.cl_eq_zero.mp e
  have ha := h.isAffineOpen u.frameSection
  rw [show u.frameSection.basicOpen = ⊤ from u.frameSection_isFrame,Sch.OpenSub.opens_top] at ha
  have : IsAffine (⊤ : X.scheme.left.Opens) := ha
  have := isAffine_of_isAffineHom X.scheme.left.topIso.inv
  exact IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance,inferInstance⟩

end LineBundle

namespace Biext
open GS Var

variable {G H : GS R}

lemma pull_diagonal (P : Biext G H) (u : G ⟶ H) (x : G.Var X) :
    x.pullCls (P.diagonal u).cl = pairCls x (push u x) P.line.cl := rfl

lemma diagonal_id (P : Biext G G) :
    (P.diagonal (𝟙 _)).cl = pairCls (gen G) (gen G) P.line.cl := rfl

/-- If a biextension has ample restriction along a graph, then
any closed subscheme sent to zero is finite. -/
lemma finite_of_diagonal (P : Biext G H) {u : G ⟶ H}
    (h : (P.diagonal u).IsAmpleClosed) (x : G.Var X)
    (hc : IsClosedImmersion x.mor.scheme.left) (hz : push u x = 0) :
    IsFinite X.scheme.hom := by
  refine LineBundle.finite_of_ample_zero (h.pull x.mor hc) ?_
  change x.pullCls (P.diagonal u).cl = 0
  rw [pull_diagonal,hz]
  exact P.biPrimitive.rightZero.pair x

end Biext

namespace AV
open LineBundle

variable {A : AV K} {L : LineBundle A.space}

lemma ample_symmetrization (h : L.IsAmpleClosed) :
    (L * L.pull (-𝟙 A.toGS).space).IsAmpleClosed := by
  have : IsIso (-𝟙 A.toGS).space := (Sch.isIso_scheme_iff _).mp
    ((GS.isIso_scheme_iff _).mpr (GS.neg_isIso _))
  exact h.mul (h.pull_iso _)

lemma ample_cross_diagonal (h : L.IsAmpleClosed) (hc : A.Cubical L.cl)
    {P : Biext A.toGS A.toGS} (hp : P.line.cl = A.crossCls L.cl) :
    (P.diagonal (𝟙 _)).IsAmpleClosed :=
  (ample_symmetrization h).of_cl_eq (by rw [Biext.diagonal_id,hp,hc.diagonal_cross]; rfl)

lemma exists_biext_ample_saw (hs : A.space.SeeSaw) :
    ∃ P : Biext A.toGS A.toGS, (P.diagonal (𝟙 _)).IsAmpleClosed := by
  obtain ⟨L,h⟩ := A.projective_saw hs
  have hc := A.cubical_saw hs L.cl
  obtain ⟨P,hp⟩ := (Biext.exists_iff _).mpr hc.biPrimitive
  exact ⟨P,ample_cross_diagonal h.isAmpleClosed hc hp⟩

end AV

/-! ## Putting it together -/

namespace AV

variable (A : AV K)

theorem seeSaw : A.space.SeeSaw :=
  have := A.integral_space
  ⟨inferInstance,inferInstance,A.space.onlyScalars_of_point (0 : A.pts K),
    Sch.divisorial_of_smooth,fun L => L.sections_finite_proper⟩

theorem cubical (p : A.space.Pics) : A.Cubical p :=
  A.cubical_saw A.seeSaw p

theorem biPrimitive_of_axes (B : AV K) {p : (A.space.prod B.space).Pics}
    (l : A.LeftZero B.toGS p) (r : A.RightZero B.toGS p) :
    A.BiPrimitive B.toGS p :=
  A.biPrimitive_of_axes_saw B A.seeSaw B.seeSaw l r

theorem exists_veryAmple : ∃ L : LineBundle A.space, L.IsVeryAmpleClosed :=
  A.projective_saw A.seeSaw

end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
