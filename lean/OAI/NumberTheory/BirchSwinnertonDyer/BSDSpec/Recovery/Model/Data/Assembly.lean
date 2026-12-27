module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data.Present
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data.Album
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadEmbedding
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Coordinator
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Projection
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProjectiveSaw
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data.Reduction
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadModelImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Component
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Lie


@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data

open CategoryTheory AlgebraicGeometry BSD.Common
open scoped nonZeroDivisors

variable {M : Data} {N : ℕ}

/-! ### Passing connectedness from the generic fiber -/

private lemma surjective_closed {R F : Type} [CommRing R] [Field F] {a : R →+* F}
    (ha : Function.Injective a) {X : Sch R} [Smooth X.scheme.hom] [IsProper X.scheme.hom]
    (u : X ⟶ X) (h : Surjective (u.bc a).scheme.left) :
    Surjective u.scheme.left := by
  have : IsProper (u.scheme.left ≫ X.scheme.hom) := by rw [Over.w]; infer_instance
  have := IsProper.of_comp u.scheme.left X.scheme.hom
  have incl : Set.range (X.bcProj a) ⊆ Set.range u.scheme.left := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := h.surj x
    exact ⟨X.bcProj a y,congr($((Sch.bcProj_naturality u a).symm) y)⟩
  exact ⟨fun x => closure_minimal incl u.scheme.left.isClosedMap.isClosed_range (dense_proj X ha x)⟩

private lemma connected {R F : Type} [CommRing R] [Field F] [CharZero F] {a : R →+* F} (ha : Function.Injective a)
    (G : GS R) [G.IsSmooth] [IsProper G.scheme.hom] [(G.bc a).GeomConnected] :
    G.GeomConnected := by
  obtain ⟨n,hn⟩ := Sch.exists_fiberDensity G.space
  apply GS.geomConnected_factorial hn
  refine surjective_closed ha _ ?_
  have := (G.bc a).nsmul_etale n.factorial (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr n.factorial_pos.ne'))
  exact GS.surjective_flat (n.factorial • 𝟙 (G.bc a) : G.bc a ⟶ G.bc a)

private lemma dimension_of_dense {R F : Type} [CommRing R] [Field F] {a : R →+* F}
    (ha : Function.Injective a)
    {X : Sch R} [Smooth X.scheme.hom] {n : ℕ}
    (h : SmoothOfRelativeDimension n (X.bc a).scheme.hom) :
    SmoothOfRelativeDimension n X.scheme.hom := by
  apply Sch.smooth_dim_of_finrank_tangent
  intro L _ b x
  let m := Module.finrank L (X.Tangent x)
  have xm := (X.dimensionOpen_support m x).mpr rfl
  obtain ⟨y,ym⟩ := (dense_proj X ha).exists_mem_open
    (X.dimensionOpen m).2 ⟨_,xm⟩
  have yn : (X.bcProj a) y ∈ X.dimensionOpen n :=
    (X.dimensionOpen_bc_iff n a).mpr h (show y ∈ _ from True.intro)
  obtain ⟨L',_,c,z,hz⟩ := Sch.exists_support_field ((X.bcProj a) y)
  exact ((X.dimensionOpen_support m z).mp (hz.symm ▸ ym)).symm.trans
    ((X.dimensionOpen_support n z).mp (hz.symm ▸ yn))

lemma of_generic {R F : Type} [CommRing R] [Field F] [CharZero F] {a : R →+* F}
    (ha : Function.Injective a) {G : GS R} [G.IsSmooth] [h : IsProper G.scheme.hom] {n}
    (g : (G.bc a).AbDim n) : G.AbDim n := by
  have := g.connected
  exact ⟨dimension_of_dense ha (X := G.space) g.smoothDim,h,connected ha _⟩

/-! ### The certificate is sound and complete -/

variable {G : GS (Base N)}

structure Presents (M : Data) (t : Table) (G : GS (Base N)) : Prop where
  ab : G.AbDim M.g
  printed : M.Printed N t
  write : ∃ b : M.Shape G.space, b.Matches t (slot N)

lemma existsGeneric (hn : 0 < N) : Nonempty (Base N →+* ℚ) :=
  let ⟨a,_⟩ := exists_base_hom (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'))
  ⟨a⟩

theorem Valid.ab {c} (h : M.Valid N c) (b : M.Shape G.space) :
    G.AbDim M.g := by
  have := base_domain h.1
  have hs := b.smooth h.certified.atlas (slot_mul N)
  have : G.IsSmooth :=
    ⟨_,SmoothOfRelativeDimension.smooth M.g G.space.scheme.hom⟩
  have := b.proper
  obtain ⟨a⟩ := existsGeneric h.1
  have := (b.bc a).generic h.certified (slot_sent a)
  have : (G.bc a).GeomConnected :=
    ⟨_,Sch.geomConnected_of_rat (0 : (G.bc a).pts ℚ)⟩
  exact ⟨hs,b.proper,connected (slot_injective a) _⟩

theorem Valid.realized {c} (h : M.Valid N c) :
    ∃ G : GS (Base N), M.Presents c.1 G := by
  obtain ⟨X,⟨b⟩⟩ := M.exists_shape (Base N)
  have := base_domain h.1
  have := b.smooth h.certified.atlas (slot_mul N)
  have := SmoothOfRelativeDimension.smooth M.g X.scheme.hom
  have := base_principal (N := N)
  obtain ⟨p,w⟩ := groupTest_iff.mp h.2.2.1
  exact ⟨b.group w,h.ab b,p,b,b.matches_group w⟩

variable {t : Table}

theorem Presents.valid (h : M.Presents t G) (hn : 0 < N) (he : 2 ∣ N) :
    ∃ A r, M.Valid N (t,A,r) := by
  obtain ⟨b,hb⟩ := h.write
  have := h.ab.smoothDim
  have := h.ab.isSmooth
  have := h.ab.connected
  have := SmoothIntegral.geomIntegral G.scheme.hom
  obtain ⟨A,r,ha,hp,hm⟩ := b.certified hn
  exact ⟨A,r,hn,he,groupTest_iff.mpr ⟨h.printed,hb.works⟩,ha,hp,hm⟩

theorem presents {g : ℕ} (hn : 0 < N) (h : G.AbDim g) (p : Embeddable G.space) :
    ∃ (M : Data) (t : Table), M.g = g ∧ M.Presents t G := by
  have := base_domain hn
  have := base_principal (N := N)
  have := h.isSmooth
  have := h.connected
  obtain ⟨M,t,b,rfl,hp,hb⟩ := present p g
  exact ⟨M,t,rfl,h,hp,b,hb⟩

/-! ### Showing this group on the generic fiber -/

section printed

variable (a : Base N →+* ℚ)

private def land : Base N →+* K := (algebraMap ℚ K).comp a

private lemma land_ink (c : Ink) :
    algebraMap ℚ K (ink (N:ℚ)⁻¹ c) = ink (land a (slot N)) c := by
  rw [← eq_inv_of_mul_eq_one_left (slot_sent a)]
  exact map_ink ..

private lemma Printed.base (h : M.Printed N t) :
    (M.base : M.Tuple K) = M.start t (land a (slot N)) := by
  funext i
  rw [Data.base,h.1,List.getElem?_map,start,List.getD_eq_getElem?_getD]
  cases t.1[i.val]? with
  | none => simp [ink]
  | some c => exact land_ink a c

private lemma printed_chart (c : LC) (x y : M.Tuple K) :
    M.run (chartQ N c) x y = M.formula (land a (slot N)) c x y := by
  funext i
  rw [run,formula,chartQ,List.getElem?_map,List.getD_eq_getElem?_getD]
  cases c[i.val]? with
  | none => rfl
  | some s =>
    simp only [Option.map_some,Option.getD_some,List.map_map,ofDegree,List.filter_map,evalTerms,Function.comp_def,land_ink a]

lemma Presents.displays (h : M.Presents t G) : M.Displays (G.bc a).spec := by
  obtain ⟨b,hb⟩ := h.write
  refine ⟨{
    coords := fun x v => (b.bc a).coords x v
    image := (b.bc a).range_coords _
    exists_local := (b.bc a).local_coords
    separates := fun hx hy => Shape.coords.same hx hy
    natural := fun _ hi _ _ hx => Shape.coords.map hx _ hi
    zero := ?_
    subtract := ?_ }⟩
  · rw [h.printed.base a]
    exact hb.identity (land a)
  · intro x y v w hv hw
    change b.coords (f := land a) x v at hv
    change b.coords (f := land a) y w at hw
    rw [h.printed.2]
    constructor
    · obtain ⟨c,hc,hn⟩ := hb.cover (land a) hv.ok hw.ok
      exact ⟨_,List.mem_map.mpr ⟨c,hc,rfl⟩,by rwa [printed_chart a]⟩
    · intro d hd
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
      rw [printed_chart a]
      exact fun ne => hb.subtract hv hw ⟨hv.ok,hw.ok,ne,c,hc,rfl⟩

end printed

lemma Displays.iso {H H' : GS ℚ} (h : M.Displays H.spec) (e : H' ≅ H) :
    M.Displays H'.spec := by
  obtain ⟨D⟩ := h
  have bij {S : Type} [CommRing S] (f : ℚ →+* S) : Function.Bijective (e.hom.app f) :=
    (GS.isIso_iff_app e.hom).mp inferInstance f
  refine ⟨{
    coords := fun x v => D.coords (e.hom.app _ x) v
    image := fun v => ((bij _).2.exists).symm.trans (D.image v)
    exists_local := fun _ => D.exists_local _
    separates := fun hx hy => (bij _).1.eq_iff.symm.trans (D.separates hx hy)
    natural := ?_
    zero := ?_
    subtract := ?_ }⟩
  · intro S R _ _ _ _ f hf t x hx
    change D.coords (e.hom.app _ (H'.map _ _ t)) _
    rw [e.hom.naturality]
    exact D.natural f hf hx
  · change D.coords (e.hom.app _ 0) _
    rw [map_zero]
    exact D.zero
  · intro x y v w hv hw
    rw [map_sub]
    exact D.subtract hv hw

/-! ### Entry at any positive even level -/

def GenericFiber (G : GS (Base N)) (T : Target) : Prop :=
  ∃ a, Nonempty (G.bc a ≅ T.av.av.toGS)

/-- Extends projectively at this level. -/
def Regional (N : ℕ) (T : Target) : Prop :=
  ∃ G : GS (Base N), G.AbDim T.g ∧ Embeddable G.space ∧ GenericFiber G T

private lemma dimension (T : Target) : T.av.av.dim = T.g :=
  (Abelian.lieBasis_iff _ _).mp ⟨T.X.b⟩

private lemma targetOfAV (A : AV ℚ) : ∃ T : Target, T.av.av.toGS = A.toGS := by
  obtain ⟨T,hT⟩ := exists_target _ A.spec_isAV
  exact ⟨T,congrArg (fun X : {B : Abelian.Points ℚ // B.IsAV} => X.2.av.toGS)
    (show (⟨T.A,T.av⟩ : {B : Abelian.Points ℚ // B.IsAV}) = ⟨A.spec,A.spec_isAV⟩
      from Subtype.ext hT)⟩

theorem Presents.entry (h : M.Presents t G) (hn : 0 < N) (he : 2 ∣ N)
    {T : Target} (ht : GenericFiber G T) : Regional N T ∧ M.Entry N T := by
  obtain ⟨a,⟨e⟩⟩ := ht
  have dim : M.g = T.g :=
    ((h.ab.bc a).of_iso e.symm).dim.symm.trans (dimension T)
  obtain ⟨b,_⟩ := h.write
  have := h.ab.isSmooth
  have := h.ab.connected
  have := h.ab.proper
  obtain ⟨bound,count⟩ := M.of_abelian_scheme T N hn a G e (fun _ _ _ => b.count_eq)
  exact ⟨⟨G,dim ▸ h.ab,b.embeddable,a,⟨e⟩⟩,he,bound,
    ⟨(h.displays a).iso e.symm,dim⟩,count⟩

theorem Valid.entry {c} (h : M.Valid N c) : ∃ T, Regional N T ∧ M.Entry N T := by
  obtain ⟨G,p⟩ := h.realized
  obtain ⟨a⟩ := existsGeneric h.1
  obtain ⟨T,hT⟩ := targetOfAV ⟨G.bc a,(p.ab.bc a).isAV⟩
  exact ⟨T,p.entry h.1 h.2.1 ⟨a,⟨eqToIso hT.symm⟩⟩⟩

theorem Regional.entry {T : Target} (r : Regional N T) (hn : 0 < N) (he : 2 ∣ N) :
    ∃ (M : Data) (c : Cert), M.Valid N c ∧ M.Entry N T := by
  obtain ⟨G,h,p,ht⟩ := r
  obtain ⟨M,t,_,hp⟩ := presents hn h p
  obtain ⟨_,_,hv⟩ := hp.valid hn he
  exact ⟨M,_,hv,(hp.entry hn he ht).2⟩

/-! ### Eventual availability -/

open LineBundle in
private lemma projective (A : AV ℚ) : Embeddable A.space := by
  obtain ⟨_,h⟩ := A.exists_veryAmple
  obtain ⟨n,_,hs⟩ := h.exists_separates
  cases n with
  | zero =>
    obtain ⟨i,-⟩ := Generated.exists_spansAt hs.generated (0 : A.pts ℚ)
    exact Fin.elim0 i
  | succ n =>
    exact ⟨n,_,hs.closed⟩

theorem exists_regional (T : Target) :
    ∃ N : ℕ, 0 < N ∧ 2 ∣ N ∧ Regional N T := by
  obtain ⟨n,i,hi⟩ := projective T.av.av
  obtain ⟨N,_,hn,he,G,e,u,h,hu,_⟩ := exists_loc_even
    ((RingNet.locNet ℚ ℤ⁰).eventually_projective T.av.av.toGS i)
  exact ⟨N,hn,he.two_dvd,G,(dimension T) ▸ h,⟨n,u,hu⟩,_,⟨e⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data
