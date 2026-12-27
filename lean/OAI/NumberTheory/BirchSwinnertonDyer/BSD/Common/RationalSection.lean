module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Rational
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BasicOpen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineEval
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.VectorProperties

/-!
# Rational sections of line bundles

On integral X, use the fiber over X.eta. Regularity at every point
(characterized simply using fiber at `X.localPt p`) is equivalent to being
the image of a global section.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory

namespace BSD.Common

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

namespace LineMod.Frame

variable {M N : LineMod R} (e f g : M.Frame) (e' f' : N.Frame)

theorem ratio_val : (e.ratio f : R) = f.coord e.val := rfl

theorem ratio_self : e.ratio e = 1 := Units.ext e.coord_val

theorem ratio_inv : (e.ratio f)⁻¹ = f.ratio e := Units.ext rfl

theorem ratio_trans : e.ratio f * f.ratio g = e.ratio g := by
  rw [eq_ratio_iff, SemigroupAction.mul_smul, ratio_smul, ratio_smul]

theorem ratio_map (a : M.LEq N) : (e.map a).ratio (f.map a) = e.ratio f :=
  Units.ext (f.coord_map a e.val)

theorem ratio_mul :
    (e.mul e').ratio (f.mul f') = (e.ratio f) * (e'.ratio f') :=
  Units.ext (f.coord_mul f' e.val e'.val)

theorem ratio_frame {P : LineMod S} {i : R →+* S} (u : Trans i M P) :
    (u.frame e).ratio (u.frame f) =
      Units.map i.toMonoidHom (e.ratio f) :=
  Units.ext (u.coord f e.val).symm

theorem ratio_dual : e.dual.ratio f.dual = (e.ratio f)⁻¹ := by
  rw [ratio_inv]
  exact Units.ext ((f.dual_coord _).trans (e.pair_dual _))

theorem ratio_smul_left (a : Rˣ) : (a • e).ratio f = a * e.ratio f := by
  symm
  rw [eq_ratio_iff, SemigroupAction.mul_smul, ratio_smul]

def ofNe {K : Type} [Field K] {P : LineMod K} (x : P) (hx : x ≠ 0) : P.Frame :=
  ⟨x,(P.isFrame_field x).mpr hx⟩

end LineMod.Frame

namespace LineBundle

variable {X : Sch R} [AlgebraicGeometry.IsIntegral X.scheme.left]
  {L M : LineBundle X} {p : X.scheme.left}

def germFF (L : LineBundle X) (p : X.scheme.left) :
    LineMod.Trans (X.stalkFF p).toRingHom (L.fiber (X.localPt p)) (L.fiber X.eta) :=
  L.map _ (X.stalkFF p).comp_algebraMap (X.map_stalkFF p)

theorem germFF_injective (L : LineBundle X) (p : X.scheme.left) :
    Function.Injective (L.germFF p) := by
  intro a b h
  let f : (L.fiber (X.localPt p)).Frame := Classical.ofNonempty
  apply f.coord.injective
  apply X.stalkFF_injective p
  exact ((L.germFF p).coord f a).trans (h ▸ ((L.germFF p).coord f b).symm)

theorem Section.germFF_app (s : L.Section) (p : X.scheme.left) :
    L.germFF p (s.app (X.localPt p)) = s.app X.eta :=
  s.naturality _ _ _

/-- Regularity at a point. -/
def RegularAt (x : L.fiber X.eta) (p : X.scheme.left) : Prop :=
  x ∈ Set.range (L.germFF p)

def rationalCoord (e : (L.fiber (X.localPt p)).Frame) :
    L.fiber X.eta ≃ₗ[X.ff] X.ff :=
  ((L.germFF p).frame e).coord

theorem rationalCoord_germFF (e : (L.fiber (X.localPt p)).Frame) (a) :
    rationalCoord e (L.germFF p a) = X.stalkFF p (e.coord a) :=
  ((L.germFF p).coord e a).symm

theorem regularAt_iff_coord (x : L.fiber X.eta) (e : (L.fiber (X.localPt p)).Frame) :
    RegularAt x p ↔ Sch.RegularFnAt (rationalCoord e x) p := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_,(rationalCoord_germFF e z).symm⟩
  · rintro ⟨a,h⟩
    refine ⟨e.coord.symm a,(rationalCoord e).injective ?_⟩
    rw [rationalCoord_germFF, LinearEquiv.apply_symm_apply, h]

variable {x : L.fiber X.eta}

private theorem vector_map (z : L.fiber (X.localPt p)) :
    L.vectors.mapPts (X.stalkFF p) ⟨X.localPt p,z⟩ =
      ⟨X.eta,L.germFF p z⟩ :=
  L.mapVec_mk _ _ _ z

private theorem regularAt_iff_extends :
    RegularAt x p ↔ Sch.ExtendsAt (𝟙 X) L.vectorProj ⟨X.eta,x⟩ p := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_,vector_map z,rfl⟩
  · rintro ⟨⟨q,z⟩,m,rfl⟩
    exact ⟨_, (VecRaw.mk.inj ((vector_map (p := p) z).symm.trans m)).2.eq⟩

theorem isOpen_regularAt (x : L.fiber X.eta) :
    IsOpen {p | RegularAt x p} := by
  simp only [regularAt_iff_extends]
  exact Sch.ExtendsAt.isOpen

theorem regularAt_generic (x : L.fiber X.eta) :
    RegularAt x (genericPoint _) :=
  regularAt_iff_extends.mpr (Sch.ExtendsAt.generic rfl)

theorem exists_section_iff :
    (∃ s : L.Section, s.app X.eta = x) ↔ ∀ p, RegularAt x p := by
  constructor
  · rintro ⟨s,rfl⟩ p; exact ⟨_, s.germFF_app p⟩
  · intro h
    obtain ⟨f,k,e⟩ := Sch.ExtendsAt.exists_hom (regularAt_iff_extends.mp <| h ·)
    obtain ⟨s,rfl⟩ := L.exists_vectorLift k
    exact ⟨s,(VecRaw.mk.inj e).2.eq⟩

theorem eval_eta_injective (L : LineBundle X) :
    Function.Injective (L.evalSection X.eta) := by
  intro s t h
  apply Section.hom_injective
  exact Sch.hom_ext_eta_rel L.vectorProj (by simp) (congrArg (VecRaw.mk X.eta) h)

theorem Section.ext_eta {s t : L.Section} (h : s.app X.eta = t.app X.eta) :
    s = t :=
  L.eval_eta_injective h

theorem Section.eta_ne_zero {s : L.Section} (h : s ≠ 0) : s.app X.eta ≠ 0 :=
  fun e => h (Section.ext_eta e)

theorem on_open_iff (P : X.OpenSub) (a : P.contains X.eta) :
    (∃ s : (L.pull P.ι).Section,
      s.app (f := algebraMap R X.ff) ⟨X.eta,a⟩ = x) ↔ ∀ p ∈ P.opens, RegularAt x p := by
  constructor
  · rintro ⟨s,rfl⟩ p hp
    exact regularAt_iff_extends.mpr
      (Sch.ExtendsAt.of_open P a (L.vectorLift P.ι s) (by simp) rfl hp)
  · intro h
    obtain ⟨f,k,e⟩ := Sch.ExtendsAt.exists_on P a (fun p hp => regularAt_iff_extends.mp (h p hp))
    rw [Category.comp_id] at k
    obtain ⟨s,rfl⟩ := L.exists_vectorLift k
    exact ⟨s,(VecRaw.mk.inj e).2.eq⟩

/-- Being a basis at p for a rational section. -/
def BasisAt (x : L.fiber X.eta) (p : X.scheme.left) : Prop :=
  ∃ e : (L.fiber (X.localPt p)).Frame, L.germFF p e.val = x

theorem BasisAt.regularAt (h : BasisAt x p) : RegularAt x p :=
  h.elim fun _ e => ⟨_,e⟩

theorem basisAt_germFF (z : L.fiber (X.localPt p)) :
    BasisAt (L.germFF p z) p ↔ (L.fiber (X.localPt p)).IsFrame z := by
  simp only [BasisAt, (L.germFF_injective p).eq_iff, LineMod.isFrame_iff_exists]

theorem Section.basisAt_iff (s : L.Section) :
    BasisAt (s.app X.eta) p ↔ p ∈ s.basicOpen.opens := by
  rw [← s.germFF_app p, basisAt_germFF, ← Sch.OpenSub.contains_localPt]
  rfl

theorem Section.isFrame_iff_basisAt (s : L.Section) :
    s.IsFrame ↔ ∀ p, BasisAt (s.app X.eta) p := by
  simp only [Section.basisAt_iff, Section.IsFrame,
    ← Sch.OpenSub.opens_injective.eq_iff, Sch.OpenSub.opens_top]
  exact ⟨fun h p => by rw [h]; trivial, fun h => top_unique (fun p _ => h p)⟩

theorem basisAt_frame_iff
    (e : (L.fiber X.eta).Frame) :
    BasisAt e.val p ↔ RegularAt e.val p ∧ RegularAt (L := L⁻¹) e.dual.val p := by
  constructor
  · intro h
    refine ⟨h.regularAt, ?_⟩
    obtain ⟨f,hf⟩ := h
    have k : (L.germFF p).frame f = e := LineMod.Frame.ext hf
    rw [← k, ← (L.germFF p).dual_frame]
    exact ⟨f.dual.val,rfl⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    have h : (L.fiber (X.localPt p)).pair y x = 1 := by
      apply X.stalkFF_injective p
      rw [map_one]
      have t := (L.germFF p).pair_dual y x
      change (L.fiber X.eta).pair ((L⁻¹).germFF p y) (L.germFF p x) = _ at t
      rw [hx, hy, e.pair_dual, e.coord_val] at t
      exact t.symm
    obtain ⟨f,rfl⟩ := LineMod.Frame.of_pair h
    exact ⟨f,hx⟩

theorem BasisAt.ne_zero (h : BasisAt x p) : x ≠ 0 := by
  obtain ⟨e,rfl⟩ := h
  exact ((L.fiber X.eta).isFrame_field _).mp ((L.germFF p).frame e).spans

theorem isOpen_basisAt (x : L.fiber X.eta) :
    IsOpen {p | BasisAt x p} := by
  by_cases hx : x = 0
  · convert isOpen_empty
    exact Set.eq_empty_iff_forall_notMem.mpr (fun _ h => BasisAt.ne_zero h hx)
  · change IsOpen {p | BasisAt (LineMod.Frame.ofNe x hx).val p}
    simp only [basisAt_frame_iff]
    exact (isOpen_regularAt _).inter (isOpen_regularAt _)

theorem basisAt_generic (h : x ≠ 0) : BasisAt x (genericPoint _) :=
  (basisAt_frame_iff (LineMod.Frame.ofNe x h)).mpr ⟨regularAt_generic _, regularAt_generic _⟩

section Pull
variable {Y : Sch R} [AlgebraicGeometry.IsIntegral Y.scheme.left]
  (i : Y ⟶ X) [IsDominant i.scheme.left]
  {q : Y.scheme.left}

def pullFF (L : LineBundle X) :
    LineMod.Trans i.ffMap.toRingHom (L.fiber X.eta) ((L.pull i).fiber Y.eta) :=
  L.map _ i.ffMap.comp_algebraMap i.map_ffMap

def pullGerm (L : LineBundle X) (h : i.scheme.left q = p) :
    LineMod.Trans (i.stalkMap h).toRingHom (L.fiber (X.localPt p)) ((L.pull i).fiber (Y.localPt q)) :=
  L.map _ (i.stalkMap h).comp_algebraMap (i.map_stalkMap h)

theorem Section.pullFF_eta (s : L.Section) :
    L.pullFF i (s.app X.eta) = (s.pull i).app Y.eta :=
  s.naturality _ _ _

omit [AlgebraicGeometry.IsIntegral X.scheme.left] in
theorem map_congr_ring {f : R →+* S} {g : R →+* T} {z : X.pt f} {y : X.pt g}
    {a b : S →+* T} (k : a = b)
    {ha : a.comp f = g} {hb : b.comp f = g} {ea : X.map a ha z = y} {eb : X.map b hb z = y}
    (x : L.fiber z) :
    L.map a ha ea x = L.map b hb eb x := by subst b; rfl

theorem pullFF_germ (h : i.scheme.left q = p) (z : L.fiber (X.localPt p)) :
    L.pullFF i (L.germFF p z) = (L.pull i).germFF q (L.pullGerm i h z) := by
  unfold pullFF germFF pullGerm pull
  simp only [L.map_map]
  exact map_congr_ring (congrArg AlgHom.toRingHom (i.stalkFF_stalkMap h).symm) _

theorem pullFF_coord (h : i.scheme.left q = p) (x : L.fiber X.eta)
    (e : (L.fiber (X.localPt p)).Frame) :
    rationalCoord ((L.pullGerm i h).frame e) (L.pullFF i x) = i.ffMap (rationalCoord e x) := by
  have a : (L.pullFF i).frame ((L.germFF p).frame e) =
      ((L.pull i).germFF q).frame ((L.pullGerm i h).frame e) :=
    LineMod.Frame.ext (pullFF_germ i h _)
  unfold rationalCoord
  rw [← a]
  exact ((L.pullFF i).coord _ _).symm

theorem RegularAt.pull (k : RegularAt x p) (h : i.scheme.left q = p) :
    RegularAt (L.pullFF i x) q :=
  k.elim fun z e => ⟨_, e ▸ (pullFF_germ i h z).symm⟩

theorem BasisAt.pull (k : BasisAt x p) (h : i.scheme.left q = p) :
    BasisAt (L.pullFF i x) q :=
  k.elim fun e a => ⟨(L.pullGerm i h).frame e, a ▸ (pullFF_germ i h e.val).symm⟩

end Pull

/-- To identify isomorphisms it suffices to check on a rational frame. -/
theorem Iso.ext_one_eta {a b : Iso L M} (e : (L.fiber X.eta).Frame)
    (h : a.app X.eta e.val = b.app X.eta e.val) : a = b := by
  have he (z : L.fiber X.eta) : a.app X.eta z = b.app X.eta z := by
    rw [← e.coord_smul_val z, map_smul, map_smul, h]
  have hg (p : X.scheme.left) (z : L.fiber (X.localPt p)) :
      a.app (X.localPt p) z = b.app (X.localPt p) z := by
    apply M.germFF_injective p
    rw [germFF, a.naturality, b.naturality, he]
  have hl {S : Type} [CommRing S] [IsLocalRing S] {f : R →+* S}
      (x : X.pt f) (z : L.fiber x) : a.app x z = b.app x z := by
    obtain ⟨i,k,m,-⟩ := Sch.exists_map_localPt_of_eq (x := x) rfl
    induction z using (L.map i k m).ind with
    | map z => rw [← a.naturality, ← b.naturality, hg]
    | zero => simp
    | add _ _ h k => rw [map_add, map_add, h, k]
    | smul _ _ h => rw [map_smul, map_smul, h]
  apply Iso.ext
  intro S _ f x z
  apply fiber_ext_local
  intro T _ _ i
  rw [a.naturality, b.naturality, hl]

end LineBundle
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
