module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Spec
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Degree
public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Regular
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.NumberTheory.Transcendence.Geo.Proj.Segre
import OAI.NumberTheory.Transcendence.Geo.Proj.Normalization
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import OAI.NumberTheory.Transcendence.Geo.Point.Aff
import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.RatComp

/-!
# Boundedness of torsion in Pic

Only finitely many classes modulo algebraic equivalence, so some
uniform multiple is algebraically trivial.

By uniform regularity (`Regular`), one twist makes all torsion lines
globally generated. Then products of generating systems for the
twisted line and twisted inverse give a generating system for a fixed
line, with associated morphism landing in the Segre. Conversely,
from the morphism we recover the twisted line. Parametrizing morphisms
of this kind gives a finite type family containing all torsion classes,
and we conclude by finiteness of its connected components.

`Bounded`: code substantially copied/adapted from
`OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Kernel` (itself using some other seed
snippets); not importing all its dependencies. Using our own Pic
classes and finite generation APIs.
-/

noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

open Limits

namespace Bounded

variable {k : Type} [Field k] {X T T' : SchFT k}

variable (X)

theorem slice_comp {T' : SchFT k} (t : star k ⟶ T) (f : T ⟶ T') :
    slice X t ≫ SFT.prodMap (𝟙 _) f = slice X (t ≫ f) :=
  SFT.prod_ext (by simp [slice]) (by simp [slice])

/-- Parameterized by a finite type k-family. -/
def Maps (P : Scheme.{0}) (C : (X.X ⟶ P) → Prop) : Prop :=
  ∃ (T : SchFT k) (f : (X.prod T).X ⟶ P), ∀ g, C g →
    ∃ t : star k ⟶ T, (slice X t).hom ≫ f = g

def Along (W : Set (X.prod T).X) : Set T.X :=
  ((SFT.snd X T).hom '' Wᶜ)ᶜ

theorem mapsInto (W : Set (X.prod T).X) (q : T' ⟶ T)
    (h : ∀ t, q.hom t ∈ Along X W) (z) :
    (SFT.prodMap (𝟙 X) q).hom z ∈ W := by
  by_contra hn
  refine h ((SFT.snd X T').hom z) ⟨_, hn, ?_⟩
  simp only [← Scheme.Hom.comp_apply, ← SFT.comp_hom]
  simp

theorem of_slice (W : Set (X.prod T).X) (t : star k ⟶ T)
    (h : ∀ x, (slice X t).hom x ∈ W) (y) : t.hom y ∈ Along X W := by
  have pb : IsPullback (slice X t).hom X.π (SFT.snd X T).hom t.hom := by
    refine .of_right ?_ ?_ (X.prod_pb T)
    · rw [← SFT.comp_hom, slice, SFT.pair_fst, t.over]
      exact IsPullback.of_horiz_isIso (by simp)
    · rw [← SFT.comp_hom, slice, SFT.pair_snd]; rfl
  rintro ⟨x, hx, e⟩
  obtain ⟨u, rfl, -⟩ := Scheme.exists_preimage_of_isPullback pb x y e
  exact hx (h u)

open Scheme.IdealSheafData

theorem inKer {Y P : Scheme.{0}} [IsReduced Y] (f : Y ⟶ P) (I : P.IdealSheafData)
    (h : ∀ y, f y ∈ I.support) : I ≤ f.ker := by
  rw [← map_bot, le_map_iff_comap_le, le_bot_iff, ← support_eq_top_iff, support_comap]
  exact top_unique fun y _ => h y

variable {X}

local instance [Smooth X.π] : Smooth (SFT.snd X T).hom :=
  MorphismProperty.of_isPullback (P := @Smooth) (X.prod_pb T) inferInstance

theorem Maps.closed [Smooth X.π] {P Q : Scheme.{0}} {C : (X.X ⟶ P) → Prop}
    (h : Maps X P C) (i : Q ⟶ P) [IsClosedImmersion i] :
    Maps X Q (fun g => C (g ≫ i)) := by
  obtain ⟨T, f, h⟩ := h
  let W := f ⁻¹' (i.ker.support : Set P)
  have hopen : IsOpen Wᶜ := (i.ker.support.isClosed.preimage f.continuous).isOpen_compl
  let I := vanishingIdeal (X := T.X) ⟨Along X W,
    ((SFT.snd X T).hom.isOpenMap _ hopen).isClosed_compl⟩
  have hI : (I.support : Set T.X) = Along X W := coe_support_vanishingIdeal _
  have hq (t) : (T.closedImm I).hom t ∈ Along X W := by
    rw [← hI, ← range_subschemeι]
    exact ⟨t, rfl⟩
  have : IsReduced (T.closedSub I).X := inferInstanceAs (IsReduced I.subscheme)
  have := Smooth.isReduced (SFT.snd X (T.closedSub I)).hom
  have hk := inKer ((SFT.prodMap (𝟙 X) (T.closedImm I)).hom ≫ f) i.ker
    (mapsInto X W _ hq)
  refine ⟨_, IsClosedImmersion.lift i _ hk, fun g hg => ?_⟩
  obtain ⟨t, ht⟩ := h _ hg
  have : IsReduced (star k).X := inferInstanceAs (IsReduced (Sp k))
  have ht' : I ≤ t.hom.ker := by
    apply inKer
    change ∀ y, t.hom y ∈ (I.support : Set T.X)
    rw [hI]
    apply of_slice
    intro x
    change f ((slice X t).hom x) ∈ (i.ker.support : Set P)
    rw [← Scheme.Hom.comp_apply, ht, i.support_ker]
    exact subset_closure ⟨_, rfl⟩
  refine ⟨t.closedLift I ht', ?_⟩
  rw [← cancel_mono i, Category.assoc, IsClosedImmersion.lift_fac, ← Category.assoc,
    ← SFT.comp_hom, slice_comp, SFT.Hom.closedLift_imm, ht]

section
variable (X) [IsProjective X.π]

theorem span (H : X.X.Line) :
    ∃ (ι : Type) (_ : Fintype ι) (b : ι → X.X.Raw),
      (∀ j, H.Reg (b j)) ∧
      ∀ s, H.Reg s → ∃ c : ι → k, ∑ j, X.π.spCoord (c j) * b j = s := by
  let := Module.compHom H.toMod.Sections X.π.spSections
  have := IsProjective.isProper X.π
  have : Module.Finite k H.toMod.Sections := H.fp.finite_sections X.π
  let r : H.toMod.Sections →+ X.X.Raw :=
    ⟨⟨fun s x => s x (), rfl⟩, fun _ _ => rfl⟩
  let b := Module.finBasis k H.toMod.Sections
  refine ⟨_, inferInstance, fun j => r (b j),
    fun j => LineBundle.toMod_global.mp (b j).isGlobal, fun s hs => ?_⟩
  let u := H.toMod.sheets.mkGlobal s (LineBundle.toMod_global.mpr hs)
  refine ⟨b.repr u, ?_⟩
  change ∑ j, r ((b.repr u j) • b j) = s
  rw [← map_sum, b.sum_repr]
  rfl

theorem sections (H : X.X.Line) (κ : Type) [Finite κ] :
    ∃ (T : SchFT k) (s : κ → (X.prod T).X.Raw),
      (∀ i, ((SFT.fst X T).hom.lineMap H).Reg (s i)) ∧
      ∀ u : κ → _, (∀ i, H.Reg (u i)) → ∃ t, ∀ i, (slice X t).hom.rawMap (s i) = u i := by
  obtain ⟨ι, _, b, hb, h⟩ := span X H
  let R := MvPolynomial (κ × ι) k
  let T := SFT.aff k R
  let p := (SFT.fst X T).hom
  let q : (X.prod T).X ⟶ Sp R := (SFT.snd X T).hom
  refine ⟨T, fun i => ∑ j, q.spCoord (MvPolynomial.X (i, j)) * p.rawMap (b j),
    fun i => LineBundle.reg_sum (fun j _ =>
      ((hb j).pull p).left_mul' (q.regAt_spCoord _)),
    fun u hu => ?_⟩
  choose c hc using fun i => h _ (hu i)
  let a : R →ₐ[k] k := MvPolynomial.aeval (fun ij => c ij.1 ij.2)
  let t : star k ⟶ T := ⟨Sp.map a.toRingHom, by
    change Sp.map _ ≫ Sp.map (algebraMap k R) = 𝟙 _
    rw [← Sp.map_comp]
    rw [show a.toRingHom.comp (algebraMap k R) = RingHom.id _ from
      RingHom.ext fun x => a.commutes x, Sp.map_id]⟩
  have hp : (slice X t).hom ≫ p = 𝟙 _ := by simp [p, slice]
  have hq : (slice X t).hom ≫ q = X.π ≫ Sp.map a.toRingHom := by
    unfold q
    rw [← SFT.comp_hom, slice, SFT.pair_snd]; rfl
  refine ⟨t, fun i => ?_⟩
  rw [map_sum, ← hc]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, ← Scheme.Hom.comp_spCoord, hq, Scheme.Hom.spCoord_comp_map,
    ← RingHom.comp_apply _ p.rawMap, ← Scheme.Hom.comp_rawMap, hp]
  simp [a, R]

theorem systems (H : X.X.Line) (κ : Type) [Finite κ] :
    Maps X (PSpace κ) (fun g => ∃ s, H.Generates s ∧ PSpace.HasCoords g s) := by
  obtain ⟨T, s, hs, h⟩ := sections X H κ
  let W := {z | ∃ i, IsUnit (s i z)}
  have hopen : IsOpen W := by
    simp only [W, Set.ofPred_exists]
    refine isOpen_iUnion fun i => ?_
    simp only [← (hs i).mem_unitOpen]
    exact ((X.prod T).X.unitOpen (s i)).isOpen
  have := IsProjective.isProper X.π
  have : IsProper (SFT.snd X T).hom :=
    MorphismProperty.of_isPullback (P := @IsProper) (X.prod_pb T) inferInstance
  let U : T.X.Opens := ⟨Along X W,
    ((SFT.snd X T).hom.isClosedMap _ hopen.isClosed_compl).isOpen_compl⟩
  let q := SFT.prodMap (𝟙 X) (T.openImm U)
  have v : (q.hom.lineMap ((SFT.fst X T).hom.lineMap H)).Generates
      (fun i => q.hom.rawMap (s i)) := by
    refine ⟨fun i => (hs i).pull _, fun z => ?_⟩
    obtain ⟨i, hi⟩ := mapsInto X W (T.openImm U) (fun t => t.property) z
    exact ⟨i, hi.map (q.hom.mapOs z)⟩
  refine ⟨_, v.hom, ?_⟩
  rintro g ⟨u, hu, hg⟩
  obtain ⟨t, ht⟩ := h u hu.reg
  have hU : ⊤ ≤ t.hom ⁻¹ᵁ U := by
    refine fun _ _ => of_slice X W t (fun x => ?_) _
    obtain ⟨i, hi⟩ := hu.exists_isUnit x
    rw [← ht, Scheme.Hom.isUnit_rawMap] at hi
    exact ⟨i, hi⟩
  use t.openLift U hU
  refine (v.hasCoords.comp _).unique ?_
  simpa only [← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, ← SFT.comp_hom,
    q, slice_comp, SFT.Hom.openLift_imm, ht] using hg

end

variable (X) [Infinite k]

-- As in ProjectiveLine/HeightFacts.
lemma below_nat (d : WithBot ℕ∞) (h : d < ⊤) :
    ∃ n : ℕ, d < ↑(n : ℕ∞) := by
  induction d with
  | bot => exact ⟨0, WithBot.bot_lt_coe _⟩
  | coe d =>
    lift d to ℕ using (WithBot.coe_lt_coe.mp h).ne
    exact ⟨d + 1, WithBot.coe_lt_coe.mpr (by exact_mod_cast Nat.lt_succ_self d)⟩

lemma fixed_length :
    ∃ n : ℕ, ∀ L : X.X.Line, L.GloballyGenerated →
      ∃ s : Fin n → _, L.Generates s := by
  obtain ⟨n, hd⟩ := below_nat _ X.π.topologicalKrullDim_lt_top
  refine ⟨n, fun L h => ?_⟩
  obtain ⟨s, hs, h⟩ := h.cover_closed X.π (n := n) isClosed_univ fun x _ =>
    WithBot.coe_lt_coe.mp ((Scheme.height_le_dim x).trans_lt hd)
  exact ⟨s, hs, fun x => h x trivial⟩

variable [IsProjective X.π] [Smooth X.π]

theorem family (H : X.X.Line) :
    ∃ (T : SchFT k) (F : Lines X (over T)), ∀ L : X.X.Line,
      (H * L).GloballyGenerated → (H * L⁻¹).GloballyGenerated →
      ∃ t : star k ⟶ T, atRat t F = X.X.pic L := by
  obtain ⟨n, h⟩ := fixed_length X
  obtain ⟨T, f, hf⟩ := (systems X (H * H) _).closed (PSpace.segre (Fin n) (Fin n))
  refine ⟨T, (X.prod T).X.pic ((f ≫ prod.fst).lineMap (PSpace.O1 _)) -
      (SFT.fst X T).hom.picMap (X.X.pic H), fun L hs ht => ?_⟩
  obtain ⟨s, hs⟩ := h _ hs
  obtain ⟨t, ht⟩ := h _ ht
  obtain ⟨x, hx⟩ := hf (prod.lift hs.hom ht.hom) ⟨_,
    by simpa only [mul_mul_mul_comm H L H, mul_inv_cancel, mul_one] using hs.mul ht,
    hs.hasCoords.segre ht.hasCoords⟩
  refine ⟨x, ?_⟩
  erw [atRat, fiber_slice, map_sub, Scheme.Hom.picMap_pic, ← MonoidHom.comp_apply,
    ← Scheme.Hom.comp_lineMap, ← Category.assoc, hx, prod.lift_fst,
    X.X.pic_eq.mpr hs.hom_lineMap]
  simp [slice]

end Bounded

open ConnectedComponents
variable {k : Type} [Field k] {X T : SchFT k}

private lemma same_component (s t : star k ⟶ T)
    (h : mk (s.hom default) = mk (t.hom default))
    (F : Lines X (over T)) :
    AlgTrivial X (atRat t F - atRat s F) := by
  have := Components.discrete_cc T.X
  let V : T.X.Opens := ⟨mk ⁻¹' {mk (t.hom default)},
    (isOpen_discrete _).preimage continuous_coe⟩
  have : ConnectedSpace (T.openSub V).X := by
    change ConnectedSpace ↥(mk ⁻¹' {mk (t.hom default)})
    rw [connectedComponents_preimage_singleton]
    exact isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  simpa only [atRat_specialize, SFT.Hom.openLift_imm] using
    algTrivial_diff
      (t.openLift V (fun x _ => by rw [Unique.eq_default x]; exact rfl))
      (s.openLift V (fun x _ => by rw [Unique.eq_default x]; exact h))
      (specializeLine X (toOver (T.openImm V)) F)

/-- A fixed positive multiple sends torsion into the identity component. -/
public theorem torsion_bound [Infinite k] (X : SchFT k) [IsProjective X.π]
    [Smooth X.π] [GeometricallyConnected X.π] :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ L : X.X.Pic, IsOfFinAddOrder L → AlgTrivial X (n • L) := by
  obtain ⟨H, g⟩ := generated_torsion X.π
  obtain ⟨T, F, f⟩ := Bounded.family X H
  have := Components.finite_cc T.X
  let := Fintype.ofFinite (ConnectedComponents T.X)
  let d := Fintype.card (ConnectedComponents T.X)
  refine ⟨d.factorial, Nat.factorial_ne_zero d, fun L hL => ?_⟩
  have ex (i : Fin (d+1)) : ∃ t : star k ⟶ T, atRat t F = i.val • L := by
    obtain ⟨M, e⟩ := X.X.pic_surjective (i.val • L)
    have h : IsOfFinAddOrder (X.X.pic M) := e.symm ▸ hL.nsmul
    rw [← e]
    exact f M (g M h) (g M⁻¹ (by rw [X.X.pic_inv]; exact h.neg))
  choose s hs using ex
  let c (i) := mk ((s i).hom default)
  obtain ⟨i, j, lt, e⟩ : ∃ i j, i < j ∧ c i = c j := by
    obtain ⟨i, j, h, e⟩ := Fintype.exists_ne_map_eq_of_card_lt c
      (by rw [Fintype.card_fin]; exact d.lt_succ_self)
    exact h.lt_or_gt.elim (fun h => ⟨_, _, h, e⟩) (fun h => ⟨_, _, h, e.symm⟩)
  have dvd : j.val - i.val ∣ d.factorial := Nat.dvd_factorial (by omega) (by omega)
  obtain ⟨m, hm⟩ := dvd
  rw [hm, mul_comm, mul_smul, sub_nsmul L (show i.val ≤ j.val by omega),
    ← sub_eq_add_neg, smul_sub, ← hs, ← hs, ← map_nsmul, ← map_nsmul]
  exact same_component _ _ e _

end OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
