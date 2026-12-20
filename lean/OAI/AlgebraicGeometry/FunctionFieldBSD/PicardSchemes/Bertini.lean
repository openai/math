module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Morph
public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.RepSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.BertiniSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Tangent
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Negative
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundExists
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Cut
import OAI.NumberTheory.Transcendence.Geo.Proj.Dimension
import OAI.NumberTheory.Transcendence.Geo.Proj.Relative
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Grothendieck
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.MixedTate.AV.HomSmooth
import OAI.NumberTheory.Transcendence.Deep.Et.EtGen
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.GenericConnected

import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.StableThick
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Global
import OAI.NumberTheory.Transcendence.Deep.PBC.Integral
import OAI.NumberTheory.Transcendence.Geo.Proj.Pointed
import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCExponent
import OAI.NumberTheory.Transcendence.Geo.Scheme.Normalize
import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.RegularCoordinate

/-!
# Smooth high hypersurfaces and ample connectedness

The existence is pointed Bertini from OAI.NumberTheory.Transcendence. For connectedness
we thicken the divisor so global sections restrict isomorphically by
negative vanishing. Hence there are no new idempotents.
-/

noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

variable {k : Type} [Field k] {X Y : Scheme.{0}} {L : X.Line} {s : X.Raw}

private lemma ample_nonempty (f : X ⟶ Sp k) [IsProper f]
    (hd : 1 ≤ Order.krullDim X) (ha : L.IsAmple) (hs : L.Reg s)
    {i : Y ⟶ X} (hi : i.IsHypersurface s) : Nonempty Y := by
  by_contra h
  -- As in OAI.NumberTheory.Transcendence.PeriodRelations.BettiCycles.Bertini: a nowhere-zero
  -- section would give a finite morphism to P^0.
  have gen : L.Generates (fun _ : Fin 1 => s) := ⟨fun _ => hs, fun x =>
    ⟨0, by_contra fun hu => h ⟨((hi.mem_range_iff _).mpr hu).choose⟩⟩⟩
  have := gen.isFinite f ha
  rw [← Scheme.topologicalKrullDim_eq] at hd
  apply (show ¬ (1 : WithBot ℕ∞) ≤ 0 from not_le.mpr zero_lt_one)
  simpa [PSpace.dim] using hd.trans (Limits.prod.lift f gen.hom).dim_le_of_locallyQuasiFinite

private lemma preconnected_of_equiv (e : Γ(Y, ⊤) ≃+* Γ(X, ⊤)) [PreconnectedSpace X] :
    PreconnectedSpace Y := by
  refine (SchemeIdempotent.preconnected_iff Y).mpr fun a ha => ?_
  rcases (SchemeIdempotent.preconnected_iff X).mp inferInstance (e a) (ha.map e) with h|h
  · left; apply e.injective; rw [map_zero, h]
  · right; apply e.injective; rw [map_one, h]

open Filter

private lemma connected (f : X ⟶ Sp k) [IsProper f] [Smooth f] [ConnectedSpace X]
    (hd : 2 ≤ Order.krullDim X) (ha : L.IsAmple) (hs : L.Reg s)
    (hn : ∀ x, IsRegular (s x))
    {i : Y ⟶ X} (hi : i.IsHypersurface s) : ConnectedSpace Y := by
  let x : X := Classical.ofNonempty
  have hd' : 2 ≤ f.rdim x := by
    rw [← Scheme.topologicalKrullDim_eq, ← f.rdim_eq_dim x] at hd
    exact_mod_cast hd
  have pure : X.CMPure (f.rdim x) := .of_smooth f (fun z => by
    exact_mod_cast (f.rdim_eq_dim z).trans (f.rdim_eq_dim x).symm)
  obtain ⟨b, -, hb⟩ := X.𝒪.vb_self.exists_bound (ha.polarized f)
  obtain ⟨m, stable, hm⟩ := ((pure.stable_thick f ha hs hn b
    (i := 0) (by omega)).and (eventually_gt_atTop 0)).exists
  let j := X.thickι s m
  have : PreconnectedSpace (X.thick s m) := preconnected_of_equiv
    (X := X) (X.sectionsEquiv.trans
      ((RingEquiv.ofBijective j.map𝒪.sections
        (stable.sections hb j.map𝒪.isBC_toMod)).trans
          (X.thick s m).sectionsEquiv.symm)).symm
  have hy := ample_nonempty f (le_trans (by norm_num) hd) ha hs hi
  have he : Set.range i = Set.range j := by
    ext z
    rw [hi.mem_range_iff, (hs.thick m).mem_range_iff, Pi.pow_apply,
      isUnit_pow_iff hm.ne']
  have := hi.closed
  have : PreconnectedSpace Y := by
    constructor
    rw [← i.isClosedEmbedding.isEmbedding.isInducing.isPreconnected_image, Set.image_univ, he]
    exact isPreconnected_range j.continuous
  exact { toNonempty := hy }

open Limits

set_option backward.isDefEq.respectTransparency.types false in
private lemma geom (f : X ⟶ Sp k) [IsProper f] [Smooth f] [GeometricallyConnected f]
    (hd : 2 ≤ Order.krullDim X) (ha : L.IsAmple) (hs : L.Reg s)
    (hn : ∀ x, IsRegular (s x))
    {i : Y ⟶ X} (hi : i.IsHypersurface s) : GeometricallyConnected (i ≫ f) := by
  constructor
  intro K _ j Z q g sq
  change Sp K ⟶ Sp k at j
  change Z ⟶ Sp K at g
  have : IsAffineHom (pullback.fst f j) :=
    MorphismProperty.pullback_fst _ _ (inferInstanceAs (IsAffineHom j))
  let i' : Z ⟶ pullback f j := pullback.lift (q ≫ i) g (by rw [Category.assoc, sq.w])
  have pb : IsPullback q i' i (pullback.fst f j) := by
    refine IsPullback.of_bot ?_ (pullback.lift_fst ..).symm (.of_hasPullback f j)
    unfold i'
    rw [pullback.lift_snd]
    exact sq
  have := GeometricallyConnected.connectedSpace f f.isOpenMap
  have := GeometricallyConnected.connectedSpace (pullback.snd f j) (pullback.snd f j).isOpenMap
  refine connected (pullback.snd f j) ?_ (ha.pull_affine _) (hs.pull _)
    ((pullback.fst f j).regular_rawMap_of_flat hn) (hi.pull pb)
  let x : ↥(pullback f j) := Classical.ofNonempty
  rwa [← Scheme.topologicalKrullDim_eq, ← (pullback.snd f j).rdim_eq_dim x,
    Scheme.Hom.rdim_baseChange (.of_hasPullback f j), f.rdim_eq_dim,
    Scheme.topologicalKrullDim_eq]

open Scheme.Hom

private lemma good_of_snc (f : X ⟶ Sp k) [IsProper f] (hd : 1 ≤ Order.krullDim X)
    (ha : L.IsAmple) (hs : L.Reg s)
    {ι : Type} {D : ι → X.IdealSheafData} (h : f.SNC D)
    (j : ι) (hj : ∀ x, (D j).stalk x = Ideal.span {s x}) : GoodCut f L s := by
  have ker {Y : Scheme.{0}} {i : Y ⟶ X} (hi : i.IsHypersurface s) : i.ker = D j :=
    Scheme.IdealSheafData.ext_stalk (fun x => (hi.stalk x).trans (hj x).symm)
  refine ⟨hs, fun x => isRegular_iff_mem_nonZeroDivisors.mpr
      ((h.sncAt x).generator_regular j (hj x)),
    fun hi => ample_nonempty f hd ha hs hi, ?_, ?_⟩
  · intro Y i hi
    have := hi.closed
    exact (h.stratum_one j (ker hi)).smooth
  · intro Y i hi y
    have := hi.closed
    rw [h.rdim_stratum {j} _ y, Nat.card_unique]
    rw [ker hi, iSup_unique]
    rfl

private lemma through {f : X ⟶ Sp k} [IsProjective f] [Smooth f]
    [GeometricallyConnected f] [Infinite k]
    (hd : 1 ≤ Order.krullDim X) (ha : L.IsVeryAmple f)
    {τ : Type} [Fintype τ] (x : τ → X.pt k)
    (hx : ∀ i, f.pt (x i) = Sp.pt (.id k)) (hinj : Function.Injective x)
    {n : ℕ} (hn : (∑ _i : τ, 2) < n) :
    ∃ s, GoodCut f (L ^ n) s ∧ ∀ i, ∃ y, y ≫ X.cutι s = (x i).hom := by
  have := GeometricallyConnected.connectedSpace f f.isOpenMap
  have := IsProjective.isProper f
  have := QuasiCompact.compactSpace_of_compactSpace f
  -- As in OAI.NumberTheory.Transcendence.Geo.Proj.Pointed
  have h : f.SNC Empty.elim := snc_empty.mpr inferInstance
  choose u hu hu' using fun i : τ => (h.sncAt _).exists_sliceAt (x i)
    (by rw [hx, Sp.toRingHom_pt]) (by
      rw [Nat.card_of_isEmpty]
      rw [← Scheme.topologicalKrullDim_eq, ← f.rdim_eq_dim (x i).support] at hd
      exact_mod_cast hd)
  obtain ⟨I, s, hI, hs, he, hj, -⟩ := h.bertini_jets ha hx hinj hu' (fun _ => le_refl 2)
    hn Set.finite_empty (fun _ => Set.notMem_empty _)
  refine ⟨s, good_of_snc f hd (ha.isAmple.pow (Nat.zero_le _ |>.trans_lt hn))
    hs hI none he, fun i => ?_⟩
  have hv : (x i).evalOs (u i - s (x i).support) = 0 := by
    by_contra hne
    exact (Ideal.pow_le_self (by decide : 2 ≠ 0) (hj i))
      ((isUnit_map_iff _ _).mp (isUnit_iff_ne_zero.mpr hne))
  rw [map_sub, hu, zero_sub, neg_eq_zero] at hv
  obtain ⟨y, hy⟩ := (hs.cut.mem_range_pt_iff (x i)).mpr hv
  exact ⟨y.hom, congrArg Scheme.pt.hom hy⟩

public instance bertini : Bertini where
  connected f _ _ _ hd _ ha _ hs hn _ _ hi := by
    have := IsProjective.isProper f
    exact geom f hd ha hs hn hi
  exists_goodCut hd _ ha := by
    obtain ⟨s, hs, -⟩ := through hd ha Empty.elim (fun i => i.elim)
      (Function.injective_of_subsingleton _) (n := 1) (by simp)
    exact ⟨s, by rwa [pow_one] at hs⟩
  pointed {k} _ _ {X} {f} _ _ _ hd {L} ha {x} hx {n} hn := by
    obtain ⟨s, hs, h⟩ := through hd ha (fun _ : Unit => ⟨x⟩)
      (fun _ => Scheme.pt.ext (by change x ≫ f = Sp.map _; simp [hx]))
      (Function.injective_of_subsingleton _) (n := n) (by simp; omega)
    exact ⟨s, hs, h ()⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

/-!
# Finite restriction of Pic⁰ to a curve

For a high, smooth ample section, negative vanishing yields injectivity on
H¹(O), hence on Pic⁰ tangent. The restriction is proper and unramified.
-/

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

open Limits
open AGp OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

variable {k K : Type} [Field k] [Field K]

-- As in OAI.NumberTheory.Transcendence.MixedTate.AV.HomSmooth for smoothness/étaleness; here
-- unramified needs no smoothness hypothesis on the groups.
private lemma unram_at {G H : AGp (Sp k)} (f : G ⟶ H) {s : (Sp k).pt K}
    (x : G.pt s) :
    (f.alg.hom.mapOs x.val.support).FormallyUnramified ↔ Function.Injective (f.d s) := by
  rw [Scheme.Hom.formallyUnramified_iff_injective_relD f.alg.over (alg_val f x)
    (f.alg.hom.fpAt _).essFiniteType]
  have e : (f.tan (x := x) rfl) ∘ translate x = translate (f.pt _ x) ∘ f.d s :=
    funext (tan_translate f rfl)
  change Function.Injective (f.tan (x := x) rfl) ↔ _
  rw [← Function.Injective.of_comp_iff' _ (translate x).bijective, e]
  exact Function.Injective.of_comp_iff (translate _).injective _

private lemma unram {G H : AGp (Sp k)} (f : G ⟶ H) {s : (Sp k).pt K}
    (h : Function.Injective (f.d s)) : FormallyUnramified f.alg.hom := by
  rw [Scheme.Hom.formallyUnramified_iff_forall_mapOs]
  intro x
  let t := G.alg.π.pt (G.alg.X.ptRes x)
  let y : G.pt t := G.mkPt _ rfl
  have hy : y.val.support = x := Scheme.pt.support_ptRes _
  have hz : (0 : G.pt t).val.support = (0 : G.pt s).val.support := by
    simp only [← zeroHom_val, Scheme.pt.support_pt]
    rw [Subsingleton.elim t.support s.support]
  rwa [← hy, unram_at, ← unram_at f (0 : G.pt t), hz, unram_at]

variable {X Y : SchFT k}

private lemma finite {D A : AGp (Sp k)} {x : star k ⟶ X} {y : star k ⟶ Y}
    [IsProper D.alg.π] {f : Y ⟶ X} {g : D ⟶ A} {P Q}
    (h : Compatible f g P Q) (r : RepresentsZero X x D P) (r' : RepresentsZero Y y A Q)
    (hf : Function.Injective (f.hom.pullO 1)) : IsFinite g.alg.hom := by
  have : FormallyUnramified g.alg.hom := unram g (s := Sp.pt (.id k)) fun v w he =>
    r.tangent.injective (hf (by rw [← h.tangent r r', ← h.tangent r r', he]))
  have : IsProper (g.alg.hom ≫ A.alg.π) := g.alg.over.symm ▸ inferInstanceAs (IsProper D.alg.π)
  have := IsProper.of_comp g.alg.hom A.alg.π
  have := lqf_unramified g.alg.hom
  exact IsFinite.of_isProper_of_locallyQuasiFinite g.alg.hom

private structure Step {k : Type} [Field k] (X : SchFT k) (x : star k ⟶ X) (d : ℕ) where
  Y : SchFT k
  y : star k ⟶ Y
  f : Y ⟶ X
  mark : y ≫ f = x
  inj : Function.Injective (f.hom.pullO 1)
  projective : IsProjective Y.π
  smooth : Smooth Y.π
  geom : GeometricallyConnected Y.π
  pure : ∀ z, Y.π.rdim z = d

private lemma step {d : ℕ} [Infinite k] (X : SchFT k)
    [IsProjective X.π] [Smooth X.π] [GeometricallyConnected X.π]
    (x : star k ⟶ X) (hd : ∀ z, X.π.rdim z = d+2) :
    Nonempty (Step X x (d+1)) := by
  have := GeometricallyConnected.connectedSpace X.π X.π.isOpenMap
  have := IsProjective.isProper X.π
  have pure : X.X.CMPure (d+2) := .of_smooth X.π hd
  have hd' : 2 ≤ Order.krullDim X.X := by
    rw [← Scheme.topologicalKrullDim_eq, ← X.π.rdim_eq_dim Classical.ofNonempty, hd]
    exact_mod_cast (show 2 ≤ d+2 by omega)
  obtain ⟨L, hL⟩ := IsProjective.exists_isVeryAmple X.π
  have ha := hL.isAmple
  obtain ⟨b, -, hb⟩ := X.X.𝒪.vb_self.exists_bound (ha.polarized X.π)
  obtain ⟨c, -, neg⟩ := pure.negative_bound X.π ha
  let n := max 3 (b+c).toNat
  have van := neg hb (n := -(n : ℤ)) (by unfold n; omega) 1 (by omega)
  rw [zpow_neg, zpow_natCast] at van
  obtain ⟨s, hs, y, hy⟩ := Bertini.pointed (le_trans (by norm_num) hd') hL x.over
    (n := n) (le_max_left ..)
  let i := X.X.cutι s
  have : IsSFT (i ≫ X.π) := { }
  let Y : SchFT k := ⟨_, i ≫ X.π⟩
  refine ⟨Y, ⟨y, (Category.assoc ..).symm.trans (by rw [hy, x.over])⟩, ⟨i, rfl⟩,
    SFT.Hom.ext hy, ?_, ?_, hs.smooth hs.reg.cut,
    Bertini.connected X.π hd' (ha.pow (by unfold n; omega))
      hs.reg hs.regular hs.reg.cut,
    fun z => Nat.add_right_cancel ((hs.rdim hs.reg.cut z).trans (hd _))⟩
  · exact (hs.reg.cut.shortExact_cut_vb hs.reg
      (fun z => isRegular_iff_mem_nonZeroDivisors.mp (hs.regular z))
      hb.vb i.map𝒪.isBC_toMod).injective_closed_H 1 van
  · exact IsProjective.comp_isClosedImmersion i X.π

private lemma zero (X : SchFT k)
    (x : star k ⟶ X) (hd : Order.krullDim X.X = 0) : Nonempty (Step X x 1) := by
  let Y := PSpace.rel (Fin 2) (Sp k)
  have gen : (1 : (Sp k).Line).Generates (fun _ : Fin 2 => 1) :=
    ⟨fun _ => LineBundle.reg_one _, fun _ => ⟨0, isUnit_one⟩⟩
  have h : Subsingleton (X.X.OH 1) := AbSh.vanishing_of_dim _ (d := 0)
    (by rw [hd]; simp) (by decide)
  let y : star k ⟶ Y := PSpace.relLift _ gen.hom
  let p : Sp k ⨯ PSpace (Fin 2) ⟶ Sp k := prod.fst
  have sm : Smooth Y.π := inferInstanceAs (Smooth p)
  have geom := p.geomConnected_of_irreducible
  refine ⟨Y, y, Y.toBase ≫ x, ?_, fun _ _ _ => h.elim .., by dsimp [Y]; infer_instance,
    sm, geom, fun z => ?_⟩
  · rw [← Category.assoc, show y ≫ Y.toBase = 𝟙 _ from SFT.Hom.ext y.over, Category.id_comp]
  have := GeometricallyConnected.connectedSpace p p.isOpenMap
  have e := (p.rdim_eq_dim z).trans (PSpace.dim ..)
  rw [Nat.card_fin] at e
  exact_mod_cast e

private lemma curve [Infinite k] {d : ℕ}
    (X : SchFT k) [IsProjective X.π] [Smooth X.π] [GeometricallyConnected X.π]
    (x : star k ⟶ X) (h : ∀ z, X.π.rdim z = d) :
    Nonempty (Step X x 1) := by
  induction d generalizing X with
  | zero =>
    have := GeometricallyConnected.connectedSpace X.π X.π.isOpenMap
    exact zero X x (by rw [← Scheme.topologicalKrullDim_eq,
      ← X.π.rdim_eq_dim Classical.ofNonempty, h, Nat.cast_zero])
  | succ d ih =>
    obtain _|d := d
    · exact ⟨X, x, 𝟙 _, Category.comp_id _, (Scheme.Hom.pullO_bijective (𝟙 X.X) 1).1,
        inferInstance, inferInstance, inferInstance, h⟩
    obtain ⟨Y, y, f, e, a, b, c, g, l⟩ := step X x h
    obtain ⟨s⟩ := ih Y y l
    refine ⟨s.Y, s.y, s.f ≫ f, by rw [← Category.assoc, s.mark, e], ?_, s.projective,
      s.smooth, s.geom, s.pure⟩
    rw [SFT.comp_hom, Scheme.Hom.pullO_comp]
    exact s.inj.comp a

/-- Finite Pic⁰ restriction to some pointed curve. -/
public lemma RepresentsZero.exists_curve [Picard] [Infinite k]
    [IsProjective X.π] [Smooth X.π] [GeometricallyConnected X.π]
    {x : star k ⟶ X} {D : AGp (Sp k)} [IsProper D.alg.π] {P}
    (r : RepresentsZero X x D P) :
    ∃ (C : SchFT k) (y : star k ⟶ C) (f : C ⟶ X)
      (A : AGp (Sp k)) (Q : Lines C (over A.alg)) (g : D ⟶ A),
      IsProjective C.π ∧ Smooth C.π ∧ GeometricallyConnected C.π ∧
      Order.krullDim C.X = 1 ∧ y ≫ f = x ∧
      IsProjective A.alg.π ∧ GeometricallyConnected A.alg.π ∧
      RepresentsZero C y A Q ∧ Compatible f g P Q ∧ IsFinite g.alg.hom := by
  have := GeometricallyConnected.connectedSpace X.π X.π.isOpenMap
  let z : X.X := Classical.ofNonempty
  obtain ⟨C, y, f, e, h, p, s, t, m⟩ := curve X x (d := X.π.rdim z) (fun z' => by
    exact_mod_cast (X.π.rdim_eq_dim z').trans (X.π.rdim_eq_dim z).symm)
  obtain ⟨A, Q, a, b, r'⟩ := Picard.exists_rep C y
  obtain ⟨g, hg⟩ := r.exists_compatible r' e
  have := GeometricallyConnected.connectedSpace C.π C.π.isOpenMap
  refine ⟨C, y, f, A, Q, g, p, s, t, ?_, e, a, b, r', hg, finite hg r r' h⟩
  rw [← Scheme.topologicalKrullDim_eq, ← C.π.rdim_eq_dim Classical.ofNonempty, m, Nat.cast_one]

end OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
