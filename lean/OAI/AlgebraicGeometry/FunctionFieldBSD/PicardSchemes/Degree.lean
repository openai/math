module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.DegreeSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Morph
public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.RepSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.ProjectSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Projective
import OAI.NumberTheory.Transcendence.MixedTate.AV.Division
import OAI.NumberTheory.Transcendence.MixedTate.AV.Rational
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Marked
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilDivisors.Degree
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Base
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.An.GeomTest

/-!
# Picard of a curve

The field-point inclusion of Pic⁰ identifies with degree-zero subgroup
on curves. One direction by divisibility of geometric points; the other by
the diagonal family and generation by points. This yields an equivariant
retract using a marked point divisor.
-/

@[expose] public section
noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
open Limits

variable {k K : Type} [Field k] [Field K] {X Y : SchFT k} {X' : SchFT K}
  {T U V : Over (Sp k)} {Z : Scheme.{0}}
  {x : star k ⟶ X}
  {Y' : SchFT K} {T' U' : Over (Sp K)} {i : Sp K ⟶ Sp k}

attribute [local implicit_reducible] SFT.prod SFT.baseChange

open AGp OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
variable {A D : AGp (Sp k)} {D' : AGp (Sp K)} {P : Lines X (over D.alg)}

lemma bijective_radicial [IsAlgClosed K] (f : D ⟶ A) [Surjective f.alg.hom]
    [UniversallyInjective f.alg.hom] (s : (Sp k).pt K) : Function.Bijective (f.pt s) := by
  refine ⟨fun x y h => ?_, f.ac_surjective s⟩
  ext
  apply ((tfae_universallyInjective f.alg.hom).out 1 2 rfl rfl).mp inferInstance K
  change (f.alg.hom.pt x.val).hom = (f.alg.hom.pt y.val).hom
  rw [alg_val, alg_val, h]

lemma divisible_pt [IsAlgClosed K] [IsProper D.alg.π] [GeometricallyConnected D.alg.π]
    (s : (Sp k).pt K) (n : ℕ) (hn : (n : k) ≠ 0) (x : D.pt s) :
    ∃ y, n • y = x := by
  obtain ⟨Q, f, Qav, h, h'⟩ := exists_av_quotient D
  have := h.surj
  have := (Qav.toGood.division hn).2.2
  obtain ⟨z, hz⟩ := (n : Q.End).ac_surjective s (f.pt s x)
  obtain ⟨y, rfl⟩ := f.ac_surjective s z
  exact ⟨y, (bijective_radicial f s).1 (by simpa using hz)⟩

namespace RepresentsZero

variable {s : (Sp k).pt K}

/-- Field-point injection. -/
def onPt (r : RepresentsZero X x D P) (c : SFT.Cart s.hom X' X) :
    D.pt s →+ X'.X.Pic :=
  (r.onField c).comp Sec.ofPt.toAddMonoidHom

variable (r : RepresentsZero X x D P)

lemma inj_onPt (c : SFT.Cart s.hom X' X) : Function.Injective (r.onPt c) :=
  (r.onField_injective c).comp Sec.toPt.symm.injective

lemma range_onPt (c : SFT.Cart s.hom X' X) : (r.onPt c).range = (r.onField c).range := by
  ext p
  exact (Sec.ofPt (q := s) (E := D)).surjective.exists (p := fun a => r.onField c a = p) |>.symm

lemma equiv_onPt (c : SFT.Cart s.hom X' X) (σ : K →+* K) (h : s.map σ = s) (p : D.pt s) :
    r.onPt c (D.map σ h p) = picAct c σ h (r.onPt c p) := by
  let a := c.act (Sp.map σ) (congrArg Scheme.pt.hom h)
  change r.onField c (Sec.ofPt _) = a.hom.picMap (r.onField c (Sec.ofPt _))
  rw [r.onField_eq, r.onField_eq]
  exact (picMap_fiber _ _ (by simp [a]) _ _ (by
    change a.hom ≫ X'.π ≫ p.val.hom = X'.π ≫ (D.map σ h p).val.hom
    rw [a.over_assoc]; rfl) P).symm

end RepresentsZero

lemma Compatible.onPt {f : Y ⟶ X} {y : star k ⟶ Y} {g : D ⟶ A} {Q}
    (h : Compatible f g P Q) (r : RepresentsZero X x D P) (t : RepresentsZero Y y A Q)
    {s : (Sp k).pt K} (c : SFT.Cart s.hom X' X) (d : SFT.Cart s.hom Y' Y) (a : D.pt s) :
    t.onPt d (g.pt s a) = (d.liftMap c f).hom.picMap (r.onPt c a) := by
  have e : Sec.ofPt (g.pt s a) = Sec.map g (Sec.ofPt a) := by
    apply Sec.toPt.injective
    rw [Sec.toPt_map]
    simp [Sec.ofPt]
  change t.onField d (Sec.ofPt _) = _
  rw [e]
  exact h.onField r t (d.comm_liftMap c f) _

private lemma cuts_prime {y : Sp k ⟶ Z} {s : Z.Raw} {L : Z.Line}
    (hy : y.IsHypersurface s) (hs : L.Reg s)
    (p : Z.PrimeDiv) (hp : y (IsLocalRing.closedPoint k) = p) : L.CutsPrime s p := by
  have := hy.closed
  refine ⟨hs, ?_, fun x hx => by_contra fun h => ?_⟩
  ·
    rw [← hp, ← hy.stalk]
    erw [y.stalk_ker]
    ext a
    let : CommRing ((Sp k).Os (IsLocalRing.closedPoint k)) :=
      (Sp k).instCommRingOs (IsLocalRing.closedPoint k)
    erw [RingHom.mem_ker, ← not_iff_not, IsLocalRing.notMem_maximalIdeal]
    let e := (stalkClosedPointIso (CommRingCat.of k)).hom
    refine (map_ne_zero_iff e.hom (ConcreteCategory.bijective_of_isIso e).1).symm.trans ?_
    let t : Z.pt k := ⟨y⟩
    change t.evalOs a ≠ 0 ↔ _
    exact isUnit_iff_ne_zero.symm.trans (isUnit_map_iff (R := Z.Os t.support) t.evalOs a)
  · obtain ⟨w, rfl⟩ := (hy.mem_range_iff x).mpr h
    rw [Subsingleton.elim w (IsLocalRing.closedPoint k), hp] at hx
    exact hx le_rfl

private lemma diagonal_pb {π : Z ⟶ Sp k} {x : Sp k ⟶ Z} (hx : x ≫ π = 𝟙 _)
    (i : Z ⟶ pullback π π) (h₁ : i ≫ pullback.fst _ _ = 𝟙 _)
    (h₂ : i ≫ pullback.snd _ _ = π ≫ x) :
    IsPullback x x (pullback.diagonal π) i := by
  refine .mk' (pullback.hom_ext ?_ ?_) (fun T a b e _ => by simpa [hx] using e =≫ π) ?_
  · simp [h₁]
  · simp [h₂, reassoc_of% hx]
  · intro T a b e
    have : a = b := by simpa [h₁] using e =≫ pullback.fst _ _
    subst a
    have h : (b ≫ π) ≫ x = b := by simpa [h₂] using (e =≫ pullback.snd _ _).symm
    exact ⟨_, h, h⟩

lemma algTrivial_diff [ConnectedSpace Y.X] (s t : star k ⟶ Y) (L : Lines X (over Y)) :
    AlgTrivial X (atRat s L - atRat t L) := by
  let M := specializeLine X (toOver (Y.toBase ≫ t)) L
  have h (p : star k ⟶ Y) : atRat p M = atRat t L := by
    unfold M
    rw [atRat_specialize, ← Category.assoc,
      show p ≫ Y.toBase = 𝟙 _ from SFT.Hom.ext p.over, Category.id_comp]
  exact algTrivial_iff.mpr ⟨Y, inferInstance, L - M, s, t,
    by rw [map_sub, h], by rw [map_sub, h, sub_self]⟩

private lemma rdim [Smooth X.π] [ConnectedSpace X.X] (hd : Order.krullDim X.X = 1) (z : X.X) :
    X.π.rdim z = 1 := by
  rw [← Scheme.topologicalKrullDim_eq, ← X.π.rdim_eq_dim z] at hd
  exact_mod_cast hd

open Scheme.WeilDiv in
lemma algTrivial_degree [IsAlgClosed k] [Smooth X.π] [IsProper X.π] [ConnectedSpace X.X]
    (hd : Order.krullDim X.X = 1) (x : star k ⟶ X)
    (p : X.X.Pic) (hp : p.degree X.π = 0) : AlgTrivial X p := by
  have := X.π.isIntegral_of_smooth
  have reg (z : X.X) := (X.π.smoothAt z).isRegularLocalRing
  obtain ⟨L, s, hs, -, hdiag⟩ := X.π.cut_diagonal (rdim hd)
  let F : Lines X (over X) := Scheme.pic _ L
  let deg := Scheme.Pic.degreeHom X.π hd.le
  suffices h : ∀ q : X.X.Pic, AlgTrivial X (q - deg q • atRat x F) by
    simpa [show deg p = 0 from hp] using h p
  intro q
  obtain ⟨D, rfl⟩ := toPic_surjective reg q
  induction D using Scheme.WeilDiv.inductionOn with
  | zero => simpa using (algTrivial_zero (X := X))
  | sub D E h g =>
    rw [map_sub, map_sub, sub_smul, sub_sub_sub_comm, sub_eq_add_neg]
    exact h.add g.neg
  | prime z =>
    have hz : IsClosed {(z : X.X)} := by
      refine closure_subset_iff_isClosed.mp fun w hw => ?_
      have he := specializes_iff_mem_closure.mpr hw
      exact (he.antisymm (z.isMin hd.le he)).eq.symm
    let y : star k ⟶ X :=
      ⟨pointOfClosedPoint X.π z hz, pointOfClosedPoint_comp ..⟩
    let i := fiberObj (SFT.Cart.id X) (toOver y)
    have cut := hdiag.pull (diagonal_pb y.over i (fiberObj_fst ..) (fiberObj_snd ..))
    have eq : atRat y F = X.X.pic (i.lineMap L) := Scheme.Hom.picMap_pic ..
    have hy : deg (atRat y F) = 1 := by
      rw [eq]
      rw [show deg _ = _ from Scheme.Pic.degree_pic ..]
      exact cut.degree_one y.over hd.le (hs.pull i)
        (cut.regular (Scheme.Hom.cartier_section (rdim hd) y.over))
    rw [toPic_of_cutsPrime reg (cuts_prime cut (hs.pull i) z (pointOfClosedPoint_apply ..)),
      ← eq, hy, one_smul]
    exact algTrivial_diff ..

private lemma cart_curve [IsProper X.π] [Smooth X.π] [GeometricallyConnected X.π]
    (hd : Order.krullDim X.X = 1) (c : SFT.Cart i X' X) :
    IsProper X'.π ∧ Smooth X'.π ∧ ConnectedSpace X'.X ∧ Order.krullDim X'.X = 1 := by
  have h₁ : Smooth X'.π := MorphismProperty.of_isPullback c.pb inferInstance
  have := GeometricallyConnected.connectedSpace X.π X.π.isOpenMap
  have h₂ : ConnectedSpace X'.X :=
    GeometricallyConnected.geometrically_connectedSpace i _ _ c.pb
  refine ⟨MorphismProperty.of_isPullback c.pb inferInstance, h₁, h₂, ?_⟩
  rw [← Scheme.topologicalKrullDim_eq, ← X'.π.rdim_eq_dim Classical.ofNonempty,
    Scheme.Hom.rdim_baseChange c.pb, rdim hd, Nat.cast_one]

private lemma degree_cart (c : SFT.Cart i X' X) (p : X.X.Pic) :
    (c.hom.picMap p).degree X'.π = p.degree X.π := by
  let s : (Sp k).pt K := ⟨i⟩
  have e : Sp.map s.toRingHom = i := congrArg Scheme.pt.hom (Sp.pt_toRingHom s)
  obtain ⟨L, rfl⟩ := X.X.pic_surjective p
  rw [Scheme.Hom.picMap_pic, Scheme.Pic.degree_pic, Scheme.Pic.degree_pic]
  exact L.degree_baseChange (σ := s.toRingHom) (by rw [e]; exact c.pb)

private lemma divisible_trick (a : ℤ) (h : ∀ n : ℕ, (n : k) ≠ 0 → (n : ℤ) ∣ a) :
    a = 0 := by
  by_contra hna
  obtain ⟨n, hn, hk⟩ : ∃ n : ℕ, a.natAbs < n ∧ (n : k) ≠ 0 := by
    by_cases e : ((a.natAbs+1 : ℕ) : k) = 0
    · exact ⟨a.natAbs+1+1, by omega,
        by rw [Nat.cast_add, e, Nat.cast_one, zero_add]; exact one_ne_zero⟩
    · exact ⟨_, Nat.lt_succ_self _, e⟩
  have dvd : n ∣ a.natAbs := by exact_mod_cast Int.dvd_natAbs.mpr (h n hk)
  exact hn.not_ge (Nat.le_of_dvd (by omega) dvd)

namespace RepresentsZero
variable [Smooth X.π] [IsProper X.π] [GeometricallyConnected X.π]
  [IsProper D.alg.π] [GeometricallyConnected D.alg.π]
  (r : RepresentsZero X x D P) (hd : Order.krullDim X.X = 1)
include r hd

private lemma alg_iff_degree [IsAlgClosed K] (c : SFT.Cart i X' X) (p : X'.X.Pic) :
    AlgTrivial X' p ↔ p.degree X'.π = 0 := by
  obtain ⟨_, _, _, d⟩ := cart_curve hd c
  constructor
  · let s : (Sp k).pt K := ⟨i⟩
    change SFT.Cart s.hom X' X at c
    rw [← r.mem_range_onField c, ← r.range_onPt]
    rintro ⟨a, rfl⟩
    refine divisible_trick (k := k) _ fun n hn => ?_
    obtain ⟨b, rfl⟩ := divisible_pt s n hn a
    rw [← Scheme.Pic.degreeHom_apply _ d.le, map_nsmul, map_nsmul, nsmul_eq_mul]
    exact dvd_mul_right _ _
  · obtain ⟨g, -, hg⟩ := c.pb.exists_lift (i ≫ x.hom) (𝟙 _)
      (by rw [Category.assoc, x.over, Category.id_comp]; exact Category.comp_id _)
    exact algTrivial_degree d ⟨g, hg⟩ p

private lemma neutral_iff_degree (c : SFT.Cart i X' X) (L : Lines X (Over.mk i)) :
    Neutral X L ↔ (fiberEquiv c L).degree X'.π = 0 := by
  rw [← fiber_id]
  have aux {F : Type} [Field F] [IsAlgClosed F]
      (j : Sp F ⟶ Sp k) (t : Over.mk j ⟶ Over.mk i) :
      AlgTrivial (X.baseChange j) (specializeLine X t L) ↔ (fiber c (𝟙 _) L).degree X'.π = 0 := by
    let d := X'.cart t.left
    let e := (d.comp c).cast (Over.w t)
    rw [← fiber_cart]
    rw [show AlgTrivial _ (fiber (X.cart j) t L) ↔ AlgTrivial _ (fiber e t L) from
      ⟨algTrivial_fiber_of_fiber _ _, algTrivial_fiber_of_fiber _ _⟩]
    rw [r.alg_iff_degree hd e,
      ← picMap_fiber c e (a := d.hom) rfl (𝟙 _) t
        d.over,
      degree_cart d]
  let a := Sp.map (algebraMap K (AlgebraicClosure K))
  let t : Over.mk (a ≫ i) ⟶ Over.mk i := Over.homMk a rfl
  exact ⟨fun h => (aux _ t).mp (h _ t), fun h _ _ _ j u => (aux j u).mpr h⟩

variable {s : (Sp k).pt K}

lemma range_iff_degree (c : SFT.Cart s.hom X' X) (p : X'.X.Pic) :
    p ∈ (r.onPt c).range ↔ p.degree X'.π = 0 := by
  rw [r.range_onPt]
  obtain ⟨L, rfl⟩ := (fiberEquiv c).surjective p
  have : Unique (Over.mk s.hom).left := inferInstanceAs (Unique (Sp K))
  rw [← r.neutral_iff_degree hd, ← and_iff_left (a := Neutral X L) (based_of_unique (x := x) L),
    ← r.mem_range_evaluate]
  exact exists_congr fun _ => (fiberEquiv c).injective.eq_iff

/-- Pic⁰ is an equivariant summand on pointed curves. -/
lemma retract_degree (c : SFT.Cart s.hom X' X) :
    ∃ g : X'.X.Pic →+ D.pt s, Function.LeftInverse g (r.onPt c) ∧
      ∀ σ h p, g (picAct c σ h p) = D.map σ h (g p) := by
  have := GeometricallyConnected.connectedSpace X.π X.π.isOpenMap
  obtain ⟨L, _, hl, hr, hi⟩ := Scheme.Hom.cut_section (rdim hd) x.over
  let p := c.hom.picMap (X.X.pic L)
  obtain ⟨_, _, _, d⟩ := cart_curve hd c
  let deg := Scheme.Pic.degreeHom X'.π d.le
  have hp : deg p = 1 := (degree_cart c _).trans ((Scheme.Pic.degree_pic ..).trans
    (hi.degree_one x.over hd.le hl hr))
  have hex (q : X'.X.Pic) : ∃ y, r.onPt c y = q - deg q • p := by
    apply (r.range_iff_degree hd c _).mpr
    change deg _ = 0
    rw [map_sub, map_zsmul, hp, zsmul_eq_mul, mul_one, Int.cast_id, sub_self]
  choose g hg using hex
  have add (a b) : g (a+b) = g a + g b := r.inj_onPt c (by
    rw [hg, map_add, add_smul, map_add, hg, hg]
    abel)
  refine ⟨AddMonoidHom.mk' g add, fun y => r.inj_onPt c ?_, fun σ h q => r.inj_onPt c ?_⟩
  · have hy : deg (r.onPt c y) = 0 := (r.range_iff_degree hd c _).mp ⟨y, rfl⟩
    change r.onPt c (g _) = _
    rw [hg, hy, zero_smul, sub_zero]
  · have hq : deg (picAct c σ h q) = deg q :=
      degree_cart (c.act (Sp.map σ) (congrArg Scheme.pt.hom h)) _
    have ep : picAct c σ h p = p := by simp [picAct, p]
    change r.onPt c (g _) = r.onPt c (D.map σ h (g _))
    rw [hg, r.equiv_onPt, hg, map_sub, map_zsmul, hq, ep]

end RepresentsZero

private lemma divisible_curve [Picard] [IsAlgClosed k]
    (X : SchFT k) [IsProjective X.π] [Smooth X.π] [ConnectedSpace X.X]
    (hd : Order.krullDim X.X = 1) (L : X.X.Pic) (hL : L.degree X.π = 0)
    (n : ℕ) (hn : (n : k) ≠ 0) : ∃ M, n • M = L := by
  have := X.π.geometricallyConnected_iff_of_algClosed.mpr inferInstance
  have := IsProjective.isProper X.π
  obtain ⟨z, _, hz⟩ := isClosed_univ.exists_closed_singleton (X := X.X) Set.univ_nonempty
  let x : star k ⟶ X := ⟨pointOfClosedPoint _ z hz, pointOfClosedPoint_comp ..⟩
  obtain ⟨D, _, _, _, r⟩ := Picard.exists_rep X x
  have := IsProjective.isProper D.alg.π
  let s : (Sp k).pt k := ⟨𝟙 _⟩
  let c : SFT.Cart s.hom X X := .id _
  obtain ⟨a, rfl⟩ := (r.range_iff_degree hd c L).mpr hL
  obtain ⟨b, rfl⟩ := divisible_pt s n hn a
  exact ⟨_, (map_nsmul ..).symm⟩

instance [Picard] : DegreeDivisible where
  divisible {k} _ _ {X} f _ _ _ hd L hL n hn := by
    have := IsProjective.isProper f
    have : IsSFT f := { }
    exact divisible_curve ⟨_, f⟩ hd L hL n hn

end OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
