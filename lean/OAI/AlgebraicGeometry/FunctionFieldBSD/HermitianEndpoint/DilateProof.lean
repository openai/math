module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.DilateSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.DilatePolarize
import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.DilateCorner
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.OfEquiv
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Projection
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.SurjSections
import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.Vanishing
import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.FrobLayers
import OAI.AlgebraicGeometry.FunctionFieldBSD.RelativeFrobenius.Smooth

/-! Proof of the interpolation vanishing interface. -/

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Filter

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint

open ModSh

private lemma torsionFree {X Y B : Scheme.{0}} (p : Y ⟶ B) {f : X ⟶ Y}
    (hf : Topology.IsClosedEmbedding f) (flat : Flat (f ≫ p))
    {M : X.Mod} (hM : M.VB) :
    TorsionFreeOver p (M.fwd f) := by
  have h := (Map.isPush_iff_isClosedEmbedding hf).mp (M.isPush_counit f)
  intro y
  by_cases hy : y ∈ Set.range f
  swap
  · exact fun _ _ _ _ _ => (h.2 y hy).allEq _ _
  obtain ⟨x, rfl⟩ := hy
  intro t ht a b e
  have flat_x : ((f ≫ p).mapOs x).Flat := Flat.stalkMap ..
  rw [Scheme.Hom.comp_mapOs] at flat_x
  have : Module.Free (X.Os x) (M x) := (hM x).free
  apply (h.1 x).1
  apply Module.Flat.isSMulRegular_of_isRegular (flat_x.map_regular ht)
  exact ((M.counit f x).map_smulₛₗ _ _).symm.trans
    ((congrArg (M.counit f x) e).trans ((M.counit f x).map_smulₛₗ _ _))

variable {k : Type} [Field k] [Fact (ringChar k).Prime] {d : ℕ} (L : Dilation k d)
local notation "p" => ringChar k

private noncomputable abbrev baseFrob (q : ℕ) :=
  L.B.iterateFrobenius p (L.β.charP p) q

private lemma frob_over (q m : ℕ) :
    L.frobD q m ≫ L.F.ι m ≫ L.π =
      (L.F.ι (m * p ^ q) ≫ L.π) ≫ baseFrob L q := by
  rw [Scheme.thickFrob_ι_assoc, Category.assoc]
  exact congrArg _ (Scheme.iterateFrobenius_naturality ..).symm

private lemma corner_square (q m : ℕ) (b : BFlag.Side) (n : ℕ) :
    ∃ g, IsPullback (L.F.κι b (m * p ^ q) (n * p ^ q)) g (L.frobD q m)
      (L.F.κι b m n) := by
  have h : (L.F.κι b (m * p ^ q) (n * p ^ q)).IsHypersurface
      ((L.frobD q m).rawMap (L.F.axisD b m ^ n)) := by
    rw [map_pow, BFlag.axisD, Scheme.thickFrob_rawMap, ← pow_mul, Nat.mul_comm _ n]
    exact (L.F.reg_axisD b _).thick _
  obtain ⟨g, hg⟩ := ((L.F.reg_axisD b m).thick n).exists_pullback h
  exact ⟨g, hg.flip⟩

private lemma frob_corner_over {q m : ℕ} {b : BFlag.Side} {n : ℕ} {g}
    (sq : IsPullback (L.F.κι b (m * p ^ q) (n * p ^ q)) g (L.frobD q m)
      (L.F.κι b m n)) :
    g ≫ L.F.κι b m n ≫ L.F.ι m ≫ L.π =
      (L.F.κι b (m * p ^ q) (n * p ^ q) ≫ L.F.ι _ ≫ L.π) ≫ baseFrob L q := by
  rw [← sq.w_assoc, frob_over, ← Category.assoc]

private lemma pow_gt (c : ℤ) :
    ∀ᶠ q : ℕ in atTop, c < ((p ^ q : ℕ) : ℤ) :=
  (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt
    (Fact.out : Nat.Prime p).one_lt)).eventually (eventually_gt_atTop c)

attribute [local instance] Dilation.projective IsProjective.isProper

omit [Fact (Nat.Prime (ringChar k))] in
private lemma split (m Q s a : ℕ) (hm : 0 < m) (A : L.B.Line) :
    (L.X.thickIncl L.F.x hm).lineMap
      ((L.F.ι m).lineMap L.F.Hx ^ (-(a:ℤ)) *
        (L.F.HD m ^ (Q*s) * (L.F.ι m ≫ L.π).lineMap (A ^ Q))) =
      L.F.HD 1 ^ ((Q:ℤ)*s-a) *
        (L.F.ι 1 ≫ L.π).lineMap (L.Δ ^ a * A ^ Q) := by
  have t : L.F.Hx⁻¹ = L.F.H⁻¹ * L.π.lineMap L.Δ := by
    rw [← L.ratio, div_eq_mul_inv, inv_mul_cancel_left]
  rw [map_mul, map_mul, map_zpow, map_pow,
    BFlag.HD, BFlag.HD,
    Scheme.thickIncl_lineMap, Scheme.thickIncl_lineMap,
    ← MonoidHom.comp_apply (L.X.thickIncl ..).lineMap,
    ← Scheme.Hom.comp_lineMap, ← Category.assoc, Scheme.thickIncl_ι,
    zpow_neg, zpow_natCast, ← inv_pow, ← map_inv, t, map_mul, map_inv,
    ← MonoidHom.comp_apply _ L.π.lineMap, ← Scheme.Hom.comp_lineMap,
    map_mul, map_pow, map_pow, mul_pow, zpow_sub, ← Nat.cast_mul, zpow_natCast, zpow_natCast, inv_pow]
  rw [mul_mul_mul_comm, mul_comm (_⁻¹)]

private lemma acyclic_fwd {X Y : Scheme.{0}} {f : X ⟶ Y} (hf : Topology.IsClosedEmbedding f)
    {M : X.Mod} (h : M.Acyclic) : (M.fwd f).Acyclic := by
  intro i hi
  have := h i hi
  exact ((M.isPush_counit f).bijective_H_closed hf i).1.subsingleton

private lemma pos (m s : ℕ) (hm : 0 < m) (hs : m < s) (A : L.B.Line)
    (hA : 0 < A.degree L.β)
    (E : (L.F.D 1).Mod) (hE : E.VB) :
    ∀ᶠ q in atTop, ∀ M : (L.F.D (m * p ^ q)).Mod, M.VB →
      (M.pb (L.X.thickIncl L.F.x (mul_pow_pos' hm q))).Equiv E →
      ((M.fwd (L.frobD q m)).twist
        (L.F.HD m ^ s * (L.F.ι m ≫ L.π).lineMap A)).Acyclic := by
  obtain ⟨c, hc⟩ := L.acyclic_high hE.fp
  filter_upwards [pow_gt (k:=k) c] with q hq
  intro M hM e
  apply Acyclic.of_equiv _ (fwdTwist ..).symm
  apply acyclic_fwd (L.X.thickFrob_isClosedEmbedding ..)
  rw [map_mul, map_pow, BFlag.HD, Scheme.thickFrob_lineMap, ← pow_mul,
    ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, frob_over,
    Scheme.Hom.comp_lineMap _ (baseFrob ..), MonoidHom.comp_apply,
    Scheme.iterateFrobenius_lineMap]
  apply (hM.powFlat (L.F.reg_x.thick _) L.over.x_regular).acyclic_twist
    (L.F.reg_x.pull _) (L.F.reg_x.thickIncl_one _) e
  intro a ha
  rw [split]
  apply hc
  · rw [LineBundle.degree_mul _ L.dim.le, LineBundle.degree_pow _ L.dim.le,
      LineBundle.degree_pow _ L.dim.le]
    exact hq.le.trans (le_add_of_nonneg_of_le (mul_nonneg (by omega) L.nonneg)
      (le_mul_of_one_le_right (by omega) (by omega)))
  · have h : p ^ q + a ≤ p ^ q * s := by
      calc
        _ ≤ p ^ q + m * p ^ q := by omega
        _ = p ^ q * (m + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hs
    exact hq.le.trans (le_sub_iff_add_le.mpr (by exact_mod_cast h))

variable [PerfectField k]

private lemma baseFlat (q : ℕ) : Flat (baseFrob L q) := by
  have := L.smooth
  have := SmoothOfRelativeDimension.smooth 1 L.β
  exact L.β.iterateFrobenius_flat ..

private lemma laws : DilateLaws L where
  regular q m {M} h := by
    apply torsionFree _ (L.X.thickFrob_isClosedEmbedding ..) _ h
    have := L.over.flat_D (m * p ^ q)
    have := baseFlat L q
    rw [frob_over]
    infer_instance
  regular_corner q m {M} h b n := by
    obtain ⟨g, sq⟩ := corner_square L q m b n
    have hf : Topology.IsClosedEmbedding (L.frobD q m) :=
      L.X.thickFrob_isClosedEmbedding ..
    have fl : Flat (g ≫ L.F.κι b m n ≫ L.F.ι m ≫ L.π) := by
      rw [frob_corner_over L sq]
      have := baseFlat L q
      have := (L.over.finite_flat_corner b (m * p ^ q) (n * p ^ q)).2
      infer_instance
    intro x t ht
    let e := pbFwd sq h.fp.qc
    exact IsSMulRegular.of_injective (e x) (e x).injective
      (torsionFree _ (Scheme.isClosedEmbedding_over hf sq.w.symm) fl (h.pb _) x t ht)
  positive hm hs := pos L _ _ hm hs _
  negative {m} hm {A} hA E hE := by
    choose c hc using L.corner_neg hE
    filter_upwards [eventually_all.mpr (fun b => pow_gt (k:=k) (-c b))] with q hq
    intro M h e b n
    obtain ⟨g, sq⟩ := corner_square L q m b n
    apply ((pbFwd sq h.fp.qc).twist _).sections.toEquiv.subsingleton_congr.mpr
    rw [subsingleton_sections_fwd_twist, ← MonoidHom.comp_apply,
      ← Scheme.Hom.comp_lineMap, frob_corner_over L sq, Scheme.Hom.comp_lineMap,
      MonoidHom.comp_apply, Scheme.iterateFrobenius_lineMap]
    apply hc b _ _ M h e
    rw [LineBundle.degree_pow _ L.dim.le, Nat.cast_mul, mul_comm (m:ℤ), mul_assoc,
      ← mul_add]
    have := mul_le_mul_of_nonneg_left
      (show m * L.Δ.degree L.β + A.degree L.β ≤ -1 by omega)
      (show (0:ℤ) ≤ ((p ^ q : ℕ) : ℤ) by omega)
    specialize hq b
    rw [mul_neg_one] at this
    omega

public instance : DilateVanish where
  laws L := laws L

end OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint
