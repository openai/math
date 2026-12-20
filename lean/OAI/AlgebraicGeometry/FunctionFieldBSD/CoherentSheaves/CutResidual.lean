module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Cut
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CutScheme
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Module
import OAI.NumberTheory.Transcendence.Geo.Topos.Quotient

/-!
# Residual exact sequence

Given an ambient cut by a product s*t (e.g., a thickening (a+b)D),
the cut by t is residual to the cut by s, assuming s a nonzerodivisor
upstairs. There is a short exact sequence

`0 → M|_t (−s) → M → M|_s → 0`

for vector bundles on the ambient cut.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.ModSh.Hom

lemma exists_desc_of_ker_le {S : Site} {R : RingSh S}
    {M : ModSh R} {N : ModSh R} {P : ModSh R}
    {u : M.Hom N} {v : M.Hom P}
    (hu : ∀ p, Function.Surjective (u p))
    (h : ∀ p, LinearMap.ker (u p) ≤ LinearMap.ker (v p)) :
    ∃ w : N.Hom P, w.comp u = v := by
  choose f hf using fun p => OAI.NumberTheory.Transcendence.QC.exists_desc_of_ker_le (hu p) (h p)
  refine ⟨⟨f, ?_⟩, Hom.ext (funext hf)⟩
  apply u.good.of_surjective hu
  change M.sheets.Map P.sheets (fun p => (f p).comp (u p))
  simp only [hf]
  exact v.good

end OAI.NumberTheory.Transcendence.ModSh.Hom

lemma Module.Flat.exact_smul {R : Type*} (M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Flat R M] {a b : R} (h : Exact (a * ·) (b * ·)) :
    Exact (fun x : M => a • x) (fun x : M => b • x) := by
  have e := Module.Flat.rTensor_exact M
    (f := a • (LinearMap.id : R →ₗ[R] R)) (g := b • LinearMap.id) h
  rw [LinearMap.rTensor_smul, LinearMap.rTensor_smul, LinearMap.rTensor_id] at e
  have comm (a : R) :
      (a • LinearMap.id) ∘ₗ (TensorProduct.lid R M) =
        (TensorProduct.lid R M).toLinearMap ∘ₗ (a • LinearMap.id) := by
    apply LinearMap.ext; intro x
    simp
  exact Exact.of_ladder_linearEquiv_of_exact (comm a) (comm b) e

lemma IsRegular.exact_quot_mul {R S : Type*} [CommRing R] [CommRing S]
    {s t : R} (hs : IsRegular s) {f : R →+* S} (hf : Function.Surjective f)
    (h : RingHom.ker f = Ideal.span {s*t}) : Exact (f t * ·) (f s * ·) := by
  intro x
  change f s * x = 0 ↔ ∃ y, f t * y = x
  constructor
  · obtain ⟨x, rfl⟩ := hf x
    rw [← map_mul, ← RingHom.mem_ker, h, Ideal.mem_span_singleton]
    rintro ⟨y, hy⟩
    rw [mul_assoc] at hy
    exact ⟨f y, by rw [← map_mul, hs.left hy]⟩
  · rintro ⟨y, rfl⟩
    have h0 : f (s*t) = 0 := by rw [← RingHom.mem_ker, h, Ideal.mem_span_singleton]
    rw [← mul_assoc, ← map_mul, h0, zero_mul]

namespace AlgebraicGeometry.Scheme.Hom.IsHypersurface

variable {X Y Z : Scheme.{0}}

lemma exact_residual {s t : X.Raw} {i : Y ⟶ X} (hi : i.IsHypersurface (s*t))
    (hs : ∀ x, IsRegular (s x)) (y : Y) :
    Exact (i.rawMap t y * ·) (i.rawMap s y * ·) := by
  have := hi.closed
  rw [rawMap_apply, rawMap_apply]
  exact (hs _).exact_quot_mul (SurjectiveOnStalks.stalkMap_surjective i y)
    ((i.stalk_ker y).symm.trans (hi.stalk _))

variable {s t : X.Raw} {i : Y ⟶ X} {j : Z ⟶ X} {L : X.Line}
  {M : X.Mod} {N : Y.Mod} {P : Z.Mod}
  {u : ModSh.Map i.map𝒪 M N} {v : ModSh.Map j.map𝒪 (M.twist L⁻¹) P}

lemma shortExact_residual (hi : i.IsHypersurface s) (hj : j.IsHypersurface t)
    (hs : L.Reg s) (h : ∀ x, Exact (fun m : M x => t x • m) (s x • ·))
    (hu : u.IsBC) (hv : v.IsBC) :
    ∃ a : (P.fwd j).Hom M, a.comp v.transpose = M.cutMul hs ∧
      ModSh.ShortExact a u.transpose := by
  have := hi.closed
  have := hj.closed
  have hv' (x : X) := hv.surjective_transpose_closed x
  have hk (x : X) (m : M x) : v.transpose x m = 0 ↔ M.cutMul hs x m = 0 :=
    (hj.exact_transpose hv x m).trans (h x m).symm
  obtain ⟨a, ha⟩ := ModSh.Hom.exists_desc_of_ker_le (v := M.cutMul hs) hv'
    (fun x m => (hk x m).mp)
  refine ⟨a, ha, ?_, ?_, hu.surjective_transpose_closed⟩
  · intro x
    refine (injective_iff_map_eq_zero _).mpr ?_
    rintro m
    obtain ⟨m, rfl⟩ := hv' x m
    rw [hk, ← ha]
    exact id
  · intro x
    apply (hv' x).comp_exact_iff_exact.mp
    change Exact ((a.comp v.transpose) x) _
    rw [ha]
    exact hi.exact_transpose hu x

end AlgebraicGeometry.Scheme.Hom.IsHypersurface

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{0}} {a b d : ℕ}

theorem thickIncl_ι (s : X.Raw) (ha : a ≤ d) :
    X.thickIncl s ha ≫ X.thickι s d = X.thickι s a :=
  X.cutIncl_ι _

theorem thickIncl_trans (s : X.Raw) (ha : a ≤ b) (hb : b ≤ d) :
    X.thickIncl s ha ≫ X.thickIncl s hb = X.thickIncl s (ha.trans hb) := by
  rw [← cancel_mono (X.thickι s d), Category.assoc, thickIncl_ι, thickIncl_ι, thickIncl_ι]

theorem thickIncl_refl (s : X.Raw) (a : ℕ) :
    X.thickIncl s (le_refl a) = 𝟙 _ := by
  rw [← cancel_mono (X.thickι s a), thickIncl_ι, Category.id_comp]

end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence.LineBundle.Reg
open _root_.AlgebraicGeometry.Scheme

variable {X : Scheme.{0}} {L : X.Line} {s : X.Raw}
  {a b d : ℕ} (hs : L.Reg s)

include hs

lemma thickIncl (ha : a ≤ d) :
    (X.thickIncl s ha).IsHypersurface ((X.thickι s d).rawMap (s^a)) :=
  (hs.thick a).factor (thickIncl_ι s ha)

lemma thick_residual (hn : ∀ x, IsRegular (s x)) (h : a+b=d) (x : X.thick s d) :
    Exact ((X.thickι s d).rawMap (s^b) x * ·) ((X.thickι s d).rawMap (s^a) x * ·) := by
  apply Hom.IsHypersurface.exact_residual (s := s^a) _ (fun y => (hn y).pow _)
  rw [← pow_add, h]
  exact hs.thick d

variable {ha : a ≤ d} {hb : b ≤ d}
  {M : (X.thick s d).Mod} {N : (X.thick s a).Mod} {P : (X.thick s b).Mod}
  {u : ModSh.Map (X.thickIncl s ha).map𝒪 M N}
  {v : ModSh.Map (X.thickIncl s hb).map𝒪 M P}

/-- Exact sequence with right-hand map restriction from dD to aD; left term
restriction to bD twisted by −aD, for a+b=d.
Use `shortExact_residual` instead directly if the left-hand map matters. -/
lemma thick_exact
    (h : ∀ x, Exact (fun m : M x => (X.thickι s d).rawMap (s^b) x • m)
      ((X.thickι s d).rawMap (s^a) x • ·))
    (hu : u.IsBC) (hv : v.IsBC) :
    ∃ i : ((P.twist ((X.thickι s b).lineMap L ^ (-(a:ℤ)))).fwd (X.thickIncl s hb)).Hom M,
      ModSh.ShortExact i u.transpose := by
  let T := ((X.thickι s d).lineMap (L ^ a))⁻¹
  have hv' : (v.twist T).IsBC := hv
  obtain ⟨i, _, hi⟩ := (hs.thickIncl ha).shortExact_residual
    (hs.thickIncl hb) ((hs.pow a).pull _) h hu hv'
  have e : (X.thickι s b).lineMap L ^ (-(a:ℤ)) = (X.thickIncl s hb).lineMap T := by
    simp only [T, ← thickIncl_ι s hb, Hom.comp_lineMap, MonoidHom.comp_apply, zpow_neg,
      zpow_natCast, map_pow, map_inv]
  rw [e]
  exact ⟨i, hi⟩

lemma thick_exact_vb (hn : ∀ x, IsRegular (s x)) (h : a+b=d) (hM : M.VB)
    (hu : u.IsBC) (hv : v.IsBC) :
    ∃ i : ((P.twist ((X.thickι s b).lineMap L ^ (-(a:ℤ)))).fwd (X.thickIncl s hb)).Hom M,
      ModSh.ShortExact i u.transpose := by
  apply hs.thick_exact _ hu hv
  intro x
  have : Module.Free ((X.thick s d).Os x) (M.stalk x) := (hM x).free
  exact Module.Flat.exact_smul _ (hs.thick_residual hn h x)

end OAI.NumberTheory.Transcendence.LineBundle.Reg
